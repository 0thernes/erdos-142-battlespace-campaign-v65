#!/usr/bin/env python3
"""Replay the fixed-profile rate advance, without changing the original witness.

Reconstruct rational rows using the pinned numerical profile, independently
decode the conservative integer rows and height trees, and reject a rate on
the other side of the limiting row. This checks numerical sufficient
inequalities, not the cited continuum transfer or the true Behrend constant.
"""
from __future__ import annotations
from fractions import Fraction as Q
from itertools import accumulate
from math import isqrt
from pathlib import Path
import hashlib
import importlib.util
import json
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
RATE_DEN = 10**21
MU_NUM = 580518528116805469013
CANDIDATE = Q(MU_NUM, RATE_DEN)
BINDING = Q(215265656373667726966128400641374719,
            370816168558799850190950000000000000)
CERT_SHA256 = "aa4a4cf7fbceaeda367a0d4beeeaea6c7b76bc745ae96fd87b6c1b50dff2353e"

def require(test: bool, message: str) -> None:
    if not test:
        raise ValueError(message)

def reject(action, name: str) -> None:
    try:
        action()
    except ValueError:
        print("Rejected:", name)
    else:
        raise ValueError(f"negative control accepted: {name}")

def load_module():
    path = ROOT / "scripts" / "verify_4c_refined.py"
    spec = importlib.util.spec_from_file_location("v65", path)
    if spec is None or spec.loader is None:
        raise RuntimeError("could not load original verifier")
    m = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = m
    spec.loader.exec_module(m)
    return m

def read_certificate(blob: bytes) -> dict:
    require(hashlib.sha256(blob).hexdigest() == CERT_SHA256,
            "original certificate digest mismatch")
    return json.loads(blob)

def integer_rows(n: int) -> list[tuple[int, ...]]:
    result = []
    for k in range(8):
        text = (ROOT / f"Tower4c/Bins{k}.lean").read_text(encoding="utf8")
        values = re.findall(r"\.leaf\s*⟨([0-9, \-]+)⟩", text)
        require(len(values) == 4096, f"wrong bin count in chunk {k}")
        for v in values:
            result.append(tuple(map(int, v.split(","))))
    require(len(result) == 2*n, "wrong total row count")
    return result

def validate_row(values, row, i, n, scale, rate, left):
    j,ch,gi,ui,ia,na,da,ib,nb,db,ic,nc,dc,id_,nd,dd = values
    require(i == j and ch == row.child and 0 <= ch <= 2,
            f"row identity mismatch {i}")
    require(0 <= gi and ui > 0 and Q(gi,scale) <= row.gain
            and Q(ui,scale) >= row.upper, f"nonconservative scalar at {i}")
    def endpoint(k, num, den):
        require(0 <= k < n and den > 0 and 0 <= num <= den,
                f"invalid endpoint {i}")
        return left+Q(k, rate)+Q(num, den*rate)
    for pair, original in (
        ((endpoint(ia,na,da),endpoint(ib,nb,db)), row.direct),
        ((endpoint(ic,nc,dc),endpoint(id_,nd,dd)), row.reflected),
    ):
        require(pair[0] >= pair[1] or original[0] <= pair[0] <= pair[1] <= original[1],
                f"nonconservative interval at {i}")

def interval_log(x: Q) -> tuple[Q, Q]:
    require(x > 1, "log input")
    t = (x-1)/(x+1)
    low = 2*sum(t**(2*j+1)/(2*j+1) for j in range(48))
    return low, low+2*t**97/(97*(1-t*t))

def binary_enclosure(mu: Q, digits: int = 19) -> tuple[int,int]:
    lo,hi = interval_log(1/mu)
    l2,h2 = interval_log(Q(2))
    lo,hi = 8*lo/h2,8*hi/l2
    s=10**digits
    a=isqrt((lo*s*s).numerator//(lo*s*s).denominator)
    b=isqrt((hi*s*s).numerator//(hi*s*s).denominator)+1
    require(Q(a,s)**2 < lo < hi < Q(b,s)**2, "incorrect log enclosure")
    return a,b

def main():
    m=load_module()
    blob=(ROOT/"scripts/cert_data_12288.json").read_bytes()
    c=read_certificate(blob)
    profile=m.read_profile((ROOT/"data/base_profile.json").read_bytes())
    n,rate,scale=c["count"],c["rate"],c["scale"]
    require((n,rate,scale)==(m.COUNT,m.RATE,m.SCALE), "certificate metadata")
    h=c["heights"]
    require(len(h)==2*n and all(type(x) is int and 0 <= x <= scale//100 for x in h),
            "height count/type/range")
    vectors=(h[:n],h[n:],list(map(min,h[:n],h[n:])))
    for name,vec in zip(("Ord","Oth","Min"),vectors,strict=True):
        text=(ROOT/f"Tower4c/Heights{name}.lean").read_text(encoding="utf8")
        from_lean=list(map(int,re.findall(r"\.leaf\s+(\d+)",text)))
        require(from_lean == vec, f"{name} Lean/JSON vector mismatch")
    prefix=[list(accumulate(v,initial=0)) for v in vectors]
    def area(ch,i,num,den,up=False):
        v=vectors[ch][i]*num
        return prefix[ch][i]+((v+den-1)//den if up else v//den)
    parsed=integer_rows(n)
    raw=list(m.lower_rows(profile,c["c_mark_1e6"],c["c_pre_1e6"]))
    require(len(raw)==len(parsed), "rational/integer row counts")
    ratios=[]
    for i,(v,row) in enumerate(zip(parsed,raw,strict=True)):
        validate_row(v,row,i,n,scale,rate,m.L)
        j,ch,gi,ui,ia,na,da,ib,nb,db,ic,nc,dc,id_,nd,dd=v
        direct=max(0,area(ch,ib,nb,db)-area(ch,ia,na,da,True))
        reflected=max(0,area(ch,id_,nd,dd)-area(ch,ic,nc,dc,True))
        ratios.append((Q(gi,scale)+Q(2*direct+reflected,4*rate*scale)
                       +m.LAM*Q(ui,scale))/Q(ui+h[i],scale))
    limiting=min(ratios)
    require(limiting==BINDING and ratios.index(limiting)==16384,
            "binding row changed")
    require(m.MU < CANDIDATE < limiting < Q(MU_NUM+2,RATE_DEN),
            "strict rate order")
    gaps=m.check_vector(raw,h,CANDIDATE)
    require(len(gaps)==32768 and min(gaps)>0, "exact rational candidate residuals")
    require(binary_enclosure(CANDIDATE)==(25053318842698251791,25053318842698251792),
            "candidate conversion")
    require(binary_enclosure(m.MU)==(25053318842698468792,25053318842698468793),
            "historical conversion")
    # Different failure modes, including a bound above the binding rate.
    reject(lambda: m.check_vector(raw,h,Q(MU_NUM+2,RATE_DEN)),"rate above binding row")
    reject(lambda: read_certificate(blob+b" "),"corrupted certificate digest")
    altered=list(parsed[0]); altered[2]+=scale
    reject(lambda: validate_row(tuple(altered),raw[0],0,n,scale,rate,m.L), "invented gain")
    altered=list(parsed[0]); altered[3]=1
    reject(lambda: validate_row(tuple(altered),raw[0],0,n,scale,rate,m.L), "understated cost")
    reject(lambda: m.check_vector(raw,h[:-1],CANDIDATE),"missing height")
    print("PASS: all 32,768 rational and conservative integer rows at MU =", CANDIDATE)
    print("Binding ratio:", limiting)
    print("Derived upper-bound expression in (2.5053318842698251791, 2.5053318842698251792).")
    print("No two-sided interval on the true Behrend constant is claimed.")

if __name__=="__main__":
    main()
