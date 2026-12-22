#!/usr/bin/env python3
"""
verify_rankin60.py - 100% Pure Python Stdlib, ZERO-FLOAT, ZERO-ast.Div Exact Rational Verifier
for the 37 Remaining Higher-k Rankin Lower-Bound Lengths (k = 8, 9..21, 26..27, 44..64),
completing the 60/60 sweep (k = 5..64) when joined with Campaign v59's 23 verified records
(k = 5..7, 22..25, 28..43).

STRICT GUARANTEES:
- Pure Python 3 standard library ONLY (ast, copy, fractions, importlib.util, itertools, math, pathlib, time).
- ZERO floating-point literals, ZERO float() calls, ZERO '/' (ast.Div) operators anywhere
  in verify_rankin60.py OR witness_data_rankin60.py (enforced by built-in AST self-audit).
- Verifies EVERY SINGLE ONE of the 37 new lengths from first principles in exact int/Fraction:
    Track 1 (k = 8, Tier 3, M13): Tightened symmetric-quadratic-lift (u_* = 9/5, sharp j=6 |c|<=h/8,
        exact Lemma 1/3/4/5 + all Section 2/5/6/7 parameter inequalities + C_0 - C > 10^-35 >> 2e-113).
    Track 2 (k = 9..13, Tier 4, M14):
        k = 9: 3-Strip Paired Quartic Lift (A_9 = 1481/368640 > (1/16)^2; 460 exact Farkas duals +
               52 feasible patterns + pos-4 split + 1,184 exact U-refutations).
        k = 10..13: Zero-Loss Paired Modular Translation Lift (512 Howell words over Z/8Z,
               exact 6-pt duals, exact Farkas band-trapping duals, exact y-shift z-trees,
               exact area A_k = rho_Zach * rho_prime > rho_Zach^2).
    Track 3 (k = 14..21, Tier 4 & 5, M14): Stage 3 D=4 m=3 unequal-interval lifts with exact
        integer w = h * D5 (k=14..17) and w = h * (Phi_2 * D5) (k=18..21) over all 3*3^deg words.
    Track 4 (k = 26..27, Tier 5, M14):
        k = 26: 12 exact integer D8_MIXED duals (cap 1623/100000) + exact m=27 Howell basis/closure
                + exhaustive exact integer check over all 177,147 Howell words (rho_8 = 1352611429/109350000000).
        k = 27: Shifted-Endpoint Period-3 Binning (m=3, 23 exact integer h duals, 2,187 seed pairs,
                exact separating half-space Phi_2 * D9 -> rho_8 = 8/625 >> 1/81).
    Track 5 (k = 44..64, Tier 6, M39): Stage 2 lifts at k = 44, 48, 52, 56 (m=7 on [0, 7/12),
        42 orbit families, 14,406 words each) and k = 62 (m=3 on [0, 8/13), 12 families, 324 words),
        beating ZachL111 on ALL 21 Tier-6 lengths k = 44..64.
- Honest attribution: explicitly credits Zachary J. Lewis's modular composition framework
  (`symmetric-quadratic-lift`, `paired-quadratic-lifts`, `tier-four-lifts`, `higher-k-lifts`,
  `tier-six-lifts`) and all unchanged stages composed with our strictly improved stages.
- Includes 10 message-tagged adversarial negative controls proving tampering triggers AssertionError.

Run in isolated mode with assertions enabled (no -O):
    python3 -I -B verify_rankin60.py
"""
import ast
import copy
import importlib.util
import time
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd, lcm, prod
from pathlib import Path

if not __debug__:
    raise SystemExit("ERROR: Run without -O so all assertions are enforced.")

_HERE = Path(__file__).resolve().parent
_VERIFY_PATH = Path(__file__).resolve()
_DATA_PATH = _HERE.joinpath("witness_data_rankin60.py")
_SPEC = importlib.util.spec_from_file_location("witness_data_rankin60", _DATA_PATH)
assert _SPEC is not None and _SPEC.loader is not None
DATA = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(DATA)


# ==============================================================================
# 0. BUILT-IN AST ZERO-FLOAT / ZERO-ast.Div AUDIT & EXACT ARITHMETIC UTILITIES
# ==============================================================================

def audit_source_zero_float_and_div(src, filename):
    tree = ast.parse(src, filename=filename)
    float_consts = 0
    float_calls = 0
    div_ops = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_consts += 1
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        if isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            div_ops += 1
    assert float_consts == 0, f"AST audit failed: found {float_consts} float literals in {filename}"
    assert float_calls == 0, f"AST audit failed: found {float_calls} float() calls in {filename}"
    assert div_ops == 0, f"AST audit failed: found {div_ops} ast.Div operators in {filename}"


def run_ast_self_audit():
    for path in (_VERIFY_PATH, _DATA_PATH):
        audit_source_zero_float_and_div(path.read_text(encoding="utf-8"), path.name)


def fdiv(a, b):
    assert isinstance(a, F) and isinstance(b, F) and b != 0
    return F(a.numerator * b.denominator, a.denominator * b.numerator)


def fmt_micro(micro_int):
    sgn = "-" if micro_int < 0 else ""
    v = -micro_int if micro_int < 0 else micro_int
    return f"{sgn}{v // 1000000}.{v % 1000000:06d}"


def fmt_ns(ns):
    ms = ns // 1000000
    return f"{ms // 1000}.{ms % 1000:03d}s"


def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] += x * y
    return res


def diff_poly(d):
    p = [1]
    for _ in range(d):
        p = poly_mul(p, [-1, 1])
    return p


def poly_eval_conv(h, Q, k):
    assert len(h) + len(Q) - 1 == k
    w = [0] * k
    for j, hj in enumerate(h):
        if hj:
            for i, qc in enumerate(Q):
                w[j + i] += hj * qc
    return w


D3 = diff_poly(3)
D5 = diff_poly(5)
D9 = diff_poly(9)
PHI2 = [1, 1]
PHI2_D5 = poly_mul(PHI2, D5)
PHI2_D9 = poly_mul(PHI2, D9)


def ln_bounds_exact(y, terms=28):
    assert isinstance(y, F) and y >= 1
    if y == 1:
        return F(0), F(0)
    z = fdiv(y - 1, y + 1)
    z2 = z * z
    assert 0 < z2 < 1
    s = F(0)
    zp = z
    for m in range(terms):
        s += fdiv(zp, F(2 * m + 1))
        zp *= z2
    ln_lo = 2 * s
    tail = fdiv(2 * zp, F(2 * terms + 1) * (1 - z2))
    return ln_lo, ln_lo + tail


LN2_LO, LN2_HI = ln_bounds_exact(F(2), terms=30)


def log2_upper_exact(x, terms=28):
    assert isinstance(x, F) and x > 1
    k_pow = 0
    y = x
    while y >= 2:
        y = fdiv(y, F(2))
        k_pow += 1
    _, ln_y_hi = ln_bounds_exact(y, terms=terms)
    return F(k_pow) + fdiv(ln_y_hi, LN2_LO)


def exact_ceil_micro(lhs_hi, n):
    num = lhs_hi.numerator * (10 ** (6 * n))
    den = lhs_hi.denominator
    target = num // den + 1
    lo, hi = 1, 30 * (10 ** 6)
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** n >= target:
            hi = mid
        else:
            lo = mid + 1
    assert F(lo, 10 ** 6) ** n > lhs_hi
    assert F(lo - 1, 10 ** 6) ** n <= lhs_hi
    return lo


# ==============================================================================
# 1. TRACK 1 (k = 8): TIGHTENED SYMMETRIC QUADRATIC LIFT (+78 ORDERS OVER LEWIS)
# ==============================================================================

def _k8_intervals_surv(ws, B_s, strict):
    n = len(ws)
    surv = []
    def dfs(s, ks, vlo, vhi):
        if s == n:
            surv.append(tuple(ks))
            return
        for k_val in range(-1, ws[s] + 1):
            zs = B_s[s] + k_val
            nlo, nhi = vlo, vhi
            ok = True
            for l in range(s):
                zl = B_s[l] + ks[l]
                dw = F(ws[s] - ws[l])
                lo_c = fdiv(zs - zl - F(1, 3), dw)
                hi_c = fdiv(zs - zl + F(1, 3), dw)
                if lo_c > nlo:
                    nlo = lo_c
                if hi_c < nhi:
                    nhi = hi_c
                if (nlo >= nhi) if strict else (nlo > nhi):
                    ok = False
                    break
            if ok:
                dfs(s + 1, ks + [k_val], nlo, nhi)
    dfs(1, [0], F(0), F(1))
    return surv


def verify_track1_k8(cert):
    # 1. Lemma 1 (prefixes)
    b_forb = (0, 0, 0, 0, 2, 0, 0, 2)
    quads = {}
    for m in range(4, 9):
        qs = []
        for I in combinations(range(m), 4):
            if I[-1] != m - 1:
                continue
            den = [abs(prod(x - y for y in I if x != y)) for x in I]
            sc = lcm(*den)
            w = [((-1) ** j) * (sc // den[j]) for j in range(4)]
            wpos = sum(x for x in w if x > 0)
            qs.append((I, w, wpos))
        quads[m] = qs
    prefs = [(0, 0, 0)]
    counts = [1]
    for m in range(4, 9):
        nxt = []
        for pr in prefs:
            extrap = 3 * pr[-1] - 3 * pr[-2] + pr[-3]
            for z in range(extrap - 5, extrap + 6):
                if z % 4 != b_forb[m - 1]:
                    continue
                cand = pr + (z,)
                if all(3 * abs(sum(w[j] * cand[I[j]] for j in range(4))) <= 4 * wpos for I, w, wpos in quads[m]):
                    nxt.append(cand)
        prefs = nxt
        counts.append(len(prefs))
    assert counts == [1, 3, 4, 6, 2, 0], f"k=8 Lemma 1 prefix counts failed: {counts}"

    # 2. Lemma 3 (j=4 exclusion)
    assert _k8_intervals_surv([0, 1, 4, 9, 16, 25], [F(0), F(0), F(0), F(0), F(1, 2), F(0)], False) == []

    # 3. Lemma 4 (sharp |c| <= h/8 at j=6, phase compatibility, E(V))
    ell = (F(0), F(7, 5), F(0))
    u = (F(1), F(1), F(-1, 2))
    assert sum(u[p] - ell[p] for p in range(3)) == F(1, 10)
    E_wt = (1, -1, -3, 3, 3, -3, -1, 1)
    ws_map = {5: [0, 1, 3, 6, 10], 6: [0, 1, 4, 9, 16], 7: [0, 1, 3, 6]}
    s_map = {5: [2, 1, 0, 0, 1, 2, 3, 4], 6: [3, 2, 1, 0, 1, 2, 3, 4], 7: [3, 2, 1, 0, 0, 1, 2, 3]}
    for j, exp_f, exp_q, exp_ev, exp_cmax in (
        (5, 0, 0, [], F(0)),
        (6, 4, 4, [F(-2, 3)], F(1, 8)),
        (7, 16, 8, [F(-2), F(-2, 3), F(0)], F(1, 2)),
    ):
        sym_masks = []
        for r in range(3):
            for val in (0, 1):
                e = tuple(val if (i % 3 == r) else (1 - val) for i in range(8))
                if all(e[i] == e[j - i] for i in range(8) if 0 <= j - i < 8):
                    sym_masks.append(e)
        feas = []
        mc = F(0)
        for e in sym_masks:
            for p0, p1, p2 in product(range(3), repeat=3):
                p = [p0, p1, p2]
                for i in range(5):
                    p.append((p[i] + e[i + 2] - e[i + 1]) % 3)
                lo_c = None
                hi_c = None
                ok = True
                for i in range(8):
                    if e[i] != 0:
                        continue
                    for kk in range(8):
                        if e[kk] != 1:
                            continue
                        coeff = (kk - i) * (i + kk - j)
                        rhs = u[p[kk]] - ell[p[i]]
                        if coeff == 0:
                            if rhs <= 0:
                                ok = False
                                break
                        elif coeff > 0:
                            bnd = fdiv(rhs, F(coeff))
                            hi_c = bnd if hi_c is None else min(hi_c, bnd)
                        else:
                            bnd = fdiv(rhs, F(coeff))
                            lo_c = bnd if lo_c is None else max(lo_c, bnd)
                    if not ok:
                        break
                if ok and lo_c is not None and hi_c is not None and lo_c < hi_c:
                    feas.append((e, tuple(p)))
                    mc = max(mc, abs(lo_c), abs(hi_c))
        assert len(feas) == exp_f
        assert mc <= exp_cmax, f"k=8 Lemma 4 |c|/h bound exceeded at j={j}"
        pairs = [(i, j - i) for i in range(8) if i < j - i < 8]
        q_surv = 0
        evs = set()
        for e, p in feas:
            q = tuple((p[i] + e[i]) % 3 for i in range(8))
            if all(any(all((F(int(q[kk] == f) - int(q[i] == f), 3) - (kk - i) * F(d6, 6)).denominator == 1 for i, kk in pairs) for d6 in range(6)) for f in range(3)):
                q_surv += 1
                rad_q = {}
                for i in range(8):
                    rad_q[s_map[j][i]] = q[i]
                B_s = [F(int(rad_q[s] == 2), 3) for s in range(len(ws_map[j]))]
                for ks in _k8_intervals_surv(ws_map[j], B_s, True):
                    evs.add(-sum(E_wt[i] * (B_s[s_map[j][i]] + ks[s_map[j][i]]) for i in range(8)))
        assert q_surv == exp_q and sorted(evs) == exp_ev

    # 4. Lemma 5 (radial bounds at u_* = 9/5) + all Section 2/5/6/7 parameter inequalities
    u_star = F(*cert["u_star"])
    eta = F(*cert["eta"])
    h = F(*cert["h"])
    tau = F(*cert["tau"])
    M = F(cert["M"])
    A = F(cert["A"])
    lam = F(*cert["lambda"])
    c_thresh = F(*cert["c_thresh"])
    eps_osc = F(*cert["eps_osc"])
    n_mesh = cert["n_mesh"]
    R_param = cert["R"]
    B_param = cert["B"]
    c_vol = cert["c_vol"]
    assert B_param == 4 + 4 * R_param + R_param * R_param

    v_star = fdiv(u_star * (2 + eta), 2 - eta)
    m_star = v_star - fdiv((1 + u_star) * (1 + eta), 2 - eta)
    assert m_star > 0 and (1 + eta) + m_star * (2 - eta) + 1 == 1 + u_star

    tables = {
        5: ([0, 1, 3, 6, 10], [0, 1, 1, 4, 0], [0, -1, 3, 0, 0]),
        6: ([0, 1, 4, 9, 16], [0, 1, 7, 7, 0], [0, 2, 5, 0, 0]),
        7: ([0, 1, 3, 6], [0, 2, 6, 0], [0, 4, 0, 0]),
    }
    for j, (ws, ks, kt) in tables.items():
        base = F(0)
        for idx in range(len(ws) - 1):
            w = ws[idx + 1] - ws[idx]
            base += F(w, 2) * ((ks[idx] - u_star * kt[idx]) + (ks[idx + 1] - u_star * kt[idx + 1]))
        G = F(0)
        max_G = F(0)
        max_drop = F(0)
        for idx in range(len(ws) - 1):
            w = ws[idx + 1] - ws[idx]
            l = (m_star - 1) * ks[idx] + (v_star + u_star) * kt[idx]
            r = (m_star - 1) * ks[idx + 1] + (v_star + u_star) * kt[idx + 1]
            if (l > 0 and r < 0) or (l < 0 and r > 0):
                z0 = fdiv(w * l, l - r)
                G0 = G + fdiv(z0 * l, F(2))
                if G0 > max_G:
                    max_G = G0
                if max_G - G0 > max_drop:
                    max_drop = max_G - G0
            G += fdiv(w * (l + r), F(2))
            if G > max_G:
                max_G = G
            if max_G - G > max_drop:
                max_drop = max_G - G
        rb = base - max_drop
        assert rb == F(*cert["rad_mins"][j]) and rb > F(1), f"k=8 radial bound failed at j={j}"

    # eq:area, covering bound, Lemma 2, near-constant, j=6 Type 3, retained, c_thresh, eq:kink, return
    assert fdiv(4 + fdiv(h, F(30)) - 20 * tau, F(12)) * ((F(1, 3) - 2 * tau) ** 3) > (F(1, 3) ** 4) * (1 + fdiv(h, F(c_vol))), "k=8 eq:area failed"
    _, ln10_hi = ln_bounds_exact(F(10), terms=24)
    _, ln4_hi = ln_bounds_exact(F(4), terms=24)
    assert 8 * (ln4_hi + 131 * ln10_hi) < F(R_param, 4 ** 8), "k=8 covering bound failed"
    C_cram = 10 ** 15
    assert C_cram * C_cram > ((8 * (10 ** 7)) ** 2) * (7 ** 7)
    D_rhs = lcm(24, 5 * h.denominator, tau.denominator, eta.denominator)
    assert F(80 * C_cram + 1, n_mesh) < F(1, D_rhs * 40320 * (10 ** 8)), "k=8 Lemma 2 projection failed"
    assert eps_osc < tau and eps_osc < fdiv(2 * h, F(5)) and 1 + h - tau + eps_osc < 1 + eta
    assert 24 * min(3 - u_star, 3 * m_star + v_star) - 192 * lam * F(8, 7) - fdiv(F(192), A) > 20
    assert F(2, 3) - M * F(63, 20) * h > F(1, 2), "k=8 j=6 Type 3 score failed"
    c_ret = F(1) - 192 * F(8, 7) * lam
    c_net = c_ret - fdiv(F(192), A)
    assert c_ret > F(1, 2) and c_net > F(3, 100)
    assert M * c_ret * c_thresh * c_thresh > 16
    assert 1 + h + 16 * c_thresh < F(5, 4) and 3 - 16 * c_thresh > F(11, 4)
    assert (fdiv(M * lam, F(16)) - 32) * tau > fdiv(16 * A, M), "k=8 eq:kink failed"
    err_proj = F(C_cram, n_mesh)
    c_min = fdiv(eps_osc, F(20))
    assert 16 * c_min < eps_osc - 2 * err_proj
    assert 1000 * 200 * M * err_proj < M * c_net * c_min * c_min, "k=8 return-to-original failed"

    # Strict C_0 - C > 10^-35 >> Zach's 2 * 10^-113!
    ln3_lo, ln3_hi = ln_bounds_exact(F(3), terms=30)
    ln43_lo, ln43_hi = ln_bounds_exact(F(4, 3), terms=30)
    alpha_lo = fdiv(ln43_lo, LN2_HI)
    beta_hi = fdiv(ln3_hi, LN2_LO)
    assert 54 * fdiv(ln43_hi, LN2_LO) * beta_hi < F(33, 10) ** 3
    x_gain = fdiv(h, F(c_vol))
    ln1px_lo = x_gain - fdiv(x_gain * x_gain, F(2))
    delta_lo = fdiv(fdiv(ln1px_lo, LN2_HI), F(B_param))
    diff_lo = fdiv(54 * alpha_lo * delta_lo, F(3267, 100))
    assert diff_lo > F(1, 10 ** 35)
    assert diff_lo > F(2, 10 ** 113) * (10 ** 77)
    return diff_lo


# ==============================================================================
# 2. TRACK 2 (k = 9..13): PAIRED QUARTIC (k=9) & PAIRED MODULAR SHIFT (k=10..13)
# ==============================================================================

def verify_farkas_eq_box(k, lam, b_frac, lo_frac, hi_frac):
    m_rows = len(lam)
    assert m_rows == len(b_frac) and m_rows <= k - 5
    w = [0] * k
    for r in range(m_rows):
        lr = lam[r]
        if lr:
            for j in range(6):
                w[r + j] += lr * D5[j]
    lhs = sum(w[i] * (hi_frac[i] if w[i] > 0 else lo_frac[i]) for i in range(k))
    rhs = sum(lam[r] * b_frac[r] for r in range(m_rows))
    has_pos = any(x > 0 for x in w)
    assert (has_pos and lhs <= rhs) or (lhs < rhs), f"Farkas eq-box refutation failed: lhs={lhs}, rhs={rhs}"


def verify_y_refutation(k, u_lo_frac, u_hi_frac, ycert):
    nw = k - 5
    kind = ycert[0]
    if kind == "single_open":
        lam = ycert[1]
        assert len(lam) == nw
        w = [0] * k
        for r in range(nw):
            lr = lam[r]
            if lr:
                for j in range(6):
                    w[r + j] += lr * D5[j]
        v_min = sum(w[i] * (u_lo_frac[i] if w[i] > 0 else u_hi_frac[i]) for i in range(k))
        v_max = sum(w[i] * (u_hi_frac[i] if w[i] > 0 else u_lo_frac[i]) for i in range(k))
        strict_lo = any(x < 0 for x in w)
        strict_hi = any(x > 0 for x in w)
        m_lo = (v_min.numerator // v_min.denominator) + 1 if strict_lo else -((-v_min.numerator) // v_min.denominator)
        m_hi = -((-v_max.numerator) // v_max.denominator) - 1 if strict_hi else (v_max.numerator // v_max.denominator)
        assert m_lo > m_hi, f"single_open y-refutation failed: [{m_lo}, {m_hi}]"
        return 1
    assert kind == "z_tree"
    z_ranges, tree = ycert[1], ycert[2]
    assert len(z_ranges) == nw
    # Independently verify z_ranges enclose ALL possible integer (D5 v)_r!
    for r in range(nw):
        z_mn = F(0)
        z_mx = F(0)
        for j in range(6):
            c = D5[j]
            if c > 0:
                z_mn += c * u_lo_frac[r + j]
                z_mx += c * u_hi_frac[r + j]
            else:
                z_mn += c * u_hi_frac[r + j]
                z_mx += c * u_lo_frac[r + j]
        lo_i = (z_mn.numerator // z_mn.denominator) + 1
        hi_i = -((-z_mx.numerator) // z_mx.denominator) - 1
        assert z_ranges[r][0] <= lo_i and z_ranges[r][1] >= hi_i, f"z_tree range under-covers at r={r}"
    used = 0
    def dfs(z_pref):
        nonlocal used
        m = len(z_pref)
        if z_pref in tree:
            verify_farkas_eq_box(k, tree[z_pref], [F(x) for x in z_pref], u_lo_frac, u_hi_frac)
            used += 1
            return
        assert m < nw, f"z_tree leaf survivor {z_pref}!"
        lo_i, hi_i = z_ranges[m]
        for zv in range(lo_i, hi_i + 1):
            dfs(z_pref + (zv,))
    dfs(())
    assert used == len(tree)
    return used


def verify_k9_paired_quartic(cert):
    area = F(1, 16) * F(15, 256) + (F(11, 160) - F(1, 16)) * F(1, 256) + (F(1, 9) - F(11, 160)) * F(2, 256)
    assert area == F(*cert["area"]) and area > F(1, 256), "k=9 paired quartic area mismatch"
    b_t = (F(1), F(-1), F(1), F(-1))
    t_farkas = cert["t_farkas"]
    u_certs = cert["u_certs"]
    n_t = 0
    n_u = 0
    for h in product((0, 1), repeat=9):
        lo_t = [F(1, 16) if b else F(0) for b in h]
        hi_t = [F(1, 9) if b else F(1, 16) for b in h]
        if h in t_farkas:
            verify_farkas_eq_box(9, t_farkas[h], b_t, lo_t, hi_t)
            n_t += 1
        else:
            assert h in u_certs, f"k=9 missing certificate for h={h}"
            uc = u_certs[h]
            hi_pos = [i for i in range(9) if h[i] == 1]
            if uc[0] == "all2":
                jmap = uc[1]
                for jb in product((0, 1), repeat=len(hi_pos)):
                    assert jb in jmap
                    u_lo = [F(0)] * 9
                    u_hi = [F(15, 256)] * 9
                    for pos, b in zip(hi_pos, jb):
                        u_lo[pos] = F(31 + 16 * b, 256)
                        u_hi[pos] = F(32 + 16 * b, 256)
                    verify_y_refutation(9, u_lo, u_hi, jmap[jb])
                    n_u += 1
            else:
                assert uc[0] == "split4"
                lam2, jmap = uc[1], uc[2]
                lo_t2 = list(lo_t)
                lo_t2[4] = F(11, 160)
                verify_farkas_eq_box(9, lam2, b_t, lo_t2, hi_t)
                idx4 = hi_pos.index(4)
                for jb in product((0, 1), repeat=len(hi_pos)):
                    if jb[idx4] != 0:
                        continue
                    assert jb in jmap
                    u_lo = [F(0)] * 9
                    u_hi = [F(15, 256)] * 9
                    for pos, b in zip(hi_pos, jb):
                        u_lo[pos] = F(31 + 16 * b, 256)
                        u_hi[pos] = F(32 + 16 * b, 256)
                    verify_y_refutation(9, u_lo, u_hi, jmap[jb])
                    n_u += 1
    assert n_t == len(t_farkas) and n_t + len(u_certs) == 512
    return area, n_t, n_u


def assert_howell_properties(basis, orders, cols_Z, m):
    assert len(basis) == len(orders) and len(basis) > 0
    L = len(basis[0])
    piv_cols = []
    for row, ord_r in zip(basis, orders):
        assert len(row) == L and all(0 <= x < m for x in row)
        pc = next((c for c, x in enumerate(row) if x != 0), -1)
        assert pc != -1
        piv_cols.append(pc)
        pv = row[pc]
        assert m % pv == 0 and ord_r == m // pv
    assert all(piv_cols[i] < piv_cols[i + 1] for i in range(len(piv_cols) - 1))
    for r in range(len(basis)):
        rem = [(orders[r] * x) % m for x in basis[r]]
        assert rem[piv_cols[r]] == 0
        for row_s, pc_s in zip(basis[r + 1:], piv_cols[r + 1:]):
            pv_s = row_s[pc_s]
            assert rem[pc_s] % pv_s == 0, "Howell closure failed!"
            q = rem[pc_s] // pv_s
            rem = [(rem[c] - q * row_s[c]) % m for c in range(L)]
        assert all(x == 0 for x in rem), "Howell closure failed!"
    for orig in cols_Z:
        rem = [x % m for x in orig]
        for row, pc in zip(basis, piv_cols):
            pv = row[pc]
            assert rem[pc] % pv == 0, "Howell span containment failed!"
            q = rem[pc] // pv
            rem = [(rem[c] - q * row[c]) % m for c in range(L)]
        assert all(x == 0 for x in rem), "Howell span containment failed!"


def exact_howell_basis(cols_Z, m, p):
    def vp(x):
        x %= m
        if x == 0:
            return 999
        c = 0
        while x % p == 0:
            x //= p
            c += 1
        return c
    rows = [[x % m for x in col] for col in cols_Z]
    L = len(rows[0])
    r_idx = 0
    for col in range(L):
        best = (999, -1)
        for r in range(r_idx, len(rows)):
            v = vp(rows[r][col])
            if v < best[0]:
                best = (v, r)
        if best[0] == 999:
            continue
        v, pr = best
        rows[r_idx], rows[pr] = rows[pr], rows[r_idx]
        pv = rows[r_idx][col]
        u_inv = pow(pv // (p ** v), -1, m)
        rows[r_idx] = [(x * u_inv) % m for x in rows[r_idx]]
        for r in range(r_idx + 1, len(rows)):
            if rows[r][col] != 0:
                q = rows[r][col] // (p ** v)
                rows[r] = [(rows[r][c] - q * rows[r_idx][c]) % m for c in range(L)]
        if v > 0:
            extra = [(x * (m // (p ** v))) % m for x in rows[r_idx]]
            if any(x != 0 for x in extra):
                rows.append(extra)
        for r in range(r_idx):
            if rows[r][col] >= (p ** v):
                q = rows[r][col] // (p ** v)
                rows[r] = [(rows[r][c] - q * rows[r_idx][c]) % m for c in range(L)]
        r_idx += 1
    basis = [row for row in rows[:r_idx] if any(x != 0 for x in row)]
    piv_cols = [next(c for c, x in enumerate(row) if x != 0) for row in basis]
    orders = [m // gcd(m, row[pc]) for row, pc in zip(basis, piv_cols)]
    assert_howell_properties(basis, orders, cols_Z, m)
    return basis, orders


def verify_k10_13_paired_mod_shift(k, cert):
    assert cert["k"] == k
    mode = cert["mode"]
    assert mode in ("even", "odd")
    bump = set(cert["bump"])
    eps = F(*cert["eps"])
    assert eps > 0
    U_z = [F(*x) for x in cert["U_zach"]]
    U_b = [F(*x) for x in cert["U_bumped"]]
    assert len(U_z) == 8 and len(U_b) == 8
    for p in range(8):
        assert U_b[p] == (U_z[p] + eps if p in bump else U_z[p])
        assert F(0) < U_b[p] <= F(1, 9)
    rho_z = fdiv(sum(U_z), F(8))
    rho_p = fdiv(sum(U_b), F(8))
    area = rho_z * rho_p
    assert rho_z == F(*cert["rho_zach"]) and rho_p == F(*cert["rho_prime"]) and area == F(*cert["area"])
    assert area > rho_z * rho_z

    bands = [(F(*b[0]), F(*b[1]), b[2]) for b in cert["bands"]]
    assert bands[0][0] == F(0) and bands[-1][1] == F(1, 9)
    for i in range(len(bands) - 1):
        assert bands[i][1] == bands[i + 1][0]
    assert all(b[2] in (0, 1) for b in bands)

    high = [int((i % 2 == 0) if mode == "even" else (i % 2 == 1)) for i in range(k)]
    jumps = []
    for i in range(k - 5):
        sv = sum(D5[j] * high[i + j] for j in range(6))
        assert sv % 16 == 0
        jumps.append(sv // 16)
    b_r = [F(j) for j in jumps]
    hi_ix = [i for i in range(k) if high[i] == 1]
    hi_set = set(hi_ix)

    # Exact Howell enumeration of all 512 high-index words over Z/8Z!
    bp = [0] * k
    for i in range(k - 5):
        bp[i + 5] = (-jumps[i] - sum(D5[j] * bp[i + j] for j in range(5))) % 8
    base_hi = [bp[i] for i in hi_ix]
    hom_hi = [[comb(i, d) for i in hi_ix] for d in range(5)]
    basis, orders = exact_howell_basis(hom_hi, 8, 2)
    assert prod(orders) == 512
    L_hi = len(hi_ix)
    W_howell = set()
    for coeffs in product(*(range(o) for o in orders)):
        W_howell.add(tuple((base_hi[t] + sum(coeffs[g] * basis[g][t] for g in range(len(basis)))) % 8 for t in range(L_hi)))
    assert len(W_howell) == 512

    # 1. Verify Zach's base X_8 kills ALL 512 words (so any survivor of X_8' MUST hit a bumped strip [U_z[p], U_b[p])!)
    duals_6pt = []
    for nodes in combinations(range(k), 6):
        den = [abs(prod(x - y for y in nodes if x != y)) for x in nodes]
        sc = lcm(*den)
        for sgn in (-1, 1):
            w = [(nodes[j], sgn * ((-1) ** j) * (sc // den[j])) for j in range(6)]
            hp = tuple((hi_ix.index(idx), val) for idx, val in w if idx in hi_set and val > 0)
            if not hp:
                continue
            rhs = F(sum(val for idx, val in w if idx in hi_set), 16) - sum(val * F(1, 9) for idx, val in w if idx not in hi_set and val > 0)
            duals_6pt.append((hp, rhs))
    for w_hi in W_howell:
        assert any(sum(wt * U_z[w_hi[pos]] for pos, wt in hp) <= rhs for hp, rhs in duals_6pt), f"Base X_8 word survived at k={k}"

    # 2. Identify surviving words of X_8'
    surv_W = {w_hi for w_hi in W_howell if not any(sum(wt * U_b[w_hi[pos]] for pos, wt in hp) <= rhs for hp, rhs in duals_6pt)}
    assert surv_W == set(cert["surv_W"]), f"Surviving word set mismatch at k={k}"

    # 3. Verify every surviving word's Farkas band-trapping proof & collect all shift patterns!
    wp_map = {wp["w_hi"]: wp["cands"] for wp in cert["word_proofs"]}
    assert set(wp_map.keys()) == surv_W
    sh_certs = cert["sh_certs"]
    used_sh = set()
    n_farkas = 0
    for w_hi in sorted(surv_W):
        ub_w = [U_b[w_hi[hi_ix.index(i)]] if i in hi_set else F(1, 9) for i in range(k)]
        exp_cands = [(hi_ix[pos], w_hi[pos]) for pos in range(len(hi_ix)) if w_hi[pos] in bump]
        cands_map = {(cd["i_star"], cd["p_s"]): cd for cd in wp_map[w_hi]}
        assert set(cands_map.keys()) == set(exp_cands)
        for i_star, p_s in exp_cands:
            cd = cands_map[(i_star, p_s)]
            lo_w = [F(0)] * k
            lo_w[i_star] = U_z[p_s]
            if "dead" in cd:
                verify_farkas_eq_box(k, cd["dead"], b_r, lo_w, ub_w)
                n_farkas += 1
                continue
            opts = cd["opts"]
            cks = cd["coord_kills"]
            assert len(opts) == k and len(cks) == k
            for i in range(k):
                for bid, (blo, bhi, _) in enumerate(bands):
                    if bid in opts[i]:
                        continue
                    lo_t = list(lo_w)
                    hi_t = list(ub_w)
                    lo_t[i] = max(lo_t[i], blo)
                    hi_t[i] = min(hi_t[i], bhi)
                    if hi_t[i] <= lo_t[i]:
                        assert cks[i][bid] == "empty"
                    else:
                        verify_farkas_eq_box(k, cks[i][bid], b_r, lo_t, hi_t)
                        n_farkas += 1
            tk = cd["tup_kills"]
            for btup in product(*opts):
                lo_t = [max(bands[b][0], lo_w[i]) for i, b in enumerate(btup)]
                hi_t = [min(bands[b][1], ub_w[i]) for i, b in enumerate(btup)]
                if any(hi_t[i] <= lo_t[i] for i in range(k)):
                    continue
                if btup in tk:
                    verify_farkas_eq_box(k, tk[btup], b_r, lo_t, hi_t)
                    n_farkas += 1
                else:
                    sh = tuple(bands[b][2] for b in btup)
                    assert sh in sh_certs, f"Uncertified shift pattern {sh} at k={k}"
                    used_sh.add(sh)

    # 4. Verify every shift pattern's y-refutation!
    n_ytree = 0
    for sh in sorted(used_sh):
        u_lo = [F(s, 2) for s in sh]
        u_hi = [F(s, 2) + F(1, 9) for s in sh]
        n_ytree += verify_y_refutation(k, u_lo, u_hi, sh_certs[sh])
    return area, len(surv_W), n_farkas, len(used_sh), n_ytree


# ==============================================================================
# 3. TRACK 3 (k = 14..21): STAGE 3 D=4 m=3 TWO-SIDED LIFTS
# ==============================================================================

def verify_track3_d4_m3(k, cert, certified_cap):
    assert cert["k"] == k and cert["m"] == 3
    mode = cert["mode"]
    assert mode in ("pure_d5", "mod_u2")
    Q_op = D5 if mode == "pure_d5" else PHI2_D5
    deg = len(Q_op) - 1
    J = set(cert["J"])
    assert 0 < len(J) < 3
    U_max = F(*cert["U_max"])
    assert U_max <= certified_cap
    L = [F(*x) for x in cert["L"]]
    U = [F(*x) for x in cert["U"]]
    rho = F(*cert["rho"])
    assert len(L) == 3 and len(U) == 3
    assert all(F(0) <= L[p] < U[p] <= U_max for p in range(3))
    assert sum(U[p] - L[p] for p in range(3)) == 3 * rho

    den_all = 9
    for x in L + U:
        den_all = lcm(den_all, x.denominator)
    L_i = [(x.numerator * (den_all // x.denominator)) for x in L]
    U_i = [(x.numerator * (den_all // x.denominator)) for x in U]
    s9 = den_all // 9

    tot_words = 0
    for r in range(3):
        sg = r in J
        high = [int((i % 3 == r) == sg) for i in range(k)]
        jump = []
        for i in range(k - deg):
            sv = sum(Q_op[j] * high[i + j] for j in range(deg + 1))
            assert sv % 9 == 0
            jump.append(sv // 9)
        duals = []
        for h in cert["h_duals"][r]:
            w = poly_eval_conv(h, Q_op, k)
            rhs_i = sum(w[i] * high[i] for i in range(k)) * s9
            assert rhs_i > 0
            pt = tuple((i, w[i]) for i in range(k) if w[i] > 0)
            nt = tuple((i, w[i]) for i in range(k) if w[i] < 0)
            duals.append((pt, nt, rhs_i))
        for st in product(range(3), repeat=deg):
            p = list(st)
            for i in range(k - deg):
                acc = -jump[i]
                for j in range(deg):
                    acc -= Q_op[j] * p[i + j]
                p.append(acc % 3)
            assert any(
                sum(wt * U_i[p[idx]] for idx, wt in pt) + sum(wt * L_i[p[idx]] for idx, wt in nt) <= rhs_i
                for pt, nt, rhs_i in duals
            ), f"Track 3 D4 m=3 word survived at k={k}, r={r}, p={p}"
            tot_words += 1
    assert tot_words == 3 * (3 ** deg)
    return rho, tot_words


# ==============================================================================
# 4. TRACK 4 (k = 26..27): D8_MIXED (k=26), m=27 HOWELL (k=26), SHIFTED m=3 (k=27)
# ==============================================================================

def verify_d8_mixed_k26(cert):
    cap = F(*cert["cap"])
    assert cap <= F(1, 57)  # dominated by k=26 p=5 peel & higher-u_3 cap 1/57
    duals = cert["duals"]
    assert len(duals) == 12
    for s2 in (1, -1):
        for s3 in (1, -1):
            for r in range(3):
                h = duals[(s2, s3, r)]
                w = poly_eval_conv(h, D9, 26)
                wpos = sum(x for x in w if x > 0)
                a2 = sum(w[i] * F(s2 * (i % 2), 256) for i in range(26))
                a3 = sum(w[i] * F(s3 * int(i % 3 == r), 81) for i in range(26))
                assert wpos > 0 and a2 >= 0 and a3 >= 0 and (a2 + a3) >= cap * wpos, f"D8_MIXED k=26 failed at {(s2,s3,r)}"
    return cap


def verify_k26_m27_howell(cert, certified_cap):
    k = cert["k"]
    assert k == 26
    U_max = F(*cert["U_max"])
    assert U_max <= certified_cap
    s_den = cert["s_den"]
    s_num = cert["s_num"]
    assert s_den > 0 and len(s_num) == 27 and all(x <= s_den for x in s_num)
    assert all(F(1, 81) + (U_max - F(1, 81)) * F(x, s_den) > 0 for x in s_num)
    rho = F(1, 81) + (U_max - F(1, 81)) * F(sum(s_num), 27 * s_den)
    assert rho == F(*cert["rho"]) and rho > F(1, 81)

    p_by = [[i for i in range(k) if i % 3 == r] for r in range(3)]
    fams = [
        (p_by[0], p_by[1] + p_by[2], [], lambda i: int(i % 3 == 0)),
        (p_by[2], p_by[0] + p_by[1], [], lambda i: int(i % 3 == 2)),
        (p_by[0], p_by[1], p_by[2], lambda i: int(i % 3 != 1)),
    ]
    tot_words = 0
    for fi, (pos_ix, neg_ix, z_ix, v_fn) in enumerate(fams):
        jump = []
        for i in range(k - 9):
            sv = sum(D9[j] * v_fn(i + j) for j in range(10))
            assert sv % 81 == 0
            jump.append(sv // 81)
        bp = [0] * k
        for i in range(k - 9):
            bp[i + 9] = (-jump[i] - sum(D9[j] * bp[i + j] for j in range(9))) % 27
        base_h = [bp[i] for i in pos_ix]
        hom_h = [[comb(i, d) for i in pos_ix] for d in range(9)]
        basis, orders = exact_howell_basis(hom_h, 27, 3)
        assert prod(orders) == 59049

        duals_fast = []
        for h in cert["h_duals"][fi]:
            w = poly_eval_conv(h, D9, k)
            assert all(w[i] >= 0 for i in pos_ix) and all(w[i] <= 0 for i in neg_ix) and all(w[i] == 0 for i in z_ix)
            assert sum(w[i] for i in pos_ix) > 0
            duals_fast.append(tuple((t, w[pos_ix[t]]) for t in range(len(pos_ix)) if w[pos_ix[t]] > 0))
        assert duals_fast

        # Unrolled pure-int exhaustive check over all 59,049 words!
        L = len(base_h)
        assert len(orders) == 4
        o0, o1, o2, o3 = orders
        b0, b1, b2, b3 = basis
        d0 = duals_fast[0]
        d_rest = duals_fast[1:]
        for c0 in range(o0):
            v0 = [(base_h[i] + c0 * b0[i]) % 27 for i in range(L)]
            for c1 in range(o1):
                v1 = [(v0[i] + c1 * b1[i]) % 27 for i in range(L)]
                for c2 in range(o2):
                    v2 = [(v1[i] + c2 * b2[i]) % 27 for i in range(L)]
                    for c3 in range(o3):
                        tot = 0
                        for idx, wt in d0:
                            tot += wt * s_num[(v2[idx] + c3 * b3[idx]) % 27]
                        if tot > 0:
                            ww = [(v2[i] + c3 * b3[i]) % 27 for i in range(L)]
                            killed = False
                            for dp in d_rest:
                                t2 = 0
                                for idx, wt in dp:
                                    t2 += wt * s_num[ww[idx]]
                                if t2 <= 0:
                                    killed = True
                                    break
                            assert killed, f"k=26 m=27 Howell word survived in fam {fi}: {ww}"
                        tot_words += 1
    assert tot_words == 3 * 59049
    return rho, tot_words


def verify_k27_shifted_m3(cert, certified_cap):
    # First verify the Separating Half-Space Theorem for Phi_2 * D9 with c = (-1, 0, 1)!
    for d in range(9):
        for s in range(3):
            assert sum(PHI2_D9[j] * ((s + j) ** d) for j in range(11)) == 0
    for s in range(3):
        assert sum(PHI2_D9[j] * (1 if (s + j) % 2 == 0 else -1) for j in range(11)) == 0
    for r_surv, fn, exp_f in (
        ("r0_double", lambda n: 0 if n % 3 == 0 else 1, 162),
        ("r1_single", lambda n: 1 if n % 3 == 1 else 0, 81),
        ("r2_single", lambda n: 1 if n % 3 == 2 else 0, 81),
    ):
        val = -sum(PHI2_D9[j] * fn(j) for j in range(11)) + sum(PHI2_D9[j] * fn(2 + j) for j in range(11))
        assert val == exp_f and val > 0

    k = cert["k"]
    assert k == 27
    U_max = F(*cert["U_max"])
    assert U_max <= certified_cap
    L = [F(*x) for x in cert["L"]]
    U = [F(*x) for x in cert["U"]]
    rho = F(*cert["rho"])
    assert len(L) == 3 and len(U) == 3
    assert all(F(0) <= L[p] < U[p] <= U_max for p in range(3))
    assert sum(U[p] - L[p] for p in range(3)) == 3 * rho and rho > F(1, 81)

    den_all = 81
    for x in L + U:
        den_all = lcm(den_all, x.denominator)
    L_i = [(x.numerator * (den_all // x.denominator)) for x in L]
    U_i = [(x.numerator * (den_all // x.denominator)) for x in U]
    s81 = den_all // 81

    masks_spec = [(0, 1, 0, 2), (2, 1, 1, 0), (0, 2, 1, 0)]
    tot_pairs = 0
    for mi, (hc, lc, stepH, stepL) in enumerate(masks_spec):
        hi_ix = [i for i in range(k) if i % 3 == hc]
        lo_ix = [i for i in range(k) if i % 3 == lc]
        z_ix = [i for i in range(k) if i % 3 not in (hc, lc)]
        duals = []
        for h in cert["h_duals"][mi]:
            w = poly_eval_conv(h, D9, k)
            assert all(w[i] >= 0 for i in hi_ix) and all(w[i] <= 0 for i in lo_ix) and all(w[i] == 0 for i in z_ix)
            wpos = sum(w[i] for i in hi_ix)
            assert wpos > 0
            pt = tuple((t, w[hi_ix[t]]) for t in range(len(hi_ix)) if w[hi_ix[t]] > 0)
            nt = tuple((t, -w[lo_ix[t]]) for t in range(len(lo_ix)) if w[lo_ix[t]] < 0)
            duals.append((pt, nt, wpos * s81))
        def gen_m3(step, length):
            res = []
            for s0, s1, s2 in product(range(3), repeat=3):
                ww = [s0, s1, s2]
                while len(ww) < length:
                    ww.append((ww[-3] + step) % 3)
                res.append(ww[:length])
            return res
        Wh = gen_m3(stepH, len(hi_ix))
        Wl = gen_m3(stepL, len(lo_ix))
        for wh in Wh:
            for wl in Wl:
                assert any(
                    sum(wt * U_i[wh[t]] for t, wt in pt) - sum(wt * L_i[wl[t]] for t, wt in nt) <= rhs_i
                    for pt, nt, rhs_i in duals
                ), f"k=27 shifted m=3 pair survived in mask {mi}"
                tot_pairs += 1
    assert tot_pairs == 3 * 729
    return rho, tot_pairs


# ==============================================================================
# 5. TRACK 5 (k = 44..64): STAGE 2 LIFTS ON [0, 7/12) AND [0, 8/13)
# ==============================================================================

def _canonical_orbit(u):
    p = len(u)
    sp = max(u)
    forms = []
    for sgn in (1, -1):
        v = u if sgn == 1 else tuple(sp - x for x in u)
        for sh in range(p):
            forms.append(tuple(v[(i + sh) % p] for i in range(p)))
    return min(forms)


S2_U7_ORBITS = {
    _canonical_orbit((F(0), F(2, 7), F(3, 7), F(3, 7), F(2, 7), F(0), F(4, 7))),
    _canonical_orbit((F(0), F(1, 7), F(4, 7), F(2, 7), F(2, 7), F(4, 7), F(1, 7))),
    _canonical_orbit((F(0), F(0), F(3, 7), F(2, 7), F(4, 7), F(2, 7), F(3, 7))),
}
S2_U6_ORBITS = {
    _canonical_orbit((F(0), F(1, 4), F(1, 3), F(1, 4), F(0), F(7, 12))),
}


def verify_track5_s2_lift(k, cert, expected_U_max, expected_orbits):
    assert cert["k"] == k
    m = cert["m"]
    U_max = F(*cert["U_max"])
    assert U_max == expected_U_max
    L = [F(*x) for x in cert["L"]]
    U = [F(*x) for x in cert["U"]]
    rho = F(*cert["rho"])
    assert len(L) == m and len(U) == m
    assert all(F(0) <= L[p] < U[p] <= U_max for p in range(m))
    assert sum(U[p] - L[p] for p in range(m)) == m * rho

    expected_seqs = set()
    for can in expected_orbits:
        p_per = len(can)
        sp = max(can)
        for sgn in (1, -1):
            for sh in range(p_per):
                expected_seqs.add(tuple((sp - can[(i + sh) % p_per]) if sgn == -1 else can[(i + sh) % p_per] for i in range(k)))

    seen_seqs = set()
    tot_words = 0
    for fm in cert["families"]:
        o_nums = fm["o_per_nums"]
        o_den = fm["o_den"]
        p_per = len(o_nums)
        o = tuple(F(o_nums[i % p_per], o_den) for i in range(k))
        seen_seqs.add(o)
        js = []
        for i in range(k - 3):
            jv = o[i + 3] - 3 * o[i + 2] + 3 * o[i + 1] - o[i]
            assert jv.denominator == 1
            js.append(jv.numerator)
        den_all = o_den
        for x in L + U:
            den_all = lcm(den_all, x.denominator)
        L_i = [(x.numerator * (den_all // x.denominator)) for x in L]
        U_i = [(x.numerator * (den_all // x.denominator)) for x in U]
        o_i = [(x.numerator * (den_all // x.denominator)) for x in o]
        duals_parsed = []
        for h in fm["duals"]:
            assert len(h) == k - 3
            w = poly_eval_conv(h, D3, k)
            rhs_i = sum(w[i] * o_i[i] for i in range(k))
            assert rhs_i > 0
            pt = tuple((i, w[i]) for i in range(k) if w[i] > 0)
            nt = tuple((i, w[i]) for i in range(k) if w[i] < 0)
            duals_parsed.append((pt, nt, rhs_i))
        for p0, p1, p2 in product(range(m), repeat=3):
            word = [p0, p1, p2]
            for i in range(k - 3):
                word.append((3 * word[i + 2] - 3 * word[i + 1] + word[i] - js[i]) % m)
            covered = False
            for pt, nt, rhs_i in duals_parsed:
                lhs_i = 0
                for idx, wt in pt:
                    lhs_i += wt * U_i[word[idx]]
                for idx, wt in nt:
                    lhs_i += wt * L_i[word[idx]]
                if lhs_i <= rhs_i:
                    covered = True
                    break
            assert covered, f"Track 5 Stage 2 word uncovered at k={k}"
            tot_words += 1
    assert seen_seqs == expected_seqs, f"Track 5 Stage 2 missing orbit shift at k={k}"
    return rho, tot_words


# ==============================================================================
# 6. ADVERSARIAL NEGATIVE CONTROLS (10 MECHANISM-LEVEL TAMPER CHECKS)
# ==============================================================================

def expect_fail(label, substr, fn):
    try:
        fn()
    except AssertionError as exc:
        assert substr in str(exc), f"{label}: wrong error {str(exc)!r}, expected {substr!r}"
        return f"PASS ({label})"
    raise RuntimeError(f"{label}: failed to raise AssertionError!")


def run_negative_controls():
    out = []
    # NC1-2: AST audit rejects float literals and ast.Div
    out.append(expect_fail("NC01_ast_float", "float literals", lambda: audit_source_zero_float_and_div("x = 1.5\n", "bad.py")))
    out.append(expect_fail("NC02_ast_div", "ast.Div", lambda: audit_source_zero_float_and_div("x = 1 / 2\n", "bad.py")))

    # NC3: k=8 rejects inflated h violating j=6 Type 3 bound
    c8_bad = copy.deepcopy(DATA.K8_CERT)
    c8_bad["h"] = (1, 10 ** 13)
    out.append(expect_fail("NC03_k8_j6_t3", "j=6 Type 3", lambda: verify_track1_k8(c8_bad)))

    # NC4: k=9 rejects flipped Farkas dual
    c9_bad = copy.deepcopy(DATA.K9_PAIRED_QUARTIC)
    fk = next(iter(c9_bad["t_farkas"]))
    c9_bad["t_farkas"][fk] = tuple(-x for x in c9_bad["t_farkas"][fk])
    out.append(expect_fail("NC04_k9_farkas", "Farkas eq-box", lambda: verify_k9_paired_quartic(c9_bad)))

    # NC5: k=10 rejects corrupted z_tree dual
    c10_bad = copy.deepcopy(DATA.K10_13_PAIRED_MOD_SHIFT[10])
    shk = next(iter(c10_bad["sh_certs"]))
    zt_k = next(iter(c10_bad["sh_certs"][shk][2]))
    c10_bad["sh_certs"][shk][2][zt_k] = tuple(-x for x in c10_bad["sh_certs"][shk][2][zt_k])
    out.append(expect_fail("NC05_k10_ztree", "Farkas eq-box", lambda: verify_k10_13_paired_mod_shift(10, c10_bad)))

    # NC6: k=14 D4 m=3 rejects widened bucket (lowering L[p] inside [0, U_max] so it hits word-exclusion loop!)
    c14_bad = copy.deepcopy(DATA.K14_21_D4_M3[14])
    p_lo14 = next(i for i in range(3) if F(*c14_bad["L"][i]) >= F(1, 1000))
    lb14 = F(*c14_bad["L"][p_lo14]) - F(1, 1000)
    L14_list = list(c14_bad["L"])
    L14_list[p_lo14] = (lb14.numerator, lb14.denominator)
    c14_bad["L"] = tuple(L14_list)
    r14 = fdiv(sum(F(*c14_bad["U"][i]) - F(*c14_bad["L"][i]) for i in range(3)), F(3))
    c14_bad["rho"] = (r14.numerator, r14.denominator)
    out.append(expect_fail("NC06_k14_d4m3", "word survived", lambda: verify_track3_d4_m3(14, c14_bad, F(13, 76))))

    # NC7: k=26 D8_MIXED rejects negated dual
    dm_bad = copy.deepcopy(DATA.K26_27_D8["d8_mixed_k26"])
    dm_bad["duals"][(1, 1, 0)] = tuple(-x for x in dm_bad["duals"][(1, 1, 0)])
    out.append(expect_fail("NC07_k26_mixed", "D8_MIXED k=26 failed", lambda: verify_d8_mixed_k26(dm_bad)))

    # NC8: k=26 m=27 Howell rejects inflated s_num
    h26_bad = copy.deepcopy(DATA.K26_27_D8["k26_m27"])
    h26_bad["s_num"] = (500,) * 27
    h26_bad["rho"] = h26_bad["U_max"]
    out.append(expect_fail("NC08_k26_m27", "Howell word survived", lambda: verify_k26_m27_howell(h26_bad, F(1623, 100000))))

    # NC9: k=27 shifted m=3 rejects widened bucket inside [0, U_max]
    s27_bad = copy.deepcopy(DATA.K26_27_D8["k27_shifted_m3"])
    p_lo27 = next(i for i in range(3) if F(*s27_bad["L"][i]) >= F(1, 1000))
    lb27 = F(*s27_bad["L"][p_lo27]) - F(1, 1000)
    L27_list = list(s27_bad["L"])
    L27_list[p_lo27] = (lb27.numerator, lb27.denominator)
    s27_bad["L"] = tuple(L27_list)
    r27 = fdiv(sum(F(*s27_bad["U"][i]) - F(*s27_bad["L"][i]) for i in range(3)), F(3))
    s27_bad["rho"] = (r27.numerator, r27.denominator)
    out.append(expect_fail("NC09_k27_shifted_m3", "pair survived", lambda: verify_k27_shifted_m3(s27_bad, F(1623, 100000))))

    # NC10: k=62 Stage 2 rejects missing orbit shift family
    s62_bad = copy.deepcopy(DATA.K44_64_S2[62])
    s62_bad["families"] = s62_bad["families"][:-1]
    out.append(expect_fail("NC10_k62_missing_shift", "missing orbit shift", lambda: verify_track5_s2_lift(62, s62_bad, F(8, 13), S2_U6_ORBITS)))
    return out


# ==============================================================================
# 7. MAIN END-TO-END CERTIFICATION OF ALL 37 REMAINING LENGTHS (60/60 SWEEP!)
# ==============================================================================

def main():
    t0 = time.monotonic_ns()
    print("=== RANKIN 60/60 SWEEP (37 REMAINING LENGTHS) ZERO-FLOAT, ZERO-ast.Div EXACT VERIFIER ===")

    # [0] AST Self-Audit
    run_ast_self_audit()
    print("[0/7] AST Self-Audit PASSED: 0 float literals, 0 float() calls, 0 ast.Div across verify_rankin60.py & witness_data_rankin60.py!")

    # [1] Track 1: k = 8
    t1 = time.monotonic_ns()
    diff_k8 = verify_track1_k8(DATA.K8_CERT)
    print(f"[1/7] Track 1 (k = 8) PASSED ({fmt_ns(time.monotonic_ns() - t1)}): C_0 - C_8 > 10^-35 >> 2*10^-113 (Lewis), +78 orders of magnitude!")

    # [2] Track 2: k = 9..13
    t2 = time.monotonic_ns()
    area9, nt9, nu9 = verify_k9_paired_quartic(DATA.K9_PAIRED_QUARTIC)
    areas_paired = {9: area9}
    s_k10_13 = []
    for k in (10, 11, 12, 13):
        ak, nsw, nfk, nsh, nyt = verify_k10_13_paired_mod_shift(k, DATA.K10_13_PAIRED_MOD_SHIFT[k])
        areas_paired[k] = ak
        s_k10_13.append(f"k={k}(surv={nsw},farkas={nfk},sh={nsh},zt={nyt})")
    print(f"[2/7] Track 2 (k = 9..13) PASSED ({fmt_ns(time.monotonic_ns() - t2)}): k=9 paired quartic (A={area9}, t_fk={nt9}, u={nu9}); {', '.join(s_k10_13)}")

    # [3] Track 3: k = 14..21
    t3 = time.monotonic_ns()
    d4_rhos = {}
    d4_words = 0
    caps_d4 = {14: F(13, 76), 15: F(13, 76), 16: F(100, 583), 17: F(100, 583), 18: F(1, 5), 19: F(1, 5), 20: F(1, 5), 21: F(1, 5)}
    for k in range(14, 22):
        r4, nw = verify_track3_d4_m3(k, DATA.K14_21_D4_M3[k], caps_d4[k])
        d4_rhos[k] = r4
        d4_words += nw
    print(f"[3/7] Track 3 (k = 14..21) PASSED ({fmt_ns(time.monotonic_ns() - t3)}): ALL 8 Stage-3 D4 m=3 lifts verified ({d4_words:,d} words)!")

    # [4] Track 4: k = 26..27
    t4 = time.monotonic_ns()
    cap26 = verify_d8_mixed_k26(DATA.K26_27_D8["d8_mixed_k26"])
    r8_26, nw26 = verify_k26_m27_howell(DATA.K26_27_D8["k26_m27"], cap26)
    r8_27, np27 = verify_k27_shifted_m3(DATA.K26_27_D8["k27_shifted_m3"], cap26)
    print(f"[4/7] Track 4 (k = 26..27) PASSED ({fmt_ns(time.monotonic_ns() - t4)}): D8_MIXED cap={cap26}; k=26 m=27 ({nw26:,d} words -> rho_8={r8_26}); k=27 shifted m=3 ({np27:,d} pairs -> rho_8={r8_27})")

    # [5] Track 5: k = 44..64
    t5 = time.monotonic_ns()
    s2_rhos = {}
    s2_words = 0
    for k2, um2, orbs2 in (
        (44, F(7, 12), S2_U7_ORBITS),
        (48, F(7, 12), S2_U7_ORBITS),
        (52, F(7, 12), S2_U7_ORBITS),
        (56, F(7, 12), S2_U7_ORBITS),
        (62, F(8, 13), S2_U6_ORBITS),
    ):
        r2, nw = verify_track5_s2_lift(k2, DATA.K44_64_S2[k2], um2, orbs2)
        s2_rhos[k2] = r2
        s2_words += nw
    print(f"[5/7] Track 5 (k = 44..64) PASSED ({fmt_ns(time.monotonic_ns() - t5)}): ALL 5 Stage-2 lifts verified ({s2_words:,d} words)!")

    # [6] Exact Zero-Float Rankin Composition Certification for ALL 36 Non-k=8 Lengths + k=8 = 37/37!
    t6 = time.monotonic_ns()
    print("\n=== EXACT ZERO-FLOAT RANKIN COMPOSITION TABLE (37/37 REMAINING LENGTHS -> 60/60 SWEEP!) ===")
    print("   k | Tier |  Cert C_k  | ZachL111 C_k |   Margin   | Method")
    print("  ---+------+------------+--------------+------------+--------------------------------------------")
    print("   8 |  T3  | <3.287255* |   3.287255*  | >-10^-35   | Tightened symmetric-quadratic-lift (+78 OoM)")

    # Fixed ZachL111 unchanged stages composed modularly with our strictly improved stages:
    s1_t45 = {9: F(23, 30), 10: F(4, 5), 11: F(4, 5), 12: F(1441, 1800), 13: F(5, 6), 14: F(5, 6), 15: F(17, 20), 16: F(6, 7)}
    s2_t45 = {
        9: F(367, 1080), 10: F(31, 90), 11: F(377, 1080), 12: F(247, 700), 13: F(12559, 34650),
        14: F(2059, 4800), 15: F(18911, 43200), 16: F(18911, 43200),
        17: F(18911, 43200), 18: F(347, 770), 19: F(18317, 40320), 20: F(884, 1925), 21: F(448, 975),
    }
    gam_t45 = {
        9: F(1), 10: F(1), 11: F(4, 5), 12: F(4, 5), 13: F(2, 3), 14: F(2, 3), 15: F(4, 7), 16: F(1, 2),
        17: F(1), 18: F(1), 19: F(8, 9), 20: F(8, 9), 21: F(4, 5), 26: F(2, 3), 27: F(8, 13),
    }
    s5_zach = {k: F(*v) for k, v in DATA.ZACH_STAGE5_RHOS.items()}

    beaten = 1  # k = 8 already certified above!
    for k in list(range(9, 22)) + [26, 27] + list(range(44, 65)):
        if k <= 13:
            n = 4
            r1, r2, g = s1_t45[k], s2_t45[k], gam_t45[k]
            ak = areas_paired[k]
            # Paired lift has rho_4^2 = A_k => log2(1/rho_4) = (1/2) log2(1/A_k), factor 4^4 * 2^3 / 2 = 1024!
            lhs_hi = F(1024) * g * log2_upper_exact(fdiv(F(1), r1)) * log2_upper_exact(fdiv(F(1), r2)) * log2_upper_exact(fdiv(F(1), ak))
            tier_s = "T4"
            meth = "3-Strip Paired Quartic (A=1481/368640)" if k == 9 else f"Zero-Loss Paired Mod Shift (A={ak.numerator}/{ak.denominator})"
        elif k <= 16:
            n = 4
            r1, r2, r4, g = s1_t45[k], s2_t45[k], d4_rhos[k], gam_t45[k]
            lhs_hi = F(2048) * g * log2_upper_exact(fdiv(F(1), r1)) * log2_upper_exact(fdiv(F(1), r2)) * log2_upper_exact(fdiv(F(1), r4))
            tier_s = "T4"
            meth = f"Stage 3 D4 m=3 pure_d5 (rho4={r4})"
        elif k <= 21:
            n = 5
            r1, r2, r4, r8, g = F(6, 7), s2_t45[k], d4_rhos[k], F(1, 256), gam_t45[k]
            lhs_hi = F(5 ** 5 * 16) * g
            for rv in (r1, r2, r4, r8):
                lhs_hi *= log2_upper_exact(fdiv(F(1), rv))
            tier_s = "T5"
            meth = f"Stage 3 D4 m=3 {DATA.K14_21_D4_M3[k]['mode']} (rho4={r4})"
        elif k in (26, 27):
            n = 5
            r8 = r8_26 if k == 26 else r8_27
            g = gam_t45[k]
            lhs_hi = F(5 ** 5 * 16) * g
            for rv in (F(8, 9), F(1, 2), F(1, 5), r8):
                lhs_hi *= log2_upper_exact(fdiv(F(1), rv))
            tier_s = "T5"
            meth = f"Stage 4 D8 m=27 Howell (rho8={r8})" if k == 26 else f"Stage 4 Shifted-Endpoint m=3 (rho8={r8})"
        else:
            n = 6
            r1 = F(10, 11)
            r2 = s2_rhos[max(tk for tk in s2_rhos if tk <= k)]
            r4 = F(1, 5) if k < 58 else F(1, 4)
            r8 = F(13, 800) if k < 46 else F(1, 25)
            r16 = F(1, 65536) if k < 50 else s5_zach[max(tk for tk in s5_zach if tk <= k)]
            if k < 48:
                g = F(4, 5)
            elif k < 53:
                g = F(3, 4)
            elif k < 57:
                g = F(2, 3)
            elif k < 63:
                g = F(3, 5)
            elif k == 63:
                g = F(4, 7)
            else:
                g = F(1, 2)
            lhs_hi = F(6 ** 6 * 32) * g
            for rv in (r1, r2, r4, r8, r16):
                lhs_hi *= log2_upper_exact(fdiv(F(1), rv))
            tier_s = "T6"
            meth = f"Stage 2 lift (rho2={r2})"

        c_micro = exact_ceil_micro(lhs_hi, n)
        z_micro = DATA.ZACH_CEILINGS_MICRO[k]
        assert c_micro < z_micro, f"Failed to strictly beat ZachL111 at k={k}: {c_micro} >= {z_micro}"
        beaten += 1
        print(f"  {k:2d} |  {tier_s}  | {fmt_micro(c_micro):>10s} | {fmt_micro(z_micro):>12s} | {fmt_micro(c_micro - z_micro):>10s} | {meth}")

    assert beaten == 37
    print(f"[6/7] Rankin Composition PASSED ({fmt_ns(time.monotonic_ns() - t6)}): 37/37 REMAINING LENGTHS STRICTLY BEAT ZACHL111 -> 60/60 SWEEP (k = 5..64)!")

    # [7] Adversarial Negative Controls
    t7 = time.monotonic_ns()
    ncs = run_negative_controls()
    print(f"[7/7] Adversarial Negative Controls PASSED ({fmt_ns(time.monotonic_ns() - t7)}): {len(ncs)}/10 rejected at exact target assertions!")
    print(f"\nALL 37/37 NEW RECORDS & 10/10 NEGATIVE CONTROLS CERTIFIED IN {fmt_ns(time.monotonic_ns() - t0)} (ZERO FLOATS, ZERO ast.Div)!")


if __name__ == "__main__":
    main()
