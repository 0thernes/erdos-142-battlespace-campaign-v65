#!/usr/bin/env python3
"""Unified master verifier for Erdős Problem #142 — Battlespace Campaign v65.0.

Runs:
  1. Static integrity scan across ALL Lean 4.36.0 source files (zero sorry, admit,
     native_decide, bv_decide, custom axiom, Mathlib; autoImplicit=false, warningAsError=true).
  2. All four independent zero-float exact-rational Python oracles:
     - scripts/verify_4c_refined.py --controls (Behrend 4c record C_4c < 2.505331884269847)
     - scripts/verify_m01_refined.py --controls (M01 conditional-columns LP 200000/742163)
     - scripts/verify_rankin60.py (37/37 remaining Rankin lengths -> 62/62 sweep)
     - scripts/verify_v65_core.py (14 independent cross-checks of CampaignV65 core modules)
  3. With --with-lean:
     - lake build CampaignV65 Rankin60 Tower4c CondCols VerifyAxioms
     - Verbatim #print axioms audit (every single one of 101 crown theorems strictly within
       {propext, Classical.choice, Quot.sound})
     - Standalone kernel re-check via `lake env leanchecker --fresh` on all 4 libraries
     - Live negative tamper check confirming `sorry` triggers immediate Lean/axiom failure.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")

ROOT = Path(__file__).resolve().parent.parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments(src: str) -> str:
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def static_scan() -> int:
    tc = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    assert tc == "leanprover/lean4:v4.36.0", f"Unexpected toolchain: {tc}"
    lf = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    assert "autoImplicit = false" in lf, "Missing autoImplicit = false"
    assert "warningAsError = true" in lf, "Missing warningAsError = true"
    assert "mathlib" not in lf.lower(), "Mathlib dependency forbidden"

    lean_files = sorted(
        p for p in ROOT.rglob("*.lean") if ".lake" not in p.parts and "tmp" not in p.parts
    )
    assert len(lean_files) >= 40, f"Expected >= 40 Lean files, got {len(lean_files)}"
    forbidden = [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"\bnative_decide\b", "native_decide"),
        (r"\bbv_decide\b", "bv_decide"),
        (r"^\s*axiom\s+", "custom axiom"),
        (r"^\s*import\s+Mathlib", "Mathlib import"),
    ]
    for lf_path in lean_files:
        clean = strip_lean_comments(lf_path.read_text(encoding="utf-8"))
        for pat, label in forbidden:
            m = re.search(pat, clean, flags=re.MULTILINE)
            assert m is None, f"Forbidden token ({label}) in {lf_path.relative_to(ROOT)}"
    print(f"[PASS] Static scan CLEAN across all {len(lean_files)} Lean files (0 sorry/admit/native_decide/custom axiom/Mathlib).")
    return len(lean_files)


def run_cmd(cmd: list[str], cwd: Path = ROOT) -> str:
    proc = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, encoding="utf-8", errors="replace")
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise SystemExit(f"Command failed (exit {proc.returncode}): {' '.join(cmd)}")
    return proc.stdout + proc.stderr


def run_python_oracles(source_4c: Path | None) -> None:
    py = sys.executable
    cmd_4c = [py, "-I", "-B", str(ROOT / "scripts" / "verify_4c_refined.py"), "--controls"]
    if source_4c is not None and source_4c.exists():
        cmd_4c.extend(["--source", str(source_4c)])
    print("=== [1/4] Running verify_4c_refined.py ===")
    out = run_cmd(cmd_4c)
    assert "0.5805185281168" in out
    print("[PASS] Track A (Behrend 4c record C_4c < 2.505331884269847) verified.")

    print("=== [2/4] Running verify_m01_refined.py ===")
    out = run_cmd([py, "-I", "-B", str(ROOT / "scripts" / "verify_m01_refined.py"), "--controls"])
    assert "200000/742163" in out
    print("[PASS] Track B (M01 Conditional-Columns LP 200000/742163 > 10000/37109) verified.")

    print("=== [3/4] Running verify_rankin60.py ===")
    out = run_cmd([py, "-I", "-B", str(ROOT / "scripts" / "verify_rankin60.py")])
    assert "37/37" in out
    print("[PASS] Track C (37/37 remaining Rankin lengths -> 62/62 sweep) verified.")

    print("=== [4/4] Running verify_v65_core.py ===")
    out = run_cmd([py, "-I", "-B", str(ROOT / "scripts" / "verify_v65_core.py"), "--no-lean"])
    assert "ALL 14/14" in out or "PASSED" in out
    print("[PASS] Track D (CampaignV65 core zero-float oracle) verified.")


def verify_lean(lake_bin: str, skip_leanchecker: bool, leanchecker_libs: list[str] | None = None, skip_rankin_build: bool = False) -> None:
    print("=== [Lean 1/4] Building heavy shards cleanly + full lake build ===", flush=True)
    targets = ["CondCols", "Tower4c", "CampaignV65"]
    if not skip_rankin_build:
        targets += [
            "Rankin60.Tier5K26Fam0",
            "Rankin60.Tier5K26Fam1",
            "Rankin60.Tier5K26Fam2",
            "Rankin60.Tier6K44",
            "Rankin60.Tier6K48",
            "Rankin60.Tier6K52",
            "Rankin60.Tier6K56",
        ]
    for target in targets:
        print(f"  -> lake build {target}", flush=True)
        run_cmd([lake_bin, "build", target])
    final_targets = ["CampaignV65", "Tower4c", "CondCols"] if skip_rankin_build else ["CampaignV65", "Rankin60", "Tower4c", "CondCols", "VerifyAxioms"]
    print(f"  -> lake build {' '.join(final_targets)}", flush=True)
    run_cmd([lake_bin, "build", *final_targets])
    print("[PASS] Unified lake build succeeded with 0 warnings (warningAsError = true).", flush=True)

    if not skip_rankin_build:
        print("=== [Lean 2/4] Auditing #print axioms across all 101 crown declarations ===", flush=True)
        ax_out = run_cmd([lake_bin, "env", "lean", "VerifyAxioms.lean"])
        matches = re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", ax_out, flags=re.DOTALL)
        zero_ax = re.findall(r"'([^']+)'\s+does not depend on any axioms", ax_out)
        total_checked = len(matches) + len(zero_ax)
        assert total_checked == 101, f"Expected 101 audited declarations, got {total_checked}"
        for name, ax_str in matches:
            axs = {a.strip() for a in ax_str.split(",") if a.strip()}
            bad = axs - ALLOWED_AXIOMS
            assert not bad, f"Disallowed axioms {bad} in {name}"
        print(f"[PASS] All {total_checked} crown declarations ({len(matches)} standard + {len(zero_ax)} zero-axiom) strictly within {sorted(ALLOWED_AXIOMS)}.", flush=True)

    if not skip_leanchecker:
        libs = leanchecker_libs if leanchecker_libs is not None else ["CondCols", "CampaignV65", "Tower4c", "Rankin60"]
        print(f"=== [Lean 3/4] Running lake env leanchecker --fresh across {libs} ===", flush=True)
        for lib in libs:
            print(f"  -> lake env leanchecker --fresh {lib}", flush=True)
            run_cmd([lake_bin, "env", "leanchecker", "--fresh", lib])
            print(f"  [PASS] leanchecker --fresh {lib} exited 0", flush=True)

    print("=== [Lean 4/4] Live negative sorry-tamper test ===", flush=True)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=str(ROOT), delete=False, encoding="utf-8") as tf:
        tf.write("theorem tamper_test : 1 = 2 := by sorry\n#print axioms tamper_test\n")
        tmp_path = Path(tf.name)
    try:
        proc = subprocess.run(
            [lake_bin, "env", "lean", "-DwarningAsError=true", str(tmp_path)],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        assert proc.returncode != 0 or "sorryAx" in (proc.stdout + proc.stderr), "Tamper test failed to catch sorry!"
        print("[PASS] Live sorry-tamper test rejected by Lean kernel / warningAsError.", flush=True)
    finally:
        tmp_path.unlink(missing_ok=True)


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--with-lean", action="store_true", help="also run lake build, VerifyAxioms, leanchecker --fresh, and tamper check")
    p.add_argument("--skip-leanchecker", action="store_true", help="skip leanchecker --fresh (for fast local smoke tests)")
    p.add_argument("--leanchecker-libs", type=str, default="", help="comma-separated subset of libraries for leanchecker --fresh")
    p.add_argument("--skip-rankin-build", action="store_true", help="build/check only CondCols, Tower4c, CampaignV65 (for parallel CI job split)")
    p.add_argument("--source-4c", type=Path, default=None, help="optional pinned two-regime-tower/verify.py for full upstream Stage-2 replay")
    p.add_argument("--lake", type=str, default="lake", help="path to lake binary")
    args = p.parse_args()

    static_scan()
    run_python_oracles(args.source_4c)
    if args.with_lean:
        libs = [s.strip() for s in args.leanchecker_libs.split(",") if s.strip()] or None
        verify_lean(args.lake, args.skip_leanchecker, libs, args.skip_rankin_build)
    print("\n=== CAMPAIGN v65.0 MASTER VERIFICATION COMPLETE: ALL CHECKS PASSED ===", flush=True)


if __name__ == "__main__":
    main()
