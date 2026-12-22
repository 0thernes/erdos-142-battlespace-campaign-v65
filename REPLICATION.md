# Replication Guide — Battlespace Campaign v65.0

## Prerequisites
- **Lean 4:** `leanprover/lean4:v4.36.0` (managed automatically by `elan` via `lean-toolchain`; **zero Mathlib / external Lean packages**).
- **Python:** Python `3.11+` standard library only (`ast`, `fractions`, `hashlib`, `json`, `math`, `pathlib`, `subprocess`). Zero third-party pip packages required.
- **LaTeX (optional, to rebuild `paper/main.pdf`):** Tectonic `0.15+` or TeX Live (`pdflatex`).

## Step 1: Verify File Integrity
```bash
sha256sum --strict -c CHECKSUMS.sha256
```

## Step 2: Run All Four Standalone Zero-Float Python Oracles (~3 seconds, offline)
```bash
python3 -I -B scripts/verify_v65.py
```

## Step 3: Optional Full Upstream Stage-2 Replay for Track A (`4c`)
To additionally replay Zachary J. Lewis's Stage-2 checks directly against his pinned `two-regime-tower/verify.py` (`SHA-256 84c664f225da18904e753b2914ee212a08296e7578703f9590d191aa2f1b8d9b`):
```bash
curl -sSfL https://raw.githubusercontent.com/ZachL111/erdos-142/98fc98548185f391bccb8c0db36ca92de371645b/two-regime-tower/verify.py -o /tmp/two_regime_verify.py
echo "84c664f225da18904e753b2914ee212a08296e7578703f9590d191aa2f1b8d9b  /tmp/two_regime_verify.py" | sha256sum -c -
python3 -I -B scripts/verify_4c_refined.py --controls --source /tmp/two_regime_verify.py
```

## Step 4: Full Zero-Mathlib Lean 4.36.0 Build, Axiom Audit, `leanchecker --fresh`, & Tamper Check
```bash
python3 -I -B scripts/verify_v65.py --with-lean
```

Or invoke each Lean step manually:
```bash
lake build CampaignV65 Rankin60 Tower4c CondCols VerifyAxioms
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh CondCols
lake env leanchecker --fresh CampaignV65
lake env leanchecker --fresh Tower4c
lake env leanchecker --fresh Rankin60
```

## Step 5: Rebuild Monograph PDF
```bash
cd paper && tectonic -X compile main.tex
```
