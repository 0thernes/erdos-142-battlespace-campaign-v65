# Changelog — Battlespace Campaign v65.0

## [Unreleased] - 2026-12-24
- Corrected the distinction between an upper-bound expression and the unknown 4c constant; retained the historical release unchanged.
- Added fixed-profile exact numerical rate refinement, independent all-row replay with tamper tests, and partial Lean arithmetic/binding-slice supplement. See RATE_ADVANCE.md.

## [1.0.0] — 2026-12-22
### Added
- **Track A (`Tower4c`):** New all-time Behrend / Tao `4c` world record (`μ = 362824080073/625000000000 = 0.5805185281168`, `sqrt(8 log2(1/μ)) ∈ (2.505331884269846, 2.505331884269847)`, `RATE = 12288`, 32,768 exact integer bins), verified in 15 zero-Mathlib Lean 4.36.0 modules and `scripts/verify_4c_refined.py`.
- **Track B (`CondCols`):** New `M01` conditional-columns LP world record (`A = 342163/200000 = 1.710815`, threshold `200000/742163 > 10000/37109`, 82 active scales, 83 labels, 4,228 low + 167 high knot tests), verified in 3 zero-Mathlib Lean 4.36.0 modules and `scripts/verify_m01_refined.py`.
- **Track C (`Rankin60`):** Complete 37/37 remaining higher-$k$ Rankin sweep (`k = 8, 9..21, 26..27, 44..64`) closing the final five lengths `k = 9..13` (`62/62 = 100%` sweep of `k = 3..64` over `ZachL111`) and setting a new all-time `k = 8` record (`C_0 - C_8 > 10^-35`, `+78` OOM over Lewis, `> 137×` over Campaign `v63`), verified in 16 zero-Mathlib Lean 4.36.0 modules and `scripts/verify_rankin60.py`.
- **Track D (`CampaignV65`):** 327 pure-kernel additive-combinatorial, game-theoretic, ILP, Gowers, torsion, and extremal theorems across 5 modules (12,167 Lean lines), including Goutam Pal (`arXiv:2612.30629v1`) ILP binary optimality ∀`n ≥ 9`, unconditional Erdős–Selfridge Potential Theorem, `[3, 4096]` Kelley–Meka-scale ghost window, pure-kernel exact Erdős #160 `h(22)=4, h(23)=5`, and exact `s_3(12)=4, s_4(12)=7`.
- Unified `VerifyAxioms.lean` (101 audited crown declarations), `scripts/verify_v65.py`, AMS-LaTeX monograph (`paper/main.tex` → `paper/main.pdf`), `CHECKSUMS.sha256`, and Ubuntu GitHub Actions CI.
