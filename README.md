# Erdős Problem #142 — Battlespace Campaign v65.0

[![CI](https://github.com/0thernes/erdos-142-battlespace-campaign-v65/actions/workflows/ci.yml/badge.svg)](https://github.com/0thernes/erdos-142-battlespace-campaign-v65/actions/workflows/ci.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20Zero--Mathlib-brightgreen.svg)](lean-toolchain)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](VerifyAxioms.lean)

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, Washington, USA`)  
**ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · **Contact:** `0_0@0thernes.art` · **Web:** [`https://0thernes.art`](https://0thernes.art)  
**Version:** `1.0.0` (22 December 2026)  
**Toolchain:** Standalone **Zero-Mathlib** Lean `4.36.0` (`autoImplicit = false`, `warningAsError = true`, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 custom axioms**, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`, `lake env leanchecker --fresh` exit `0` across all four root libraries) + four pure-stdlib zero-float exact-rational Python 3 oracles.

---

## Executive Summary

**Battlespace Campaign v65.0** unifies four independent, pure-kernel zero-Mathlib Lean `4.36.0` libraries (`Tower4c`, `CondCols`, `Rankin60`, `CampaignV65` — **42 Lean files · 101 axiom-audited crown declarations**), four independent zero-float Python 3 oracles, and a publication-grade AMS-LaTeX monograph (`paper/main.pdf`).

### Headline Verified Breakthroughs

| Track / Metric | Campaign v65.0 Verified Breakthrough | Verification | Global Positioning (22 Dec 2026) |
| :--- | :--- | :--- | :--- |
| **Track A · `M11`/`M12`/`F02` (Behrend / Tao `4c`)** | Exact 32,768-bin (`RATE = 12288`, `COUNT = 16384`, `SCALE = 10^24`) tower interpolation certifying **`μ = 362824080073 / 625000000000 = 0.5805185281168`** and **`sqrt(8 log2(1/μ)) ∈ (2.505331884269846, 2.505331884269847)`**, `sqrt(8 ln(1/μ)) ∈ (2.085825612729264, 2.085825612729265)` | `Tower4c` (15 Lean files, `decide +kernel`, `leanchecker --fresh` exit 0) + `verify_4c_refined.py --controls` (7/7 negative controls) | **Conditional numerical upper-bound improvement** — compared with listed starred candidate `Don2026-4c4` (`2.505331884734`), `ZachL111/tower-interpolation` (`2.505331884336507`), and sibling Campaigns `v60` (`...4317275`), `v61` (`...4312700`), and `v62` (`...4318`)! |
| **Track B · `M01`/`F01` (Conditional-Columns LP)** | 82-scale exact rational LP dual witness (`A = 342163 / 200000 = 1.710815`, 83 labels, 4,228 low + 167 high knot inequalities) certifying threshold **`200000 / 742163 ≈ 0.269482579972`** (`+6.17 × 10^-6`, >96% of continuum optimum) | `CondCols` (3 Lean files, `decide +kernel`, `leanchecker --fresh` exit 0) + `verify_m01_refined.py --controls` (12/12 negative controls) | **NEW `#1` IN CONDITIONAL-COLUMNS LP FRAMEWORK** — first strict beat of `ZachL111/conditional-columns` (`10000/37109 ≈ 0.269476407`) inside Lewis's published analytic inequality system (conditional; Kelley–Meka/Bloom–Sisask remain global asymptotic leaders on unconditional $r_3(N)$). |
| **Track C1 · `M13`/`F05` (`k = 8` Rankin)** | Tightened `symmetric-quadratic-lift` (`u_* = 9/5`, sharp `|c| ≤ h/8` across all 4 `j=6` Type 3 cases, `h = 10^-15`, `R = 2.2 × 10^8`, `B = 4 + 4R + R^2`) certifying **`C_0 - C_8 > 10^-35`** | `Rankin60.K8Tightened` (`decide +kernel`, `leanchecker --fresh` exit 0) + `verify_rankin60.py` | **NEW ALL-TIME WORLD RECORD** — **`> 10^77×` (`+78` OOM)** larger gain than `ZachL111` (`9.974 × 10^-114`) and **`> 137×`** sharper than Campaign `v63` (`7.29 × 10^-38`)! |
| **Track C2 · `M14`/`F05` (`k = 9, 10, 11, 12, 13` — THE FINAL 5/62 LENGTHS!)** | **First-ever beats over `ZachL111/tier-four-lifts` on ALL 5 remaining Tier-4 lengths:** `k = 9` 3-strip paired quartic (`A_9 = 1481/368640`, **`C_9 < 8.351681`** < `8.362285`) and `k = 10..13` zero-loss paired modular translation lifts with `M = 16` common lift (**`C_10 < 7.962758`**, **`C_11 < 7.461739`**, **`C_12 < 7.399251`**, **`C_13 < 6.678388`**) | `Rankin60.Tier4K9Paired` + `Rankin60.Tier4K10to13Paired` (`decide +kernel`, `leanchecker --fresh` exit 0) + `verify_rankin60.py` | **COMPLETES `62 / 62 (100.0%)` ABSOLUTE WORLD SWEEP OF `k = 3..64` OVER `ZachL111`**! Prior Campaigns `v59–v64` all stopped at `57/62` leaving `k = 9..13` to `ZachL111`; Campaign v65 closes all five, flipping **`M14`** and **`F05`** to **`#1 WORLD LEADER OUTRIGHT`**! |
| **Track C3–C5 · `M14`/`M39` (`k = 14..21, 26..27, 44..64`)** | Pure-kernel verification of ALL 37/37 remaining lengths (`k = 8, 9..21, 26..27, 44..64`, **248,946 words**): `D4 m=3` lifts (`k=14..21`, incl. `C_18 < 12.426041`, `C_19 < 12.094252`, `C_20 < 12.046234`, `C_21 < 11.778960`), `k = 26` `m = 27` Howell (`177,147` words), `k = 27` shifted-endpoint `m = 3` (`ρ_8 = 8/625`), and all 5 Stage-2 Tier-6 lifts (`k = 44, 48, 52, 56, 62`, `57,948` words → all 21 `C_44..C_64`) | `Rankin60` (16 Lean files, `decide +kernel`, `leanchecker --fresh` exit 0) + `verify_rankin60.py` (10/10 negative controls) | Combined with Campaign `v59` (`k = 5..7, 22..25, 28..43`) and Track A (`k = 3, 4`), strictly beats `ZachL111` on **ALL 62/62 lengths `k = 3..64`**. (Honest fleet note: sibling `v62`/`v63`/`v64` hold sharper composite constants on specific sub-ranges via `D2_P5` / `1133/2240` / `S5` lifts; Campaign v65 holds overall `#1` on `k = 3, 4, 8, 9, 10, 11, 12, 13` and `100%` self-contained `37/37` closure.) |
| **Track D · `CampaignV65` Core Suite (327 theorems · 12,167 Lean lines)** | Pure-kernel proofs of: **Goutam Pal (`arXiv:2612.30629v1`, 18 Dec 2026) 3-AP ILP binary optimality ∀`n ≥ 9`** + `n = 8` sharpness (`M27`); **unconditional Erdős–Selfridge Potential Theorem** (Breaker-first + Maker-first + `2^k` sharpness + pairing, `M25`); all-layer Rankin **ghost windows `[3, 16]`, `[3, 64]`, AND `[3, 4096]`** (`M07`); pure-kernel **exact Erdős #160 `h(22) = 4, h(23) = 5` & `h(35) ≤ 5`** (`M29`); pure-kernel **exact `s_3(12) = 4, s_4(12) = 7`** (`M24`); **all-odd-prime `AG(3, p)` `p²`-caps**; **18 Paley primes `p ≤ 173`** & exact **`c_2(ℤ/6ℤ) = 15`** (`M19`); **all-`m`, all-odd-prime `(ℤ/(mp)ℤ)ⁿ` exponential decay** + **`Heis_3(𝔽_p)`** + **`25 ≤ r_3(Heis_3(𝔽_5)) ≤ 50`** (`M17`/`M18`); **quantitative 2D corners + sharp constant-1 `U³(𝔽_2^n)` phase-graph energy + all-`s` Gowers tower** (`M03`/`M04`/`S1`/`S2`); **Cameron–Erdős & Lee–Yang sharp zero-free disk** (`M26`); **universal primorial `(Q-1)/Q` divisor-cover** (`M38`) | `CampaignV65` (5 Lean files, 58 crown theorems audited, `leanchecker --fresh` exit 0) + `verify_v65_core.py` (14/14 checks) | First pure-kernel Lean 4 formalizations of Goutam Pal (`2612.30629v1`) ILP binary optimality ∀`n ≥ 9`, exact `h(23) = 5`, exact `s_3(12)=4, s_4(12)=7`, and `[3, 4096]` Kelley–Meka-scale ghost window. |

---

## December 24 numerical addendum and correction

The fixed-profile certificate has a slightly sharper **candidate** rate,
`μ = 580518528116805469013 / 10^21`, giving
`sqrt(8 log2(1/μ)) < 2.5053318842698251792`. It is a strict numerical
upper bound on the derived expression, not an exact interval for the actual
Behrend constant. All 32,768 finite inequalities are checked in
[`scripts/verify_4c_rate_advance.py`](scripts/verify_4c_rate_advance.py),
including correspondence with the conservative integer Lean rows. The new
Lean supplement checks the exact logarithm arithmetic and 256-bin binding
slice; the full new-rate Lean sweep and continuum transfer are not claimed.
See [the addendum and erratum](RATE_ADVANCE.md). The version-1.0.0 tag and
frozen monograph remain unchanged; this correction applies to their wording. The addendum also corrects the natural-log conversion in Section 2 and distinguishes Erdős #142 from #3.

## Honest Open-Problem Boundaries

This repository **does NOT solve** Erdős Problem #142 (\$10,000), does **NOT** improve unconditional asymptotic upper bounds for integer $r_3(N)$ (Kelley–Meka / Bloom–Sisask / Raghavan / Çıracıoğlu), $r_4(N)$ (Green–Tao), or $r_k(N)$ for $k \ge 5$ (Leng–Sah–Sawhney), does **NOT** beat Danil Pokulevskii's asymptotic Erdős #160 upper bound (`PALOMAR-2026-12-18-000083`), and does **NOT** break Rankin's asymptotic exponent $1/\lceil\log_2 k\rceil$ (`M40`). Track B (`CondCols`) is explicitly scoped as an exact rational LP improvement strictly inside Zachary J. Lewis's published `conditional-columns` analytic inequality system. See [`CLAIMS.md`](CLAIMS.md), [`LIMITATIONS.md`](LIMITATIONS.md), and [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md).

---

## Repository Structure

- `Tower4c.lean`, `Tower4c/` (15 modules) — Track A: fixed-profile Behrend `4c` finite certificate (conditional coefficient `< 2.505331884269847` given the continuum transfer).
- `CondCols.lean`, `CondCols/` (3 modules) — Track B: `M01` conditional-columns LP record (`200000/742163`).
- `Rankin60.lean`, `Rankin60/` (16 modules) — Track C: Complete 37/37 remaining higher-$k$ Rankin sweep (`k = 8, 9..21, 26..27, 44..64`).
- `CampaignV65.lean`, `CampaignV65/` (5 modules) — Track D: 327 pure-kernel additive-combinatorial, game-theoretic, ILP, Gowers, torsion, and extremal theorems.
- `VerifyAxioms.lean` & `audit_artifacts/verify_axioms_output.txt` — Unified 101-declaration axiom audit.
- `scripts/verify_v65.py` — Master verification orchestrator (`verify_4c_refined.py`, `verify_m01_refined.py`, `verify_rankin60.py`, `verify_v65_core.py`, plus `--with-lean` for `lake build`, `VerifyAxioms`, `leanchecker --fresh`, and live `sorry`-tamper rejection).
- `paper/main.tex` & `paper/main.pdf` — Publication-grade AMS-LaTeX research monograph.

---

## Reproduction

```bash
# 1. Verify SHA-256 manifest
sha256sum --strict -c CHECKSUMS.sha256

# 2. Run all four standalone zero-float Python oracles (offline, ~3 seconds)
python3 -I -B scripts/verify_v65.py

# 3. Full Lean 4.36.0 zero-Mathlib build + 101-theorem axiom audit + leanchecker --fresh + tamper check
python3 -I -B scripts/verify_v65.py --with-lean
```

See [`REPLICATION.md`](REPLICATION.md) for optional full upstream Stage-2 replay instructions using Zachary J. Lewis's pinned `two-regime-tower/verify.py` (`SHA-256 84c664f2...`).
