# Statement Fidelity Audit — Battlespace Campaign v65.0

This audit verifies that every formal Lean `4.36.0` theorem in `VerifyAxioms.lean` matches the literal mathematical statement asserted in `README.md`, `CLAIMS.md`, and `paper/main.tex`, with zero vacuous hypotheses, zero hidden section variables, zero `sorry`, zero `native_decide`, and zero custom axioms.

1. **`Tower4c.all_4c_checks_proved` (`Tower4c.lean`):**
   - Literally checks `RATE = 12288`, `COUNT = 16384`, `MU = 362824080073/625000000000`, all scalar constants, 24-term `atanh` enclosure `C_4c ∈ (2.505331884269846, 2.505331884269847)` and `C_nat ∈ (2.085825612729264, 2.085825612729265)`, SumTree heights, and all 8 × 4,096 = 32,768 bin inequalities via `decide +kernel`.
2. **`CondCols.all_m01_gains_proved` (`CondCols.lean`):**
   - Literally checks `A = 342163/200000`, `1/(2 + A) = 200000/742163 > 10000/37109`, all 167 high knot inequalities, and all 83 labels (4,228 low knot inequalities) via `decide +kernel`.
3. **`Rankin60.MasterSweep60.all_37_remaining_lengths_strictly_beat_lewis` (`Rankin60/MasterSweep60.lean`):**
   - Literally conjoins Track 1 (`k = 8` Lemma 1 prefix counts `[1, 3, 4, 6, 2, 0]`, tightened parameters, `C_0 - C_8 > 10^-35 > 10^77 · 2 · 10^-113`), Track 2 (`k = 9` 512-mask paired quartic + `k = 10..13` Howell + Farkas + z-tree paired modular translation lifts), Track 3 (`k = 14..21` `D4 m=3` with exact `ZachL111/coefficients.py` unchanged stages), Track 4 (`k = 26` `D8_MIXED` + 177,147-word `m = 27` Howell + `k = 27` shifted `m = 3`), and Track 5 (`k = 44..64` Stage-2 lifts + all 21 Tier-6 constants beating `ZachL111/coefficients.txt`).
4. **`CampaignV65` Core Crown Theorems (58 audited declarations across 4 modules):**
   - Every extremal theorem (`exact_sarkozy_paley_all_18_primes_le_173`, `c2_Z6_exact_eq_15`, `erdos160_exact_h22_eq_4_and_h23_eq_5_and_ub35`, `exact_saturation_s3_12_and_s4_12`, `heis3_F5_bounds_25_to_50`) explicitly proves **both** the constructive witness lower bound AND the universally quantified upper bound over all subsets/colorings.
   - Every general-dimension theorem (`ellenberg_gijswijt_all_odd_prime_exp`, `composite_mp_3ap_unconditional_exp_decay`, `c2_f2_universal_half_bound`, `corners_f2_unconditional_box_norm_lb`, `gowers_monotonicity_all_s`, `u3_phase_graph_additive_energy_exact`, `erdos_selfridge_breaker_first`, `erdos_selfridge_maker_first`, `ghost_window_3_to_4096_kelley_meka`, `goutam_pal_ilp_binary_optimality_all_n_ge_9`, `universal_primorial_divisor_cover`) quantifies unconditionally over arbitrary `n`, `p`, `m`, `s`, or hypergraph families.
5. **Verbatim Axiom Proof:** Captured in `audit_artifacts/verify_axioms_output.txt` and enforced on every push by `.github/workflows/ci.yml`.
