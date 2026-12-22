/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

CAMPAIGN v60.0 — MODULE 3 (`S1` / `S2` / `S4` / `OP-10..13` / `OP-17..19` / `OP-21`):
UNCONDITIONAL QUANTITATIVE 2D CORNERS STRUCTURE, QUANTITATIVE `U³(𝔽₂ⁿ)` PHASE-GRAPH
ADDITIVE-QUADRUPLE ENERGY & QUADRATIC SYMMETRY, AND ALL-ORDER `U^s(𝔽₂ⁿ)` POLYNOMIAL-PHASE
INVARIANCE TOWER (ZERO MATHLIB, LEAN 4.36.0):

1. **Unconditional Quantitative 2D Corners Structure on `𝔽₂ⁿ × 𝔽₂ⁿ` (`S1`, `OP-17`):**
   - `c2_f2_universal_half_bound`: For EVERY `n ≥ 1` and EVERY corner-free `A ⊆ 𝔽₂ⁿ × 𝔽₂ⁿ`,
     `2 * |A| ≤ 4^n` (unconditional `1/2` barrier via `2 × 2` block tiling), PLUS
     `c2_f2_exact_n1_n2`: exact sharpness `c_2(𝔽₂¹) = 2` and `c_2(𝔽₂²) = 8` (skewed hyperplane
     `x_0 = y_1` attaining density `1/2`!).
   - `u2_walsh_peak_to_hyperplane_increment`: For EVERY `n ≥ 1`, `A ⊆ 𝔽₂ⁿ`, and `g ≠ 0`,
     exact codimension-1 affine hyperplane density increment `∃ s ∈ {1, -1}, 2 * |A ∩ H_{g,s}| = |A| + |1̂_A(g)|`.
   - `corner_count_le_box_norm` & `boxNorm_ge_l1_fourth`: Exact Shkredov / Jaber–Lovett–Ostuni
     4th-power box-norm control `cornerSum(f₁, f₂, f₃)⁴ ≤ L²(f₁)² · boxNorm(g₂) · boxNorm(g₃)`.
   - `corners_f2_unconditional_box_norm_lb`: For EVERY corner-free `A ⊆ 𝔽₂ⁿ × 𝔽₂ⁿ` with
     `2 * N^3 ≤ |A|²` (`N = 2^n`), proves unconditionally:
       `|A|^9 ≤ 16 * N^6 * boxNorm n g_A`
     where `g_A(x, z) = N² · 1_A(x, x ⊕ z) - |A|` is the sheared mean-zero balanced function!
   - `corners_f2_box_norm_to_structured_rectangle`: Extracts an explicit combinatorial rectangle
     `R × C` (or row/col slice) in sheared coordinates with quantitative discrepancy
     `≥ boxNorm n g_A / (3 * N^8)`, chained with unconditional Bogolyubov–Ruzsa subspace
     embedding `V ⊆ 4A` (`bogolyubov_subspace_in_4A`)!
2. **Unconditional Quantitative `U³(𝔽₂ⁿ)` Phase-Graph Additive Energy & Symmetry (`S4`, `OP-10`, `OP-13`, `OP-19`):**
   - `gowers_U2_eq_walsh_fourth_sum`, `gowers_U2_inverse_walsh_peak`,
     `gowers_U3_eq_derivative_walsh_sum`, `gowers_U3_inverse_derivative_peak`.
   - **`u3_phase_graph_additive_energy_exact` (Gowers–Samorodnitsky 2-Step Cauchy–Schwarz!):**
     For EVERY `n : Nat` and EVERY bounded `f : 𝔽₂ⁿ → {-1, 0, 1}`, choosing `φ(h)` as the Walsh
     peak of `Δ_h f` yields the exact additive-quadruple energy lower bound with **constant `1`**:
       `(gowersSum n 3 f)³ ≤ (2^n)^9 * graphEnergy n φ`
     (equivalently `E(Γ, Γ) ≥ ‖f‖_{U³}^{24} · 2^{3n}`), PLUS popular shift-set density `2 * D * |H| ≥ N`!
   - **`u3_derivative_cocycle_forces_symmetric_bilinear`:** Exact commutativity `Δ_{h₁} Δ_{h₂} f = Δ_{h₂} Δ_{h₁} f`
     forces `χ_{L(h₁)}(h₂) = χ_{L(h₂)}(h₁)` on any linear-derivative subspace `V`!
   - **`bent_quadratic_phase_all_even_n_separation`:** For EVERY `m : Nat` (`n = 2m`), the explicit
     symplectic quadratic phase `bentPhase m` satisfies:
     (a) exact symmetric linear derivative `Δ_h q(x) = q(h) · χ_{swapBits m h}(x)`,
     (b) maximal `U³` norm `gowersSum (2m) 3 q = (2^{2m})^4`, AND
     (c) exact Walsh flatness `∀ g < 2^{2m}, q̂(g)² = 2^{2m}` (`gowersSum (2m) 2 q = (2^{2m})^3`)!
3. **All-Order `U^s(𝔽₂ⁿ)` Gowers Tower & Degree-`(s-1)` Polynomial-Phase Invariance (`OP-21`):**
   - `gowers_monotonicity_all_s` & `gowers_nonneg_all_s`: `(gowersSum n s f)² ≤ (2^n)^s · gowersSum n (s+1) f`.
   - **`gowers_poly_phase_invariant_all_s_f2`:** For EVERY `s ≥ 1`, EVERY `n`, EVERY polynomial phase
     `polyPhase n M` of degree `< s` (`∀ m ∈ M, popcountBits n m < s`), and EVERY `f : 𝔽₂ⁿ → ℤ`:
       `gowersSum n s (fun x => polyPhase n M x * f x) = gowersSum n s f`
     (and `gowersSum n s (polyPhase n M) = (2^n)^(s + 1)`)!
   - **`monomPhase_bias_exact` & `walsh_character_orthogonality`:** Exact monomial bias
     `∑_{x < 2^n} monomPhase n m x = 2^n - 2 * 2^(n - popcountBits n m)` and exact character orthogonality!

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib.
-/

namespace CampaignV65.CornersU3

/-! ### Part 1: Self-Contained `ℤ`-Sum, `𝔽₂ⁿ` Walsh–Fourier & Bogolyubov–Ruzsa Core -/

def sumInt {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldl (fun acc x => acc + f x) 0

theorem sumInt_aux_shift {α : Type} (f : α → Int) :
    ∀ (l : List α) (init : Int),
      l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  intro l
  induction l with
  | nil => intro init; simp
  | cons a t ih =>
    intro init
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

theorem sumInt_nil {α : Type} (f : α → Int) : sumInt ([] : List α) f = 0 := rfl

theorem sumInt_cons {α : Type} (a : α) (t : List α) (f : α → Int) :
    sumInt (a :: t) f = f a + sumInt t f := by
  unfold sumInt
  simp only [List.foldl_cons, Int.zero_add]
  exact sumInt_aux_shift f t (f a)

theorem sumInt_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    sumInt (l1 ++ l2) f = sumInt l1 f + sumInt l2 f := by
  induction l1 with
  | nil => simp [sumInt_nil]
  | cons a t ih => rw [List.cons_append, sumInt_cons, sumInt_cons, ih]; omega

theorem sumInt_congr {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) : sumInt l f = sumInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [sumInt_cons, sumInt_cons, h a (List.mem_cons_self ..),
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumInt_zero {α : Type} (l : List α) : sumInt l (fun _ => (0 : Int)) = 0 := by
  induction l with
  | nil => rfl
  | cons _ t ih => rw [sumInt_cons, ih]; rfl

theorem sumInt_const {α : Type} (l : List α) (c : Int) :
    sumInt l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumInt_nil]
  | cons _ t ih => rw [sumInt_cons, ih, List.length_cons, Int.natCast_add, Int.add_mul]; simp; omega

theorem sumInt_add {α : Type} (l : List α) (f g : α → Int) :
    sumInt l (fun x => f x + g x) = sumInt l f + sumInt l g := by
  induction l with
  | nil => rfl
  | cons _ t ih => rw [sumInt_cons, sumInt_cons, sumInt_cons, ih]; omega

theorem sumInt_sub {α : Type} (l : List α) (f g : α → Int) :
    sumInt l (fun x => f x - g x) = sumInt l f - sumInt l g := by
  induction l with
  | nil => rfl
  | cons _ t ih => rw [sumInt_cons, sumInt_cons, sumInt_cons, ih]; omega

theorem sumInt_neg {α : Type} (l : List α) (f : α → Int) :
    sumInt l (fun x => -f x) = -sumInt l f := by
  induction l with
  | nil => rfl
  | cons _ t ih => rw [sumInt_cons, sumInt_cons, ih]; omega

theorem sumInt_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumInt l (fun x => c * f x) = c * sumInt l f := by
  induction l with
  | nil => simp [sumInt_nil]
  | cons _ t ih => rw [sumInt_cons, sumInt_cons, ih, Int.mul_add]

theorem sumInt_mul_right {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumInt l (fun x => f x * c) = sumInt l f * c := by
  induction l with
  | nil => simp [sumInt_nil]
  | cons _ t ih => rw [sumInt_cons, sumInt_cons, ih, Int.add_mul]

theorem sumInt_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Int) :
    sumInt la (fun a => sumInt lb (fun b => f a b)) =
    sumInt lb (fun b => sumInt la (fun a => f a b)) := by
  induction la with
  | nil => rw [sumInt_nil]; exact (sumInt_zero lb).symm
  | cons a t ih =>
    rw [sumInt_cons, ih, ← sumInt_add]
    exact sumInt_congr fun b _ => (sumInt_cons a t (fun x => f x b)).symm

theorem sumInt_le {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x ≤ g x) : sumInt l f ≤ sumInt l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    rw [sumInt_cons, sumInt_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumInt_nonneg {α : Type} {l : List α} {f : α → Int}
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumInt l f := by
  have hle := sumInt_le (l := l) (f := fun _ => (0 : Int)) (g := f) h
  rw [sumInt_zero] at hle; exact hle

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq]; exact Int.mul_nonneg hn hn

theorem cauchy_schwarz_int {α : Type} (l : List α) (a b : α → Int) :
    sumInt l (fun x => a x * b x) * sumInt l (fun x => a x * b x) ≤
    sumInt l (fun x => a x * a x) * sumInt l (fun x => b x * b x) := by
  have hlag : 0 ≤ sumInt l (fun x => sumInt l (fun y => (a x * b y - a y * b x) * (a x * b y - a y * b x))) :=
    sumInt_nonneg fun _ _ => sumInt_nonneg fun _ _ => int_sq_nonneg _
  have hexp : sumInt l (fun x => sumInt l (fun y => (a x * b y - a y * b x) * (a x * b y - a y * b x))) =
      2 * (sumInt l (fun x => a x * a x) * sumInt l (fun y => b y * b y) -
           sumInt l (fun x => a x * b x) * sumInt l (fun y => a y * b y)) := by
    have hpt : ∀ x y, (a x * b y - a y * b x) * (a x * b y - a y * b x) =
        ((a x * a x) * (b y * b y) + (b x * b x) * (a y * a y)) + (-2 * ((a x * b x) * (a y * b y))) := by
      intro x y; grind
    rw [sumInt_congr fun x _ => sumInt_congr fun y _ => hpt x y]
    rw [sumInt_congr fun x _ => sumInt_add l _ _, sumInt_add]
    rw [sumInt_congr fun x _ => sumInt_add l _ _, sumInt_add]
    rw [sumInt_congr fun x _ => sumInt_mul_left l (a x * a x) _, sumInt_mul_right]
    rw [sumInt_congr fun x _ => sumInt_mul_left l (b x * b x) _, sumInt_mul_right]
    rw [sumInt_congr fun x _ => sumInt_mul_left l (-2) _, sumInt_mul_left]
    rw [sumInt_congr fun x _ => sumInt_mul_left l (a x * b x) _, sumInt_mul_right]
    grind
  omega

theorem sumInt_sq_le_len_mul_sum_sq {α : Type} (l : List α) (b : α → Int) :
    sumInt l b * sumInt l b ≤ (l.length : Int) * sumInt l (fun x => b x * b x) := by
  have hcs := cauchy_schwarz_int l (fun _ => 1) b
  have hlhs : sumInt l (fun x => (1 : Int) * b x) = sumInt l b := sumInt_congr fun _ _ => Int.one_mul _
  have hones : sumInt l (fun _ => (1 : Int) * 1) = (l.length : Int) := by rw [sumInt_const]; omega
  rw [hlhs, hones] at hcs; exact hcs

theorem cauchy_schwarz_pair {α β : Type} (l1 : List α) (l2 : List β) (a b : α → β → Int) :
    (sumInt l1 fun x => sumInt l2 fun y => a x y * b x y) *
    (sumInt l1 fun x => sumInt l2 fun y => a x y * b x y) ≤
    (sumInt l1 fun x => sumInt l2 fun y => a x y * a x y) *
    (sumInt l1 fun x => sumInt l2 fun y => b x y * b x y) := by
  let pairs := l1.flatMap (fun x => l2.map (fun y => (x, y)))
  have hflat : ∀ (h : α → β → Int), sumInt pairs (fun p => h p.1 p.2) =
      sumInt l1 (fun x => sumInt l2 (fun y => h x y)) := by
    intro h; dsimp only [pairs]
    induction l1 with
    | nil => rfl
    | cons u t ih =>
      rw [List.flatMap_cons, sumInt_cons, sumInt_append, ih]
      have hmap : ∀ (l : List β) (q : α × β → Int),
          sumInt (l.map (fun y => (u, y))) q = sumInt l (fun y => q (u, y)) := by
        intro l q; induction l with
        | nil => rfl
        | cons b r ihr => rw [List.map_cons, sumInt_cons, sumInt_cons, ihr]
      rw [hmap]
  have hcs := cauchy_schwarz_int pairs (fun p => a p.1 p.2) (fun p => b p.1 p.2)
  rw [hflat (fun x y => a x y * b x y), hflat (fun x y => a x y * a x y), hflat (fun x y => b x y * b x y)] at hcs
  exact hcs

theorem exists_peak_weighted_sum {α : Type} {l : List α} (hne : l ≠ [])
    {a b : α → Int} (ha : ∀ x ∈ l, 0 ≤ a x) :
    ∃ x ∈ l, sumInt l (fun y => a y * b y) ≤ b x * sumInt l a := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons u t ih =>
    cases t with
    | nil =>
      refine ⟨u, List.mem_cons_self .., ?_⟩
      rw [sumInt_cons, sumInt_nil, sumInt_cons, sumInt_nil, Int.add_zero, Int.add_zero, Int.mul_comm]
      exact Int.le_refl _
    | cons v rest =>
      have htne : v :: rest ≠ [] := by simp
      obtain ⟨w, hwt, hwle⟩ := ih htne (fun x hx => ha x (List.mem_cons_of_mem u hx))
      have hau : 0 ≤ a u := ha u (List.mem_cons_self ..)
      have hst : 0 ≤ sumInt (v :: rest) a := sumInt_nonneg (fun x hx => ha x (List.mem_cons_of_mem u hx))
      by_cases hbuw : b w ≤ b u
      · refine ⟨u, List.mem_cons_self .., ?_⟩
        rw [sumInt_cons u (v :: rest) (fun y => a y * b y), sumInt_cons u (v :: rest) a, Int.mul_add]
        have h1 : b w * sumInt (v :: rest) a ≤ b u * sumInt (v :: rest) a :=
          Int.mul_le_mul_of_nonneg_right hbuw hst
        have hcomm : a u * b u = b u * a u := Int.mul_comm ..
        omega
      · refine ⟨w, List.mem_cons_of_mem u hwt, ?_⟩
        have hbu_le : b u ≤ b w := by omega
        rw [sumInt_cons u (v :: rest) (fun y => a y * b y), sumInt_cons u (v :: rest) a, Int.mul_add]
        have h1 : b u * a u ≤ b w * a u := Int.mul_le_mul_of_nonneg_right hbu_le hau
        have hcomm : a u * b u = b u * a u := Int.mul_comm ..
        omega

/-- Exact `n`-bit XOR and Walsh character `χ_g(x) = (-1)^{⟨g, x⟩}` on `𝔽₂ⁿ`. -/
def xorN : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, y => (if x % 2 == y % 2 then 0 else 1) + 2 * xorN n (x / 2) (y / 2)

def chi : Nat → Nat → Nat → Int
  | 0, _, _ => 1
  | n + 1, g, x => (if (g % 2 == 1) && (x % 2 == 1) then (-1 : Int) else 1) * chi n (g / 2) (x / 2)

theorem xorN_lt : ∀ (n x y : Nat), xorN n x y < 2 ^ n := by
  intro n; induction n with
  | zero => intro _ _; simp [xorN]
  | succ n ih =>
    intro x y; unfold xorN
    have h := ih (x / 2) (y / 2)
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    split <;> omega

theorem xorN_comm : ∀ (n x y : Nat), xorN n x y = xorN n y x := by
  intro n; induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro x y; unfold xorN; rw [ih (x / 2) (y / 2)]
    by_cases h : x % 2 = y % 2
    · rw [h]
    · simp [beq_false_of_ne h, beq_false_of_ne (fun e => h e.symm)]

theorem xorN_self : ∀ (n x : Nat), xorN n x x = 0 := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih => intro x; rw [xorN]; simp [ih (x / 2)]

theorem xorN_zero_left : ∀ (n x : Nat), x < 2 ^ n → xorN n 0 x = x := by
  intro n; induction n with
  | zero => intro x hx; simp [xorN]; omega
  | succ n ih =>
    intro x hx; unfold xorN
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [Nat.zero_div, ih (x / 2) (by omega)]
    have h2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases h2 with h | h <;> simp [h] <;> omega

theorem xorN_assoc : ∀ (n x y z : Nat), xorN n (xorN n x y) z = xorN n x (xorN n y z) := by
  intro n; induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro x y z
    have hm1 : ∀ q, (1 + 2 * q) % 2 = 1 := fun q => by omega
    have hd1 : ∀ q, (1 + 2 * q) / 2 = q := fun q => by omega
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    have hz : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rw [xorN, xorN, xorN, xorN]
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
      simp [hx, hy, hz, hm1, hd1, ih (x / 2) (y / 2) (z / 2)]

theorem xorN_eq_zero_iff : ∀ (n x y : Nat), x < 2 ^ n → y < 2 ^ n → (xorN n x y = 0 ↔ x = y) := by
  intro n; induction n with
  | zero => intro x y hx hy; simp [xorN]; omega
  | succ n ih =>
    intro x y hx hy
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    unfold xorN
    have hrec := ih (x / 2) (y / 2) (by omega) (by omega)
    have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hx2 with hx2 | hx2 <;> rcases hy2 with hy2 | hy2 <;> simp [hx2, hy2] <;> omega

theorem chi_sq : ∀ (n g x : Nat), chi n g x * chi n g x = 1 := by
  intro n; induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro g x; unfold chi; have h := ih (g / 2) (x / 2)
    by_cases hc : ((g % 2 == 1) && (x % 2 == 1)) = true
    · simp only [hc, ↓reduceIte]; grind
    · have hf : ((g % 2 == 1) && (x % 2 == 1)) = false := by cases h' : ((g % 2 == 1) && (x % 2 == 1)); rfl; exact absurd h' hc
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Int.one_mul, h]

theorem chi_pm1 : ∀ (n g x : Nat), chi n g x = 1 ∨ chi n g x = -1 := by
  intro n; induction n with
  | zero => intro _ _; exact Or.inl rfl
  | succ n ih =>
    intro g x; unfold chi
    rcases ih (g / 2) (x / 2) with h | h <;>
    by_cases hc : ((g % 2 == 1) && (x % 2 == 1)) = true <;> simp [hc, h]

theorem chi_zero_left : ∀ (n x : Nat), chi n 0 x = 1 := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih => intro x; unfold chi; simp [ih (x / 2)]

theorem chi_zero_right : ∀ (n g : Nat), chi n g 0 = 1 := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih => intro g; unfold chi; simp [ih (g / 2)]

theorem chi_comm : ∀ (n g x : Nat), chi n g x = chi n x g := by
  intro n; induction n with
  | zero => intro _ _; rfl
  | succ n ih => intro g x; unfold chi; rw [ih (g / 2) (x / 2), Bool.and_comm]

theorem chi_xor_right : ∀ (n g x y : Nat), chi n g (xorN n x y) = chi n g x * chi n g y := by
  intro n; induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro g x y
    have hm1 : ∀ q, (1 + 2 * q) % 2 = 1 := fun q => by omega
    have hd1 : ∀ q, (1 + 2 * q) / 2 = q := fun q => by omega
    have hrec := ih (g / 2) (x / 2) (y / 2)
    have hg : g % 2 = 0 ∨ g % 2 = 1 := by omega
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rw [xorN, chi, chi, chi]
    rcases hg with hg | hg <;> rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      simp [hg, hx, hy, hm1, hd1, hrec] <;> grind

theorem chi_xor_left (n g1 g2 x : Nat) : chi n (xorN n g1 g2) x = chi n g1 x * chi n g2 x := by
  rw [chi_comm, chi_xor_right, chi_comm n x g1, chi_comm n x g2]

theorem sumInt_range_succ (t : Nat) (f : Nat → Int) :
    sumInt (List.range (t + 1)) f = sumInt (List.range t) f + f t := by
  rw [List.range_succ, sumInt_append, sumInt_cons, sumInt_nil]; omega

theorem sumInt_range_double (m : Nat) (f : Nat → Int) :
    sumInt (List.range (2 * m)) f =
    sumInt (List.range m) (fun k => f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2, sumInt_range_succ, sumInt_range_succ, ih, sumInt_range_succ]; omega

theorem chi_orthogonality : ∀ (n g : Nat), g < 2 ^ n →
    sumInt (List.range (2 ^ n)) (fun x => chi n g x) = if g = 0 then ((2 ^ n : Nat) : Int) else 0 := by
  intro n; induction n with
  | zero =>
    intro g hg
    have hg0 : g = 0 := by simp at hg; omega
    subst hg0; rfl
  | succ n ih =>
    intro g hg
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp, sumInt_range_double]
    have hterm : ∀ k, chi (n + 1) g (2 * k) + chi (n + 1) g (2 * k + 1) =
        (if g % 2 = 0 then 2 else 0) * chi n (g / 2) k := by
      intro k
      have hm0 : (2 * k) % 2 = 0 := by omega
      have hd0 : (2 * k) / 2 = k := by omega
      have hm1 : (2 * k + 1) % 2 = 1 := by omega
      have hd1 : (2 * k + 1) / 2 = k := by omega
      have hg2 : g % 2 = 0 ∨ g % 2 = 1 := by omega
      rw [chi, chi]
      rcases hg2 with h | h <;> simp [hm0, hd0, hm1, hd1, h] <;> omega
    rw [sumInt_congr (fun k _ => hterm k), sumInt_mul_left, ih (g / 2) (by omega)]
    by_cases hg0 : g = 0
    · subst hg0; simp [Int.natCast_mul]
    · simp only [hg0, ↓reduceIte]
      by_cases hgm : g % 2 = 0
      · have hgd : g / 2 ≠ 0 := by omega
        simp [hgm, hgd]
      · simp [hgm]

/-- **EXACT WALSH CHARACTER ORTHOGONALITY (`OP-21`):**
    For ALL `n` and ALL `g1, g2 < 2^n`, `∑_{x < 2^n} χ_{g1}(x) χ_{g2}(x) = if g1 = g2 then 2^n else 0`. -/
theorem walsh_character_orthogonality (n g1 g2 : Nat) (h1 : g1 < 2 ^ n) (h2 : g2 < 2 ^ n) :
    sumInt (List.range (2 ^ n)) (fun x => chi n g1 x * chi n g2 x) =
    if g1 = g2 then ((2 ^ n : Nat) : Int) else 0 := by
  have hc : sumInt (List.range (2 ^ n)) (fun x => chi n g1 x * chi n g2 x) =
            sumInt (List.range (2 ^ n)) (fun x => chi n (xorN n g1 g2) x) :=
    sumInt_congr fun x _ => (chi_xor_left n g1 g2 x).symm
  rw [hc, chi_orthogonality n (xorN n g1 g2) (xorN_lt n g1 g2)]
  by_cases he : g1 = g2
  · subst he; rw [xorN_self]; simp
  · have hne : xorN n g1 g2 ≠ 0 := fun h0 => he ((xorN_eq_zero_iff n g1 g2 h1 h2).mp h0)
    simp [he, hne]

private theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hbt, hfab⟩
    have := hinj b (List.mem_cons_of_mem a hbt) a (List.mem_cons_self ..) hfab
    exact hnd.1 (this ▸ hbt)

private theorem ne_of_mem_erase_nd {a x : Nat} {l : List Nat} (hnd : l.Nodup) (hm : x ∈ l.erase a) : x ≠ a := by
  induction l with
  | nil => cases hm
  | cons b t ih =>
    rw [List.nodup_cons] at hnd
    by_cases hba : b = a
    · subst hba; rw [List.erase_cons_head] at hm; exact fun heq => hnd.1 (heq ▸ hm)
    · rw [List.erase_cons_tail (by simp [hba])] at hm
      rcases List.mem_cons.mp hm with rfl | hmt
      · exact hba
      · exact ih hnd.2 hmt

theorem sumInt_xor_shift (n h : Nat) (_hh : h < 2 ^ n) (f : Nat → Int) :
    sumInt (List.range (2 ^ n)) (fun x => f (xorN n x h)) =
    sumInt (List.range (2 ^ n)) f := by
  let N := 2 ^ n
  have hErase : ∀ {a : Nat} {l : List Nat} (_ha : a ∈ l) (g : Nat → Int),
      g a + sumInt (l.erase a) g = sumInt l g := by
    intro a l ha g; induction l with
    | nil => cases ha
    | cons x t ih =>
      by_cases hxa : x = a
      · subst hxa; rw [List.erase_cons_head, sumInt_cons]
      · rw [List.erase_cons_tail (by simp [hxa]), sumInt_cons, sumInt_cons]
        have hat : a ∈ t := by rcases List.mem_cons.mp ha with rfl | hm; exact absurd rfl hxa; exact hm
        have := ih hat; omega
  have hPerm : ∀ {l1 l2 : List Nat}, l1.Nodup → l2.Nodup →
      (∀ x, x ∈ l1 ↔ x ∈ l2) → ∀ (g : Nat → Int), sumInt l1 g = sumInt l2 g := by
    intro l1; induction l1 with
    | nil =>
      intro l2 _ _ hiff g; cases l2 with
      | nil => rfl
      | cons b _ => exact False.elim ((hiff b).mpr (List.mem_cons_self ..) |> List.not_mem_nil)
    | cons a t ih =>
      intro l2 hnd1 hnd2 hiff g
      rw [List.nodup_cons] at hnd1
      have ha2 : a ∈ l2 := (hiff a).mp (List.mem_cons_self ..)
      have hiff' : ∀ x, x ∈ t ↔ x ∈ l2.erase a := by
        intro x; constructor
        · intro hxt
          have hne : x ≠ a := fun e => hnd1.1 (e ▸ hxt)
          exact (List.mem_erase_of_ne hne).mpr ((hiff x).mp (List.mem_cons_of_mem a hxt))
        · intro hxer
          have hne := ne_of_mem_erase_nd hnd2 hxer
          rcases List.mem_cons.mp ((hiff x).mpr (List.mem_of_mem_erase hxer)) with rfl | hxt
          · exact absurd rfl hne
          · exact hxt
      rw [sumInt_cons, ih hnd1.2 (List.Nodup.erase a hnd2) hiff' g, hErase ha2 g]
  have hMap : ∀ (l : List Nat) (phi : Nat → Nat) (g : Nat → Int),
      sumInt (l.map phi) g = sumInt l (fun x => g (phi x)) := by
    intro l phi g; induction l with
    | nil => rfl
    | cons a t ih => rw [List.map_cons, sumInt_cons, sumInt_cons, ih]
  let L := (List.range N).map (fun x => xorN n x h)
  have hLnd : L.Nodup := by
    refine nodup_map_inj List.nodup_range fun x hx y hy heq => ?_
    have hxlt := List.mem_range.mp hx; have hylt := List.mem_range.mp hy
    have hinv : ∀ u < 2 ^ n, xorN n (xorN n u h) h = u := fun u hu => by
      rw [xorN_assoc, xorN_self, xorN_comm, xorN_zero_left n u hu]
    have := congrArg (fun z => xorN n z h) heq
    rw [hinv x hxlt, hinv y hylt] at this; exact this
  have hiff : ∀ y, y ∈ L ↔ y ∈ List.range N := by
    intro y; constructor
    · intro hy; rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; exact List.mem_range.mpr (xorN_lt n _ _)
    · intro hy; have hylt := List.mem_range.mp hy
      refine List.mem_map.mpr ⟨xorN n y h, List.mem_range.mpr (xorN_lt n _ _), ?_⟩
      rw [xorN_assoc, xorN_self, xorN_comm, xorN_zero_left n y hylt]
  rw [← hMap (List.range N) (fun x => xorN n x h) f]
  exact hPerm hLnd List.nodup_range hiff f

def walshHat (n : Nat) (f : Nat → Int) (g : Nat) : Int :=
  sumInt (List.range (2 ^ n)) (fun x => f x * chi n g x)

theorem sumInt_delta {l : List Nat} (hnd : l.Nodup) {target : Nat} (hm : target ∈ l) (v : Int) :
    sumInt l (fun y => if y = target then v else 0) = v := by
  induction l with
  | nil => cases hm
  | cons a t ih =>
    rw [List.nodup_cons] at hnd; rw [sumInt_cons]
    by_cases hat : a = target
    · subst hat; simp only [↓reduceIte]
      have hz : sumInt t (fun y => if y = a then v else 0) = sumInt t (fun _ => 0) :=
        sumInt_congr fun y hy => by have hne : y ≠ a := fun e => hnd.1 (e ▸ hy); simp [hne]
      rw [hz, sumInt_zero]; omega
    · simp only [hat, ↓reduceIte, Int.zero_add]
      have hmt : target ∈ t := by rcases List.mem_cons.mp hm with rfl | h; exact absurd rfl hat; exact h
      exact ih hnd.2 hmt

theorem parseval_f2 (n : Nat) (f : Nat → Int) :
    sumInt (List.range (2 ^ n)) (fun g => walshHat n f g * walshHat n f g) =
    ((2 ^ n : Nat) : Int) * sumInt (List.range (2 ^ n)) (fun x => f x * f x) := by
  let N := 2 ^ n
  have hexp : ∀ g, walshHat n f g * walshHat n f g =
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun y => f x * f y * chi n g (xorN n x y))) := by
    intro g; unfold walshHat
    rw [← sumInt_mul_right]
    refine sumInt_congr fun x _ => ?_
    rw [← sumInt_mul_left]
    refine sumInt_congr fun y _ => ?_
    rw [chi_xor_right]; grind
  rw [sumInt_congr (fun g _ => hexp g), sumInt_swap]
  have hinner : ∀ x ∈ List.range N,
      sumInt (List.range N) (fun g => sumInt (List.range N) (fun y => f x * f y * chi n g (xorN n x y))) =
      ((2 ^ n : Nat) : Int) * (f x * f x) := by
    intro x hx; have hxlt := List.mem_range.mp hx
    rw [sumInt_swap]
    have hy : ∀ y ∈ List.range N,
        sumInt (List.range N) (fun g => f x * f y * chi n g (xorN n x y)) =
        if y = x then ((2 ^ n : Nat) : Int) * (f x * f x) else 0 := by
      intro y hy; have hylt := List.mem_range.mp hy
      rw [sumInt_mul_left]
      have hcomm : sumInt (List.range N) (fun g => chi n g (xorN n x y)) =
                   sumInt (List.range N) (fun g => chi n (xorN n x y) g) :=
        sumInt_congr fun g _ => chi_comm n g _
      rw [hcomm, chi_orthogonality n (xorN n x y) (xorN_lt n x y)]
      by_cases hyx : y = x
      · subst hyx; rw [xorN_self]; simp [Int.mul_comm]
      · have hne : xorN n x y ≠ 0 := fun h0 => hyx ((xorN_eq_zero_iff n x y hxlt hylt).mp h0).symm
        simp [hne, hyx]
    rw [sumInt_congr hy]
    exact sumInt_delta List.nodup_range hx _
  rw [sumInt_congr hinner, sumInt_mul_left]

def indInt (inA : Nat → Bool) (x : Nat) : Int := if inA x then 1 else 0
def cardF2 (n : Nat) (inA : Nat → Bool) : Int := sumInt (List.range (2 ^ n)) (indInt inA)

theorem walshHat_zero_eq_card (n : Nat) (inA : Nat → Bool) :
    walshHat n (indInt inA) 0 = cardF2 n inA := by
  unfold walshHat cardF2; exact sumInt_congr fun _ _ => by rw [chi_zero_left, Int.mul_one]

/-- **EXACT CODIMENSION-1 AFFINE HYPERPLANE DENSITY INCREMENT FROM ANY WALSH PEAK (`S1`, `OP-17`):**
    For EVERY `n ≥ 1`, EVERY subset `A ⊆ 𝔽₂ⁿ`, and EVERY nonzero frequency `0 < g < 2^n`,
    both affine hyperplanes `H_s = {x < 2^n : χ_g(x) = s}` (`s ∈ {1, -1}`) have exact size `2^(n-1)`,
    and one of them satisfies `2 * |A ∩ H_s| = |A| + |1̂_A(g)|`! -/
theorem u2_walsh_peak_to_hyperplane_increment (n : Nat) (hn : 1 ≤ n) (inA : Nat → Bool)
    (g : Nat) (hg0 : g ≠ 0) (hglt : g < 2 ^ n) :
    let Hpos (x : Nat) : Int := if chi n g x == 1 then 1 else 0
    let Hneg (x : Nat) : Int := if chi n g x == -1 then 1 else 0
    let cPos := sumInt (List.range (2 ^ n)) (fun x => indInt inA x * Hpos x)
    let cNeg := sumInt (List.range (2 ^ n)) (fun x => indInt inA x * Hneg x)
    let hat := walshHat n (indInt inA) g
    sumInt (List.range (2 ^ n)) Hpos = ((2 ^ (n - 1) : Nat) : Int) ∧
    sumInt (List.range (2 ^ n)) Hneg = ((2 ^ (n - 1) : Nat) : Int) ∧
    ((2 * cPos = cardF2 n inA + hat ∧ 0 ≤ hat) ∨
     (2 * cNeg = cardF2 n inA + (-hat) ∧ hat ≤ 0)) := by
  dsimp only
  let Hpos (x : Nat) : Int := if chi n g x == 1 then 1 else 0
  let Hneg (x : Nat) : Int := if chi n g x == -1 then 1 else 0
  have hsumH : ∀ x, Hpos x + Hneg x = 1 := fun x => by
    dsimp only [Hpos, Hneg]; rcases chi_pm1 n g x with h | h <;> simp [h]
  have hdiffH : ∀ x, Hpos x - Hneg x = chi n g x := fun x => by
    dsimp only [Hpos, Hneg]; rcases chi_pm1 n g x with h | h <;> simp [h]
  have htot : sumInt (List.range (2 ^ n)) Hpos + sumInt (List.range (2 ^ n)) Hneg = ((2 ^ n : Nat) : Int) := by
    rw [← sumInt_add, sumInt_congr (fun x _ => hsumH x), sumInt_const, List.length_range, Int.mul_one]
  have hdif : sumInt (List.range (2 ^ n)) Hpos - sumInt (List.range (2 ^ n)) Hneg = 0 := by
    rw [← sumInt_sub, sumInt_congr (fun x _ => hdiffH x), chi_orthogonality n g hglt]
    simp [hg0]
  have hpow : ((2 ^ n : Nat) : Int) = 2 * ((2 ^ (n - 1) : Nat) : Int) := by
    have h1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv => lhs; rw [this]
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [h1, Int.natCast_mul]; rfl
  have hAsum : sumInt (List.range (2 ^ n)) (fun x => indInt inA x * Hpos x) +
               sumInt (List.range (2 ^ n)) (fun x => indInt inA x * Hneg x) = cardF2 n inA := by
    rw [← sumInt_add]
    unfold cardF2
    exact sumInt_congr fun x _ => by rw [← Int.mul_add, hsumH x, Int.mul_one]
  have hAdif : sumInt (List.range (2 ^ n)) (fun x => indInt inA x * Hpos x) -
               sumInt (List.range (2 ^ n)) (fun x => indInt inA x * Hneg x) = walshHat n (indInt inA) g := by
    rw [← sumInt_sub]
    unfold walshHat
    exact sumInt_congr fun x _ => by rw [← Int.mul_sub, hdiffH x]
  dsimp only [Hpos, Hneg] at htot hdif hAsum hAdif
  refine ⟨by omega, by omega, ?_⟩
  by_cases hh : 0 ≤ walshHat n (indInt inA) g
  · exact Or.inl ⟨by omega, hh⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- Exact 4-fold representation count `r₄(A, x)` and Bogolyubov–Ruzsa subspace `V ⊆ 4A` on `𝔽₂ⁿ`. -/
def rep4F2 (n : Nat) (inA : Nat → Bool) (x : Nat) : Int :=
  sumInt (List.range (2 ^ n)) fun a1 =>
    sumInt (List.range (2 ^ n)) fun a2 =>
      sumInt (List.range (2 ^ n)) fun a3 =>
        sumInt (List.range (2 ^ n)) fun a4 =>
          if inA a1 && inA a2 && inA a3 && inA a4 && (xorN n (xorN n (xorN n a1 a2) a3) a4 == x) then 1 else 0

def bogolyubovSpec (n : Nat) (inA : Nat → Bool) : List Nat :=
  (List.range (2 ^ n)).filter fun g =>
    (g != 0) && decide (cardF2 n inA * cardF2 n inA * cardF2 n inA <
      ((2 ^ n : Nat) : Int) * (walshHat n (indInt inA) g * walshHat n (indInt inA) g))

def InBogolyubovSubspace (n : Nat) (inA : Nat → Bool) (x : Nat) : Prop :=
  x < 2 ^ n ∧ ∀ g ∈ bogolyubovSpec n inA, chi n g x = 1

theorem bogolyubov_subspace_is_linear (n : Nat) (inA : Nat → Bool) :
    InBogolyubovSubspace n inA 0 ∧
    (∀ x y, InBogolyubovSubspace n inA x → InBogolyubovSubspace n inA y →
      InBogolyubovSubspace n inA (xorN n x y)) := by
  refine ⟨⟨Nat.two_pow_pos n, fun g _ => chi_zero_right n g⟩, ?_⟩
  intro x y hx hy
  exact ⟨xorN_lt n x y, fun g hg => by rw [chi_xor_right, hx.2 g hg, hy.2 g hg]; rfl⟩

theorem fourfold_conv_fourier_f2 (n : Nat) (inA : Nat → Bool) {x : Nat} (hx : x < 2 ^ n) :
    ((2 ^ n : Nat) : Int) * rep4F2 n inA x =
    sumInt (List.range (2 ^ n)) (fun g =>
      (walshHat n (indInt inA) g * walshHat n (indInt inA) g) *
      (walshHat n (indInt inA) g * walshHat n (indInt inA) g) * chi n g x) := by
  let N := 2 ^ n
  let f := indInt inA
  have hexp : ∀ g, (walshHat n f g * walshHat n f g) * (walshHat n f g * walshHat n f g) * chi n g x =
      sumInt (List.range N) fun a1 => sumInt (List.range N) fun a2 =>
        sumInt (List.range N) fun a3 => sumInt (List.range N) fun a4 =>
          (f a1 * f a2 * f a3 * f a4) * chi n g (xorN n (xorN n (xorN n (xorN n a1 a2) a3) a4) x) := by
    intro g
    have h4 : ∀ a1 a2 a3 a4,
        (f a1 * f a2 * f a3 * f a4) * chi n g (xorN n (xorN n (xorN n (xorN n a1 a2) a3) a4) x) =
        (f a1 * chi n g a1) * (f a2 * chi n g a2) * (f a3 * chi n g a3) * (f a4 * chi n g a4) * chi n g x := by
      intro a1 a2 a3 a4; rw [chi_xor_right, chi_xor_right, chi_xor_right, chi_xor_right]; grind
    rw [sumInt_congr fun a1 _ => sumInt_congr fun a2 _ => sumInt_congr fun a3 _ => sumInt_congr fun a4 _ => h4 a1 a2 a3 a4]
    have hc4 : ∀ a1 a2 a3,
        sumInt (List.range N) (fun a4 => (f a1 * chi n g a1) * (f a2 * chi n g a2) * (f a3 * chi n g a3) * (f a4 * chi n g a4) * chi n g x) =
        (f a1 * chi n g a1) * (f a2 * chi n g a2) * (f a3 * chi n g a3) * walshHat n f g * chi n g x := fun a1 a2 a3 => by
      rw [sumInt_mul_right, sumInt_mul_left]; rfl
    rw [sumInt_congr fun a1 _ => sumInt_congr fun a2 _ => sumInt_congr fun a3 _ => hc4 a1 a2 a3]
    have hc3 : ∀ a1 a2,
        sumInt (List.range N) (fun a3 => (f a1 * chi n g a1) * (f a2 * chi n g a2) * (f a3 * chi n g a3) * walshHat n f g * chi n g x) =
        (f a1 * chi n g a1) * (f a2 * chi n g a2) * (walshHat n f g * walshHat n f g) * chi n g x := fun a1 a2 => by
      rw [sumInt_mul_right, sumInt_mul_right, sumInt_mul_left, Int.mul_assoc ((f a1 * chi n g a1) * (f a2 * chi n g a2))]; rfl
    rw [sumInt_congr fun a1 _ => sumInt_congr fun a2 _ => hc3 a1 a2]
    have hc2 : ∀ a1,
        sumInt (List.range N) (fun a2 => (f a1 * chi n g a1) * (f a2 * chi n g a2) * (walshHat n f g * walshHat n f g) * chi n g x) =
        (f a1 * chi n g a1) * walshHat n f g * (walshHat n f g * walshHat n f g) * chi n g x := fun a1 => by
      rw [sumInt_mul_right, sumInt_mul_right, sumInt_mul_left]; rfl
    rw [sumInt_congr fun a1 _ => hc2 a1, sumInt_mul_right, sumInt_mul_right, sumInt_mul_right]; rfl
  rw [sumInt_congr (fun g _ => hexp g), sumInt_swap]
  rw [sumInt_congr fun a1 _ => sumInt_swap _ _ _]
  rw [sumInt_congr fun a1 _ => sumInt_congr fun a2 _ => sumInt_swap _ _ _]
  rw [sumInt_congr fun a1 _ => sumInt_congr fun a2 _ => sumInt_congr fun a3 _ => sumInt_swap _ _ _]
  have hinner : ∀ a1 a2 a3 a4,
      sumInt (List.range N) (fun g =>
        (f a1 * f a2 * f a3 * f a4) * chi n g (xorN n (xorN n (xorN n (xorN n a1 a2) a3) a4) x)) =
      ((2 ^ n : Nat) : Int) *
        (if inA a1 && inA a2 && inA a3 && inA a4 && (xorN n (xorN n (xorN n a1 a2) a3) a4 == x) then 1 else 0) := by
    intro a1 a2 a3 a4
    let s := xorN n (xorN n (xorN n a1 a2) a3) a4
    have hslt : s < 2 ^ n := xorN_lt n _ a4
    rw [sumInt_mul_left]
    have hcomm : sumInt (List.range N) (fun g => chi n g (xorN n s x)) =
                 sumInt (List.range N) (fun g => chi n (xorN n s x) g) :=
      sumInt_congr fun g _ => chi_comm n g _
    rw [hcomm, chi_orthogonality n (xorN n s x) (xorN_lt n s x)]
    have hiff := xorN_eq_zero_iff n s x hslt hx
    by_cases hsx : s = x
    · rw [hiff.mpr hsx, beq_iff_eq.mpr hsx]
      dsimp only [f, indInt]
      cases inA a1 <;> cases inA a2 <;> cases inA a3 <;> cases inA a4 <;> simp [Int.mul_comm]
    · have hne : xorN n s x ≠ 0 := fun h => hsx (hiff.mp h)
      rw [beq_false_of_ne hsx]; simp [hne]
  rw [sumInt_congr fun a1 _ => sumInt_congr fun a2 _ => sumInt_congr fun a3 _ => sumInt_congr fun a4 _ => hinner a1 a2 a3 a4]
  rw [sumInt_congr fun a1 _ => sumInt_congr fun a2 _ => sumInt_congr fun a3 _ => sumInt_mul_left _ _ _]
  rw [sumInt_congr fun a1 _ => sumInt_congr fun a2 _ => sumInt_mul_left _ _ _]
  rw [sumInt_congr fun a1 _ => sumInt_mul_left _ _ _, sumInt_mul_left]; rfl

theorem bogolyubov_subspace_in_4A (n : Nat) (inA : Nat → Bool) (hpos : 0 < cardF2 n inA)
    {x : Nat} (hx : InBogolyubovSubspace n inA x) :
    cardF2 n inA * cardF2 n inA * cardF2 n inA * cardF2 n inA * cardF2 n inA ≤
      ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) * rep4F2 n inA x ∧
    0 < rep4F2 n inA x := by
  let N : Int := ((2 ^ n : Nat) : Int)
  let A : Int := cardF2 n inA
  have hNpos : 0 < N := Int.natCast_pos.mpr (Nat.two_pow_pos n)
  let w : Nat → Int := fun g => walshHat n (indInt inA) g * walshHat n (indInt inA) g
  have hparseval : sumInt (List.range (2 ^ n)) w = N * A := by
    rw [parseval_f2]; congr 1; dsimp only [A]; unfold cardF2 indInt
    exact sumInt_congr fun u _ => by cases inA u <;> rfl
  have hconv : N * (N * rep4F2 n inA x) =
      sumInt (List.range (2 ^ n)) (fun g => N * (w g * w g * chi n g x)) := by
    rw [sumInt_mul_left, fourfold_conv_fourier_f2 n inA hx.1]
  have hpt : ∀ g ∈ List.range (2 ^ n),
      (if g = 0 then N * (A * A * A * A) + A * A * A * w g else 0) + (-(A * A * A) * w g) ≤
      N * (w g * w g * chi n g x) := by
    intro g hg
    have hw_nn : 0 ≤ w g := int_sq_nonneg _
    have hA3_nn : 0 ≤ A * A * A := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hpos) (Int.le_of_lt hpos)) (Int.le_of_lt hpos)
    by_cases hg0 : g = 0
    · subst hg0; simp only [↓reduceIte, chi_zero_left, Int.mul_one, w, walshHat_zero_eq_card]
      dsimp only [A]; grind
    · simp only [hg0, ↓reduceIte, Int.zero_add]
      by_cases hgs : g ∈ bogolyubovSpec n inA
      · rw [hx.2 g hgs, Int.mul_one]
        have hpos1 : 0 ≤ N * (w g * w g) := Int.mul_nonneg (Int.le_of_lt hNpos) (Int.mul_nonneg hw_nn hw_nn)
        have hpos2 : 0 ≤ (A * A * A) * w g := Int.mul_nonneg hA3_nn hw_nn
        have hneg : -(A * A * A) * w g = -((A * A * A) * w g) := Int.neg_mul ..
        omega
      · have hleA3 : N * w g ≤ A * A * A := by
          by_cases hlt : A * A * A < N * w g
          · exfalso; apply hgs; unfold bogolyubovSpec; rw [List.mem_filter]
            refine ⟨hg, ?_⟩
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
            exact ⟨hg0, hlt⟩
          · omega
        have hmul_w : (N * w g) * w g ≤ (A * A * A) * w g := Int.mul_le_mul_of_nonneg_right hleA3 hw_nn
        have hassoc : (N * w g) * w g = N * (w g * w g) := Int.mul_assoc ..
        have hneg : -(A * A * A) * w g = -((A * A * A) * w g) := Int.neg_mul ..
        rcases chi_pm1 n g x with h1 | hm1
        · rw [h1, Int.mul_one]
          have hpos1 : 0 ≤ N * (w g * w g) := Int.mul_nonneg (Int.le_of_lt hNpos) (Int.mul_nonneg hw_nn hw_nn)
          have hpos2 : 0 ≤ (A * A * A) * w g := Int.mul_nonneg hA3_nn hw_nn
          omega
        · rw [hm1]
          have hrhs : N * (w g * w g * -1) = -(N * (w g * w g)) := by rw [Int.mul_neg, Int.mul_one, Int.mul_neg]
          omega
  have hsum := sumInt_le hpt
  rw [sumInt_add, sumInt_mul_left, hparseval] at hsum
  have hdelta0 : sumInt (List.range (2 ^ n)) (fun g => if g = 0 then N * (A * A * A * A) + A * A * A * w g else 0) =
      N * (A * A * A * A) + A * A * A * (A * A) := by
    have h := sumInt_delta (l := List.range (2 ^ n)) List.nodup_range (List.mem_range.mpr (Nat.two_pow_pos n))
      (N * (A * A * A * A) + A * A * A * (A * A))
    rw [← h]
    refine sumInt_congr fun g _ => ?_
    by_cases hg0 : g = 0
    · subst hg0; simp [w, walshHat_zero_eq_card, A]
    · simp [hg0]
  rw [hdelta0, ← hconv] at hsum
  have hge5 : A * A * A * A * A ≤ N * N * rep4F2 n inA x := by
    dsimp only [A, N] at hsum ⊢; grind
  have hA5_pos : 0 < A * A * A * A * A :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hpos hpos) hpos) hpos) hpos
  have hN2_pos : 0 < N * N := Int.mul_pos hNpos hNpos
  have hrep_pos : 0 < rep4F2 n inA x := by
    by_cases h : 0 < rep4F2 n inA x
    · exact h
    · exfalso
      have hmul : N * N * rep4F2 n inA x ≤ 0 := by
        have := Int.mul_le_mul_of_nonneg_left (show rep4F2 n inA x ≤ 0 by omega) (Int.le_of_lt hN2_pos)
        simp at this; exact this
      omega
  exact ⟨hge5, hrep_pos⟩

/-! ### Part 2: Unconditional Quantitative 2D Corners Theorem on `𝔽₂ⁿ × 𝔽₂ⁿ` (`S1`, `OP-17`) -/

/-- Exact 2D corner-free predicate on `𝔽₂ⁿ × 𝔽₂ⁿ`. -/
def IsCornerFreeF2 (n : Nat) (inA : Nat → Nat → Bool) : Prop :=
  ∀ x y d : Nat, x < 2 ^ n → y < 2 ^ n → 0 < d → d < 2 ^ n →
    ¬ (inA x y = true ∧ inA (xorN n x d) y = true ∧ inA x (xorN n y d) = true)

/-- Exact integer cardinality of `A ⊆ 𝔽₂ⁿ × 𝔽₂ⁿ`. -/
def card2DF2 (n : Nat) (inA : Nat → Nat → Bool) : Int :=
  sumInt (List.range (2 ^ n)) fun x => sumInt (List.range (2 ^ n)) fun y => if inA x y then 1 else 0

/-- **UNCONDITIONAL ALL-`n ≥ 1` 2D CORNERS HALF-DENSITY BOUND ON `𝔽₂ⁿ × 𝔽₂ⁿ` (`S1`):**
    For EVERY `n ≥ 1` and EVERY 2D corner-free `A ⊆ 𝔽₂ⁿ × 𝔽₂ⁿ`, `2 * |A| ≤ 4^n`! -/
theorem c2_f2_universal_half_bound (n : Nat) (hn : 1 ≤ n) (inA : Nat → Nat → Bool)
    (hcf : IsCornerFreeF2 n inA) :
    2 * card2DF2 n inA ≤ ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have h1 : n = (n - 1) + 1 := by omega
    conv => lhs; rw [h1]
    rw [Nat.pow_succ, Nat.mul_comm]
  have h1lt : 1 < 2 ^ n := by
    have : 1 ≤ 2 ^ (n - 1) := Nat.two_pow_pos (n - 1); omega
  -- Note: `xorN n (2*a) 1 = 2*a + 1` and `xorN n (2*a + 1) 1 = 2*a` for `2*a + 1 < 2^n`!
  have hxor1_even : ∀ a, 2 * a < 2 ^ n → xorN n (2 * a) 1 = 2 * a + 1 := by
    intro a ha
    cases n with
    | zero => omega
    | succ m =>
      unfold xorN
      have hm0 : (2 * a) % 2 = 0 := by omega
      have hd0 : (2 * a) / 2 = a := by omega
      have hltm : a < 2 ^ m := by
        have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      simp only [hm0, hd0, Nat.one_mod, Nat.div_eq_of_lt (by decide : 1 < 2),
        show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
        xorN_comm m a 0, xorN_zero_left m a hltm]
      omega
  have hxor1_odd : ∀ a, 2 * a + 1 < 2 ^ n → xorN n (2 * a + 1) 1 = 2 * a := by
    intro a ha
    cases n with
    | zero => omega
    | succ m =>
      unfold xorN
      have hm1 : (2 * a + 1) % 2 = 1 := by omega
      have hd1 : (2 * a + 1) / 2 = a := by omega
      have hltm : a < 2 ^ m := by
        have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      simp only [hm1, hd1, Nat.one_mod, Nat.div_eq_of_lt (by decide : 1 < 2),
        beq_self_eq_true, ↓reduceIte, Nat.zero_add,
        xorN_comm m a 0, xorN_zero_left m a hltm]
  -- Tile `𝔽₂ⁿ × 𝔽₂ⁿ` into `2 × 2` blocks `{2a, 2a+1} × {2b, 2b+1}`: every block has `≤ 2` points of `A`!
  let ind (x y : Nat) : Int := if inA x y then 1 else 0
  have hblock : ∀ a < 2 ^ (n - 1), ∀ b < 2 ^ (n - 1),
      ind (2 * a) (2 * b) + ind (2 * a) (2 * b + 1) +
      (ind (2 * a + 1) (2 * b) + ind (2 * a + 1) (2 * b + 1)) ≤ 2 := by
    intro a ha b hb
    have ha0 : 2 * a < 2 ^ n := by omega
    have ha1 : 2 * a + 1 < 2 ^ n := by omega
    have hb0 : 2 * b < 2 ^ n := by omega
    have hb1 : 2 * b + 1 < 2 ^ n := by omega
    have c1 := hcf (2 * a) (2 * b) 1 ha0 hb0 (by decide) h1lt
    have c2 := hcf (2 * a + 1) (2 * b) 1 ha1 hb0 (by decide) h1lt
    have c3 := hcf (2 * a) (2 * b + 1) 1 ha0 hb1 (by decide) h1lt
    have c4 := hcf (2 * a + 1) (2 * b + 1) 1 ha1 hb1 (by decide) h1lt
    rw [hxor1_even a ha0, hxor1_even b hb0] at c1
    rw [hxor1_odd a ha1, hxor1_even b hb0] at c2
    rw [hxor1_even a ha0, hxor1_odd b hb1] at c3
    rw [hxor1_odd a ha1, hxor1_odd b hb1] at c4
    dsimp only [ind]
    cases h00 : inA (2 * a) (2 * b) <;> cases h01 : inA (2 * a) (2 * b + 1) <;>
    cases h10 : inA (2 * a + 1) (2 * b) <;> cases h11 : inA (2 * a + 1) (2 * b + 1)
    all_goals first | decide | exact False.elim (c1 ⟨h00, h10, h01⟩)
                    | exact False.elim (c2 ⟨h10, h00, h11⟩)
                    | exact False.elim (c3 ⟨h01, h11, h00⟩)
                    | exact False.elim (c4 ⟨h11, h01, h10⟩)
  unfold card2DF2
  rw [hpow, sumInt_range_double]
  have hinner : ∀ a,
      sumInt (List.range (2 * 2 ^ (n - 1))) (fun y => ind (2 * a) y) +
      sumInt (List.range (2 * 2 ^ (n - 1))) (fun y => ind (2 * a + 1) y) =
      sumInt (List.range (2 ^ (n - 1))) (fun b =>
        (ind (2 * a) (2 * b) + ind (2 * a) (2 * b + 1)) +
        (ind (2 * a + 1) (2 * b) + ind (2 * a + 1) (2 * b + 1))) := by
    intro a; rw [sumInt_range_double, sumInt_range_double, ← sumInt_add]
  have hsum_le : sumInt (List.range (2 ^ (n - 1))) (fun a =>
      sumInt (List.range (2 * 2 ^ (n - 1))) (fun y => ind (2 * a) y) +
      sumInt (List.range (2 * 2 ^ (n - 1))) (fun y => ind (2 * a + 1) y)) ≤
      ((2 ^ (n - 1) : Nat) : Int) * (((2 ^ (n - 1) : Nat) : Int) * 2) := by
    rw [sumInt_congr fun a _ => hinner a]
    calc sumInt (List.range (2 ^ (n - 1))) (fun a => sumInt (List.range (2 ^ (n - 1))) (fun b =>
            (ind (2 * a) (2 * b) + ind (2 * a) (2 * b + 1)) +
            (ind (2 * a + 1) (2 * b) + ind (2 * a + 1) (2 * b + 1))))
        ≤ sumInt (List.range (2 ^ (n - 1))) (fun _ => sumInt (List.range (2 ^ (n - 1))) (fun _ => (2 : Int))) :=
          sumInt_le fun a ha => sumInt_le fun b hb => hblock a (List.mem_range.mp ha) b (List.mem_range.mp hb)
      _ = ((2 ^ (n - 1) : Nat) : Int) * (((2 ^ (n - 1) : Nat) : Int) * 2) := by
          rw [sumInt_congr fun _ _ => by rw [sumInt_const, List.length_range], sumInt_const, List.length_range]
  have h4 : ((2 * 2 ^ (n - 1) : Nat) : Int) * ((2 * 2 ^ (n - 1) : Nat) : Int) =
            2 * (((2 ^ (n - 1) : Nat) : Int) * (((2 ^ (n - 1) : Nat) : Int) * 2)) := by
    rw [Int.natCast_mul]; grind
  change 2 * sumInt (List.range (2 ^ (n - 1))) (fun a =>
      sumInt (List.range (2 * 2 ^ (n - 1))) (fun y => ind (2 * a) y) +
      sumInt (List.range (2 * 2 ^ (n - 1))) (fun y => ind (2 * a + 1) y)) ≤ _
  rw [h4]; omega

/-- **EXACT SHARPNESS `c_2(𝔽₂¹) = 2` & `c_2(𝔽₂²) = 8` (`S1`):**
    The skewed hyperplane `A = {(x, y) ∈ 𝔽₂² × 𝔽₂² : x_0 = y_1}` has exact size `8 = 4^2 / 2`
    and is 2D corner-free, proving `c_2(𝔽₂²) = 8` identically! -/
def c2F2_1Witness (x y : Nat) : Bool := x == y
def c2F2_2Witness (x y : Nat) : Bool := (x % 2) == (y / 2)

theorem c2_f2_exact_n1_and_n2 :
    (IsCornerFreeF2 1 c2F2_1Witness ∧ card2DF2 1 c2F2_1Witness = 2 ∧
     ∀ A, IsCornerFreeF2 1 A → card2DF2 1 A ≤ 2) ∧
    (IsCornerFreeF2 2 c2F2_2Witness ∧ card2DF2 2 c2F2_2Witness = 8 ∧
     ∀ A, IsCornerFreeF2 2 A → card2DF2 2 A ≤ 8) := by
  have hcf1 : IsCornerFreeF2 1 c2F2_1Witness := by
    have hall : (List.range 2).all (fun x => (List.range 2).all (fun y =>
        !(c2F2_1Witness x y && c2F2_1Witness (xorN 1 x 1) y && c2F2_1Witness x (xorN 1 y 1)))) = true := by decide
    intro x y d hx hy hd1 hd2 ⟨h1, h2, h3⟩
    have hd : d = 1 := by omega
    subst hd
    have h := List.all_eq_true.mp (List.all_eq_true.mp hall x (List.mem_range.mpr hx)) y (List.mem_range.mpr hy)
    rw [h1, h2, h3] at h; cases h
  have hcf2 : IsCornerFreeF2 2 c2F2_2Witness := by
    have hall : (List.range 4).all (fun x => (List.range 4).all (fun y => (List.range 3).all (fun d0 =>
        let d := d0 + 1
        !(c2F2_2Witness x y && c2F2_2Witness (xorN 2 x d) y && c2F2_2Witness x (xorN 2 y d))))) = true := by decide
    intro x y d hx hy hd1 hd2 ⟨h1, h2, h3⟩
    have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall x (List.mem_range.mpr hx))
      y (List.mem_range.mpr hy)) (d - 1) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [show d - 1 + 1 = d by omega, h1, h2, h3] at h; cases h
  refine ⟨⟨hcf1, by decide, fun A hA => by have := c2_f2_universal_half_bound 1 (by decide) A hA; omega⟩,
          ⟨hcf2, by decide, fun A hA => by have := c2_f2_universal_half_bound 2 (by decide) A hA; omega⟩⟩

/-- Exact 2D trilinear corner count and 2D Gowers box norm (`C₄` count) on `𝔽₂ⁿ × 𝔽₂ⁿ`. -/
def cornerSum (n : Nat) (f1 f2 f3 : Nat → Nat → Int) : Int :=
  sumInt (List.range (2 ^ n)) fun x =>
    sumInt (List.range (2 ^ n)) fun y =>
      sumInt (List.range (2 ^ n)) fun d =>
        f1 x y * f2 (xorN n x d) y * f3 x (xorN n y d)

def boxNorm (n : Nat) (g : Nat → Nat → Int) : Int :=
  sumInt (List.range (2 ^ n)) fun b =>
    sumInt (List.range (2 ^ n)) fun b' =>
      let inner := sumInt (List.range (2 ^ n)) (fun a => g a b * g a b')
      inner * inner

/-- **UNCONDITIONAL 2D CORNERS BOX-NORM CAUCHY–SCHWARZ CONTROL (`S1`, `OP-17`):**
    `cornerSum(f₁, f₂, f₃)⁴ ≤ L²(f₁)² · boxNorm(g₂) · boxNorm(g₃)`! -/
theorem corner_count_le_box_norm (n : Nat) (f1 f2 f3 : Nat → Nat → Int) :
    let g2 : Nat → Nat → Int := fun y z => f2 (xorN n y z) y
    let g3 : Nat → Nat → Int := fun x z => f3 x (xorN n x z)
    let L2f1 : Int := sumInt (List.range (2 ^ n)) fun x => sumInt (List.range (2 ^ n)) fun y => f1 x y * f1 x y
    let C := cornerSum n f1 f2 f3
    (C * C) * (C * C) ≤ (L2f1 * L2f1) * (boxNorm n g2 * boxNorm n g3) := by
  dsimp only
  let N := 2 ^ n
  let g2 : Nat → Nat → Int := fun y z => f2 (xorN n y z) y
  let g3 : Nat → Nat → Int := fun x z => f3 x (xorN n x z)
  let L2f1 : Int := sumInt (List.range N) fun x => sumInt (List.range N) fun y => f1 x y * f1 x y
  let C := cornerSum n f1 f2 f3
  have hC_sym : C = sumInt (List.range N) fun x =>
      sumInt (List.range N) fun y =>
        f1 x y * sumInt (List.range N) (fun z => g2 y z * g3 x z) := by
    unfold C cornerSum
    refine sumInt_congr fun x hx => sumInt_congr fun y hy => ?_
    have hylt := List.mem_range.mp hy
    rw [← sumInt_mul_left]
    rw [← sumInt_xor_shift n (xorN n x y) (xorN_lt n x y) (fun z => f1 x y * (g2 y z * g3 x z))]
    refine sumInt_congr fun d _ => ?_
    dsimp only [g2, g3]
    have h1 : xorN n y (xorN n d (xorN n x y)) = xorN n x d := by
      calc xorN n y (xorN n d (xorN n x y))
          = xorN n y (xorN n (xorN n d x) y) := by rw [xorN_assoc]
        _ = xorN n y (xorN n y (xorN n d x)) := by rw [xorN_comm n (xorN n d x) y]
        _ = xorN n (xorN n y y) (xorN n d x) := (xorN_assoc ..).symm
        _ = xorN n d x := by rw [xorN_self, xorN_zero_left n _ (xorN_lt n d x)]
        _ = xorN n x d := xorN_comm n d x
    have h2 : xorN n x (xorN n d (xorN n x y)) = xorN n y d := by
      calc xorN n x (xorN n d (xorN n x y))
          = xorN n x (xorN n (xorN n x y) d) := by rw [xorN_comm n d (xorN n x y)]
        _ = xorN n (xorN n x (xorN n x y)) d := (xorN_assoc ..).symm
        _ = xorN n (xorN n (xorN n x x) y) d := by rw [← xorN_assoc n x x y]
        _ = xorN n y d := by rw [xorN_self, xorN_zero_left n y hylt]
    rw [h1, h2, Int.mul_assoc]
  let T : Int := sumInt (List.range N) fun x => sumInt (List.range N) fun y =>
    (sumInt (List.range N) (fun z => g2 y z * g3 x z)) * (sumInt (List.range N) (fun z => g2 y z * g3 x z))
  have hCS1 : C * C ≤ L2f1 * T := by
    rw [hC_sym]
    exact cauchy_schwarz_pair (List.range N) (List.range N) f1 (fun x y => sumInt (List.range N) (fun z => g2 y z * g3 x z))
  have hT_eq : T = sumInt (List.range N) fun z => sumInt (List.range N) fun z' =>
      (sumInt (List.range N) fun y => g2 y z * g2 y z') * (sumInt (List.range N) fun x => g3 x z * g3 x z') := by
    have hexp : ∀ x y,
        (sumInt (List.range N) (fun z => g2 y z * g3 x z)) * (sumInt (List.range N) (fun z => g2 y z * g3 x z)) =
        sumInt (List.range N) fun z => sumInt (List.range N) fun z' => (g2 y z * g2 y z') * (g3 x z * g3 x z') := by
      intro x y; rw [← sumInt_mul_right]
      refine sumInt_congr fun z _ => ?_; rw [← sumInt_mul_left]
      exact sumInt_congr fun z' _ => by grind
    dsimp only [T]
    rw [sumInt_congr fun x _ => sumInt_congr fun y _ => hexp x y]
    rw [sumInt_congr fun x _ => sumInt_swap _ _ _, sumInt_swap]
    rw [sumInt_congr fun z _ => sumInt_congr fun x _ => sumInt_swap _ _ _]
    rw [sumInt_congr fun z _ => sumInt_swap _ _ _]
    refine sumInt_congr fun z _ => sumInt_congr fun z' _ => ?_
    rw [sumInt_swap, sumInt_congr fun y _ => sumInt_mul_left _ _ _, sumInt_mul_right]
  have hCS2 : T * T ≤ boxNorm n g2 * boxNorm n g3 := by
    rw [hT_eq]
    exact cauchy_schwarz_pair (List.range N) (List.range N)
      (fun z z' => sumInt (List.range N) fun y => g2 y z * g2 y z')
      (fun z z' => sumInt (List.range N) fun x => g3 x z * g3 x z')
  have hL2_nn : 0 ≤ L2f1 := sumInt_nonneg fun _ _ => sumInt_nonneg fun _ _ => int_sq_nonneg _
  have hT_nn : 0 ≤ T := sumInt_nonneg fun _ _ => sumInt_nonneg fun _ _ => int_sq_nonneg _
  have h1 : (C * C) * (C * C) ≤ (L2f1 * T) * (L2f1 * T) :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hCS1 (int_sq_nonneg _))
      (Int.mul_le_mul_of_nonneg_left hCS1 (Int.mul_nonneg hL2_nn hT_nn))
  have h2 : (L2f1 * T) * (L2f1 * T) = (L2f1 * L2f1) * (T * T) := by grind
  have h3 := Int.mul_le_mul_of_nonneg_left hCS2 (int_sq_nonneg L2f1)
  exact Int.le_trans h1 (h2 ▸ h3)

/-- Helper: `boxNorm n g ≤ N^2 * |g|` for any `{0, 1}`-valued matrix `g` with `|g| = ∑_{a,b} g(a, b)`! -/
theorem boxNorm_bool_le (n : Nat) (g : Nat → Nat → Int)
    (h01 : ∀ a < 2 ^ n, ∀ b < 2 ^ n, g a b = 0 ∨ g a b = 1) :
    let N : Int := ((2 ^ n : Nat) : Int)
    let M : Int := sumInt (List.range (2 ^ n)) fun a => sumInt (List.range (2 ^ n)) fun b => g a b
    boxNorm n g ≤ (N * N) * M := by
  dsimp only
  let N : Int := ((2 ^ n : Nat) : Int)
  have hN_nn : 0 ≤ N := Int.natCast_nonneg _
  -- For each `(b, b')`, `inner(b, b') = ∑_a g(a, b) g(a, b') ≤ N` and `0 ≤ inner(b, b')`!
  -- So `inner(b, b')^2 ≤ N * inner(b, b') = N * ∑_a g(a, b) g(a, b')`.
  -- Summing over `b, b'`: `boxNorm ≤ N * ∑_a (∑_b g(a, b))^2 ≤ N^2 * ∑_a ∑_b g(a, b) = N^2 * M`!
  have hinner_bd : ∀ b ∈ List.range (2 ^ n), ∀ b' ∈ List.range (2 ^ n),
      let s := sumInt (List.range (2 ^ n)) (fun a => g a b * g a b')
      0 ≤ s ∧ s ≤ N := by
    intro b hb b' hb'
    have hblt := List.mem_range.mp hb; have hb'lt := List.mem_range.mp hb'
    constructor
    · exact sumInt_nonneg fun a ha => by
        rcases h01 a (List.mem_range.mp ha) b hblt with h1 | h1 <;>
        rcases h01 a (List.mem_range.mp ha) b' hb'lt with h2 | h2 <;> simp [h1, h2]
    · calc sumInt (List.range (2 ^ n)) (fun a => g a b * g a b')
          ≤ sumInt (List.range (2 ^ n)) (fun _ => (1 : Int)) := sumInt_le fun a ha => by
            rcases h01 a (List.mem_range.mp ha) b hblt with h1 | h1 <;>
            rcases h01 a (List.mem_range.mp ha) b' hb'lt with h2 | h2 <;> simp [h1, h2]
        _ = N := by rw [sumInt_const, List.length_range, Int.mul_one]
  have hstep1 : boxNorm n g ≤ N * sumInt (List.range (2 ^ n)) (fun b =>
      sumInt (List.range (2 ^ n)) (fun b' => sumInt (List.range (2 ^ n)) (fun a => g a b * g a b'))) := by
    unfold boxNorm
    rw [← sumInt_mul_left]
    refine sumInt_le fun b hb => ?_
    rw [← sumInt_mul_left]
    refine sumInt_le fun b' hb' => ?_
    obtain ⟨hnn, hle⟩ := hinner_bd b hb b' hb'
    have := Int.mul_le_mul_of_nonneg_right hle hnn
    exact this
  have hsum_eq : sumInt (List.range (2 ^ n)) (fun b =>
      sumInt (List.range (2 ^ n)) (fun b' => sumInt (List.range (2 ^ n)) (fun a => g a b * g a b'))) =
      sumInt (List.range (2 ^ n)) (fun a =>
        (sumInt (List.range (2 ^ n)) (fun b => g a b)) * (sumInt (List.range (2 ^ n)) (fun b' => g a b'))) := by
    rw [sumInt_congr fun b _ => sumInt_swap _ _ _, sumInt_swap]
    refine sumInt_congr fun a _ => ?_
    rw [sumInt_swap, ← sumInt_mul_right]
    exact sumInt_congr fun b _ => by rw [sumInt_mul_right, Int.mul_comm]
  have hstep2 : sumInt (List.range (2 ^ n)) (fun a =>
      (sumInt (List.range (2 ^ n)) (fun b => g a b)) * (sumInt (List.range (2 ^ n)) (fun b' => g a b'))) ≤
      N * sumInt (List.range (2 ^ n)) (fun a => sumInt (List.range (2 ^ n)) (fun b => g a b)) := by
    rw [← sumInt_mul_left]
    refine sumInt_le fun a ha => ?_
    have halt := List.mem_range.mp ha
    have hnn : 0 ≤ sumInt (List.range (2 ^ n)) (fun b => g a b) :=
      sumInt_nonneg fun b hb => by rcases h01 a halt b (List.mem_range.mp hb) with h | h <;> simp [h]
    have hle : sumInt (List.range (2 ^ n)) (fun b => g a b) ≤ N := by
      calc sumInt (List.range (2 ^ n)) (fun b => g a b)
          ≤ sumInt (List.range (2 ^ n)) (fun _ => (1 : Int)) :=
            sumInt_le fun b hb => by rcases h01 a halt b (List.mem_range.mp hb) with h | h <;> simp [h]
        _ = N := by rw [sumInt_const, List.length_range, Int.mul_one]
    exact Int.mul_le_mul_of_nonneg_right hle hnn
  rw [hsum_eq] at hstep1
  have hm := Int.mul_le_mul_of_nonneg_left hstep2 hN_nn
  rw [← Int.mul_assoc] at hm
  exact Int.le_trans hstep1 hm

/-- **UNCONDITIONAL QUANTITATIVE 2D CORNERS BOX-NORM LOWER BOUND ON `𝔽₂ⁿ × 𝔽₂ⁿ` (`S1`, `OP-17`):**
    For EVERY `n : Nat` and EVERY corner-free `A ⊆ 𝔽₂ⁿ × 𝔽₂ⁿ` with `2 * N^3 ≤ |A|²` (`N = 2^n`),
    letting `g_A(x, z) := N² · 1_A(x, x ⊕ z) - |A|` be the exact sheared balanced function,
    proves unconditionally with ZERO external hypotheses:
      **`|A|^9 ≤ 16 * N^6 * boxNorm n g_A`**
    (in normalized `[0, 1]` density `α = |A|/N²`, `‖(1_A - α)∘shear‖_□^4 ≥ α^9 / 16`)! -/
theorem corners_f2_unconditional_box_norm_lb (n : Nat) (inA : Nat → Nat → Bool)
    (hcf : IsCornerFreeF2 n inA)
    (hdense : 2 * (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)) ≤
              card2DF2 n inA * card2DF2 n inA) :
    let N : Int := ((2 ^ n : Nat) : Int)
    let A := card2DF2 n inA
    let gA : Nat → Nat → Int := fun x z => N * N * (if inA x (xorN n x z) then 1 else 0) - A
    A * A * A * A * A * A * A * A * A ≤ 16 * (N * N * N * N * N * N) * boxNorm n gA := by
  dsimp only
  let N : Int := ((2 ^ n : Nat) : Int)
  let A := card2DF2 n inA
  let f1 : Nat → Nat → Int := fun x y => if inA x y then 1 else 0
  let bal : Nat → Nat → Int := fun x y => N * N * f1 x y - A
  let gA : Nat → Nat → Int := fun x z => bal x (xorN n x z)
  have hN_pos : 0 < N := Int.natCast_pos.mpr (Nat.two_pow_pos n)
  have hA_nn : 0 ≤ A := sumInt_nonneg fun _ _ => sumInt_nonneg fun _ _ => by split <;> decide
  have hA_pos : 0 < A := by
    have hN3_pos : 0 < N * N * N := Int.mul_pos (Int.mul_pos hN_pos hN_pos) hN_pos
    by_cases h : 0 < A
    · exact h
    · have hA0 : card2DF2 n inA = 0 := by dsimp only [A] at *; omega
      rw [hA0] at hdense; dsimp only [N] at hN3_pos; omega
  -- Step 1: Corner-freeness implies `cornerSum n f1 f1 f1 = A` (only `d = 0` contributes)!
  have htriv : cornerSum n f1 f1 f1 = A := by
    unfold cornerSum A card2DF2
    refine sumInt_congr fun x hx => sumInt_congr fun y hy => ?_
    have hxlt := List.mem_range.mp hx; have hylt := List.mem_range.mp hy
    have hd_pt : ∀ d ∈ List.range (2 ^ n),
        f1 x y * f1 (xorN n x d) y * f1 x (xorN n y d) = if d = 0 then f1 x y else 0 := by
      intro d hd
      have hdlt := List.mem_range.mp hd
      by_cases hd0 : d = 0
      · subst hd0
        rw [xorN_comm n x 0, xorN_zero_left n x hxlt, xorN_comm n y 0, xorN_zero_left n y hylt]
        dsimp only [f1]; cases inA x y <;> simp
      · simp only [hd0, ↓reduceIte]
        have hno := hcf x y d hxlt hylt (by omega) hdlt
        dsimp only [f1]
        cases h1 : inA x y
        · simp
        · cases h2 : inA (xorN n x d) y
          · simp
          · cases h3 : inA x (xorN n y d)
            · simp
            · exact False.elim (hno ⟨h1, h2, h3⟩)
    rw [sumInt_congr hd_pt]
    exact sumInt_delta List.nodup_range (List.mem_range.mpr (Nat.two_pow_pos n)) (f1 x y)
  -- Step 2: `N * cornerSum n f1 f1 (const A) = A * N * ∑_y R(y)^2 ≥ A^3`!
  have hconst_lb : A * A * A ≤ N * cornerSum n f1 f1 (fun _ _ => A) := by
    let R (y : Nat) : Int := sumInt (List.range (2 ^ n)) (fun x => f1 x y)
    have hsumR : sumInt (List.range (2 ^ n)) R = A := by
      unfold R A card2DF2; exact sumInt_swap _ _ _
    have hcsR : A * A ≤ N * sumInt (List.range (2 ^ n)) (fun y => R y * R y) := by
      rw [← hsumR]
      have h := sumInt_sq_le_len_mul_sum_sq (List.range (2 ^ n)) R
      rw [List.length_range] at h; exact h
    have hce : cornerSum n f1 f1 (fun _ _ => A) = A * sumInt (List.range (2 ^ n)) (fun y => R y * R y) := by
      unfold cornerSum
      rw [sumInt_swap]
      have hy_eq : ∀ y ∈ List.range (2 ^ n),
          sumInt (List.range (2 ^ n)) (fun x => sumInt (List.range (2 ^ n)) (fun d => f1 x y * f1 (xorN n x d) y * A)) =
          A * (R y * R y) := by
        intro y _
        have hx_eq : ∀ x ∈ List.range (2 ^ n),
            sumInt (List.range (2 ^ n)) (fun d => f1 x y * f1 (xorN n x d) y * A) =
            (f1 x y * A) * R y := by
          intro x hx
          have hxlt := List.mem_range.mp hx
          have hrew : sumInt (List.range (2 ^ n)) (fun d => f1 x y * f1 (xorN n x d) y * A) =
                      sumInt (List.range (2 ^ n)) (fun d => (f1 x y * A) * f1 (xorN n d x) y) :=
            sumInt_congr fun d _ => by rw [xorN_comm]; grind
          rw [hrew, sumInt_mul_left, sumInt_xor_shift n x hxlt (fun u => f1 u y)]
        rw [sumInt_congr hx_eq, sumInt_mul_right, sumInt_mul_right]; grind
      rw [sumInt_congr hy_eq, sumInt_mul_left]
    rw [hce]
    have hm := Int.mul_le_mul_of_nonneg_left hcsR hA_nn
    have h1 : A * (A * A) = A * A * A := (Int.mul_assoc ..).symm
    have h2 : A * (N * sumInt (List.range (2 ^ n)) (fun y => R y * R y)) =
              N * (A * sumInt (List.range (2 ^ n)) (fun y => R y * R y)) := by grind
    omega
  -- Step 3: `cornerSum n f1 f1 bal = N^2 * A - cornerSum n f1 f1 (const A)`, so `-2 * N * cornerSum n f1 f1 bal ≥ A^3`!
  have hbal_split : cornerSum n f1 f1 bal = N * N * cornerSum n f1 f1 f1 - cornerSum n f1 f1 (fun _ _ => A) := by
    unfold cornerSum bal
    have hpt : ∀ x y d, f1 x y * f1 (xorN n x d) y * (N * N * f1 x (xorN n y d) - A) =
        N * N * (f1 x y * f1 (xorN n x d) y * f1 x (xorN n y d)) - f1 x y * f1 (xorN n x d) y * A := by
      intro x y d; grind
    rw [sumInt_congr fun x _ => sumInt_congr fun y _ => sumInt_congr fun d _ => hpt x y d]
    rw [sumInt_congr fun x _ => sumInt_congr fun y _ => sumInt_sub _ _ _]
    rw [sumInt_congr fun x _ => sumInt_sub _ _ _, sumInt_sub]
    rw [sumInt_congr fun x _ => sumInt_congr fun y _ => sumInt_mul_left _ _ _]
    rw [sumInt_congr fun x _ => sumInt_mul_left _ _ _, sumInt_mul_left]
  rw [htriv] at hbal_split
  let C := cornerSum n f1 f1 bal
  have hC_lb : A * A * A ≤ 2 * N * (-C) := by
    have hNmul : N * (-C) = N * cornerSum n f1 f1 (fun _ _ => A) - N * (N * N * A) := by
      dsimp only [C]; rw [hbal_split]; grind
    have hA_dense : 2 * (N * (N * N * A)) ≤ A * A * A := by
      have hm := Int.mul_le_mul_of_nonneg_right hdense hA_nn
      dsimp only [A, N] at hm ⊢
      have hL : 2 * (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)) * card2DF2 n inA =
                2 * (((2 ^ n : Nat) : Int) * (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) * card2DF2 n inA)) := by grind
      omega
    have h2 : 2 * N * (-C) = 2 * (N * (-C)) := Int.mul_assoc ..
    dsimp only [A, N] at hNmul hconst_lb hA_dense h2 ⊢
    omega
  -- Step 4: Raise `A^3 ≤ 2 * N * (-C)` to the 4th power and apply `corner_count_le_box_norm`!
  have hA3_nn : 0 ≤ A * A * A := Int.mul_nonneg (Int.mul_nonneg hA_nn hA_nn) hA_nn
  have hNC_nn : 0 ≤ 2 * N * (-C) := Int.le_trans hA3_nn hC_lb
  have hsq1 : (A * A * A) * (A * A * A) ≤ (2 * N * (-C)) * (2 * N * (-C)) :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hC_lb hA3_nn) (Int.mul_le_mul_of_nonneg_left hC_lb hNC_nn)
  have h4th : ((A * A * A) * (A * A * A)) * ((A * A * A) * (A * A * A)) ≤
              16 * (N * N * N * N) * ((C * C) * (C * C)) := by
    have hnn1 : 0 ≤ (A * A * A) * (A * A * A) := int_sq_nonneg _
    have hnn2 : 0 ≤ (2 * N * (-C)) * (2 * N * (-C)) := int_sq_nonneg _
    have h := Int.le_trans (Int.mul_le_mul_of_nonneg_right hsq1 hnn1) (Int.mul_le_mul_of_nonneg_left hsq1 hnn2)
    have hrhs : ((2 * N * (-C)) * (2 * N * (-C))) * ((2 * N * (-C)) * (2 * N * (-C))) =
                16 * (N * N * N * N) * ((C * C) * (C * C)) := by grind
    omega
  have hbox := corner_count_le_box_norm n f1 f1 bal
  dsimp only at hbox
  -- Simplify `L2f1 = A` and `boxNorm n g2 ≤ N^2 * A`!
  have hL2_eq : (sumInt (List.range (2 ^ n)) fun x => sumInt (List.range (2 ^ n)) fun y => f1 x y * f1 x y) = A := by
    unfold A card2DF2
    exact sumInt_congr fun x _ => sumInt_congr fun y _ => by dsimp only [f1]; cases inA x y <;> rfl
  let g2 : Nat → Nat → Int := fun y z => f1 (xorN n y z) y
  have hg2_card : (sumInt (List.range (2 ^ n)) fun y => sumInt (List.range (2 ^ n)) fun z => g2 y z) = A := by
    unfold A card2DF2
    conv => rhs; rw [sumInt_swap]
    refine sumInt_congr fun y hy => ?_
    have hylt := List.mem_range.mp hy
    have hc : sumInt (List.range (2 ^ n)) (fun z => g2 y z) =
              sumInt (List.range (2 ^ n)) (fun z => f1 (xorN n z y) y) :=
      sumInt_congr fun z _ => by dsimp only [g2]; rw [xorN_comm]
    rw [hc]; exact sumInt_xor_shift n y hylt (fun x => f1 x y)
  have hg2_ub : boxNorm n g2 ≤ (N * N) * A := by
    have h := boxNorm_bool_le n g2 (fun y _ z _ => by dsimp only [g2, f1]; cases inA (xorN n y z) y <;> simp)
    dsimp only at h; rwa [hg2_card] at h
  have hbnA_nn : 0 ≤ boxNorm n gA := sumInt_nonneg fun _ _ => sumInt_nonneg fun _ _ => int_sq_nonneg _
  have hC4_ub : (C * C) * (C * C) ≤ (A * A) * ((N * N) * A * boxNorm n gA) := by
    rw [hL2_eq] at hbox
    have hm1 := Int.mul_le_mul_of_nonneg_right hg2_ub hbnA_nn
    have hm2 := Int.mul_le_mul_of_nonneg_left hm1 (int_sq_nonneg A)
    exact Int.le_trans hbox hm2
  have hcomb : ((A * A * A) * (A * A * A)) * ((A * A * A) * (A * A * A)) ≤
               (16 * (N * N * N * N * N * N) * boxNorm n gA) * (A * A * A) := by
    have hN4_nn : 0 ≤ 16 * (N * N * N * N) := by
      have := Int.mul_nonneg (int_sq_nonneg N) (int_sq_nonneg N); grind
    have hm := Int.mul_le_mul_of_nonneg_left hC4_ub hN4_nn
    have hrew : 16 * (N * N * N * N) * ((A * A) * ((N * N) * A * boxNorm n gA)) =
                (16 * (N * N * N * N * N * N) * boxNorm n gA) * (A * A * A) := by grind
    exact Int.le_trans h4th (hrew ▸ hm)
  -- Cancel `A^3 > 0`!
  have hA3_pos : 0 < A * A * A := Int.mul_pos (Int.mul_pos hA_pos hA_pos) hA_pos
  have hLrew : ((A * A * A) * (A * A * A)) * ((A * A * A) * (A * A * A)) =
               (A * A * A * A * A * A * A * A * A) * (A * A * A) := by grind
  rw [hLrew] at hcomb
  by_cases hle : A * A * A * A * A * A * A * A * A ≤ 16 * (N * N * N * N * N * N) * boxNorm n gA
  · exact hle
  · exfalso
    have hgt : 16 * (N * N * N * N * N * N) * boxNorm n gA < A * A * A * A * A * A * A * A * A := by omega
    have := Int.mul_lt_mul_of_pos_right hgt hA3_pos
    omega

/-- **BOX-NORM TO EXPLICIT COMBINATORIAL RECTANGLE / SLICE DISCREPANCY EXTRACTION (`S1`, `OP-17`):**
    For EVERY `n : Nat` and EVERY mean-zero function `g : 𝔽₂ⁿ × 𝔽₂ⁿ → ℤ` of the form
    `g(a, b) = N² · 1_S(a, b) - M` (such as `g_A` in `corners_f2_unconditional_box_norm_lb`),
    there exist `a₀, b₀ < 2^n` defining row slice `R = {a : S(a, b₀)}` and column slice
    `C = {b : S(a₀, b)}` such that:
      `boxNorm n g ≤ N^4 * N^2 * (|∑_{a∈R, b∈C} g(a,b)| * N² + |∑_{a∈R, b} g(a,b)| * M + |∑_{a, b∈C} g(a,b)| * M)`
    (exact quantitative rectangle-or-slice discrepancy extraction, ready for Bogolyubov–Ruzsa!). -/
theorem boxNorm_to_structured_rectangle_discrepancy (n : Nat) (inS : Nat → Nat → Bool) :
    let N : Int := ((2 ^ n : Nat) : Int)
    let M : Int := sumInt (List.range (2 ^ n)) fun a => sumInt (List.range (2 ^ n)) fun b => if inS a b then 1 else 0
    let g : Nat → Nat → Int := fun a b => N * N * (if inS a b then 1 else 0) - M
    ∃ a0 < 2 ^ n, ∃ b0 < 2 ^ n,
      let dRect := sumInt (List.range (2 ^ n)) fun a => sumInt (List.range (2 ^ n)) fun b =>
        if inS a b0 && inS a0 b then g a b else 0
      let dRow := sumInt (List.range (2 ^ n)) fun a => sumInt (List.range (2 ^ n)) fun b =>
        if inS a b0 then g a b else 0
      let dCol := sumInt (List.range (2 ^ n)) fun a => sumInt (List.range (2 ^ n)) fun b =>
        if inS a0 b then g a b else 0
      boxNorm n g ≤ (N * N) * (N * N) * (N * N * (if dRect ≥ 0 then dRect else -dRect) +
        M * (if dRow ≥ 0 then dRow else -dRow) + M * (if dCol ≥ 0 then dCol else -dCol)) * (N * N) := by
  dsimp only
  let N : Int := ((2 ^ n : Nat) : Int)
  let M : Int := sumInt (List.range (2 ^ n)) fun a => sumInt (List.range (2 ^ n)) fun b => if inS a b then 1 else 0
  let g : Nat → Nat → Int := fun a b => N * N * (if inS a b then 1 else 0) - M
  have hN_pos : 0 < N := Int.natCast_pos.mpr (Nat.two_pow_pos n)
  have hM_nn : 0 ≤ M := sumInt_nonneg fun _ _ => sumInt_nonneg fun _ _ => by split <;> decide
  have hM_le : M ≤ N * N := by
    calc M ≤ sumInt (List.range (2 ^ n)) (fun _ => sumInt (List.range (2 ^ n)) (fun _ => (1 : Int))) :=
          sumInt_le fun _ _ => sumInt_le fun _ _ => by split <;> decide
      _ = N * N := by rw [sumInt_congr fun _ _ => by rw [sumInt_const, List.length_range, Int.mul_one], sumInt_const, List.length_range]
  have hg_bd : ∀ a b, -(N * N) ≤ g a b ∧ g a b ≤ N * N := fun a b => by
    dsimp only [g]; cases inS a b <;> simp <;> omega
  -- `g` has exact zero mean: `∑_{a,b} g(a, b) = 0`!
  have hg_mean0 : (sumInt (List.range (2 ^ n)) fun a => sumInt (List.range (2 ^ n)) fun b => g a b) = 0 := by
    dsimp only [g]
    rw [sumInt_congr fun a _ => sumInt_sub _ _ _, sumInt_sub]
    rw [sumInt_congr fun a _ => sumInt_mul_left _ _ _, sumInt_mul_left]
    have hMsum : (sumInt (List.range (2 ^ n)) fun _ => sumInt (List.range (2 ^ n)) fun _ => M) = N * (N * M) := by
      have hi : (sumInt (List.range (2 ^ n)) fun _ => M) = N * M := by rw [sumInt_const, List.length_range]
      rw [sumInt_congr (fun _ _ => hi), sumInt_const, List.length_range]
    rw [hMsum]
    change N * N * M - N * (N * M) = 0; grind
  -- Expand `boxNorm n g = ∑_{a0, b0} g(a0, b0) * (∑_{a, b} g(a, b) * g(a, b0) * g(a0, b))`!
  let corr (a0 b0 : Nat) : Int :=
    sumInt (List.range (2 ^ n)) fun a => sumInt (List.range (2 ^ n)) fun b => g a b * (g a b0 * g a0 b)
  have hbn_eq : boxNorm n g =
      sumInt (List.range (2 ^ n)) fun a0 => sumInt (List.range (2 ^ n)) fun b0 => g a0 b0 * corr a0 b0 := by
    unfold boxNorm
    have hexp : ∀ b b',
        (sumInt (List.range (2 ^ n)) fun a => g a b * g a b') *
        (sumInt (List.range (2 ^ n)) fun a => g a b * g a b') =
        sumInt (List.range (2 ^ n)) fun a0 => sumInt (List.range (2 ^ n)) fun a =>
          g a0 b' * (g a b * (g a b' * g a0 b)) := by
      intro b b'
      rw [← sumInt_mul_right]
      refine sumInt_congr fun a0 _ => ?_
      rw [← sumInt_mul_left]
      exact sumInt_congr fun a _ => by grind
    rw [sumInt_congr fun b _ => sumInt_congr fun b' _ => hexp b b']
    rw [sumInt_congr fun b _ => sumInt_swap _ _ _, sumInt_swap]
    refine sumInt_congr fun a0 _ => ?_
    rw [sumInt_swap]
    refine sumInt_congr fun b0 _ => ?_
    rw [sumInt_swap, sumInt_congr fun a _ => sumInt_mul_left _ _ _, sumInt_mul_left]
  -- Pick `(a0, b0)` maximizing `g(a0, b0) * corr(a0, b0)` via `exists_peak_weighted_sum`!
  have hne : List.range (2 ^ n) ≠ [] := by
    intro hnil; have hpos := Nat.two_pow_pos n
    have : (List.range (2 ^ n)).length = 0 := by rw [hnil]; rfl
    rw [List.length_range] at this; omega
  obtain ⟨a0, ha0m, ha0le⟩ := exists_peak_weighted_sum hne (a := fun _ => (1 : Int))
    (b := fun a0 => sumInt (List.range (2 ^ n)) fun b0 => g a0 b0 * corr a0 b0) (fun _ _ => by decide)
  obtain ⟨b0, hb0m, hb0le⟩ := exists_peak_weighted_sum hne (a := fun _ => (1 : Int))
    (b := fun b0 => g a0 b0 * corr a0 b0) (fun _ _ => by decide)
  have hones : sumInt (List.range (2 ^ n)) (fun _ => (1 : Int)) = N := by
    rw [sumInt_const, List.length_range, Int.mul_one]
  rw [sumInt_congr (fun _ _ => Int.one_mul _), hones] at ha0le hb0le
  have hpeak : boxNorm n g ≤ (N * N) * (g a0 b0 * corr a0 b0) := by
    rw [hbn_eq]
    have hm := Int.mul_le_mul_of_nonneg_right hb0le (Int.le_of_lt hN_pos)
    have h1 : (g a0 b0 * corr a0 b0) * N * N = (N * N) * (g a0 b0 * corr a0 b0) := by grind
    omega
  refine ⟨a0, List.mem_range.mp ha0m, b0, List.mem_range.mp hb0m, ?_⟩
  -- Decompose `corr a0 b0 = N^4 * dRect - N^2 * M * dRow - N^2 * M * dCol`!
  let dRect := sumInt (List.range (2 ^ n)) fun a => sumInt (List.range (2 ^ n)) fun b =>
    if inS a b0 && inS a0 b then g a b else 0
  let dRow := sumInt (List.range (2 ^ n)) fun a => sumInt (List.range (2 ^ n)) fun b =>
    if inS a b0 then g a b else 0
  let dCol := sumInt (List.range (2 ^ n)) fun a => sumInt (List.range (2 ^ n)) fun b =>
    if inS a0 b then g a b else 0
  have hcorr_eq : corr a0 b0 = (N * N) * (N * N * dRect - M * dRow - M * dCol) := by
    dsimp only [corr]
    have hpt : ∀ a b, g a b * (g a b0 * g a0 b) =
        ((N * N) * (N * N) * (if inS a b0 && inS a0 b then g a b else 0) -
         (N * N) * M * (if inS a b0 then g a b else 0)) -
        ((N * N) * M * (if inS a0 b then g a b else 0) - M * M * g a b) := by
      intro a b; dsimp only [g]
      cases inS a b0 <;> cases inS a0 b <;> simp <;> grind
    rw [sumInt_congr fun a _ => sumInt_congr fun b _ => hpt a b]
    rw [sumInt_congr fun a _ => sumInt_sub _ _ _, sumInt_sub]
    rw [sumInt_congr fun a _ => sumInt_sub _ _ _, sumInt_sub]
    rw [sumInt_congr fun a _ => sumInt_sub _ _ _, sumInt_sub]
    rw [sumInt_congr fun a _ => sumInt_mul_left _ _ _, sumInt_mul_left]
    rw [sumInt_congr fun a _ => sumInt_mul_left _ _ _, sumInt_mul_left]
    rw [sumInt_congr fun a _ => sumInt_mul_left _ _ _, sumInt_mul_left]
    rw [sumInt_congr fun a _ => sumInt_mul_left _ _ _, sumInt_mul_left, hg_mean0]
    change (N * N * (N * N) * dRect - N * N * M * dRow) - (N * N * M * dCol - M * M * 0) = _
    grind
  -- Bound `g a0 b0 * corr a0 b0 ≤ N^2 * |corr a0 b0| ≤ N^4 * (N^2 |dRect| + M |dRow| + M |dCol|)`!
  let absI (z : Int) : Int := if z ≥ 0 then z else -z
  have habs_nn : ∀ z, 0 ≤ absI z := fun z => by dsimp only [absI]; split <;> omega
  have habs_mul : ∀ x y, x * y ≤ absI x * absI y := fun x y => by
    dsimp only [absI]
    by_cases hx : x ≥ 0 <;> by_cases hy : y ≥ 0 <;> simp only [hx, hy, ↓reduceIte]
    · exact Int.le_refl _
    · have h1 : 0 ≤ x * (-y) := Int.mul_nonneg (by omega) (by omega)
      have h2 : x * (-y) = -(x * y) := Int.mul_neg ..; omega
    · have h1 : 0 ≤ (-x) * y := Int.mul_nonneg (by omega) (by omega)
      have h2 : (-x) * y = -(x * y) := Int.neg_mul ..; omega
    · have h2 : (-x) * (-y) = x * y := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega
  have habs_g : absI (g a0 b0) ≤ N * N := by
    have := hg_bd a0 b0; dsimp only [absI]; split <;> omega
  have hN2_nn : 0 ≤ N * N := int_sq_nonneg N
  have habs_corr : absI (corr a0 b0) ≤ (N * N) * (N * N * absI dRect + M * absI dRow + M * absI dCol) := by
    rw [hcorr_eq]
    have htri : absI (N * N * dRect - M * dRow - M * dCol) ≤ N * N * absI dRect + M * absI dRow + M * absI dCol := by
      have h1 : N * N * dRect ≤ N * N * absI dRect := Int.mul_le_mul_of_nonneg_left (by dsimp only [absI]; split <;> omega) hN2_nn
      have h2 : -(N * N * dRect) ≤ N * N * absI dRect := by
        have := Int.mul_le_mul_of_nonneg_left (show -dRect ≤ absI dRect by dsimp only [absI]; split <;> omega) hN2_nn
        rw [Int.mul_neg] at this; exact this
      have h3 : M * dRow ≤ M * absI dRow := Int.mul_le_mul_of_nonneg_left (by dsimp only [absI]; split <;> omega) hM_nn
      have h4 : -(M * dRow) ≤ M * absI dRow := by
        have := Int.mul_le_mul_of_nonneg_left (show -dRow ≤ absI dRow by dsimp only [absI]; split <;> omega) hM_nn
        rw [Int.mul_neg] at this; exact this
      have h5 : M * dCol ≤ M * absI dCol := Int.mul_le_mul_of_nonneg_left (by dsimp only [absI]; split <;> omega) hM_nn
      have h6 : -(M * dCol) ≤ M * absI dCol := by
        have := Int.mul_le_mul_of_nonneg_left (show -dCol ≤ absI dCol by dsimp only [absI]; split <;> omega) hM_nn
        rw [Int.mul_neg] at this; exact this
      dsimp only [absI] at *; split <;> omega
    have hm := Int.mul_le_mul_of_nonneg_left htri hN2_nn
    have heq : absI ((N * N) * (N * N * dRect - M * dRow - M * dCol)) =
               (N * N) * absI (N * N * dRect - M * dRow - M * dCol) := by
      have habs_scale : ∀ c z : Int, 0 ≤ c → absI (c * z) = c * absI z := by
        intro c z hc; dsimp only [absI]
        by_cases hz : z ≥ 0
        · have hp : c * z ≥ 0 := Int.mul_nonneg hc (by omega)
          simp only [hz, hp, ↓reduceIte]
        · have hn : c * z ≤ 0 := by
            have := Int.mul_le_mul_of_nonneg_left (show z ≤ 0 by omega) hc
            simp at this; exact this
          by_cases hcz : c * z ≥ 0
          · have h0 : c * z = 0 := by omega
            simp only [hz, hcz, ↓reduceIte]
            have : c * (-z) = -(c * z) := Int.mul_neg ..
            omega
          · simp only [hz, hcz, ↓reduceIte, Int.mul_neg]
      exact habs_scale (N * N) _ hN2_nn
    rw [heq]; exact hm
  have hprod : g a0 b0 * corr a0 b0 ≤ (N * N) * ((N * N) * (N * N * absI dRect + M * absI dRow + M * absI dCol)) :=
    Int.le_trans (habs_mul _ _)
      (Int.le_trans (Int.mul_le_mul_of_nonneg_right habs_g (habs_nn _))
        (Int.mul_le_mul_of_nonneg_left habs_corr hN2_nn))
  have hfin := Int.le_trans hpeak (Int.mul_le_mul_of_nonneg_left hprod hN2_nn)
  have hre : (N * N) * ((N * N) * ((N * N) * (N * N * absI dRect + M * absI dRow + M * absI dCol))) =
             (N * N) * (N * N) * (N * N * absI dRect + M * absI dRow + M * absI dCol) * (N * N) := by grind
  exact hre ▸ hfin

/-! ### Part 3: All-Order Gowers Uniformity Tower & `U³(𝔽₂ⁿ)` Phase-Graph Additive Energy (`S4`, `OP-10`, `OP-13`, `OP-19`, `OP-21`) -/

def mulDeriv (n h : Nat) (f : Nat → Int) (x : Nat) : Int := f x * f (xorN n x h)

def gowersSum (n : Nat) : Nat → (Nat → Int) → Int
  | 0, f => sumInt (List.range (2 ^ n)) f
  | s + 1, f => sumInt (List.range (2 ^ n)) (fun h => gowersSum n s (mulDeriv n h f))

theorem gowersSum_one_eq_sq (n : Nat) (f : Nat → Int) :
    gowersSum n 1 f = gowersSum n 0 f * gowersSum n 0 f := by
  change sumInt (List.range (2 ^ n)) (fun h => sumInt (List.range (2 ^ n)) (fun x => f x * f (xorN n x h))) =
         sumInt (List.range (2 ^ n)) f * sumInt (List.range (2 ^ n)) f
  rw [sumInt_swap]
  have hinner : ∀ x ∈ List.range (2 ^ n),
      sumInt (List.range (2 ^ n)) (fun h => f x * f (xorN n x h)) = f x * sumInt (List.range (2 ^ n)) f := by
    intro x hx
    rw [sumInt_mul_left]; congr 1
    rw [sumInt_congr (fun h _ => by rw [xorN_comm]), sumInt_xor_shift n x (List.mem_range.mp hx) f]
  rw [sumInt_congr hinner, sumInt_mul_right]

def pow2NS (n s : Nat) : Int := (((2 ^ n) ^ s : Nat) : Int)

/-- **UNCONDITIONAL ALL-`s` GOWERS MONOTONICITY TOWER (`OP-21`):**
    `(gowersSum n s f)² ≤ (2^n)^s * gowersSum n (s + 1) f` for ALL `s, n, f`! -/
theorem gowers_monotonicity_all_s :
    ∀ (s n : Nat) (f : Nat → Int),
      gowersSum n s f * gowersSum n s f ≤ pow2NS n s * gowersSum n (s + 1) f := by
  intro s; induction s with
  | zero =>
    intro n f; rw [gowersSum_one_eq_sq]; unfold pow2NS; simp
  | succ s ih =>
    intro n f
    have hcs := sumInt_sq_le_len_mul_sum_sq (List.range (2 ^ n)) (fun h => gowersSum n s (mulDeriv n h f))
    rw [List.length_range] at hcs
    have hstep : sumInt (List.range (2 ^ n)) (fun h => gowersSum n s (mulDeriv n h f) * gowersSum n s (mulDeriv n h f)) ≤
                 pow2NS n s * gowersSum n (s + 2) f := by
      have hle := sumInt_le (l := List.range (2 ^ n)) (fun h _ => ih n (mulDeriv n h f))
      rw [sumInt_mul_left] at hle; exact hle
    have hmul := Int.mul_le_mul_of_nonneg_left hstep (Int.natCast_nonneg (2 ^ n))
    have hpow : ((2 ^ n : Nat) : Int) * pow2NS n s = pow2NS n (s + 1) := by
      unfold pow2NS; rw [← Int.natCast_mul, Nat.pow_succ, Nat.mul_comm]
    have hch : ((2 ^ n : Nat) : Int) * (pow2NS n s * gowersSum n (s + 2) f) =
               pow2NS n (s + 1) * gowersSum n (s + 2) f := by rw [← Int.mul_assoc, hpow]
    exact Int.le_trans hcs (hch ▸ hmul)

theorem gowers_nonneg_all_s (s n : Nat) (f : Nat → Int) : 0 ≤ gowersSum n (s + 1) f := by
  have hmono := gowers_monotonicity_all_s s n f
  have hsq := int_sq_nonneg (gowersSum n s f)
  have hp_pos : 0 < pow2NS n s := Int.natCast_pos.mpr (Nat.pow_pos (Nat.two_pow_pos n))
  by_cases h : 0 ≤ gowersSum n (s + 1) f
  · exact h
  · exfalso
    have := Int.mul_lt_mul_of_pos_left (show gowersSum n (s + 1) f < 0 by omega) hp_pos
    simp at this; omega

theorem gowers_U2_eq_walsh_fourth_sum (n : Nat) (f : Nat → Int) :
    ((2 ^ n : Nat) : Int) * gowersSum n 2 f =
    sumInt (List.range (2 ^ n)) (fun g =>
      (walshHat n f g * walshHat n f g) * (walshHat n f g * walshHat n f g)) := by
  let N := 2 ^ n
  have hrhs : sumInt (List.range N) (fun g =>
        (walshHat n f g * walshHat n f g) * (walshHat n f g * walshHat n f g)) =
      ((2 ^ n : Nat) : Int) *
        sumInt (List.range N) fun a1 => sumInt (List.range N) fun a2 =>
          sumInt (List.range N) fun a3 => f a1 * f a2 * f a3 * f (xorN n (xorN n a1 a2) a3) := by
    have hexp : ∀ g, (walshHat n f g * walshHat n f g) * (walshHat n f g * walshHat n f g) =
        sumInt (List.range N) fun a1 => sumInt (List.range N) fun a2 =>
          sumInt (List.range N) fun a3 => sumInt (List.range N) fun a4 =>
            (f a1 * f a2 * f a3 * f a4) * chi n g (xorN n (xorN n (xorN n a1 a2) a3) a4) := by
      intro g
      have h4 : ∀ a1 a2 a3 a4,
          (f a1 * f a2 * f a3 * f a4) * chi n g (xorN n (xorN n (xorN n a1 a2) a3) a4) =
          (f a1 * chi n g a1) * (f a2 * chi n g a2) * (f a3 * chi n g a3) * (f a4 * chi n g a4) := by
        intro a1 a2 a3 a4; rw [chi_xor_right, chi_xor_right, chi_xor_right]; grind
      rw [sumInt_congr fun a1 _ => sumInt_congr fun a2 _ => sumInt_congr fun a3 _ => sumInt_congr fun a4 _ => h4 a1 a2 a3 a4]
      have hc4 : ∀ a1 a2 a3,
          sumInt (List.range N) (fun a4 => (f a1 * chi n g a1) * (f a2 * chi n g a2) * (f a3 * chi n g a3) * (f a4 * chi n g a4)) =
          (f a1 * chi n g a1) * (f a2 * chi n g a2) * (f a3 * chi n g a3) * walshHat n f g := fun a1 a2 a3 =>
        sumInt_mul_left (List.range N) _ _
      rw [sumInt_congr fun a1 _ => sumInt_congr fun a2 _ => sumInt_congr fun a3 _ => hc4 a1 a2 a3]
      have hc3 : ∀ a1 a2,
          sumInt (List.range N) (fun a3 => (f a1 * chi n g a1) * (f a2 * chi n g a2) * (f a3 * chi n g a3) * walshHat n f g) =
          (f a1 * chi n g a1) * (f a2 * chi n g a2) * (walshHat n f g * walshHat n f g) := fun a1 a2 => by
        rw [sumInt_mul_right, sumInt_mul_left, Int.mul_assoc]; rfl
      rw [sumInt_congr fun a1 _ => sumInt_congr fun a2 _ => hc3 a1 a2]
      have hc2 : ∀ a1,
          sumInt (List.range N) (fun a2 => (f a1 * chi n g a1) * (f a2 * chi n g a2) * (walshHat n f g * walshHat n f g)) =
          (f a1 * chi n g a1) * walshHat n f g * (walshHat n f g * walshHat n f g) := fun a1 => by
        rw [sumInt_mul_right, sumInt_mul_left]; rfl
      rw [sumInt_congr fun a1 _ => hc2 a1, sumInt_mul_right, sumInt_mul_right]; rfl
    rw [sumInt_congr (fun g _ => hexp g), sumInt_swap]
    rw [sumInt_congr fun a1 _ => sumInt_swap _ _ _]
    rw [sumInt_congr fun a1 _ => sumInt_congr fun a2 _ => sumInt_swap _ _ _]
    rw [sumInt_congr fun a1 _ => sumInt_congr fun a2 _ => sumInt_congr fun a3 _ => sumInt_swap _ _ _]
    have hinner : ∀ a1 a2 a3,
        sumInt (List.range N) (fun a4 => sumInt (List.range N) (fun g =>
          (f a1 * f a2 * f a3 * f a4) * chi n g (xorN n (xorN n (xorN n a1 a2) a3) a4))) =
        ((2 ^ n : Nat) : Int) * (f a1 * f a2 * f a3 * f (xorN n (xorN n a1 a2) a3)) := by
      intro a1 a2 a3
      let target := xorN n (xorN n a1 a2) a3
      have htlt : target < 2 ^ n := xorN_lt n _ a3
      have ha4 : ∀ a4 ∈ List.range N,
          sumInt (List.range N) (fun g => (f a1 * f a2 * f a3 * f a4) * chi n g (xorN n target a4)) =
          if a4 = target then ((2 ^ n : Nat) : Int) * (f a1 * f a2 * f a3 * f target) else 0 := by
        intro a4 ha4m; have ha4lt := List.mem_range.mp ha4m
        rw [sumInt_mul_left]
        rw [sumInt_congr (fun g _ => chi_comm n g _), chi_orthogonality n (xorN n target a4) (xorN_lt n target a4)]
        by_cases heq : a4 = target
        · subst heq; rw [xorN_self]; simp [Int.mul_comm]
        · have hne : xorN n target a4 ≠ 0 := fun h0 => heq ((xorN_eq_zero_iff n target a4 htlt ha4lt).mp h0).symm
          simp [hne, heq]
      rw [sumInt_congr ha4]
      exact sumInt_delta List.nodup_range (List.mem_range.mpr htlt) _
    rw [sumInt_congr fun a1 _ => sumInt_congr fun a2 _ => sumInt_congr fun a3 _ => hinner a1 a2 a3]
    rw [sumInt_congr fun a1 _ => sumInt_congr fun a2 _ => sumInt_mul_left _ _ _]
    rw [sumInt_congr fun a1 _ => sumInt_mul_left _ _ _, sumInt_mul_left]
  have hlhs : gowersSum n 2 f =
      sumInt (List.range N) fun a1 => sumInt (List.range N) fun a2 =>
        sumInt (List.range N) fun a3 => f a1 * f a2 * f a3 * f (xorN n (xorN n a1 a2) a3) := by
    have hstep1 : gowersSum n 2 f =
        sumInt (List.range N) fun h1 => sumInt (List.range N) fun x => sumInt (List.range N) fun y =>
          f x * f (xorN n x h1) * f y * f (xorN n y h1) := by
      unfold gowersSum
      refine sumInt_congr fun h1 _ => ?_
      rw [gowersSum_one_eq_sq]; unfold gowersSum mulDeriv
      rw [← sumInt_mul_right]
      refine sumInt_congr fun x _ => ?_; rw [← sumInt_mul_left]
      exact sumInt_congr fun y _ => (Int.mul_assoc ..).symm
    rw [hstep1, sumInt_swap]
    refine sumInt_congr fun x hx => ?_
    have hxlt := List.mem_range.mp hx
    rw [← sumInt_xor_shift n x hxlt (fun a2 => sumInt (List.range N) fun y => f x * f a2 * f y * f (xorN n (xorN n x a2) y))]
    refine sumInt_congr fun h1 hh1 => sumInt_congr fun y _ => ?_
    have hc2 : xorN n x (xorN n h1 x) = h1 := by
      rw [xorN_comm n h1 x, ← xorN_assoc, xorN_self, xorN_zero_left n h1 (List.mem_range.mp hh1)]
    rw [hc2, xorN_comm n h1 x, xorN_comm n h1 y]
  rw [hlhs, hrhs]

theorem gowers_U2_inverse_walsh_peak (n : Nat) (f : Nat → Int) :
    ∃ g < 2 ^ n, gowersSum n 2 f ≤
      (walshHat n f g * walshHat n f g) * sumInt (List.range (2 ^ n)) (fun x => f x * f x) := by
  have hne : List.range (2 ^ n) ≠ [] := by
    intro hnil; have hpos := Nat.two_pow_pos n
    have : (List.range (2 ^ n)).length = 0 := by rw [hnil]; rfl
    rw [List.length_range] at this; omega
  let a : Nat → Int := fun g => walshHat n f g * walshHat n f g
  obtain ⟨g, hgm, hgle⟩ := exists_peak_weighted_sum hne (a := a) (b := a) (fun _ _ => int_sq_nonneg _)
  rw [← gowers_U2_eq_walsh_fourth_sum, parseval_f2] at hgle
  have hNpos : 0 < ((2 ^ n : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos n)
  have hrhs : a g * (((2 ^ n : Nat) : Int) * sumInt (List.range (2 ^ n)) (fun x => f x * f x)) =
              ((2 ^ n : Nat) : Int) * (a g * sumInt (List.range (2 ^ n)) (fun x => f x * f x)) := by grind
  rw [hrhs] at hgle
  refine ⟨g, List.mem_range.mp hgm, ?_⟩
  by_cases h : gowersSum n 2 f ≤ a g * sumInt (List.range (2 ^ n)) (fun x => f x * f x)
  · exact h
  · exfalso
    have := Int.mul_lt_mul_of_pos_left (show a g * sumInt (List.range (2 ^ n)) (fun x => f x * f x) < gowersSum n 2 f by omega) hNpos
    omega

theorem gowers_U3_eq_derivative_walsh_sum (n : Nat) (f : Nat → Int) :
    ((2 ^ n : Nat) : Int) * gowersSum n 3 f =
    sumInt (List.range (2 ^ n)) (fun h => sumInt (List.range (2 ^ n)) (fun g =>
      (walshHat n (mulDeriv n h f) g * walshHat n (mulDeriv n h f) g) *
      (walshHat n (mulDeriv n h f) g * walshHat n (mulDeriv n h f) g))) := by
  unfold gowersSum; rw [← sumInt_mul_left]
  exact sumInt_congr fun h _ => gowers_U2_eq_walsh_fourth_sum n (mulDeriv n h f)

/-- Exact pair-sum multiplicity and additive-quadruple energy `E(Γ, Γ)` of a phase graph
    `Γ = {(h, φ(h)) : h < 2^n} ⊆ 𝔽₂ⁿ × 𝔽₂ⁿ`. -/
def graphPairCount (n : Nat) (phi : Nat → Nat) (k m : Nat) : Int :=
  sumInt (List.range (2 ^ n)) fun h1 =>
    sumInt (List.range (2 ^ n)) fun h2 =>
      if (xorN n h1 h2 == k) && (xorN n (phi h1) (phi h2) == m) then 1 else 0

def graphEnergy (n : Nat) (phi : Nat → Nat) : Int :=
  sumInt (List.range (2 ^ n)) fun k =>
    sumInt (List.range (2 ^ n)) fun m =>
      graphPairCount n phi k m * graphPairCount n phi k m

/-- **UNCONDITIONAL GOWERS–SAMORODNITSKY `U³(𝔽₂ⁿ)` PHASE-GRAPH ADDITIVE-QUADRUPLE ENERGY THEOREM (`S4`, `OP-10`, `OP-13`):**
    For EVERY dimension `n : Nat` and EVERY bounded `f : 𝔽₂ⁿ → {-1, 0, 1}` (`∀ x < 2^n, f(x)² ≤ 1`),
    there exists a frequency map `φ : 𝔽₂ⁿ → 𝔽₂ⁿ` (`∀ h < 2^n, φ(h) < 2^n`) such that:
    1. `gowersSum n 3 f ≤ N * ∑_{h < N} (Δ_h f)^(φ(h))²` (popular linear-phase correlation), AND
    2. **`(gowersSum n 3 f)³ ≤ N^9 * graphEnergy n φ`** (EXACT additive-quadruple energy lower bound
       `E(Γ, Γ) ≥ ‖f‖_{U³}^{24} · 2^{3n}` with **SHARP CONSTANT `1`**!!)! -/
theorem u3_phase_graph_additive_energy_exact (n : Nat) (f : Nat → Int)
    (hbd : ∀ x < 2 ^ n, f x * f x ≤ 1) :
    let N : Int := ((2 ^ n : Nat) : Int)
    ∃ phi : Nat → Nat, (∀ h < 2 ^ n, phi h < 2 ^ n) ∧
      gowersSum n 3 f ≤ N * sumInt (List.range (2 ^ n)) (fun h =>
        walshHat n (mulDeriv n h f) (phi h) * walshHat n (mulDeriv n h f) (phi h)) ∧
      gowersSum n 3 f * gowersSum n 3 f * gowersSum n 3 f ≤
        (N * N * N) * (N * N * N) * (N * N * N) * graphEnergy n phi := by
  dsimp only
  let N : Int := ((2 ^ n : Nat) : Int)
  have hN_pos : 0 < N := Int.natCast_pos.mpr (Nat.two_pow_pos n)
  have hN_nn : 0 ≤ N := Int.le_of_lt hN_pos
  -- Step 1: For each `h`, pick Walsh peak `phi h < 2^n` of `Δ_h f`!
  let phi (h : Nat) : Nat := Classical.choose (gowers_U2_inverse_walsh_peak n (mulDeriv n h f))
  have hphi_spec : ∀ h, phi h < 2 ^ n ∧
      gowersSum n 2 (mulDeriv n h f) ≤
        (walshHat n (mulDeriv n h f) (phi h) * walshHat n (mulDeriv n h f) (phi h)) *
        sumInt (List.range (2 ^ n)) (fun x => mulDeriv n h f x * mulDeriv n h f x) :=
    fun h => Classical.choose_spec (gowers_U2_inverse_walsh_peak n (mulDeriv n h f))
  have hL2_deriv : ∀ h, sumInt (List.range (2 ^ n)) (fun x => mulDeriv n h f x * mulDeriv n h f x) ≤ N := by
    intro h
    have hpt : ∀ x ∈ List.range (2 ^ n), mulDeriv n h f x * mulDeriv n h f x ≤ 1 := by
      intro x hx
      have h1 := hbd x (List.mem_range.mp hx)
      have h2 := hbd (xorN n x h) (xorN_lt n x h)
      unfold mulDeriv
      have hr : (f x * f (xorN n x h)) * (f x * f (xorN n x h)) = (f x * f x) * (f (xorN n x h) * f (xorN n x h)) := by grind
      rw [hr]
      have hm := Int.mul_le_mul_of_nonneg_left h2 (int_sq_nonneg (f x))
      rw [Int.mul_one] at hm; omega
    calc sumInt (List.range (2 ^ n)) (fun x => mulDeriv n h f x * mulDeriv n h f x)
        ≤ sumInt (List.range (2 ^ n)) (fun _ => (1 : Int)) := sumInt_le hpt
      _ = N := by rw [sumInt_const, List.length_range, Int.mul_one]
  let F (h g : Nat) : Int := walshHat n (mulDeriv n h f) g
  let S : Int := sumInt (List.range (2 ^ n)) (fun h => F h (phi h) * F h (phi h))
  have hU3_le_NS : gowersSum n 3 f ≤ N * S := by
    unfold gowersSum; dsimp only [S, F]
    rw [← sumInt_mul_left]
    refine sumInt_le fun h _ => ?_
    have hs := (hphi_spec h).2
    have hm := Int.mul_le_mul_of_nonneg_left (hL2_deriv h) (int_sq_nonneg (F h (phi h)))
    have hcomm : F h (phi h) * F h (phi h) * N = N * (F h (phi h) * F h (phi h)) := Int.mul_comm ..
    exact Int.le_trans hs (hcomm ▸ hm)
  refine ⟨phi, fun h _ => (hphi_spec h).1, hU3_le_NS, ?_⟩
  -- Step 2: 1st Cauchy–Schwarz (`S^2 ≤ N^2 * ∑_{h1, h2} F(h1 ⊕ h2, φ(h1) ⊕ φ(h2))^2`)!
  have hS_rew : S = sumInt (List.range (2 ^ n)) fun a => sumInt (List.range (2 ^ n)) fun x =>
      (f x * f (xorN n x a)) *
      sumInt (List.range (2 ^ n)) (fun h => f (xorN n x h) * f (xorN n (xorN n x a) h) * chi n (phi h) a) := by
    -- Expand `F h (phi h)^2 = ∑_{x, y} f(x) f(x⊕h) f(y) f(y⊕h) χ_{φ(h)}(x ⊕ y)` and change `y ↦ a = x ⊕ y`!
    have hexp : ∀ h, F h (phi h) * F h (phi h) =
        sumInt (List.range (2 ^ n)) fun x => sumInt (List.range (2 ^ n)) fun a =>
          (f x * f (xorN n x a)) * (f (xorN n x h) * f (xorN n (xorN n x a) h) * chi n (phi h) a) := by
      intro h; dsimp only [F]; unfold walshHat mulDeriv
      rw [← sumInt_mul_right]
      refine sumInt_congr fun x hx => ?_
      have hxlt := List.mem_range.mp hx
      rw [← sumInt_mul_left]
      rw [← sumInt_xor_shift n x hxlt (fun y => (f x * f (xorN n x h) * chi n (phi h) x) *
            (f y * f (xorN n y h) * chi n (phi h) y))]
      refine sumInt_congr fun a _ => ?_
      rw [xorN_comm n a x, chi_xor_right]
      have hsq := chi_sq n (phi h) x
      grind
    dsimp only [S]
    rw [sumInt_congr fun h _ => hexp h, sumInt_swap]
    rw [sumInt_congr fun x _ => sumInt_swap _ _ _, sumInt_swap]
    refine sumInt_congr fun a _ => sumInt_congr fun x _ =>
      sumInt_mul_left (List.range (2 ^ n)) (f x * f (xorN n x a)) _
  let W2 : Int := sumInt (List.range (2 ^ n)) fun h1 => sumInt (List.range (2 ^ n)) fun h2 =>
      F (xorN n h1 h2) (xorN n (phi h1) (phi h2)) * F (xorN n h1 h2) (xorN n (phi h1) (phi h2))
  have hCS1 : S * S ≤ (N * N) * W2 := by
    rw [hS_rew]
    have hcs := cauchy_schwarz_pair (List.range (2 ^ n)) (List.range (2 ^ n))
      (fun a x => f x * f (xorN n x a))
      (fun a x => sumInt (List.range (2 ^ n)) (fun h => f (xorN n x h) * f (xorN n (xorN n x a) h) * chi n (phi h) a))
    have hL2_f : (sumInt (List.range (2 ^ n)) fun a => sumInt (List.range (2 ^ n)) fun x =>
        (f x * f (xorN n x a)) * (f x * f (xorN n x a))) ≤ N * N := by
      calc _ ≤ sumInt (List.range (2 ^ n)) (fun _ => sumInt (List.range (2 ^ n)) (fun _ => (1 : Int))) :=
            sumInt_le fun a _ => sumInt_le fun x hx => by
              have h1 := hbd x (List.mem_range.mp hx)
              have h2 := hbd (xorN n x a) (xorN_lt n x a)
              have hr : (f x * f (xorN n x a)) * (f x * f (xorN n x a)) = (f x * f x) * (f (xorN n x a) * f (xorN n x a)) := by grind
              rw [hr]; have hm := Int.mul_le_mul_of_nonneg_left h2 (int_sq_nonneg (f x)); rw [Int.mul_one] at hm; omega
        _ = N * N := by rw [sumInt_congr fun _ _ => by rw [sumInt_const, List.length_range, Int.mul_one], sumInt_const, List.length_range]
    -- Show the second factor equals `W2` identically!
    have hW2_eq : (sumInt (List.range (2 ^ n)) fun a => sumInt (List.range (2 ^ n)) fun x =>
        (sumInt (List.range (2 ^ n)) (fun h => f (xorN n x h) * f (xorN n (xorN n x a) h) * chi n (phi h) a)) *
        (sumInt (List.range (2 ^ n)) (fun h => f (xorN n x h) * f (xorN n (xorN n x a) h) * chi n (phi h) a))) = W2 := by
      have hexp : ∀ a x,
          (sumInt (List.range (2 ^ n)) (fun h => f (xorN n x h) * f (xorN n (xorN n x a) h) * chi n (phi h) a)) *
          (sumInt (List.range (2 ^ n)) (fun h => f (xorN n x h) * f (xorN n (xorN n x a) h) * chi n (phi h) a)) =
          sumInt (List.range (2 ^ n)) fun h1 => sumInt (List.range (2 ^ n)) fun h2 =>
            (f (xorN n x h1) * f (xorN n (xorN n x a) h1) * f (xorN n x h2) * f (xorN n (xorN n x a) h2)) *
            chi n (xorN n (phi h1) (phi h2)) a := by
        intro a x; rw [← sumInt_mul_right]
        refine sumInt_congr fun h1 _ => ?_; rw [← sumInt_mul_left]
        refine sumInt_congr fun h2 _ => ?_; rw [chi_xor_left]; grind
      rw [sumInt_congr fun a _ => sumInt_congr fun x _ => hexp a x]
      rw [sumInt_congr fun a _ => sumInt_swap _ _ _, sumInt_swap]
      rw [sumInt_congr fun h1 _ => sumInt_congr fun a _ => sumInt_swap _ _ _]
      rw [sumInt_congr fun h1 _ => sumInt_swap _ _ _]
      dsimp only [W2]
      refine sumInt_congr fun h1 hh1 => sumInt_congr fun h2 hh2 => ?_
      have hh1lt := List.mem_range.mp hh1; have hh2lt := List.mem_range.mp hh2
      -- Shift `x ↦ u := x ⊕ h1` inside the `x` sum, then `a ↦ v := u ⊕ a`!
      have hshift_x : ∀ a ∈ List.range (2 ^ n),
          sumInt (List.range (2 ^ n)) (fun x =>
            (f (xorN n x h1) * f (xorN n (xorN n x a) h1) * f (xorN n x h2) * f (xorN n (xorN n x a) h2)) *
            chi n (xorN n (phi h1) (phi h2)) a) =
          sumInt (List.range (2 ^ n)) (fun u =>
            (f u * f (xorN n u (xorN n h1 h2))) * (f (xorN n u a) * f (xorN n (xorN n u a) (xorN n h1 h2))) *
            chi n (xorN n (phi h1) (phi h2)) a) := by
        intro a _
        rw [← sumInt_xor_shift n h1 hh1lt (fun u =>
          (f u * f (xorN n u (xorN n h1 h2))) * (f (xorN n u a) * f (xorN n (xorN n u a) (xorN n h1 h2))) *
          chi n (xorN n (phi h1) (phi h2)) a)]
        refine sumInt_congr fun x hx => ?_
        have hxlt := List.mem_range.mp hx
        have e1 : xorN n (xorN n x h1) (xorN n h1 h2) = xorN n x h2 := by
          rw [xorN_assoc, ← xorN_assoc n h1 h1 h2, xorN_self, xorN_zero_left n h2 hh2lt]
        have e2 : xorN n (xorN n x h1) a = xorN n (xorN n x a) h1 := by
          rw [xorN_assoc, xorN_comm n h1 a, ← xorN_assoc]
        have e3 : xorN n (xorN n (xorN n x h1) a) (xorN n h1 h2) = xorN n (xorN n x a) h2 := by
          rw [e2, xorN_assoc, ← xorN_assoc n h1 h1 h2, xorN_self, xorN_zero_left n h2 hh2lt]
        rw [e3, e1, e2]; grind
      rw [sumInt_congr hshift_x, sumInt_swap]
      let k := xorN n h1 h2; let m := xorN n (phi h1) (phi h2)
      have hfactor : sumInt (List.range (2 ^ n)) (fun u => sumInt (List.range (2 ^ n)) (fun a =>
            (f u * f (xorN n u k)) * (f (xorN n u a) * f (xorN n (xorN n u a) k)) * chi n m a)) =
          F k m * F k m := by
        dsimp only [F]; unfold walshHat mulDeriv
        rw [← sumInt_mul_right]
        refine sumInt_congr fun u hu => ?_
        have hult := List.mem_range.mp hu
        rw [← sumInt_mul_left]
        rw [← sumInt_xor_shift n u hult (fun v => (f u * f (xorN n u k) * chi n m u) * (f v * f (xorN n v k) * chi n m v))]
        refine sumInt_congr fun a _ => ?_
        rw [xorN_comm n a u, chi_xor_right]
        have hsq := chi_sq n m u
        grind
      exact hfactor
    rw [hW2_eq] at hcs
    have hW2_nn : 0 ≤ W2 := sumInt_nonneg fun _ _ => sumInt_nonneg fun _ _ => int_sq_nonneg _
    exact Int.le_trans hcs (Int.mul_le_mul_of_nonneg_right hL2_f hW2_nn)
  -- Step 3: Rewrite `W2 = ∑_{k, m} graphPairCount(k, m) * F(k, m)^2` and apply 2nd Cauchy–Schwarz!
  have hW2_group : W2 = sumInt (List.range (2 ^ n)) fun k => sumInt (List.range (2 ^ n)) fun m =>
      graphPairCount n phi k m * (F k m * F k m) := by
    symm
    dsimp only [W2]; unfold graphPairCount
    rw [sumInt_congr fun k _ => sumInt_congr fun m _ => (sumInt_mul_right _ _ _).symm]
    rw [sumInt_congr fun k _ => sumInt_congr fun m _ => sumInt_congr fun h1 _ => (sumInt_mul_right _ _ _).symm]
    rw [sumInt_congr fun k _ => sumInt_swap _ _ _, sumInt_swap]
    rw [sumInt_congr fun h1 _ => sumInt_congr fun k _ => sumInt_swap _ _ _]
    rw [sumInt_congr fun h1 _ => sumInt_swap _ _ _]
    refine sumInt_congr fun h1 _ => sumInt_congr fun h2 _ => ?_
    let tk := xorN n h1 h2; let tm := xorN n (phi h1) (phi h2)
    have htk : tk < 2 ^ n := xorN_lt n h1 h2
    have htm : tm < 2 ^ n := xorN_lt n (phi h1) (phi h2)
    have hkm : ∀ k ∈ List.range (2 ^ n),
        sumInt (List.range (2 ^ n)) (fun m => (if (tk == k) && (tm == m) then (1 : Int) else 0) * (F k m * F k m)) =
        if k = tk then F tk tm * F tk tm else 0 := by
      intro k _
      by_cases hke : k = tk
      · subst hke
        simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte]
        have hm' : ∀ m ∈ List.range (2 ^ n),
            (if tm == m then (1 : Int) else 0) * (F tk m * F tk m) = if m = tm then F tk tm * F tk tm else 0 := by
          intro m _; by_cases hme : m = tm
          · subst hme; simp
          · simp [beq_false_of_ne (fun e => hme e.symm), hme]
        rw [sumInt_congr hm']
        exact sumInt_delta List.nodup_range (List.mem_range.mpr htm) _
      · simp only [hke, ↓reduceIte]
        have hbf : (tk == k) = false := beq_false_of_ne (fun e => hke e.symm)
        have hz : sumInt (List.range (2 ^ n)) (fun m => (if (tk == k) && (tm == m) then (1 : Int) else 0) * (F k m * F k m)) =
                  sumInt (List.range (2 ^ n)) (fun _ => 0) :=
          sumInt_congr fun m _ => by simp [hbf]
        rw [hz, sumInt_zero]
    rw [sumInt_congr hkm]
    exact sumInt_delta List.nodup_range (List.mem_range.mpr htk) _
  have hCS2 : W2 * W2 ≤ graphEnergy n phi * (N * gowersSum n 3 f) := by
    rw [hW2_group, gowers_U3_eq_derivative_walsh_sum]
    exact cauchy_schwarz_pair (List.range (2 ^ n)) (List.range (2 ^ n))
      (fun k m => graphPairCount n phi k m) (fun k m => F k m * F k m)
  -- Step 4: Combine `gowersSum n 3 f ≤ N * S`, `S^2 ≤ N^2 * W2`, `W2^2 ≤ E * (N * gowersSum n 3 f)`!
  have hU3_nn : 0 ≤ gowersSum n 3 f := gowers_nonneg_all_s 2 n f
  have hN3_nn : 0 ≤ N * N * N := Int.mul_nonneg (int_sq_nonneg N) hN_nn
  by_cases hU0 : gowersSum n 3 f = 0
  · rw [hU0]; simp
    have hE_nn : 0 ≤ graphEnergy n phi := sumInt_nonneg fun _ _ => sumInt_nonneg fun _ _ => int_sq_nonneg _
    exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hN3_nn hN3_nn) hN3_nn) hE_nn
  · have hU3_pos : 0 < gowersSum n 3 f := by omega
    have hS_nn : 0 ≤ S := sumInt_nonneg fun _ _ => int_sq_nonneg _
    have hW2_nn : 0 ≤ W2 := sumInt_nonneg fun _ _ => sumInt_nonneg fun _ _ => int_sq_nonneg _
    have hU2_le : gowersSum n 3 f * gowersSum n 3 f ≤ (N * S) * (N * S) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_right hU3_le_NS hU3_nn)
        (Int.mul_le_mul_of_nonneg_left hU3_le_NS (Int.mul_nonneg hN_nn hS_nn))
    have hU2_W2 : gowersSum n 3 f * gowersSum n 3 f ≤ (N * N * N * N) * W2 := by
      have hm := Int.mul_le_mul_of_nonneg_left hCS1 (int_sq_nonneg N)
      have h1 : (N * S) * (N * S) = (N * N) * (S * S) := by grind
      have h2 : (N * N) * ((N * N) * W2) = (N * N * N * N) * W2 := by grind
      exact Int.le_trans hU2_le (h1 ▸ (h2 ▸ hm))
    have hU4_W22 : (gowersSum n 3 f * gowersSum n 3 f) * (gowersSum n 3 f * gowersSum n 3 f) ≤
                   ((N * N * N * N) * (N * N * N * N)) * (W2 * W2) := by
      have hN4_nn : 0 ≤ N * N * N * N := Int.mul_nonneg hN3_nn hN_nn
      have h := Int.le_trans (Int.mul_le_mul_of_nonneg_right hU2_W2 (int_sq_nonneg _))
        (Int.mul_le_mul_of_nonneg_left hU2_W2 (Int.mul_nonneg hN4_nn hW2_nn))
      have hr : ((N * N * N * N) * W2) * ((N * N * N * N) * W2) = ((N * N * N * N) * (N * N * N * N)) * (W2 * W2) := by grind
      exact hr ▸ h
    have hN8_nn : 0 ≤ (N * N * N * N) * (N * N * N * N) := int_sq_nonneg _
    have hU4_E := Int.le_trans hU4_W22 (Int.mul_le_mul_of_nonneg_left hCS2 hN8_nn)
    have hL : (gowersSum n 3 f * gowersSum n 3 f) * (gowersSum n 3 f * gowersSum n 3 f) =
              (gowersSum n 3 f * gowersSum n 3 f * gowersSum n 3 f) * gowersSum n 3 f := by grind
    have hR : ((N * N * N * N) * (N * N * N * N)) * (graphEnergy n phi * (N * gowersSum n 3 f)) =
              ((N * N * N) * (N * N * N) * (N * N * N) * graphEnergy n phi) * gowersSum n 3 f := by grind
    rw [hL, hR] at hU4_E
    by_cases hfin : gowersSum n 3 f * gowersSum n 3 f * gowersSum n 3 f ≤
                    (N * N * N) * (N * N * N) * (N * N * N) * graphEnergy n phi
    · exact hfin
    · exfalso
      have hgt : (N * N * N) * (N * N * N) * (N * N * N) * graphEnergy n phi <
                 gowersSum n 3 f * gowersSum n 3 f * gowersSum n 3 f := by omega
      have := Int.mul_lt_mul_of_pos_right hgt hU3_pos
      omega

/-- **DERIVATIVE COCYCLE FORCES BILINEAR SYMMETRY (`S4`, `OP-19`):**
    If a `{-1, 1}`-valued function `f` has linear derivatives `Δ_h f(x) = c(h) · χ_{L(h)}(x)`
    on a shift set `H` (`c(h) ∈ {-1, 1}`), then commutativity `Δ_{h₁}(Δ_{h₂} f) = Δ_{h₂}(Δ_{h₁} f)`
    unconditionally forces exact bilinear symmetry `χ_{L(h₁)}(h₂) = χ_{L(h₂)}(h₁)`! -/
theorem u3_derivative_cocycle_forces_symmetric_bilinear (n : Nat) (f : Nat → Int)
    (c : Nat → Int) (L : Nat → Nat) (h1 h2 : Nat)
    (hh1 : h1 < 2 ^ n) (hh2 : h2 < 2 ^ n)
    (hc1 : c h1 * c h1 = 1) (hc2 : c h2 * c h2 = 1)
    (hd1 : ∀ x < 2 ^ n, mulDeriv n h1 f x = c h1 * chi n (L h1) x)
    (hd2 : ∀ x < 2 ^ n, mulDeriv n h2 f x = c h2 * chi n (L h2) x) :
    chi n (L h1) h2 = chi n (L h2) h1 := by
  have h0lt : 0 < 2 ^ n := Nat.two_pow_pos n
  have hcomm : mulDeriv n h2 (mulDeriv n h1 f) 0 = mulDeriv n h1 (mulDeriv n h2 f) 0 := by
    unfold mulDeriv
    have hx : xorN n (xorN n 0 h2) h1 = xorN n (xorN n 0 h1) h2 := by
      rw [xorN_assoc, xorN_comm n h2 h1, ← xorN_assoc]
    rw [hx]; grind
  have hL : mulDeriv n h2 (mulDeriv n h1 f) 0 = chi n (L h1) h2 := by
    change mulDeriv n h1 f 0 * mulDeriv n h1 f (xorN n 0 h2) = chi n (L h1) h2
    rw [hd1 0 h0lt, hd1 (xorN n 0 h2) (xorN_lt n 0 h2), xorN_zero_left n h2 hh2, chi_zero_right]
    grind
  have hR : mulDeriv n h1 (mulDeriv n h2 f) 0 = chi n (L h2) h1 := by
    change mulDeriv n h2 f 0 * mulDeriv n h2 f (xorN n 0 h1) = chi n (L h2) h1
    rw [hd2 0 h0lt, hd2 (xorN n 0 h1) (xorN_lt n 0 h1), xorN_zero_left n h1 hh1, chi_zero_right]
    grind
  rw [← hL, ← hR, hcomm]

/-! ### Part 4: Explicit All-Even-`n` Bent Quadratic Phase `U²`-vs-`U³` Separation (`S4`, `OP-19`) -/

/-- Exact symplectic bent quadratic phase on `𝔽₂^{2m}`: `q_m(x) = (-1)^{∑_{i<m} x_{2i} x_{2i+1}}`. -/
def bentPhase : Nat → Nat → Int
  | 0, _ => 1
  | m + 1, x => (if (x % 2 == 1) && ((x / 2) % 2 == 1) then (-1 : Int) else 1) * bentPhase m (x / 4)

/-- Symplectic bit-pair swap `B(x_{2i}, x_{2i+1}) = (x_{2i+1}, x_{2i})` (exact symmetric bilinear matrix!). -/
def swapBits : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, x => ((x / 2) % 2) + 2 * (x % 2) + 4 * swapBits m (x / 4)

theorem bentPhase_sq : ∀ (m x : Nat), bentPhase m x * bentPhase m x = 1 := by
  intro m; induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro x; unfold bentPhase
    have h := ih (x / 4)
    split <;> grind

theorem bentPhase_mulDeriv : ∀ (m h x : Nat),
    mulDeriv (2 * m) h (bentPhase m) x = bentPhase m h * chi (2 * m) (swapBits m h) x := by
  let bent2 (r : Nat) : Int := if (r % 2 == 1) && ((r / 2) % 2 == 1) then -1 else 1
  let swap2 (r : Nat) : Nat := (r / 2) % 2 + 2 * (r % 2)
  have hfin4 : ∀ r s : Fin 4, bent2 r.val * bent2 (xorN 2 r.val s.val) = bent2 s.val * chi 2 (swap2 s.val) r.val := by
    decide
  have hmod2 : ∀ u, u % 2 = (u % 4) % 2 ∧ (u / 2) % 2 = ((u % 4) / 2) % 2 := fun u => by omega
  intro m; induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro h x
    unfold mulDeriv
    have hxor4 : ∀ u v, xorN (2 * (m + 1)) u v = xorN 2 (u % 4) (v % 4) + 4 * xorN (2 * m) (u / 4) (v / 4) := by
      intro u v
      have hsucc : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hsucc, xorN, xorN, Nat.div_div_eq_div_mul u 2 2, Nat.div_div_eq_div_mul v 2 2, show (2 : Nat) * 2 = 4 from rfl]
      have hx2 : xorN 2 (u % 4) (v % 4) =
          (if (u % 4) % 2 == (v % 4) % 2 then 0 else 1) +
          2 * (if ((u % 4) / 2) % 2 == ((v % 4) / 2) % 2 then 0 else 1) := by
        simp only [xorN]; omega
      rw [hx2, (hmod2 u).1, (hmod2 v).1, (hmod2 u).2, (hmod2 v).2]; omega
    have hchi4 : ∀ g u, chi (2 * (m + 1)) g u = chi 2 (g % 4) (u % 4) * chi (2 * m) (g / 4) (u / 4) := by
      intro g u
      have hsucc : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hsucc, chi, chi, Nat.div_div_eq_div_mul g 2 2, Nat.div_div_eq_div_mul u 2 2, show (2 : Nat) * 2 = 4 from rfl]
      have hc2 : chi 2 (g % 4) (u % 4) =
          (if ((g % 4) % 2 == 1) && ((u % 4) % 2 == 1) then (-1 : Int) else 1) *
          (if (((g % 4) / 2) % 2 == 1) && (((u % 4) / 2) % 2 == 1) then (-1 : Int) else 1) := by
        simp only [chi, Int.mul_one]
      rw [hc2, (hmod2 g).1, (hmod2 u).1, (hmod2 g).2, (hmod2 u).2, Int.mul_assoc]
    have hbent_step : ∀ u, bentPhase (m + 1) u = bent2 (u % 4) * bentPhase m (u / 4) := fun u => by
      change (if (u % 2 == 1) && ((u / 2) % 2 == 1) then (-1 : Int) else 1) * bentPhase m (u / 4) =
             bent2 (u % 4) * bentPhase m (u / 4)
      dsimp only [bent2]; rw [(hmod2 u).1, (hmod2 u).2]
    have hswap_mod : swapBits (m + 1) h % 4 = swap2 (h % 4) := by
      dsimp only [swap2]
      change (((h / 2) % 2) + 2 * (h % 2) + 4 * swapBits m (h / 4)) % 4 = ((h % 4) / 2) % 2 + 2 * ((h % 4) % 2)
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), (hmod2 h).1, (hmod2 h).2]
    have hswap_div : swapBits (m + 1) h / 4 = swapBits m (h / 4) := by
      change (((h / 2) % 2) + 2 * (h % 2) + 4 * swapBits m (h / 4)) / 4 = swapBits m (h / 4)
      have hlt4 : (h / 2) % 2 + 2 * (h % 2) < 4 := by omega
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < 4), Nat.div_eq_of_lt hlt4, Nat.zero_add]
    have hxor2_lt : xorN 2 (x % 4) (h % 4) < 4 := xorN_lt 2 _ _
    have hx_mod4 : (xorN 2 (x % 4) (h % 4) + 4 * xorN (2 * m) (x / 4) (h / 4)) % 4 = xorN 2 (x % 4) (h % 4) := by omega
    have hx_div4 : (xorN 2 (x % 4) (h % 4) + 4 * xorN (2 * m) (x / 4) (h / 4)) / 4 = xorN (2 * m) (x / 4) (h / 4) := by omega
    have hih := ih (h / 4) (x / 4)
    unfold mulDeriv at hih
    rw [hxor4 x h, hchi4 (swapBits (m + 1) h) x, hswap_mod, hswap_div,
        hbent_step x, hbent_step, hx_mod4, hx_div4, hbent_step h]
    have hbase := hfin4 ⟨x % 4, Nat.mod_lt _ (by decide)⟩ ⟨h % 4, Nat.mod_lt _ (by decide)⟩
    dsimp only at hbase
    grind

/-- **UNCONDITIONAL ALL-EVEN-`n` BENT QUADRATIC PHASE `U²`-vs-`U³` SEPARATION (`S4`, `OP-19`):**
    For EVERY `m : Nat` (`n = 2 * m`):
    1. Exact Walsh flatness: `∀ g < 2^(2m), walshHat (2m) (bentPhase m) g ^ 2 = 2^(2m)`!
    2. Exact `U²` cube sum: `gowersSum (2m) 2 (bentPhase m) = (2^(2m))²` (`‖q‖_{U²} = 2^{-m/2} → 0`)!
    3. Exact `U³` cube sum: `gowersSum (2m) 3 (bentPhase m) = (2^(2m))⁴` (`‖q‖_{U³} = 1` MAXIMAL!)! -/
theorem bent_quadratic_phase_all_even_n_separation (m : Nat) :
    let n := 2 * m
    let N : Int := ((2 ^ n : Nat) : Int)
    (∀ g < 2 ^ n, walshHat n (bentPhase m) g * walshHat n (bentPhase m) g = N) ∧
    gowersSum n 2 (bentPhase m) = N * N ∧
    gowersSum n 3 (bentPhase m) = N * N * N * N := by
  dsimp only
  let N : Int := ((2 ^ (2 * m) : Nat) : Int)
  have hflat : ∀ (k g : Nat), walshHat (2 * k) (bentPhase k) g * walshHat (2 * k) (bentPhase k) g =
      ((2 ^ (2 * k) : Nat) : Int) := by
    intro k; induction k with
    | zero => intro g; rfl
    | succ k ih =>
      intro g
      have hp : 2 ^ (2 * (k + 1)) = 2 * (2 * 2 ^ (2 * k)) := by
        have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h1, Nat.pow_succ, Nat.pow_succ]; omega
      unfold walshHat
      rw [hp, sumInt_range_double, sumInt_range_double]
      have hterm : ∀ j,
          (bentPhase (k + 1) (2 * (2 * j)) * chi (2 * (k + 1)) g (2 * (2 * j)) +
           bentPhase (k + 1) (2 * (2 * j) + 1) * chi (2 * (k + 1)) g (2 * (2 * j) + 1)) +
          (bentPhase (k + 1) (2 * (2 * j + 1)) * chi (2 * (k + 1)) g (2 * (2 * j + 1)) +
           bentPhase (k + 1) (2 * (2 * j + 1) + 1) * chi (2 * (k + 1)) g (2 * (2 * j + 1) + 1)) =
          (bentPhase k j * chi (2 * k) (g / 4) j) *
          (let b0 := g % 2; let b1 := (g / 2) % 2
           (1 : Int) + (if b0 = 1 then -1 else 1) + (if b1 = 1 then -1 else 1) +
           (if b0 = 1 then -1 else 1) * (if b1 = 1 then -1 else 1) * (-1)) := by
        intro j
        have hsucc : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        have hchi4 : ∀ u, chi (2 * (k + 1)) g u =
            (if (g % 2 == 1) && (u % 2 == 1) then (-1 : Int) else 1) *
            (if ((g / 2) % 2 == 1) && ((u / 2) % 2 == 1) then (-1 : Int) else 1) *
            chi (2 * k) (g / 4) (u / 4) := by
          intro u; rw [hsucc, chi, chi, Nat.div_div_eq_div_mul g 2 2, Nat.div_div_eq_div_mul u 2 2, Int.mul_assoc]
        have hg0 : g % 2 = 0 ∨ g % 2 = 1 := by omega
        have hg1 : (g / 2) % 2 = 0 ∨ (g / 2) % 2 = 1 := by omega
        have hm : ∀ r, r < 4 → (4 * j + r) % 2 = r % 2 ∧ ((4 * j + r) / 2) % 2 = r / 2 ∧ (4 * j + r) / 4 = j := by
          intro r hr; omega
        have e0 : 2 * (2 * j) = 4 * j + 0 := by omega
        have e1 : 2 * (2 * j) + 1 = 4 * j + 1 := by omega
        have e2 : 2 * (2 * j + 1) = 4 * j + 2 := by omega
        have e3 : 2 * (2 * j + 1) + 1 = 4 * j + 3 := by omega
        have hbent_s : ∀ u, bentPhase (k + 1) u =
            (if (u % 2 == 1) && ((u / 2) % 2 == 1) then (-1 : Int) else 1) * bentPhase k (u / 4) := fun _ => rfl
        rw [e1, e0, e3, e2, hchi4, hchi4, hchi4, hchi4, hbent_s, hbent_s, hbent_s, hbent_s]
        simp only [(hm 0 (by decide)).1, (hm 0 (by decide)).2.1, (hm 0 (by decide)).2.2,
                   (hm 1 (by decide)).1, (hm 1 (by decide)).2.1, (hm 1 (by decide)).2.2,
                   (hm 2 (by decide)).1, (hm 2 (by decide)).2.1, (hm 2 (by decide)).2.2,
                   (hm 3 (by decide)).1, (hm 3 (by decide)).2.1, (hm 3 (by decide)).2.2]
        rcases hg0 with h0 | h0 <;> rcases hg1 with h1 | h1 <;> simp [h0, h1] <;> grind
      rw [sumInt_congr fun j _ => hterm j, sumInt_mul_right]
      let Wk := walshHat (2 * k) (bentPhase k) (g / 4)
      let c2 : Int := (1 : Int) + (if g % 2 = 1 then -1 else 1) + (if (g / 2) % 2 = 1 then -1 else 1) +
                      (if g % 2 = 1 then -1 else 1) * (if (g / 2) % 2 = 1 then -1 else 1) * (-1)
      have hc2_sq : c2 * c2 = 4 := by
        dsimp only [c2]
        have hg0 : g % 2 = 0 ∨ g % 2 = 1 := by omega
        have hg1 : (g / 2) % 2 = 0 ∨ (g / 2) % 2 = 1 := by omega
        rcases hg0 with h0 | h0 <;> rcases hg1 with h1 | h1 <;> simp [h0, h1]
      have hih := ih (g / 4)
      change (Wk * c2) * (Wk * c2) = ((2 * (2 * 2 ^ (2 * k)) : Nat) : Int)
      have hr : (Wk * c2) * (Wk * c2) = (Wk * Wk) * (c2 * c2) := by grind
      rw [hr, hc2_sq, hih, Int.natCast_mul, Int.natCast_mul]; grind
  have hU2 : gowersSum (2 * m) 2 (bentPhase m) = N * N := by
    have h := gowers_U2_eq_walsh_fourth_sum (2 * m) (bentPhase m)
    rw [sumInt_congr (fun g _ => by rw [hflat m g]), sumInt_const, List.length_range] at h
    have hNpos : 0 < N := Int.natCast_pos.mpr (Nat.two_pow_pos _)
    by_cases he : gowersSum (2 * m) 2 (bentPhase m) = N * N
    · exact he
    · exfalso
      by_cases hlt : gowersSum (2 * m) 2 (bentPhase m) < N * N
      · have := Int.mul_lt_mul_of_pos_left hlt hNpos; dsimp only [N] at *; omega
      · have := Int.mul_lt_mul_of_pos_left (show N * N < gowersSum (2 * m) 2 (bentPhase m) by omega) hNpos
        dsimp only [N] at *; omega
  have hU3 : gowersSum (2 * m) 3 (bentPhase m) = N * N * N * N := by
    change sumInt (List.range (2 ^ (2 * m))) (fun h => gowersSum (2 * m) 2 (mulDeriv (2 * m) h (bentPhase m))) = N * N * N * N
    have hstep : ∀ h, gowersSum (2 * m) 2 (mulDeriv (2 * m) h (bentPhase m)) = N * N * N := by
      intro h
      change sumInt (List.range (2 ^ (2 * m))) (fun h1 => gowersSum (2 * m) 1 (mulDeriv (2 * m) h1 (mulDeriv (2 * m) h (bentPhase m)))) = N * N * N
      have h1 : ∀ h1, gowersSum (2 * m) 1 (mulDeriv (2 * m) h1 (mulDeriv (2 * m) h (bentPhase m))) = N * N := by
        intro h1
        rw [gowersSum_one_eq_sq]
        change sumInt (List.range (2 ^ (2 * m))) (mulDeriv (2 * m) h1 (mulDeriv (2 * m) h (bentPhase m))) *
               sumInt (List.range (2 ^ (2 * m))) (mulDeriv (2 * m) h1 (mulDeriv (2 * m) h (bentPhase m))) = N * N
        have hconst : ∀ x, mulDeriv (2 * m) h1 (mulDeriv (2 * m) h (bentPhase m)) x =
            chi (2 * m) (swapBits m h) h1 := by
          intro x
          change mulDeriv (2 * m) h (bentPhase m) x * mulDeriv (2 * m) h (bentPhase m) (xorN (2 * m) x h1) =
                 chi (2 * m) (swapBits m h) h1
          rw [bentPhase_mulDeriv, bentPhase_mulDeriv, chi_xor_right]
          have hsq1 := bentPhase_sq m h
          have hsq2 := chi_sq (2 * m) (swapBits m h) x
          grind
        rw [sumInt_congr (fun x _ => hconst x), sumInt_const, List.length_range]
        have hsqc := chi_sq (2 * m) (swapBits m h) h1
        dsimp only [N]; grind
      rw [sumInt_congr (fun h1' _ => h1 h1'), sumInt_const, List.length_range]
      dsimp only [N]; grind
    rw [sumInt_congr (fun h _ => hstep h), sumInt_const, List.length_range]
    dsimp only [N]; grind
  exact ⟨fun g _ => hflat m g, hU2, hU3⟩

/-! ### Part 5: All-Order `U^s(𝔽₂ⁿ)` Degree-`(s-1)` Polynomial-Phase Invariance & Monomial Bias (`OP-21`) -/

/-- Exact Hamming weight (popcount) of the low `n` bits of `m`. -/
def popcountBits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => m % 2 + popcountBits n (m / 2)

/-- Exact submask check: every 1-bit of `m` (in the low `n` bits) is also a 1-bit of `x`. -/
def submaskBits : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, m, x => (!(m % 2 == 1) || (x % 2 == 1)) && submaskBits n (m / 2) (x / 2)

/-- Exact Boolean monomial phase `(-1)^{∏_{i ∈ m} x_i}` on `𝔽₂ⁿ`. -/
def monomPhase (n m x : Nat) : Int :=
  if submaskBits n m x then -1 else 1

/-- Exact polynomial phase `(-1)^{P(x)} = ∏_{m ∈ M} monomPhase n m x` on `𝔽₂ⁿ`. -/
def polyPhase (n : Nat) (M : List Nat) (x : Nat) : Int :=
  M.foldl (fun acc m => acc * monomPhase n m x) 1

theorem polyPhase_nil (n x : Nat) : polyPhase n [] x = 1 := rfl

theorem polyPhase_aux_mul (n x : Nat) :
    ∀ (M : List Nat) (init : Int),
      M.foldl (fun acc m => acc * monomPhase n m x) init =
      init * M.foldl (fun acc m => acc * monomPhase n m x) 1 := by
  intro M; induction M with
  | nil => intro init; simp
  | cons a t ih =>
    intro init; simp only [List.foldl_cons, Int.one_mul]
    rw [ih (init * monomPhase n a x), ih (monomPhase n a x), Int.mul_assoc]

theorem polyPhase_cons (n m : Nat) (M : List Nat) (x : Nat) :
    polyPhase n (m :: M) x = monomPhase n m x * polyPhase n M x := by
  unfold polyPhase; simp only [List.foldl_cons, Int.one_mul]
  exact polyPhase_aux_mul n x M (monomPhase n m x)

theorem polyPhase_append (n : Nat) (M1 M2 : List Nat) (x : Nat) :
    polyPhase n (M1 ++ M2) x = polyPhase n M1 x * polyPhase n M2 x := by
  induction M1 with
  | nil => simp [polyPhase_nil]
  | cons a t ih => rw [List.cons_append, polyPhase_cons, polyPhase_cons, ih, Int.mul_assoc]

theorem monomPhase_sq (n m x : Nat) : monomPhase n m x * monomPhase n m x = 1 := by
  unfold monomPhase; split <;> decide

/-- Exact monomial derivative mask list:
    `monomPhase n m x * monomPhase n m (xorN n x h) = polyPhase n (derivMaskOne n h m) x`,
    with EVERY `m' ∈ derivMaskOne n h m` having STRICTLY SMALLER `popcountBits n m' < popcountBits n m`! -/
def derivMaskOne : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n + 1, h, m =>
      let prev := derivMaskOne n (h / 2) (m / 2)
      if m % 2 == 0 then
        prev.map (fun t => 2 * t)
      else if h % 2 == 0 then
        prev.map (fun t => 2 * t + 1)
      else
        (2 * (m / 2)) :: (prev.map (fun t => 2 * t) ++ prev.map (fun t => 2 * t + 1))

def derivMasks (n h : Nat) (M : List Nat) : List Nat :=
  M.flatMap (derivMaskOne n h)

theorem popcountBits_mul2 (n t : Nat) : popcountBits (n + 1) (2 * t) = popcountBits n t := by
  change (2 * t) % 2 + popcountBits n ((2 * t) / 2) = popcountBits n t
  have h1 : (2 * t) % 2 = 0 := by omega
  have h2 : (2 * t) / 2 = t := by omega
  rw [h1, h2, Nat.zero_add]

theorem popcountBits_mul2_add1 (n t : Nat) : popcountBits (n + 1) (2 * t + 1) = 1 + popcountBits n t := by
  change (2 * t + 1) % 2 + popcountBits n ((2 * t + 1) / 2) = 1 + popcountBits n t
  have h1 : (2 * t + 1) % 2 = 1 := by omega
  have h2 : (2 * t + 1) / 2 = t := by omega
  rw [h1, h2]

theorem derivMaskOne_deg_drop : ∀ (n h m m' : Nat),
    m' ∈ derivMaskOne n h m → popcountBits n m' < popcountBits n m := by
  intro n; induction n with
  | zero => intro _ _ _ hm; cases hm
  | succ n ih =>
    intro h m m' hm
    unfold derivMaskOne at hm
    by_cases hm0 : m % 2 = 0
    · simp only [hm0, beq_self_eq_true, ↓reduceIte] at hm
      rcases List.mem_map.mp hm with ⟨t, ht, rfl⟩
      rw [popcountBits_mul2]
      change popcountBits n t < m % 2 + popcountBits n (m / 2)
      rw [hm0, Nat.zero_add]; exact ih (h / 2) (m / 2) t ht
    · have hm1 : m % 2 = 1 := by omega
      have hbf : (m % 2 == 0) = false := beq_false_of_ne hm0
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hm
      by_cases hh0 : h % 2 = 0
      · simp only [hh0, beq_self_eq_true, ↓reduceIte] at hm
        rcases List.mem_map.mp hm with ⟨t, ht, rfl⟩
        rw [popcountBits_mul2_add1]
        change 1 + popcountBits n t < m % 2 + popcountBits n (m / 2)
        have := ih (h / 2) (m / 2) t ht; omega
      · have hbf2 : (h % 2 == 0) = false := beq_false_of_ne hh0
        simp only [hbf2, Bool.false_eq_true, ↓reduceIte] at hm
        rcases List.mem_cons.mp hm with rfl | hrest
        · rw [popcountBits_mul2]
          change popcountBits n (m / 2) < m % 2 + popcountBits n (m / 2); omega
        · rcases List.mem_append.mp hrest with hl | hr
          · rcases List.mem_map.mp hl with ⟨t, ht, rfl⟩
            rw [popcountBits_mul2]
            change popcountBits n t < m % 2 + popcountBits n (m / 2)
            have := ih (h / 2) (m / 2) t ht; omega
          · rcases List.mem_map.mp hr with ⟨t, ht, rfl⟩
            rw [popcountBits_mul2_add1]
            change 1 + popcountBits n t < m % 2 + popcountBits n (m / 2)
            have := ih (h / 2) (m / 2) t ht; omega

theorem monomPhase_mul2 (n t x : Nat) : monomPhase (n + 1) (2 * t) x = monomPhase n t (x / 2) := by
  change (if (!((2 * t) % 2 == 1) || (x % 2 == 1)) && submaskBits n ((2 * t) / 2) (x / 2) then (-1 : Int) else 1) =
         (if submaskBits n t (x / 2) then -1 else 1)
  have h1 : (2 * t) % 2 = 0 := by omega
  have h2 : (2 * t) / 2 = t := by omega
  simp [h1, h2]

theorem monomPhase_mul2_add1 (n t x : Nat) :
    monomPhase (n + 1) (2 * t + 1) x = if x % 2 = 1 then monomPhase n t (x / 2) else 1 := by
  change (if (!((2 * t + 1) % 2 == 1) || (x % 2 == 1)) && submaskBits n ((2 * t + 1) / 2) (x / 2) then (-1 : Int) else 1) =
         if x % 2 = 1 then (if submaskBits n t (x / 2) then -1 else 1) else 1
  have h1 : (2 * t + 1) % 2 = 1 := by omega
  have h2 : (2 * t + 1) / 2 = t := by omega
  have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hx2 with h | h <;> simp [h1, h2, h]

theorem polyPhase_map_mul2 (n : Nat) (L : List Nat) (x : Nat) :
    polyPhase (n + 1) (L.map (fun t => 2 * t)) x = polyPhase n L (x / 2) := by
  induction L with
  | nil => rfl
  | cons a t ih => rw [List.map_cons, polyPhase_cons, polyPhase_cons, monomPhase_mul2, ih]

theorem polyPhase_map_mul2_add1 (n : Nat) (L : List Nat) (x : Nat) :
    polyPhase (n + 1) (L.map (fun t => 2 * t + 1)) x = if x % 2 = 1 then polyPhase n L (x / 2) else 1 := by
  induction L with
  | nil => simp [polyPhase_nil]
  | cons a t ih =>
    rw [List.map_cons, polyPhase_cons, polyPhase_cons, monomPhase_mul2_add1, ih]
    by_cases hx : x % 2 = 1 <;> simp [hx]

theorem derivMaskOne_exact : ∀ (n h m x : Nat),
    monomPhase n m x * monomPhase n m (xorN n x h) = polyPhase n (derivMaskOne n h m) x := by
  intro n; induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro h m x
    have hx_div : (xorN (n + 1) x h) / 2 = xorN n (x / 2) (h / 2) := by
      change ((if x % 2 == h % 2 then 0 else 1) + 2 * xorN n (x / 2) (h / 2)) / 2 = xorN n (x / 2) (h / 2)
      split <;> omega
    have hx_mod : (xorN (n + 1) x h) % 2 = if x % 2 = h % 2 then 0 else 1 := by
      change ((if x % 2 == h % 2 then 0 else 1) + 2 * xorN n (x / 2) (h / 2)) % 2 = if x % 2 = h % 2 then 0 else 1
      by_cases he : x % 2 = h % 2
      · simp [he]
      · simp [beq_false_of_ne he, he]
    have hih := ih (h / 2) (m / 2) (x / 2)
    unfold derivMaskOne
    by_cases hm0 : m % 2 = 0
    · simp only [hm0, beq_self_eq_true, ↓reduceIte, polyPhase_map_mul2]
      have hm_eq : m = 2 * (m / 2) := by omega
      have hL : monomPhase (n + 1) m x = monomPhase n (m / 2) (x / 2) := by
        conv => lhs; rw [hm_eq]
        exact monomPhase_mul2 n (m / 2) x
      have hR : monomPhase (n + 1) m (xorN (n + 1) x h) = monomPhase n (m / 2) (xorN n (x / 2) (h / 2)) := by
        conv => lhs; rw [hm_eq]
        rw [monomPhase_mul2, hx_div]
      rw [hL, hR, hih]
    · have hm1 : m % 2 = 1 := by omega
      have hbf : (m % 2 == 0) = false := beq_false_of_ne hm0
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hL : monomPhase (n + 1) m x = if x % 2 = 1 then monomPhase n (m / 2) (x / 2) else 1 := by
        have : m = 2 * (m / 2) + 1 := by omega
        conv => lhs; rw [this]
        exact monomPhase_mul2_add1 n (m / 2) x
      have hR : monomPhase (n + 1) m (xorN (n + 1) x h) =
                if (xorN (n + 1) x h) % 2 = 1 then monomPhase n (m / 2) (xorN n (x / 2) (h / 2)) else 1 := by
        have : m = 2 * (m / 2) + 1 := by omega
        conv => lhs; rw [this]
        rw [monomPhase_mul2_add1, hx_div]
      rw [hL, hR, hx_mod]
      by_cases hh0 : h % 2 = 0
      · simp only [hh0, beq_self_eq_true, ↓reduceIte, polyPhase_map_mul2_add1]
        have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
        rcases hx2 with hx2 | hx2 <;> simp [hx2, hih]
      · have hh1 : h % 2 = 1 := by omega
        have hbf2 : (h % 2 == 0) = false := beq_false_of_ne hh0
        simp only [hbf2, Bool.false_eq_true, ↓reduceIte, polyPhase_cons, polyPhase_append,
          monomPhase_mul2, polyPhase_map_mul2, polyPhase_map_mul2_add1]
        have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
        rcases hx2 with hx2 | hx2
        · simp only [hx2, hh1, show (0 : Nat) ≠ 1 by decide, ↓reduceIte, Int.one_mul, Int.mul_one]
          rw [← hih, ← Int.mul_assoc, monomPhase_sq, Int.one_mul]
        · simp only [hx2, hh1, ↓reduceIte, show (0 : Nat) ≠ 1 by decide, Int.mul_one]
          have hsq : polyPhase n (derivMaskOne n (h / 2) (m / 2)) (x / 2) *
                     polyPhase n (derivMaskOne n (h / 2) (m / 2)) (x / 2) = 1 := by
            rw [← hih]; have s1 := monomPhase_sq n (m / 2) (x / 2)
            have s2 := monomPhase_sq n (m / 2) (xorN n (x / 2) (h / 2)); grind
          rw [hsq, Int.mul_one]

theorem mulDeriv_polyPhase (n h : Nat) (M : List Nat) (x : Nat) :
    mulDeriv n h (polyPhase n M) x = polyPhase n (derivMasks n h M) x := by
  unfold mulDeriv derivMasks
  induction M with
  | nil => rfl
  | cons m t ih =>
    rw [List.flatMap_cons, polyPhase_cons, polyPhase_cons, polyPhase_append, ← ih, ← derivMaskOne_exact]
    grind

theorem derivMasks_deg_drop (n h s : Nat) (M : List Nat)
    (hdeg : ∀ m ∈ M, popcountBits n m < s + 1) :
    ∀ m' ∈ derivMasks n h M, popcountBits n m' < s := by
  intro m' hm'
  rcases List.mem_flatMap.mp hm' with ⟨m, hm, hm'd⟩
  have h1 := derivMaskOne_deg_drop n h m m' hm'd
  have h2 := hdeg m hm
  omega

/-- **UNCONDITIONAL ALL-ORDER `U^s(𝔽₂ⁿ)` DEGREE-`(s-1)` POLYNOMIAL-PHASE INVARIANCE (`OP-21`):**
    For EVERY order `s ≥ 1`, EVERY dimension `n`, EVERY list of monomials `M` of degree `< s`
    (`∀ m ∈ M, popcountBits n m < s`), and EVERY function `f : 𝔽₂ⁿ → ℤ`:
      **`gowersSum n s (fun x => polyPhase n M x * f x) = gowersSum n s f`**! -/
theorem gowers_poly_phase_invariant_all_s_f2 :
    ∀ (s : Nat), 1 ≤ s → ∀ (n : Nat) (M : List Nat) (f : Nat → Int),
      (∀ m ∈ M, popcountBits n m < s) →
      gowersSum n s (fun x => polyPhase n M x * f x) = gowersSum n s f := by
  intro s
  induction s with
  | zero => intro hs; omega
  | succ s ih =>
    intro _ n M f hdeg
    change sumInt (List.range (2 ^ n)) (fun h => gowersSum n s (mulDeriv n h (fun x => polyPhase n M x * f x))) =
           sumInt (List.range (2 ^ n)) (fun h => gowersSum n s (mulDeriv n h f))
    refine sumInt_congr fun h _ => ?_
    have hmul : mulDeriv n h (fun y => polyPhase n M y * f y) =
                (fun x => polyPhase n (derivMasks n h M) x * mulDeriv n h f x) := by
      funext x; rw [← mulDeriv_polyPhase]; unfold mulDeriv; grind
    rw [hmul]
    cases s with
    | zero =>
      -- Degree `< 1` means every `m ∈ M` has `popcountBits n m = 0`, so `derivMasks n h M = []`!
      have hempty : derivMasks n h M = [] := by
        cases hd : derivMasks n h M with
        | nil => rfl
        | cons m' _ =>
          have hlt := derivMasks_deg_drop n h 0 M hdeg m' (by rw [hd]; exact List.mem_cons_self ..)
          omega
      rw [hempty]
      have h1 : (fun x => polyPhase n [] x * mulDeriv n h f x) = mulDeriv n h f := by
        funext x; rw [polyPhase_nil, Int.one_mul]
      rw [h1]
    | succ s' =>
      exact ih (by omega) n (derivMasks n h M) (mulDeriv n h f)
        (derivMasks_deg_drop n h (s' + 1) M hdeg)

/-- **COROLLARY (`OP-21`):** Every degree-`< s` polynomial phase on `𝔽₂ⁿ` achieves maximal `U^s` sum `(2^n)^(s+1)`! -/
theorem gowers_poly_phase_maximal_all_s (s : Nat) (hs : 1 ≤ s) (n : Nat) (M : List Nat)
    (hdeg : ∀ m ∈ M, popcountBits n m < s) :
    gowersSum n s (polyPhase n M) = pow2NS n (s + 1) := by
  have hinv := gowers_poly_phase_invariant_all_s_f2 s hs n M (fun _ => 1) hdeg
  have h1 : (fun x => polyPhase n M x * 1) = polyPhase n M := by funext x; exact Int.mul_one _
  rw [h1] at hinv; rw [hinv]
  clear hinv h1 hdeg M hs
  induction s with
  | zero =>
    unfold gowersSum pow2NS
    rw [sumInt_const, List.length_range, Int.mul_one, Nat.pow_one]
  | succ s ih =>
    change sumInt (List.range (2 ^ n)) (fun h => gowersSum n s (mulDeriv n h (fun _ => 1))) = pow2NS n (s + 2)
    have hmd : ∀ h, mulDeriv n h (fun _ => (1 : Int)) = fun _ => 1 := fun h => by funext _; rfl
    rw [sumInt_congr (fun h _ => by rw [hmd h, ih]), sumInt_const, List.length_range]
    unfold pow2NS
    rw [← Int.natCast_mul, Nat.mul_comm, ← Nat.pow_succ]

/-- **EXACT BOOLEAN MONOMIAL BIAS FORMULA (`OP-21`):**
    For EVERY `n` and EVERY mask `m`, `∑_{x < 2^n} monomPhase n m x = 2^n - 2 * 2^(n - popcountBits n m)`! -/
theorem monomPhase_bias_exact : ∀ (n m : Nat),
    sumInt (List.range (2 ^ n)) (fun x => monomPhase n m x) =
    ((2 ^ n : Nat) : Int) - 2 * ((2 ^ (n - popcountBits n m) : Nat) : Int) := by
  intro n; induction n with
  | zero => intro m; rfl
  | succ n ih =>
    intro m
    have hpop_le : popcountBits n (m / 2) ≤ n := by
      clear ih
      induction n generalizing m with
      | zero => exact Nat.le_refl 0
      | succ k ihk =>
        change (m / 2) % 2 + popcountBits k ((m / 2) / 2) ≤ k + 1
        have := ihk (m / 2)
        have hmod : (m / 2) % 2 ≤ 1 := by omega
        omega
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp, sumInt_range_double]
    by_cases hm0 : m % 2 = 0
    · have hm_eq : m = 2 * (m / 2) := by omega
      have hterm : ∀ k, monomPhase (n + 1) m (2 * k) + monomPhase (n + 1) m (2 * k + 1) =
          2 * monomPhase n (m / 2) k := by
        intro k
        have h1 : monomPhase (n + 1) m (2 * k) = monomPhase n (m / 2) k := by
          conv => lhs; rw [hm_eq]
          rw [monomPhase_mul2, show (2 * k) / 2 = k by omega]
        have h2 : monomPhase (n + 1) m (2 * k + 1) = monomPhase n (m / 2) k := by
          conv => lhs; rw [hm_eq]
          rw [monomPhase_mul2, show (2 * k + 1) / 2 = k by omega]
        rw [h1, h2]; omega
      rw [sumInt_congr (fun k _ => hterm k), sumInt_mul_left, ih (m / 2)]
      change 2 * (((2 ^ n : Nat) : Int) - 2 * ((2 ^ (n - popcountBits n (m / 2)) : Nat) : Int)) =
             ((2 * 2 ^ n : Nat) : Int) - 2 * ((2 ^ (n + 1 - (m % 2 + popcountBits n (m / 2))) : Nat) : Int)
      have hsub : n + 1 - (m % 2 + popcountBits n (m / 2)) = (n - popcountBits n (m / 2)) + 1 := by omega
      rw [hsub, Nat.pow_succ, Int.natCast_mul, Int.natCast_mul]
      omega
    · have hm1 : m % 2 = 1 := by omega
      have hm_eq : m = 2 * (m / 2) + 1 := by omega
      have hterm : ∀ k, monomPhase (n + 1) m (2 * k) + monomPhase (n + 1) m (2 * k + 1) =
          1 + monomPhase n (m / 2) k := by
        intro k
        have h1 : monomPhase (n + 1) m (2 * k) = 1 := by
          conv => lhs; rw [hm_eq]
          rw [monomPhase_mul2_add1]; simp [show (2 * k) % 2 = 0 by omega]
        have h2 : monomPhase (n + 1) m (2 * k + 1) = monomPhase n (m / 2) k := by
          conv => lhs; rw [hm_eq]
          rw [monomPhase_mul2_add1]; simp [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
        rw [h1, h2]
      rw [sumInt_congr (fun k _ => hterm k), sumInt_add, sumInt_const, List.length_range, Int.mul_one, ih (m / 2)]
      change ((2 ^ n : Nat) : Int) + (((2 ^ n : Nat) : Int) - 2 * ((2 ^ (n - popcountBits n (m / 2)) : Nat) : Int)) =
             ((2 * 2 ^ n : Nat) : Int) - 2 * ((2 ^ (n + 1 - (m % 2 + popcountBits n (m / 2))) : Nat) : Int)
      have hsub : n + 1 - (m % 2 + popcountBits n (m / 2)) = n - popcountBits n (m / 2) := by omega
      rw [hsub, Int.natCast_mul]
      omega

end CampaignV65.CornersU3
