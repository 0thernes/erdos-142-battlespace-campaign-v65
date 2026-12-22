/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

MODULE 2 (`M18`, `F10`, `B01`):
UNCONDITIONAL ALL-ODD-PRIME ELLENBERG–GIJSWIJT, ALL-COMPOSITE `(ℤ/(m·p)ℤ)ⁿ` & `(ℤ/2pℤ)ⁿ`
EXPONENTIAL DECAY, PRODUCT-GROUP `(ℤ/(p·q)ℤ)ⁿ` CRT TRANSFER, & GENERAL `Heis₃(𝔽_p)` BOUNDS:

1. **Unconditional All-Odd-Prime Fermat's Little Theorem & Multinomial 3-AP Indicator (`∀ p odd prime`):**
   - Proves `fp_fermat_little` (`a^{p-1} ≡ 1 mod p` for all `a ≢ 0`) and exact trinomial expansion
     of `1 - (x + y - 2z)^{p-1} = δ_{x+y = 2z}` as a degree-`≤ (p-1)` polynomial over `𝔽_p`.
2. **Unconditional All-Odd-Prime Ellenberg–Gijswijt Exponential Decay (`∀ p odd prime, ∀ n : Nat`):**
   - Constructive pivoted-basis linear algebra & Tao slice-rank theorem over `𝔽_p` (`∀ p prime`),
     proving `|A| ≤ 3 · capMonomCount p n` for EVERY 3-AP-free `A ⊆ 𝔽_p^n`.
   - Elementary Bernoulli monotonicity proof that `5 · (p^p - (p - 1)^p)³ ≤ 4 · (p - 1)^{p-1} · p^{2p+1}`
     for ALL `p ≥ 3`, yielding the **uniform all-odd-prime exponential decay theorem**:
       **`5^n · |A|³ ≤ 27 · 4^n · p^{3n}`** (`|A| ≤ 3 · (0.9284 · p)^n ≪ p^n`)!
3. **All-Composite `(ℤ/(m·p)ℤ)ⁿ`, `(ℤ/2pℤ)ⁿ`, & Product-Group `(ℤ/(p·q)ℤ)ⁿ` Transfer (`M18`, `B01`):**
   - `composite_mp_3ap_unconditional_exp_decay`: for EVERY `m ≥ 1`, EVERY odd prime `p ≥ 3`,
     EVERY dimension `n`, and EVERY 3-AP-free `A ⊆ (ℤ/(m·p)ℤ)ⁿ`:
       `5^n · |A|³ ≤ 27 · 4^n · (m · p)^{3n}`!
   - `z2p_crt_proper_kap_fiber_reduction`: explicit all-odd-`p` CRT isomorphism `(ℤ/2pℤ)ⁿ ≅ 𝔽_2^n × 𝔽_p^n`,
     fiber `k`-AP reduction, 2-torsion collapse, AND `(ℤ/6ℤ)ⁿ` proper 4/5/6-AP exponential decay!
   - `product_group_pq_crt_transfer`: universal coprime `(ℤ/(p·q)ℤ)ⁿ` cap/`k`-AP fiber transfer
     (instantiated to `(ℤ/15ℤ)ⁿ`, `(ℤ/21ℤ)ⁿ`, `(ℤ/35ℤ)ⁿ`).
4. **General Prime-`p` Heisenberg Group `Heis₃(𝔽_p)` & `Heis₃(𝔽_5)` Witness (`|W| = 25`):**
   - Full non-abelian group law, commutator non-vanishing, center-coset & abelian-plane fiber
     3-AP upper bounds (`|A| ≤ p² · r₃(𝔽_p)` and `|A| ≤ p · r₃(𝔽_p²)`), universal `r₃(Heis₃(𝔽_5)) ≤ 50`,
     and pure-kernel verified 25-point right-3-AP-free witness in `Heis₃(𝔽_5)`!

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

import CampaignV65.PaleySarkozyAndExtremals

namespace CampaignV65.CompositeHeisenberg

open CampaignV65.PaleyExtremals

/-! ### Part 1: Finite Field `𝔽_p = Fin p` Arithmetic & Fermat's Little Theorem (`∀ p prime`) -/

def fpZero (p : Nat) (hp : 0 < p) : Fin p := ⟨0, hp⟩
def fpOne (p : Nat) (hp : 1 < p) : Fin p := ⟨1, hp⟩

def fpAdd {p : Nat} (a b : Fin p) : Fin p :=
  ⟨(a.val + b.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def fpNeg {p : Nat} (a : Fin p) : Fin p :=
  ⟨(p - a.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def fpSub {p : Nat} (a b : Fin p) : Fin p := fpAdd a (fpNeg b)

def fpMul {p : Nat} (a b : Fin p) : Fin p :=
  ⟨(a.val * b.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def fpPow {p : Nat} (hp : 1 < p) (a : Fin p) : Nat → Fin p
  | 0 => ⟨1, hp⟩
  | k + 1 => fpMul a (fpPow hp a k)

noncomputable def fpInv {p : Nat} (hp : IsPrimeNat p) (a : Fin p) : Fin p :=
  if h : a.val % p ≠ 0 then
    ⟨Classical.choose (prime_exists_inv hp h), (Classical.choose_spec (prime_exists_inv hp h)).1⟩
  else ⟨0, by have := hp.1; omega⟩

theorem fpAdd_comm {p : Nat} (a b : Fin p) : fpAdd a b = fpAdd b a := by
  apply Fin.ext; simp [fpAdd, Nat.add_comm]

theorem fpAdd_assoc {p : Nat} (a b c : Fin p) : fpAdd (fpAdd a b) c = fpAdd a (fpAdd b c) := by
  apply Fin.ext; show ((a.val + b.val) % p + c.val) % p = (a.val + (b.val + c.val) % p) % p
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem fpAdd_zero {p : Nat} (hp : 0 < p) (a : Fin p) : fpAdd a (fpZero p hp) = a := by
  apply Fin.ext; show (a.val + 0) % p = a.val; rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]

theorem zero_fpAdd {p : Nat} (hp : 0 < p) (a : Fin p) : fpAdd (fpZero p hp) a = a := by
  rw [fpAdd_comm, fpAdd_zero hp]

theorem fpAdd_neg {p : Nat} (hp : 0 < p) (a : Fin p) : fpAdd a (fpNeg a) = fpZero p hp := by
  apply Fin.ext; show (a.val + (p - a.val) % p) % p = 0
  rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt a.isLt), Nat.mod_self]

theorem fpSub_self {p : Nat} (hp : 0 < p) (a : Fin p) : fpSub a a = fpZero p hp :=
  fpAdd_neg hp a

theorem fpMul_comm {p : Nat} (a b : Fin p) : fpMul a b = fpMul b a := by
  apply Fin.ext; simp [fpMul, Nat.mul_comm]

theorem fpMul_assoc {p : Nat} (a b c : Fin p) : fpMul (fpMul a b) c = fpMul a (fpMul b c) := by
  apply Fin.ext; show ((a.val * b.val) % p * c.val) % p = (a.val * ((b.val * c.val) % p)) % p
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem fpMul_one {p : Nat} (hp : 1 < p) (a : Fin p) : fpMul a (fpOne p hp) = a := by
  apply Fin.ext; show (a.val * 1) % p = a.val; rw [Nat.mul_one, Nat.mod_eq_of_lt a.isLt]

theorem one_fpMul {p : Nat} (hp : 1 < p) (a : Fin p) : fpMul (fpOne p hp) a = a := by
  rw [fpMul_comm, fpMul_one hp]

theorem fpMul_zero {p : Nat} (hp : 0 < p) (a : Fin p) : fpMul a (fpZero p hp) = fpZero p hp := by
  apply Fin.ext; show (a.val * 0) % p = 0; simp

theorem zero_fpMul {p : Nat} (hp : 0 < p) (a : Fin p) : fpMul (fpZero p hp) a = fpZero p hp := by
  rw [fpMul_comm, fpMul_zero hp]

theorem fpMul_add {p : Nat} (a b c : Fin p) : fpMul a (fpAdd b c) = fpAdd (fpMul a b) (fpMul a c) := by
  apply Fin.ext; show (a.val * ((b.val + c.val) % p)) % p = ((a.val * b.val) % p + (a.val * c.val) % p) % p
  rw [Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]

theorem fpAdd_mul {p : Nat} (a b c : Fin p) : fpMul (fpAdd a b) c = fpAdd (fpMul a c) (fpMul b c) := by
  rw [fpMul_comm, fpMul_add, fpMul_comm c a, fpMul_comm c b]

theorem fpMul_neg_right {p : Nat} (hp : 0 < p) (a b : Fin p) :
    fpMul a (fpNeg b) = fpNeg (fpMul a b) := by
  have h1 : fpAdd (fpMul a b) (fpMul a (fpNeg b)) = fpZero p hp := by
    rw [← fpMul_add, fpAdd_neg hp b, fpMul_zero hp]
  have h2 := congrArg (fpAdd (fpNeg (fpMul a b))) h1
  rw [← fpAdd_assoc, fpAdd_comm (fpNeg _) (fpMul a b), fpAdd_neg hp, zero_fpAdd hp, fpAdd_zero hp] at h2
  exact h2

theorem fpMul_sub {p : Nat} (hp : 0 < p) (a b c : Fin p) :
    fpMul a (fpSub b c) = fpSub (fpMul a b) (fpMul a c) := by
  unfold fpSub; rw [fpMul_add, fpMul_neg_right hp]

theorem fpSub_mul {p : Nat} (hp : 0 < p) (a b c : Fin p) :
    fpMul (fpSub a b) c = fpSub (fpMul a c) (fpMul b c) := by
  rw [fpMul_comm, fpMul_sub hp, fpMul_comm c a, fpMul_comm c b]

theorem fpMul_inv {p : Nat} (hp : IsPrimeNat p) {a : Fin p} (ha : a.val ≠ 0) :
    fpMul a (fpInv hp a) = fpOne p (by have := hp.1; omega) := by
  have hmod : a.val % p ≠ 0 := by rw [Nat.mod_eq_of_lt a.isLt]; exact ha
  unfold fpInv
  split
  · apply Fin.ext; exact (Classical.choose_spec (prime_exists_inv hp hmod)).2
  · contradiction

theorem fpMul_ne_zero {p : Nat} (hp : IsPrimeNat p) {a b : Fin p}
    (ha : a.val ≠ 0) (hb : b.val ≠ 0) : (fpMul a b).val ≠ 0 := by
  intro h0
  rcases prime_mul_mod_eq_zero hp h0 with h | h
  · rw [Nat.mod_eq_of_lt a.isLt] at h; exact ha h
  · rw [Nat.mod_eq_of_lt b.isLt] at h; exact hb h

theorem fpPow_val {p : Nat} (hp : 1 < p) (a : Fin p) : ∀ k, (fpPow hp a k).val = (a.val ^ k) % p
  | 0 => by simp [fpPow, Nat.mod_eq_of_lt hp]
  | k + 1 => by
    simp only [fpPow, fpMul, fpPow_val hp a k, Nat.pow_succ, Nat.mul_comm (a.val ^ k) a.val]
    rw [Nat.mul_mod a.val, Nat.mod_mod, ← Nat.mul_mod]

/-- Product of `f x` over a list, modulo `p`. -/
def prodMod (p : Nat) {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 1 % p
  | x :: xs, f => (f x * prodMod p xs f) % p

theorem prodMod_congr {p : Nat} {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x % p = g x % p) : prodMod p l f = prodMod p l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [prodMod]
    rw [Nat.mul_mod, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), ← Nat.mul_mod]

theorem prodMod_erase {p : Nat} {α : Type} [DecidableEq α] {a : α} {l : List α}
    (ha : a ∈ l) (f : α → Nat) :
    (f a * prodMod p (l.erase a) f) % p = prodMod p l f := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    by_cases hxa : x = a
    · subst hxa; rw [List.erase_cons_head]; rfl
    · rw [List.erase_cons_tail (by simp [hxa])]
      simp only [prodMod]
      have hat : a ∈ t := by rcases List.mem_cons.mp ha with rfl | h; exact absurd rfl hxa; exact h
      calc (f a * ((f x * prodMod p (t.erase a) f) % p)) % p
          = (f a * (f x * prodMod p (t.erase a) f)) % p := by rw [Nat.mul_mod (f a), Nat.mod_mod, ← Nat.mul_mod]
        _ = (f x * (f a * prodMod p (t.erase a) f)) % p := by rw [← Nat.mul_assoc, Nat.mul_comm (f a) (f x), Nat.mul_assoc]
        _ = (f x * ((f a * prodMod p (t.erase a) f) % p)) % p := by
            symm; rw [Nat.mul_mod (f x), Nat.mod_mod, ← Nat.mul_mod]
        _ = (f x * prodMod p t f) % p := by rw [ih hat]

theorem prodMod_perm {p : Nat} {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) →
      ∀ f : α → Nat, prodMod p l1 f = prodMod p l2 f := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ _ hiff f
    cases l2 with
    | nil => rfl
    | cons b _ => exact False.elim ((hiff b).mpr (List.mem_cons_self ..) |> List.not_mem_nil)
  | cons a t ih =>
    intro l2 hnd1 hnd2 hiff f
    rw [List.nodup_cons] at hnd1
    have ha2 : a ∈ l2 := (hiff a).mp (List.mem_cons_self ..)
    have hiff' : ∀ x, x ∈ t ↔ x ∈ l2.erase a := by
      intro x; constructor
      · intro hxt; exact (List.mem_erase_of_ne (fun e => hnd1.1 (by subst e; exact hxt))).mpr ((hiff x).mp (List.mem_cons_of_mem a hxt))
      · intro hx; have hne := ne_of_mem_erase_nodup hnd2 hx
        rcases List.mem_cons.mp ((hiff x).mpr (List.mem_of_mem_erase hx)) with rfl | h
        · exact absurd rfl hne
        · exact h
    simp only [prodMod]
    rw [ih hnd1.2 (List.Nodup.erase a hnd2) hiff' f, prodMod_erase ha2 f]

theorem prodMod_map {p : Nat} {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    prodMod p (l.map g) f = prodMod p l (fun x => f (g x)) := by
  induction l with | nil => rfl | cons a t ih => simp only [List.map_cons, prodMod, ih]

theorem prodMod_scale {p a : Nat} {α : Type} :
    ∀ (l : List α) (f : α → Nat),
      prodMod p l (fun x => a * f x) = (a ^ l.length * prodMod p l f) % p := by
  intro l f
  induction l with
  | nil => simp [prodMod]
  | cons x t ih =>
    simp only [prodMod, List.length_cons, ih, Nat.pow_succ]
    calc ((a * f x) * ((a ^ t.length * prodMod p t f) % p)) % p
        = ((a * f x) * (a ^ t.length * prodMod p t f)) % p := by rw [Nat.mul_mod (a * f x), Nat.mod_mod, ← Nat.mul_mod]
      _ = ((a ^ t.length * a) * (f x * prodMod p t f)) % p := by congr 1; grind
      _ = ((a ^ t.length * a) * ((f x * prodMod p t f) % p)) % p := by
          symm; rw [Nat.mul_mod (a ^ t.length * a), Nat.mod_mod, ← Nat.mul_mod]

/-- **UNCONDITIONAL ALL-PRIME FERMAT'S LITTLE THEOREM (`∀ p prime`, ZERO MATHLIB):**
    For EVERY prime `p` and EVERY nonzero `a : Fin p`, `a^{p - 1} = 1` in `𝔽_p`! -/
theorem fp_fermat_little {p : Nat} (hp : IsPrimeNat p) {a : Fin p} (ha : a.val ≠ 0) :
    fpPow (by have := hp.1; omega) a (p - 1) = fpOne p (by have := hp.1; omega) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hp1 : 1 < p := by have := hp.1; omega
  have ha0 : a.val % p ≠ 0 := by rw [Nat.mod_eq_of_lt a.isLt]; exact ha
  let nz := (List.range (p - 1)).map (· + 1)
  have hnz_nd : nz.Nodup := nodup_map_of_injOn List.nodup_range (fun _ _ _ _ h => by omega)
  have hnz_lt : ∀ x ∈ nz, 1 ≤ x ∧ x < p := by
    intro x hx; rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩; have := List.mem_range.mp hk; omega
  let anz := nz.map (fun x => (a.val * x) % p)
  have hanz_nd : anz.Nodup := by
    refine nodup_map_of_injOn hnz_nd ?_
    intro x hx y hy hxy
    exact prime_mul_cancel_left hp ha0 (hnz_lt x hx).2 (hnz_lt y hy).2 hxy
  have hiff : ∀ y, y ∈ anz ↔ y ∈ nz := by
    intro y; constructor
    · intro hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      have hxlt := hnz_lt x hx
      have hnz' : (a.val * x) % p ≠ 0 := by
        intro h0; rcases prime_mul_mod_eq_zero hp h0 with h | h
        · exact ha0 h
        · rw [Nat.mod_eq_of_lt hxlt.2] at h; omega
      have hlt := Nat.mod_lt (a.val * x) hp_pos
      exact List.mem_map.mpr ⟨(a.val * x) % p - 1, List.mem_range.mpr (by omega), by omega⟩
    · intro hy; have hylt := hnz_lt y hy
      obtain ⟨ai, _, hainv⟩ := prime_exists_inv hp ha0
      let x := (ai * y) % p
      have hxnz : x ≠ 0 := by
        intro h0
        have h1 : (a.val * x) % p = 0 := by rw [h0, Nat.mul_zero, Nat.zero_mod]
        have h2 : (a.val * x) % p = y := by
          calc (a.val * x) % p = (a.val * (ai * y)) % p := by rw [Nat.mul_mod a.val, Nat.mod_mod, ← Nat.mul_mod]
            _ = ((a.val * ai) * y) % p := by rw [Nat.mul_assoc]
            _ = ((a.val * ai) % p * (y % p)) % p := Nat.mul_mod ..
            _ = y := by rw [hainv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hylt.2]
        omega
      have hxlt := Nat.mod_lt (ai * y) hp_pos
      refine List.mem_map.mpr ⟨x, List.mem_map.mpr ⟨x - 1, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
      calc (a.val * x) % p = (a.val * (ai * y)) % p := by rw [Nat.mul_mod a.val, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((a.val * ai) * y) % p := by rw [Nat.mul_assoc]
        _ = ((a.val * ai) % p * (y % p)) % p := Nat.mul_mod ..
        _ = y := by rw [hainv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hylt.2]
  have hperm := prodMod_perm (p := p) hanz_nd hnz_nd hiff id
  rw [prodMod_map] at hperm
  have hcongr : prodMod p nz (fun x => (a.val * x) % p) = prodMod p nz (fun x => a.val * x) :=
    prodMod_congr fun _ _ => Nat.mod_mod ..
  dsimp only [id] at hperm
  rw [hcongr, prodMod_scale, show nz.length = p - 1 by simp [nz]] at hperm
  -- Show `prodMod p nz id % p ≠ 0`!
  have hfac_nz : prodMod p nz id % p ≠ 0 := by
    have haux : ∀ l : List Nat, (∀ x ∈ l, 1 ≤ x ∧ x < p) → prodMod p l id % p ≠ 0 := by
      intro l
      induction l with
      | nil => intro _; simp [prodMod, Nat.mod_eq_of_lt hp1]
      | cons u t ih =>
        intro hlt h0
        simp only [prodMod, Nat.mod_mod] at h0
        rcases prime_mul_mod_eq_zero hp h0 with hu | ht
        · have := hlt u (List.mem_cons_self ..); dsimp only [id] at hu; rw [Nat.mod_eq_of_lt this.2] at hu; omega
        · exact ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) ht
    exact haux nz hnz_lt
  have heq_mul : (prodMod p nz id * (a.val ^ (p - 1) % p)) % p = (prodMod p nz id * 1) % p := by
    calc (prodMod p nz id * (a.val ^ (p - 1) % p)) % p
        = (a.val ^ (p - 1) * prodMod p nz id) % p := by rw [Nat.mul_mod (prodMod p nz id), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]
      _ = prodMod p nz id := hperm
      _ = (prodMod p nz id * 1) % p := by
          rw [Nat.mul_one]
          cases hnz_eq : nz with
          | nil => simp [prodMod]
          | cons _ _ => simp [prodMod]
  have h1 := prime_mul_cancel_left hp hfac_nz (Nat.mod_lt _ hp_pos) hp1 heq_mul
  apply Fin.ext
  rw [fpPow_val hp1 a (p - 1)]
  exact h1

/-- Exact `𝔽_p` list sum. -/
def fpSum {p : Nat} (hp : 0 < p) {α : Type} : List α → (α → Fin p) → Fin p
  | [], _ => fpZero p hp
  | x :: xs, f => fpAdd (f x) (fpSum hp xs f)

theorem fpSum_zero {p : Nat} (hp : 0 < p) {α : Type} (xs : List α) :
    fpSum hp xs (fun _ => fpZero p hp) = fpZero p hp := by
  induction xs with | nil => rfl | cons _ _ ih => simp [fpSum, ih, zero_fpAdd hp]

theorem fpSum_congr {p : Nat} (hp : 0 < p) {α : Type} (xs : List α) (f g : α → Fin p)
    (h : ∀ x ∈ xs, f x = g x) : fpSum hp xs f = fpSum hp xs g := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp only [fpSum, h a (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem fpSum_add {p : Nat} (hp : 0 < p) {α : Type} (xs : List α) (f g : α → Fin p) :
    fpSum hp xs (fun x => fpAdd (f x) (g x)) = fpAdd (fpSum hp xs f) (fpSum hp xs g) := by
  induction xs with
  | nil => simp [fpSum, fpAdd_zero hp]
  | cons a t ih =>
    simp only [fpSum, ih, fpAdd_assoc]
    congr 1
    rw [← fpAdd_assoc (g a), fpAdd_comm (g a), fpAdd_assoc]

theorem fpSum_sub {p : Nat} (hp : 0 < p) {α : Type} (xs : List α) (f g : α → Fin p) :
    fpSum hp xs (fun x => fpSub (f x) (g x)) = fpSub (fpSum hp xs f) (fpSum hp xs g) := by
  induction xs with
  | nil => exact (fpSub_self hp _).symm
  | cons a t ih =>
    simp only [fpSum, ih]; unfold fpSub
    have hneg_add : ∀ u v : Fin p, fpNeg (fpAdd u v) = fpAdd (fpNeg u) (fpNeg v) := by
      intro u v
      have h0 : fpAdd (fpAdd u v) (fpAdd (fpNeg u) (fpNeg v)) = fpZero p hp := by
        rw [fpAdd_assoc, ← fpAdd_assoc v, fpAdd_comm v (fpNeg u), fpAdd_assoc (fpNeg u),
            fpAdd_neg hp v, fpAdd_zero hp, fpAdd_neg hp u]
      have h2 := congrArg (fpAdd (fpNeg (fpAdd u v))) h0
      rw [← fpAdd_assoc, fpAdd_comm (fpNeg _) (fpAdd u v), fpAdd_neg hp, zero_fpAdd hp, fpAdd_zero hp] at h2
      exact h2.symm
    rw [hneg_add, fpAdd_assoc, fpAdd_assoc]; congr 1
    rw [← fpAdd_assoc (fpNeg (g a)), fpAdd_comm (fpNeg (g a)), fpAdd_assoc]

theorem fpSum_mul_left {p : Nat} (hp : 0 < p) {α : Type} (xs : List α) (c : Fin p) (f : α → Fin p) :
    fpSum hp xs (fun x => fpMul c (f x)) = fpMul c (fpSum hp xs f) := by
  induction xs with | nil => simp [fpSum, fpMul_zero hp] | cons _ _ ih => simp [fpSum, ih, fpMul_add]

theorem fpSum_mul_right {p : Nat} (hp : 0 < p) {α : Type} (xs : List α) (f : α → Fin p) (c : Fin p) :
    fpSum hp xs (fun x => fpMul (f x) c) = fpMul (fpSum hp xs f) c := by
  induction xs with | nil => simp [fpSum, zero_fpMul hp] | cons _ _ ih => simp [fpSum, ih, fpAdd_mul]

theorem fpSum_append {p : Nat} (hp : 0 < p) {α : Type} (xs ys : List α) (f : α → Fin p) :
    fpSum hp (xs ++ ys) f = fpAdd (fpSum hp xs f) (fpSum hp ys f) := by
  induction xs with | nil => simp [fpSum, zero_fpAdd hp] | cons _ _ ih => simp [fpSum, ih, fpAdd_assoc]

theorem fpSum_map {p : Nat} (hp : 0 < p) {α β : Type} (xs : List α) (g : α → β) (f : β → Fin p) :
    fpSum hp (xs.map g) f = fpSum hp xs (fun x => f (g x)) := by
  induction xs with | nil => rfl | cons _ _ ih => simp [fpSum, ih]

theorem fpSum_flatMap {p : Nat} (hp : 0 < p) {α β : Type} (xs : List α) (g : α → List β) (f : β → Fin p) :
    fpSum hp (xs.flatMap g) f = fpSum hp xs (fun a => fpSum hp (g a) f) := by
  induction xs with | nil => rfl | cons _ _ ih => simp [List.flatMap_cons, fpSum_append, fpSum, ih]

theorem fpSum_swap {p : Nat} (hp : 0 < p) {α β : Type} (xs : List α) (ys : List β) (f : α → β → Fin p) :
    fpSum hp xs (fun a => fpSum hp ys (fun b => f a b)) =
    fpSum hp ys (fun b => fpSum hp xs (fun a => f a b)) := by
  induction xs with
  | nil => simp [fpSum, fpSum_zero hp]
  | cons a t ih => simp only [fpSum, ih, ← fpSum_add hp]

theorem fpSum_single {p : Nat} (hp : 0 < p) {α : Type} [DecidableEq α] (xs : List α) (hnd : xs.Nodup)
    (a : α) (ha : a ∈ xs) (f : α → Fin p) :
    fpSum hp xs (fun x => if x = a then f x else fpZero p hp) = f a := by
  induction xs with
  | nil => cases ha
  | cons x t ih =>
    rw [List.nodup_cons] at hnd
    simp only [fpSum]
    by_cases hxa : x = a
    · subst hxa
      have hz : fpSum hp t (fun y => if y = x then f y else fpZero p hp) = fpZero p hp := by
        rw [fpSum_congr hp t _ (fun _ => fpZero p hp) (fun y hy => by
          have hne : y ≠ x := fun h => hnd.1 (h ▸ hy); simp [hne])]
        exact fpSum_zero hp t
      simp [hz, fpAdd_zero hp]
    · have ha' : a ∈ t := by rcases List.mem_cons.mp ha with rfl | h; exact absurd rfl hxa; exact h
      simp [hxa, zero_fpAdd hp, ih hnd.2 ha']

/-! ### Part 2: Trinomial Expansion of `1 - (x + y - 2z)^{p - 1}` over `𝔽_p` (`∀ p odd prime`) -/

def trinomCoeff : Nat → Nat → Nat → Nat → Nat
  | 0, a, b, c => if a == 0 && b == 0 && c == 0 then 1 else 0
  | m + 1, a, b, c =>
      (if 0 < a then trinomCoeff m (a - 1) b c else 0) +
      (if 0 < b then trinomCoeff m a (b - 1) c else 0) +
      (if 0 < c then trinomCoeff m a b (c - 1) else 0)

theorem trinomCoeff_support : ∀ m a b c, trinomCoeff m a b c ≠ 0 → a + b + c = m := by
  intro m
  induction m with
  | zero =>
    intro a b c h; unfold trinomCoeff at h
    by_cases h0 : (a == 0 && b == 0 && c == 0) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at h0; omega
    · have hf : (a == 0 && b == 0 && c == 0) = false := by cases h' : (a == 0 && b == 0 && c == 0); rfl; exact absurd h' h0
      simp [hf] at h
  | succ m ih =>
    intro a b c h; unfold trinomCoeff at h
    by_cases h1 : (if 0 < a then trinomCoeff m (a - 1) b c else 0) ≠ 0
    · have ha : 0 < a := by by_cases h' : 0 < a; exact h'; simp [h'] at h1
      simp only [ha, ↓reduceIte] at h1; have := ih (a - 1) b c h1; omega
    · by_cases h2 : (if 0 < b then trinomCoeff m a (b - 1) c else 0) ≠ 0
      · have hb : 0 < b := by by_cases h' : 0 < b; exact h'; simp [h'] at h2
        simp only [hb, ↓reduceIte] at h2; have := ih a (b - 1) c h2; omega
      · have h3 : (if 0 < c then trinomCoeff m a b (c - 1) else 0) ≠ 0 := by omega
        have hc : 0 < c := by by_cases h' : 0 < c; exact h'; simp [h'] at h3
        simp only [hc, ↓reduceIte] at h3; have := ih a b (c - 1) h3; omega

def fpOfNat {p : Nat} (hp : 0 < p) (k : Nat) : Fin p := ⟨k % p, Nat.mod_lt _ hp⟩

theorem fpOfNat_add {p : Nat} (hp : 0 < p) (a b : Nat) :
    fpOfNat hp (a + b) = fpAdd (fpOfNat hp a) (fpOfNat hp b) := by
  apply Fin.ext; exact Nat.add_mod a b p

theorem fp_trinomial_pow_expand {p : Nat} (hp : 1 < p) (x y w : Fin p) :
    ∀ m, m < p →
      fpPow hp (fpAdd (fpAdd x y) w) m =
      fpSum (by omega) (List.finRange p) fun a =>
        fpSum (by omega) (List.finRange p) fun b =>
          fpSum (by omega) (List.finRange p) fun c =>
            fpMul (fpOfNat (by omega) (trinomCoeff m a.val b.val c.val))
              (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val))) := by
  have hp0 : 0 < p := by omega
  intro m
  induction m with
  | zero =>
    intro _
    let h0 : Fin p := ⟨0, hp0⟩
    have hinner : ∀ a b : Fin p,
        fpSum hp0 (List.finRange p) (fun c =>
          fpMul (fpOfNat hp0 (trinomCoeff 0 a.val b.val c.val))
            (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val)))) =
        if a = h0 ∧ b = h0 then fpOne p hp else fpZero p hp0 := by
      intro a b
      by_cases hab : a = h0 ∧ b = h0
      · rcases hab with ⟨ha0, hb0⟩
        rw [ha0, hb0]
        simp only [and_self, ↓reduceIte]
        have hcongr : ∀ c ∈ List.finRange p,
            fpMul (fpOfNat hp0 (trinomCoeff 0 h0.val h0.val c.val))
              (fpMul (fpPow hp x h0.val) (fpMul (fpPow hp y h0.val) (fpPow hp w c.val))) =
            if c = h0 then fpOne p hp else fpZero p hp0 := by
          intro c _
          by_cases hc : c = h0
          · rw [hc]; apply Fin.ext; simp [h0, trinomCoeff, fpPow, fpOfNat, fpOne, fpMul, Nat.mod_eq_of_lt hp]
          · have hcv : c.val ≠ 0 := fun h => hc (Fin.ext h)
            simp [hc, h0, trinomCoeff, beq_false_of_ne hcv, fpOfNat, fpZero, fpMul]
        rw [fpSum_congr hp0 _ _ _ hcongr, fpSum_single hp0 _ (List.nodup_finRange p) h0 (List.mem_finRange h0)]
      · simp only [hab, ↓reduceIte]
        have hcongr : ∀ c ∈ List.finRange p,
            fpMul (fpOfNat hp0 (trinomCoeff 0 a.val b.val c.val))
              (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val))) = fpZero p hp0 := by
          intro c _
          have h0c : trinomCoeff 0 a.val b.val c.val = 0 := by
            unfold trinomCoeff
            have hne : a.val ≠ 0 ∨ b.val ≠ 0 := by
              by_cases ha : a.val = 0
              · right; intro hb; exact hab ⟨Fin.ext (by simpa [h0] using ha), Fin.ext (by simpa [h0] using hb)⟩
              · exact Or.inl ha
            rcases hne with h | h <;> simp [beq_false_of_ne h]
          rw [h0c]; apply Fin.ext; simp [fpOfNat, fpZero, fpMul]
        rw [fpSum_congr hp0 _ _ _ hcongr, fpSum_zero hp0]
    rw [fpSum_congr hp0 _ _ _ (fun a _ => fpSum_congr hp0 _ _ _ (fun b _ => hinner a b))]
    have hmid : ∀ a ∈ List.finRange p,
        fpSum hp0 (List.finRange p) (fun b => if a = h0 ∧ b = h0 then fpOne p hp else fpZero p hp0) =
        if a = h0 then fpOne p hp else fpZero p hp0 := by
      intro a _
      by_cases ha : a = h0
      · rw [ha]; simp only [true_and, ↓reduceIte]
        exact fpSum_single hp0 _ (List.nodup_finRange p) h0 (List.mem_finRange h0) (fun _ => fpOne p hp)
      · simp only [ha, false_and, ↓reduceIte]; exact fpSum_zero hp0 _
    rw [fpSum_congr hp0 _ _ _ hmid, fpSum_single hp0 _ (List.nodup_finRange p) h0 (List.mem_finRange h0)]
    rfl
  | succ m ih =>
    intro hmp
    rw [fpPow, ih (by omega)]
    -- Helper shifting a sum over `Fin p`: if `g (p - 1) = 0`, `∑_{i : Fin p} f(i) * (if 0 < i then g(i-1) else 0) = ∑_{i : Fin p} f(i+1) * g(i)`!
    have hshift : ∀ (G : Fin p → Fin p) (u : Fin p),
        G ⟨p - 1, by omega⟩ = fpZero p hp0 →
        fpSum hp0 (List.finRange p) (fun a => fpMul (if h : 0 < a.val then G ⟨a.val - 1, by omega⟩ else fpZero p hp0) (fpPow hp u a.val)) =
        fpMul u (fpSum hp0 (List.finRange p) (fun a => fpMul (G a) (fpPow hp u a.val))) := by
      intro G u hlast
      rw [← fpSum_mul_left hp0]
      -- Prove on `List.finRange p` via index split `0 :: (1..p-1)` vs `(0..p-2) ++ [p-1]`!
      have haux : ∀ k (hk : k + 1 ≤ p),
          fpSum hp0 ((List.range (k + 1)).attach.map (fun ⟨i, hi⟩ => (⟨i, Nat.lt_of_lt_of_le (List.mem_range.mp hi) hk⟩ : Fin p)))
            (fun a => fpMul (if h : 0 < a.val then G ⟨a.val - 1, by omega⟩ else fpZero p hp0) (fpPow hp u a.val)) =
          fpSum hp0 ((List.range k).attach.map (fun ⟨i, hi⟩ => (⟨i, by have := List.mem_range.mp hi; omega⟩ : Fin p)))
            (fun a => fpMul u (fpMul (G a) (fpPow hp u a.val))) := by
        intro k
        induction k with
        | zero =>
          intro _
          have h1 : (List.range 1).attach.map (fun ⟨i, hi⟩ => (⟨i, Nat.lt_of_lt_of_le (List.mem_range.mp hi) (by omega)⟩ : Fin p)) = [⟨0, hp0⟩] := rfl
          rw [h1]; simp [fpSum, zero_fpMul hp0, fpAdd_zero hp0]
        | succ r ihk =>
          intro hk
          have hsplit : ∀ (n : Nat) (hn : n + 1 ≤ p) (F : Fin p → Fin p),
              fpSum hp0 ((List.range (n + 1)).attach.map (fun ⟨i, hi⟩ => (⟨i, Nat.lt_of_lt_of_le (List.mem_range.mp hi) hn⟩ : Fin p))) F =
              fpAdd (fpSum hp0 ((List.range n).attach.map (fun ⟨i, hi⟩ => (⟨i, by have := List.mem_range.mp hi; omega⟩ : Fin p))) F) (F ⟨n, by omega⟩) := by
            intro n hn F
            have hmap_eq : (List.range (n + 1)).attach.map (fun ⟨i, hi⟩ => (⟨i, Nat.lt_of_lt_of_le (List.mem_range.mp hi) hn⟩ : Fin p)) =
                           ((List.range n).attach.map (fun ⟨i, hi⟩ => (⟨i, by have := List.mem_range.mp hi; omega⟩ : Fin p))) ++ [⟨n, by omega⟩] := by
              apply List.ext_getElem
              · simp
              · intro idx h1 h2
                simp only [List.length_map, List.length_attach, List.length_range] at h1
                by_cases hlt : idx < n
                · rw [List.getElem_append_left (by simp; omega)]
                  simp [List.getElem_range]
                · have heq : idx = n := by omega
                  subst heq
                  rw [List.getElem_append_right (by simp)]
                  simp [List.getElem_range]
            rw [hmap_eq, fpSum_append, fpSum, fpSum, fpAdd_zero hp0]
          rw [hsplit (r + 1) hk, ihk (by omega), hsplit r (by omega)]
          congr 1
          simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel, fpPow]
          rw [← fpMul_assoc, fpMul_comm (G ⟨r, by omega⟩) u, fpMul_assoc]
      have hfin_eq : List.finRange p = (List.range p).attach.map (fun ⟨i, hi⟩ => (⟨i, List.mem_range.mp hi⟩ : Fin p)) := by
        apply List.ext_getElem
        · simp
        · intro idx h1 h2; simp [List.getElem_finRange, List.getElem_range]
      have htop : fpSum hp0 ((List.range p).attach.map (fun ⟨i, hi⟩ => (⟨i, List.mem_range.mp hi⟩ : Fin p)))
            (fun a => fpMul (if h : 0 < a.val then G ⟨a.val - 1, by omega⟩ else fpZero p hp0) (fpPow hp u a.val)) =
          fpSum hp0 ((List.range (p - 1)).attach.map (fun ⟨i, hi⟩ => (⟨i, by have := List.mem_range.mp hi; omega⟩ : Fin p)))
            (fun a => fpMul u (fpMul (G a) (fpPow hp u a.val))) := by
        have h := haux (p - 1) (by omega)
        have hp_eq : p - 1 + 1 = p := by omega
        have hmap : (List.range (p - 1 + 1)).attach.map (fun ⟨i, hi⟩ => (⟨i, Nat.lt_of_lt_of_le (List.mem_range.mp hi) (by omega : p - 1 + 1 ≤ p)⟩ : Fin p)) =
                    (List.range p).attach.map (fun ⟨i, hi⟩ => (⟨i, List.mem_range.mp hi⟩ : Fin p)) := by
          apply List.ext_getElem
          · simp; omega
          · intro idx h1 h2; simp [List.getElem_range]
        rwa [hmap] at h
      rw [hfin_eq, htop]
      -- Append the last term `⟨p - 1, _⟩` which is `0` by `hlast`!
      have hsplit_p : (List.range p).attach.map (fun ⟨i, hi⟩ => (⟨i, List.mem_range.mp hi⟩ : Fin p)) =
                      ((List.range (p - 1)).attach.map (fun ⟨i, hi⟩ => (⟨i, by have := List.mem_range.mp hi; omega⟩ : Fin p))) ++ [⟨p - 1, by omega⟩] := by
        apply List.ext_getElem
        · simp; omega
        · intro idx h1 h2
          simp only [List.length_map, List.length_attach, List.length_range] at h1
          by_cases hlt : idx < p - 1
          · rw [List.getElem_append_left (by simp; omega)]; simp [List.getElem_range]
          · have heq : idx = p - 1 := by omega
            subst heq; rw [List.getElem_append_right (by simp)]; simp [List.getElem_range]
      rw [hsplit_p, fpSum_append, fpSum, fpSum, fpAdd_zero hp0, hlast, zero_fpMul hp0, fpMul_zero hp0, fpAdd_zero hp0]
    -- Split RHS `trinomCoeff (m + 1) a b c` into its 3 summands and apply `hshift` to `a`, `b`, `c`!
    have hsplit_rhs : ∀ a b c : Fin p,
        fpMul (fpOfNat hp0 (trinomCoeff (m + 1) a.val b.val c.val))
          (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val))) =
        fpAdd (fpAdd
          (fpMul (if h : 0 < a.val then fpOfNat hp0 (trinomCoeff m (a.val - 1) b.val c.val) else fpZero p hp0)
            (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val))))
          (fpMul (if h : 0 < b.val then fpOfNat hp0 (trinomCoeff m a.val (b.val - 1) c.val) else fpZero p hp0)
            (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val)))))
          (fpMul (if h : 0 < c.val then fpOfNat hp0 (trinomCoeff m a.val b.val (c.val - 1)) else fpZero p hp0)
            (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val)))) := by
      intro a b c
      have htc : trinomCoeff (m + 1) a.val b.val c.val =
          (if 0 < a.val then trinomCoeff m (a.val - 1) b.val c.val else 0) +
          (if 0 < b.val then trinomCoeff m a.val (b.val - 1) c.val else 0) +
          (if 0 < c.val then trinomCoeff m a.val b.val (c.val - 1) else 0) := rfl
      rw [htc, fpOfNat_add, fpOfNat_add, fpAdd_mul, fpAdd_mul]
      congr 1
      · congr 1
        · congr 1; by_cases ha : 0 < a.val <;> simp [ha, fpOfNat, fpZero]
        · congr 1; by_cases hb : 0 < b.val <;> simp [hb, fpOfNat, fpZero]
      · congr 1; by_cases hc : 0 < c.val <;> simp [hc, fpOfNat, fpZero]
    rw [fpSum_congr hp0 _ _ _ (fun a _ => fpSum_congr hp0 _ _ _ (fun b _ => fpSum_congr hp0 _ _ _ (fun c _ => hsplit_rhs a b c)))]
    -- Distribute `fpSum` over the 3 terms:
    have hadd3 : ∀ (F G : Fin p → Fin p → Fin p → Fin p),
        fpSum hp0 (List.finRange p) (fun a => fpSum hp0 (List.finRange p) fun b => fpSum hp0 (List.finRange p) fun c => fpAdd (F a b c) (G a b c)) =
        fpAdd (fpSum hp0 (List.finRange p) fun a => fpSum hp0 (List.finRange p) fun b => fpSum hp0 (List.finRange p) fun c => F a b c)
              (fpSum hp0 (List.finRange p) fun a => fpSum hp0 (List.finRange p) fun b => fpSum hp0 (List.finRange p) fun c => G a b c) := by
      intro F G
      rw [fpSum_congr hp0 _ _ _ (fun a _ => fpSum_congr hp0 _ _ _ (fun b _ => fpSum_add hp0 _ _ _))]
      rw [fpSum_congr hp0 _ _ _ (fun a _ => fpSum_add hp0 _ _ _), fpSum_add hp0]
    rw [hadd3, hadd3]
    -- Expand LHS `((x + y) + w) * S = (x * S + y * S) + w * S`!
    rw [fpAdd_mul, fpAdd_mul]
    have hlast_zero : ∀ a b c : Nat, a + b + c ≥ p - 1 → trinomCoeff m a b c = 0 := by
      intro a b c hge
      by_cases h0 : trinomCoeff m a b c = 0
      · exact h0
      · exfalso; have := trinomCoeff_support m a b c h0; omega
    -- Match each of the 3 terms using `hshift`!
    have hT1 : fpMul x (fpSum hp0 (List.finRange p) fun a => fpSum hp0 (List.finRange p) fun b => fpSum hp0 (List.finRange p) fun c =>
            fpMul (fpOfNat hp0 (trinomCoeff m a.val b.val c.val)) (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val)))) =
        fpSum hp0 (List.finRange p) fun a => fpSum hp0 (List.finRange p) fun b => fpSum hp0 (List.finRange p) fun c =>
          fpMul (if h : 0 < a.val then fpOfNat hp0 (trinomCoeff m (a.val - 1) b.val c.val) else fpZero p hp0)
            (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val))) := by
      -- Pull `b, c` outside `a`, apply `hshift` on `a`, pull back!
      rw [fpSum_swap hp0 (List.finRange p) (List.finRange p)]
      rw [fpSum_congr hp0 _ _ _ (fun b _ => fpSum_swap hp0 _ _ _)]
      rw [← fpSum_mul_left hp0, fpSum_congr hp0 _ _ _ (fun b _ => (fpSum_mul_left hp0 _ _ _).symm)]
      have hinnerA : ∀ b c : Fin p,
          fpMul x (fpSum hp0 (List.finRange p) fun a =>
            fpMul (fpOfNat hp0 (trinomCoeff m a.val b.val c.val)) (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val)))) =
          fpSum hp0 (List.finRange p) fun a =>
            fpMul (if h : 0 < a.val then fpOfNat hp0 (trinomCoeff m (a.val - 1) b.val c.val) else fpZero p hp0)
              (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val))) := by
        intro b c
        let G : Fin p → Fin p := fun a => fpMul (fpOfNat hp0 (trinomCoeff m a.val b.val c.val)) (fpMul (fpPow hp y b.val) (fpPow hp w c.val))
        have hGlast : G ⟨p - 1, by omega⟩ = fpZero p hp0 := by
          dsimp only [G]; rw [hlast_zero (p - 1) b.val c.val (by omega)]
          apply Fin.ext; simp [fpOfNat, fpZero, fpMul]
        have hs := (hshift G x hGlast).symm
        have hL : fpSum hp0 (List.finRange p) (fun a => fpMul (G a) (fpPow hp x a.val)) =
                  fpSum hp0 (List.finRange p) (fun a => fpMul (fpOfNat hp0 (trinomCoeff m a.val b.val c.val)) (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val)))) :=
          fpSum_congr hp0 _ _ _ (fun a _ => by
            dsimp only [G]; rw [fpMul_assoc, fpMul_comm (fpMul (fpPow hp y b.val) (fpPow hp w c.val))])
        have hR : fpSum hp0 (List.finRange p) (fun a => fpMul (if h : 0 < a.val then G ⟨a.val - 1, by omega⟩ else fpZero p hp0) (fpPow hp x a.val)) =
                  fpSum hp0 (List.finRange p) (fun a => fpMul (if h : 0 < a.val then fpOfNat hp0 (trinomCoeff m (a.val - 1) b.val c.val) else fpZero p hp0) (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val)))) :=
          fpSum_congr hp0 _ _ _ (fun a _ => by
            by_cases ha : 0 < a.val
            · simp only [ha, ↓reduceDIte, G]; rw [fpMul_assoc, fpMul_comm (fpMul (fpPow hp y b.val) (fpPow hp w c.val))]
            · simp only [ha, ↓reduceDIte, zero_fpMul hp0])
        rw [← hL, hs, hR]
      rw [fpSum_congr hp0 _ _ _ (fun b _ => fpSum_congr hp0 _ _ _ (fun c _ => hinnerA b c))]
      rw [fpSum_congr hp0 _ _ _ (fun b _ => fpSum_swap hp0 _ _ _), fpSum_swap hp0]
    have hT2 : fpMul y (fpSum hp0 (List.finRange p) fun a => fpSum hp0 (List.finRange p) fun b => fpSum hp0 (List.finRange p) fun c =>
            fpMul (fpOfNat hp0 (trinomCoeff m a.val b.val c.val)) (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val)))) =
        fpSum hp0 (List.finRange p) fun a => fpSum hp0 (List.finRange p) fun b => fpSum hp0 (List.finRange p) fun c =>
          fpMul (if h : 0 < b.val then fpOfNat hp0 (trinomCoeff m a.val (b.val - 1) c.val) else fpZero p hp0)
            (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val))) := by
      rw [← fpSum_mul_left hp0]
      refine fpSum_congr hp0 _ _ _ fun a _ => ?_
      rw [fpSum_swap hp0, ← fpSum_mul_left hp0]
      have hinnerB : ∀ c : Fin p,
          fpMul y (fpSum hp0 (List.finRange p) fun b =>
            fpMul (fpOfNat hp0 (trinomCoeff m a.val b.val c.val)) (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val)))) =
          fpSum hp0 (List.finRange p) fun b =>
            fpMul (if h : 0 < b.val then fpOfNat hp0 (trinomCoeff m a.val (b.val - 1) c.val) else fpZero p hp0)
              (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val))) := by
        intro c
        let G : Fin p → Fin p := fun b => fpMul (fpOfNat hp0 (trinomCoeff m a.val b.val c.val)) (fpMul (fpPow hp x a.val) (fpPow hp w c.val))
        have hGlast : G ⟨p - 1, by omega⟩ = fpZero p hp0 := by
          dsimp only [G]; rw [hlast_zero a.val (p - 1) c.val (by omega)]
          apply Fin.ext; simp [fpOfNat, fpZero, fpMul]
        have hs := (hshift G y hGlast).symm
        have hcomm3 : ∀ u1 u2 u3 u4 : Fin p, fpMul (fpMul u1 (fpMul u2 u4)) u3 = fpMul u1 (fpMul u2 (fpMul u3 u4)) := by
          intro u1 u2 u3 u4; rw [fpMul_assoc, fpMul_assoc, fpMul_comm u4 u3]
        have hL : fpSum hp0 (List.finRange p) (fun b => fpMul (G b) (fpPow hp y b.val)) =
                  fpSum hp0 (List.finRange p) (fun b => fpMul (fpOfNat hp0 (trinomCoeff m a.val b.val c.val)) (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val)))) :=
          fpSum_congr hp0 _ _ _ (fun b _ => hcomm3 ..)
        have hR : fpSum hp0 (List.finRange p) (fun b => fpMul (if h : 0 < b.val then G ⟨b.val - 1, by omega⟩ else fpZero p hp0) (fpPow hp y b.val)) =
                  fpSum hp0 (List.finRange p) (fun b => fpMul (if h : 0 < b.val then fpOfNat hp0 (trinomCoeff m a.val (b.val - 1) c.val) else fpZero p hp0) (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val)))) :=
          fpSum_congr hp0 _ _ _ (fun b _ => by
            by_cases hb : 0 < b.val
            · simp only [hb, ↓reduceDIte, G]; exact hcomm3 ..
            · simp only [hb, ↓reduceDIte, zero_fpMul hp0])
        rw [← hL, hs, hR]
      rw [fpSum_congr hp0 _ _ _ (fun c _ => hinnerB c), fpSum_swap hp0]
    have hT3 : fpMul w (fpSum hp0 (List.finRange p) fun a => fpSum hp0 (List.finRange p) fun b => fpSum hp0 (List.finRange p) fun c =>
            fpMul (fpOfNat hp0 (trinomCoeff m a.val b.val c.val)) (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val)))) =
        fpSum hp0 (List.finRange p) fun a => fpSum hp0 (List.finRange p) fun b => fpSum hp0 (List.finRange p) fun c =>
          fpMul (if h : 0 < c.val then fpOfNat hp0 (trinomCoeff m a.val b.val (c.val - 1)) else fpZero p hp0)
            (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val))) := by
      rw [← fpSum_mul_left hp0]
      refine fpSum_congr hp0 _ _ _ fun a _ => ?_
      rw [← fpSum_mul_left hp0]
      refine fpSum_congr hp0 _ _ _ fun b _ => ?_
      let G : Fin p → Fin p := fun c => fpMul (fpOfNat hp0 (trinomCoeff m a.val b.val c.val)) (fpMul (fpPow hp x a.val) (fpPow hp y b.val))
      have hGlast : G ⟨p - 1, by omega⟩ = fpZero p hp0 := by
        dsimp only [G]; rw [hlast_zero a.val b.val (p - 1) (by omega)]
        apply Fin.ext; simp [fpOfNat, fpZero, fpMul]
      have hs := (hshift G w hGlast).symm
      have hcomm3 : ∀ u1 u2 u3 u4 : Fin p, fpMul (fpMul u1 (fpMul u2 u3)) u4 = fpMul u1 (fpMul u2 (fpMul u3 u4)) := by
        intro u1 u2 u3 u4; rw [fpMul_assoc, fpMul_assoc]
      have hL : fpSum hp0 (List.finRange p) (fun c => fpMul (G c) (fpPow hp w c.val)) =
                fpSum hp0 (List.finRange p) (fun c => fpMul (fpOfNat hp0 (trinomCoeff m a.val b.val c.val)) (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val)))) :=
        fpSum_congr hp0 _ _ _ (fun c _ => hcomm3 ..)
      have hR : fpSum hp0 (List.finRange p) (fun c => fpMul (if h : 0 < c.val then G ⟨c.val - 1, by omega⟩ else fpZero p hp0) (fpPow hp w c.val)) =
                fpSum hp0 (List.finRange p) (fun c => fpMul (if h : 0 < c.val then fpOfNat hp0 (trinomCoeff m a.val b.val (c.val - 1)) else fpZero p hp0) (fpMul (fpPow hp x a.val) (fpMul (fpPow hp y b.val) (fpPow hp w c.val)))) :=
        fpSum_congr hp0 _ _ _ (fun c _ => by
          by_cases hc : 0 < c.val
          · simp only [hc, ↓reduceDIte, G]; exact hcomm3 ..
          · simp only [hc, ↓reduceDIte, zero_fpMul hp0])
      rw [← hL, hs, hR]
    rw [hT1, hT2, hT3]

/-- Exact 3-AP indicator polynomial coefficients over `𝔽_p` (`1 - (x + y - 2z)^{p - 1}`). -/
def ind3APCoeff (p : Nat) (hp : 1 < p) (a b c : Fin p) : Fin p :=
  let hp0 : 0 < p := by omega
  let m2 : Fin p := fpNeg (fpOfNat hp0 2)
  let base := fpMul (fpOfNat hp0 (trinomCoeff (p - 1) a.val b.val c.val)) (fpPow hp m2 c.val)
  if a.val = 0 ∧ b.val = 0 ∧ c.val = 0 then fpSub (fpOne p hp) base else fpNeg base

theorem ind3APCoeff_support {p : Nat} (hp : 1 < p) (a b c : Fin p)
    (hne : (ind3APCoeff p hp a b c).val ≠ 0) : a.val + b.val + c.val ≤ p - 1 := by
  unfold ind3APCoeff at hne
  by_cases h0 : a.val = 0 ∧ b.val = 0 ∧ c.val = 0
  · omega
  · simp only [h0, ↓reduceIte] at hne
    by_cases htc : trinomCoeff (p - 1) a.val b.val c.val = 0
    · exfalso; apply hne
      rw [htc]; simp [fpOfNat, fpMul, fpNeg]
    · have := trinomCoeff_support (p - 1) a.val b.val c.val htc; omega

theorem fp_3ap_indicator_expand {p : Nat} (hp : IsPrimeNat p) (x y z : Fin p) :
    let hp0 : 0 < p := by have := hp.1; omega
    let hp1 : 1 < p := by have := hp.1; omega
    (if fpAdd x y = fpAdd z z then fpOne p hp1 else fpZero p hp0) =
    fpSum hp0 (List.finRange p) fun a =>
      fpSum hp0 (List.finRange p) fun b =>
        fpSum hp0 (List.finRange p) fun c =>
          fpMul (ind3APCoeff p hp1 a b c) (fpMul (fpPow hp1 x a.val) (fpMul (fpPow hp1 y b.val) (fpPow hp1 z c.val))) := by
  dsimp only
  have hp0 : 0 < p := by have := hp.1; omega
  have hp1 : 1 < p := by have := hp.1; omega
  let m2 : Fin p := fpNeg (fpOfNat hp0 2)
  let w : Fin p := fpMul m2 z
  -- Step 1: Show `fpAdd (fpAdd x y) w = fpZero p hp0 ↔ fpAdd x y = fpAdd z z`!
  have hw_eq : w = fpNeg (fpAdd z z) := by
    have h2 : fpMul (fpOfNat hp0 2) z = fpAdd z z := by
      apply Fin.ext; show ((2 % p) * z.val) % p = (z.val + z.val) % p
      rw [Nat.mod_mul_mod, Nat.two_mul]
    dsimp only [w, m2]
    rw [fpMul_comm, fpMul_neg_right hp0, fpMul_comm, h2]
  have hdiff_zero : fpAdd (fpAdd x y) w = fpZero p hp0 ↔ fpAdd x y = fpAdd z z := by
    rw [hw_eq]
    constructor
    · intro h
      have h2 := congrArg (fun u => fpAdd u (fpAdd z z)) h
      rw [fpAdd_assoc, fpAdd_comm (fpNeg _) (fpAdd z z), fpAdd_neg hp0, fpAdd_zero hp0, zero_fpAdd hp0] at h2
      exact h2
    · intro h; rw [h, fpAdd_neg hp0]
  -- Step 2: By Fermat's Little Theorem, `1 - (x + y + w)^{p - 1} = if x + y = 2z then 1 else 0`!
  have hflt : (if fpAdd x y = fpAdd z z then fpOne p hp1 else fpZero p hp0) =
              fpSub (fpOne p hp1) (fpPow hp1 (fpAdd (fpAdd x y) w) (p - 1)) := by
    by_cases heq : fpAdd x y = fpAdd z z
    · have hlhs : (if fpAdd x y = fpAdd z z then fpOne p hp1 else fpZero p hp0) = fpOne p hp1 := by simp [heq]
      rw [hlhs, hdiff_zero.mpr heq]
      have hp0_pow : fpPow hp1 (fpZero p hp0) (p - 1) = fpZero p hp0 := by
        obtain ⟨k, hk⟩ : ∃ k, p - 1 = k + 1 := ⟨p - 2, by omega⟩
        rw [hk, fpPow, zero_fpMul hp0]
      rw [hp0_pow]; unfold fpSub; apply Fin.ext
      simp [fpOne, fpZero, fpNeg, fpAdd, Nat.mod_eq_of_lt hp1]
    · have hlhs : (if fpAdd x y = fpAdd z z then fpOne p hp1 else fpZero p hp0) = fpZero p hp0 := by simp [heq]
      rw [hlhs]
      have hnz : (fpAdd (fpAdd x y) w).val ≠ 0 := by
        intro h0; exact heq (hdiff_zero.mp (Fin.ext h0))
      rw [fp_fermat_little hp hnz, fpSub_self hp0]
  rw [hflt, fp_trinomial_pow_expand hp1 x y w (p - 1) (by omega)]
  -- Step 3: Pull `fpPow hp1 w c.val = fpMul (fpPow hp1 m2 c.val) (fpPow hp1 z c.val)` and subtract from `1`!
  have hw_pow : ∀ k, fpPow hp1 w k = fpMul (fpPow hp1 m2 k) (fpPow hp1 z k) := by
    intro k
    induction k with
    | zero => simp only [fpPow]; exact (fpMul_one hp1 _).symm
    | succ k ih =>
      simp only [fpPow, ih]; dsimp only [w]
      rw [fpMul_assoc, fpMul_assoc]; congr 1
      rw [← fpMul_assoc z, fpMul_comm z (fpPow hp1 m2 k), fpMul_assoc]
  let h0 : Fin p := ⟨0, hp0⟩
  have hone_sum : fpOne p hp1 =
      fpSum hp0 (List.finRange p) fun a => fpSum hp0 (List.finRange p) fun b => fpSum hp0 (List.finRange p) fun c =>
        if a.val = 0 ∧ b.val = 0 ∧ c.val = 0 then
          fpMul (fpOne p hp1) (fpMul (fpPow hp1 x a.val) (fpMul (fpPow hp1 y b.val) (fpPow hp1 z c.val)))
        else fpZero p hp0 := by
    have hinner : ∀ a b : Fin p,
        fpSum hp0 (List.finRange p) (fun c =>
          if a.val = 0 ∧ b.val = 0 ∧ c.val = 0 then
            fpMul (fpOne p hp1) (fpMul (fpPow hp1 x a.val) (fpMul (fpPow hp1 y b.val) (fpPow hp1 z c.val)))
          else fpZero p hp0) = if a = h0 ∧ b = h0 then fpOne p hp1 else fpZero p hp0 := by
      intro a b
      by_cases hab : a = h0 ∧ b = h0
      · rcases hab with ⟨ha0, hb0⟩
        rw [ha0, hb0]
        simp only [and_self, ↓reduceIte]
        have hc : ∀ c ∈ List.finRange p,
            (if h0.val = 0 ∧ h0.val = 0 ∧ c.val = 0 then
              fpMul (fpOne p hp1) (fpMul (fpPow hp1 x h0.val) (fpMul (fpPow hp1 y h0.val) (fpPow hp1 z c.val)))
             else fpZero p hp0) = if c = h0 then fpOne p hp1 else fpZero p hp0 := by
          intro c _
          by_cases hcz : c = h0
          · rw [hcz]; simp only [h0, and_self, ↓reduceIte, fpPow]; apply Fin.ext; simp [fpOne, fpMul, Nat.mod_eq_of_lt hp1]
          · have hcv : c.val ≠ 0 := fun h => hcz (Fin.ext h); simp [hcz, hcv]
        rw [fpSum_congr hp0 _ _ _ hc, fpSum_single hp0 _ (List.nodup_finRange p) h0 (List.mem_finRange h0)]
      · simp only [hab, ↓reduceIte]
        have hc : ∀ c ∈ List.finRange p,
            (if a.val = 0 ∧ b.val = 0 ∧ c.val = 0 then
              fpMul (fpOne p hp1) (fpMul (fpPow hp1 x a.val) (fpMul (fpPow hp1 y b.val) (fpPow hp1 z c.val)))
             else fpZero p hp0) = fpZero p hp0 := by
          intro c _
          have hne : ¬ (a.val = 0 ∧ b.val = 0) := fun ⟨ha, hb⟩ => hab ⟨Fin.ext ha, Fin.ext hb⟩
          split; rename_i h'; exact absurd ⟨h'.1, h'.2.1⟩ hne; rfl
        rw [fpSum_congr hp0 _ _ _ hc, fpSum_zero hp0]
    rw [fpSum_congr hp0 _ _ _ (fun a _ => fpSum_congr hp0 _ _ _ (fun b _ => hinner a b))]
    have hmid : ∀ a ∈ List.finRange p,
        fpSum hp0 (List.finRange p) (fun b => if a = h0 ∧ b = h0 then fpOne p hp1 else fpZero p hp0) =
        if a = h0 then fpOne p hp1 else fpZero p hp0 := by
      intro a _; by_cases ha : a = h0
      · rw [ha]; simp only [true_and, ↓reduceIte]; exact fpSum_single hp0 _ (List.nodup_finRange p) h0 (List.mem_finRange h0) _
      · simp only [ha, false_and, ↓reduceIte]; exact fpSum_zero hp0 _
    rw [fpSum_congr hp0 _ _ _ hmid, fpSum_single hp0 _ (List.nodup_finRange p) h0 (List.mem_finRange h0)]
  conv => lhs; rw [hone_sum]
  rw [← fpSum_sub hp0]
  refine fpSum_congr hp0 _ _ _ fun a _ => ?_
  rw [← fpSum_sub hp0]
  refine fpSum_congr hp0 _ _ _ fun b _ => ?_
  rw [← fpSum_sub hp0]
  refine fpSum_congr hp0 _ _ _ fun c _ => ?_
  rw [hw_pow c.val]
  have hre : fpMul (fpOfNat hp0 (trinomCoeff (p - 1) a.val b.val c.val))
               (fpMul (fpPow hp1 x a.val) (fpMul (fpPow hp1 y b.val) (fpMul (fpPow hp1 m2 c.val) (fpPow hp1 z c.val)))) =
             fpMul (fpMul (fpOfNat hp0 (trinomCoeff (p - 1) a.val b.val c.val)) (fpPow hp1 m2 c.val))
               (fpMul (fpPow hp1 x a.val) (fpMul (fpPow hp1 y b.val) (fpPow hp1 z c.val))) := by
    rw [← fpMul_assoc (fpPow hp1 y b.val), fpMul_comm (fpPow hp1 y b.val) (fpPow hp1 m2 c.val), fpMul_assoc (fpPow hp1 m2 c.val)]
    rw [← fpMul_assoc (fpPow hp1 x a.val), fpMul_comm (fpPow hp1 x a.val) (fpPow hp1 m2 c.val), fpMul_assoc (fpPow hp1 m2 c.val)]
    rw [← fpMul_assoc]
  rw [hre]
  unfold ind3APCoeff
  by_cases h000 : a.val = 0 ∧ b.val = 0 ∧ c.val = 0
  · simp only [h000, and_self, ↓reduceIte]; rw [fpSub_mul hp0]
  · simp only [h000, ↓reduceIte]; unfold fpSub
    rw [zero_fpAdd hp0, fpMul_comm (fpNeg _), fpMul_neg_right hp0, fpMul_comm]

/-! ### Part 3: All-Odd-Prime Pivoted-Basis Slice-Rank & Ellenberg–Gijswijt (`∀ p odd prime, ∀ n`) -/

private theorem find_split {α : Type} (p : α → Bool) :
    ∀ xs : List α,
      (∀ x ∈ xs, p x = false) ∨
      ∃ pre suf : List α, ∃ x : α, xs = pre ++ x :: suf ∧ p x = true
  | [] => Or.inl (fun _ h => by cases h)
  | x :: xs =>
    match hpx : p x with
    | true => Or.inr ⟨[], xs, x, rfl, hpx⟩
    | false =>
      match find_split p xs with
      | Or.inl hall => Or.inl (fun y hy => by cases hy with | head => exact hpx | tail _ hy' => exact hall y hy')
      | Or.inr ⟨pre, suf, z, heq, hz⟩ => Or.inr ⟨x :: pre, suf, z, by rw [heq]; rfl, hz⟩

private structure PivotedBasisFp (p : Nat) (hp : IsPrimeNat p) {α : Type} [DecidableEq α]
    (xs : List α) (rows : List (α → Fin p)) (S : List (α × (α → Fin p))) : Prop where
  mem_xs : ∀ pb ∈ S, pb.1 ∈ xs
  nodup_pivots : (S.map Prod.fst).Nodup
  orth : ∀ pb ∈ S, ∀ f ∈ rows, fpSum (by have := hp.1; omega) xs (fun x => fpMul (pb.2 x) (f x)) = fpZero p (by have := hp.1; omega)
  delta : ∀ pb ∈ S, ∀ qb ∈ S, pb.2 qb.1 = if qb.1 = pb.1 then fpOne p (by have := hp.1; omega) else fpZero p (by have := hp.1; omega)

private theorem exists_pivoted_basis_fp {p : Nat} (hp : IsPrimeNat p) {α : Type} [DecidableEq α]
    (xs : List α) (hnd : xs.Nodup) :
    ∀ rows : List (α → Fin p),
      ∃ S : List (α × (α → Fin p)), PivotedBasisFp p hp xs rows S ∧ xs.length ≤ rows.length + S.length
  | [] => by
    have hp0 : 0 < p := by have := hp.1; omega
    have hp1 : 1 < p := by have := hp.1; omega
    refine ⟨xs.map (fun q => (q, fun x => if x = q then fpOne p hp1 else fpZero p hp0)), ?_, by simp⟩
    refine ⟨(fun pb hpb => by rcases List.mem_map.mp hpb with ⟨q, hq, rfl⟩; exact hq), ?_, (fun _ _ _ hf => by cases hf), ?_⟩
    · have hmap : (xs.map (fun q => (q, fun x => if x = q then fpOne p hp1 else fpZero p hp0))).map Prod.fst = xs := by
        rw [List.map_map]; exact List.map_id'' (fun _ => rfl) xs
      rw [hmap]; exact hnd
    · intro pb hpb qb hqb
      rcases List.mem_map.mp hpb with ⟨q1, _, rfl⟩
      rcases List.mem_map.mp hqb with ⟨q2, _, rfl⟩
      rfl
  | f :: rest => by
    have hp0 : 0 < p := by have := hp.1; omega
    have hp1 : 1 < p := by have := hp.1; omega
    obtain ⟨S, hS, hlen⟩ := exists_pivoted_basis_fp hp xs hnd rest
    let evalF (pb : α × (α → Fin p)) : Fin p := fpSum hp0 xs (fun x => fpMul (pb.2 x) (f x))
    rcases find_split (fun pb => decide ((evalF pb).val ≠ 0)) S with hall0 | ⟨pre, suf, pb0, hSeq, hne0⟩
    · refine ⟨S, ⟨hS.mem_xs, hS.nodup_pivots, ?_, hS.delta⟩, by simp; omega⟩
      intro pb hpb g hg
      rcases List.mem_cons.mp hg with rfl | hgr
      · have h0 := hall0 pb hpb
        have : (evalF pb).val = 0 := by
          by_cases hv : (evalF pb).val = 0; exact hv
          exfalso; have := decide_eq_true hv; rw [this] at h0; cases h0
        exact Fin.ext this
      · exact hS.orth pb hpb g hgr
    · have hpb0_mem : pb0 ∈ S := by rw [hSeq]; simp
      have hev0_nz : (evalF pb0).val ≠ 0 := of_decide_eq_true hne0
      let inv0 := fpInv hp (evalF pb0)
      let elim (pb : α × (α → Fin p)) : α × (α → Fin p) :=
        let lam := fpMul (evalF pb) inv0
        (pb.1, fun x => fpSub (pb.2 x) (fpMul lam (pb0.2 x)))
      let S' := (pre ++ suf).map elim
      have hsub_S : ∀ pb ∈ pre ++ suf, pb ∈ S := by
        intro pb hpb; rw [hSeq]
        rcases List.mem_append.mp hpb with h | h <;> simp [h]
      have hne_piv : ∀ pb ∈ pre ++ suf, pb.1 ≠ pb0.1 := by
        have hndS := hS.nodup_pivots
        rw [hSeq, List.map_append, List.map_cons, List.nodup_append] at hndS
        have hnd2 := List.nodup_cons.mp hndS.2.1
        intro pb hpb heq
        rcases List.mem_append.mp hpb with h1 | h2
        · exact hndS.2.2 pb.1 (List.mem_map.mpr ⟨pb, h1, rfl⟩) pb0.1 (List.mem_cons_self ..) heq
        · exact hnd2.1 (heq ▸ List.mem_map.mpr ⟨pb, h2, rfl⟩)
      refine ⟨S', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro qb hqb; rcases List.mem_map.mp hqb with ⟨pb, hpb, rfl⟩; exact hS.mem_xs pb (hsub_S pb hpb)
      · have hmap : S'.map Prod.fst = (pre ++ suf).map Prod.fst := by
          dsimp only [S']; rw [List.map_map]; rfl
        rw [hmap]
        have hndS := hS.nodup_pivots
        rw [hSeq, List.map_append, List.map_cons, List.nodup_append] at hndS
        rw [List.map_append, List.nodup_append]
        refine ⟨hndS.1, (List.nodup_cons.mp hndS.2.1).2, fun a ha b hb => hndS.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
      · intro qb hqb g hg
        rcases List.mem_map.mp hqb with ⟨pb, hpb, rfl⟩
        dsimp only [elim]
        have hlin : fpSum hp0 xs (fun x => fpMul (fpSub (pb.2 x) (fpMul (fpMul (evalF pb) inv0) (pb0.2 x))) (g x)) =
                    fpSub (fpSum hp0 xs (fun x => fpMul (pb.2 x) (g x)))
                          (fpMul (fpMul (evalF pb) inv0) (fpSum hp0 xs (fun x => fpMul (pb0.2 x) (g x)))) := by
          rw [fpSum_congr hp0 _ _ _ (fun x _ => by rw [fpSub_mul hp0, fpMul_assoc]),
              fpSum_sub hp0, fpSum_mul_left hp0]
        rw [hlin]
        rcases List.mem_cons.mp hg with rfl | hgr
        · change fpSub (evalF pb) (fpMul (fpMul (evalF pb) inv0) (evalF pb0)) = fpZero p hp0
          rw [fpMul_assoc, fpMul_comm inv0, fpMul_inv hp hev0_nz, fpMul_one hp1, fpSub_self hp0]
        · rw [hS.orth pb (hsub_S pb hpb) g hgr, hS.orth pb0 hpb0_mem g hgr, fpMul_zero hp0, fpSub_self hp0]
      · intro qb1 hqb1 qb2 hqb2
        rcases List.mem_map.mp hqb1 with ⟨pb1, hpb1, rfl⟩
        rcases List.mem_map.mp hqb2 with ⟨pb2, hpb2, rfl⟩
        dsimp only [elim]
        have hpb0_at2 : pb0.2 pb2.1 = fpZero p hp0 := by
          rw [hS.delta pb0 hpb0_mem pb2 (hsub_S pb2 hpb2)]
          simp [hne_piv pb2 hpb2]
        rw [hpb0_at2, fpMul_zero hp0]
        unfold fpSub
        have hneg0 : fpNeg (fpZero p hp0) = fpZero p hp0 := by apply Fin.ext; simp [fpNeg, fpZero]
        rw [hneg0, fpAdd_zero hp0]
        exact hS.delta pb1 (hsub_S pb1 hpb1) pb2 (hsub_S pb2 hpb2)
      · have hlenS : S.length = (pre ++ suf).length + 1 := by rw [hSeq]; simp; omega
        have hlenS' : S'.length = (pre ++ suf).length := List.length_map ..
        simp only [List.length_cons]; omega

/-- **ALL-PRIME TAO SLICE-RANK DIAGONAL TENSOR THEOREM (`∀ p prime`, ZERO MATHLIB):**
    If a diagonal 3-tensor on `A × A × A` (`T(x, y, z) = c_x · δ_{x = y = z}`, `c_x ≠ 0`) is written
    as a sum of `|L1| + |L2| + |L3|` rank-1 slices over `𝔽_p`, then `|A| ≤ |L1| + |L2| + |L3|`! -/
theorem slice_rank_diag_fp {p : Nat} (hp : IsPrimeNat p) {α : Type} [DecidableEq α]
    (A : List α) (hnd : A.Nodup)
    (L1 : List ((α → Fin p) × (α → α → Fin p)))
    (L2 : List ((α → Fin p) × (α → α → Fin p)))
    (L3 : List ((α → Fin p) × (α → α → Fin p)))
    (c : α → Fin p) (hc : ∀ x ∈ A, (c x).val ≠ 0)
    (hT : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      fpAdd (fpAdd
        (fpSum (by have := hp.1; omega) L1 (fun s => fpMul (s.1 x) (s.2 y z)))
        (fpSum (by have := hp.1; omega) L2 (fun s => fpMul (s.1 y) (s.2 x z))))
        (fpSum (by have := hp.1; omega) L3 (fun s => fpMul (s.1 z) (s.2 x y))) =
      if x = y ∧ y = z then c x else fpZero p (by have := hp.1; omega)) :
    A.length ≤ L1.length + L2.length + L3.length := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hp1 : 1 < p := by have := hp.1; omega
  -- Construct `S` orthogonal to all `L1` first-factors; its pivots `P` have `|A| ≤ |L1| + |P|`!
  obtain ⟨S, hS, hlen1⟩ := exists_pivoted_basis_fp hp A hnd (L1.map Prod.fst)
  -- Build a single vector `v(x) = ∑_{pb ∈ S} λ_{pb} pb.2(x)` orthogonal to `L1` with `v(q) ≠ 0` on every `q ∈ P`?
  -- Even simpler: by `exists_pivoted_basis_fp` again? No! We just pick `w(x) := ∑_{pb ∈ S} pb.2(x)`:
  -- Wait: on every `qb ∈ S`, `w(qb.1) = ∑_{pb ∈ S} pb.2(qb.1) = 1 ≠ 0` (by `hS.delta`!)!!
  -- AND `w` is orthogonal to EVERY `f ∈ L1.map Prod.fst` (by `hS.orth`!)!!
  let w : α → Fin p := fun x => fpSum hp0 S (fun pb => pb.2 x)
  have hw_orth : ∀ s ∈ L1, fpSum hp0 A (fun x => fpMul (w x) (s.1 x)) = fpZero p hp0 := by
    intro s hs
    have h1 : fpSum hp0 A (fun x => fpMul (w x) (s.1 x)) =
              fpSum hp0 S (fun pb => fpSum hp0 A (fun x => fpMul (pb.2 x) (s.1 x))) := by
      rw [← fpSum_swap hp0]
      exact fpSum_congr hp0 A _ _ (fun x _ => (fpSum_mul_right hp0 S _ _).symm)
    rw [h1, fpSum_congr hp0 S _ (fun _ => fpZero p hp0) (fun pb hpb => hS.orth pb hpb s.1 (List.mem_map.mpr ⟨s, hs, rfl⟩)),
        fpSum_zero hp0]
  have hw_piv : ∀ qb ∈ S, w qb.1 = fpOne p hp1 := by
    intro qb hqb
    dsimp only [w]
    have hsum_piv : ∀ (l : List (α × (α → Fin p))) (q : α),
        (l.map Prod.fst).Nodup → q ∈ l.map Prod.fst →
        ∀ (g : (α × (α → Fin p)) → Fin p),
          (∀ pb ∈ l, g pb = if q = pb.1 then fpOne p hp1 else fpZero p hp0) →
          fpSum hp0 l g = fpOne p hp1 := by
      intro l; induction l with
      | nil => intro _ _ hq; cases hq
      | cons a t ih =>
        intro q hnd' hq g hg
        rw [List.map_cons, List.nodup_cons] at hnd'
        simp only [fpSum, hg a (List.mem_cons_self ..)]
        by_cases hqa : q = a.1
        · rw [hqa]; simp only [↓reduceIte]
          have hz : fpSum hp0 t g = fpZero p hp0 := by
            rw [fpSum_congr hp0 t g (fun _ => fpZero p hp0) fun pb hpb => by
              rw [hg pb (List.mem_cons_of_mem _ hpb)]
              have hne : a.1 ≠ pb.1 := fun e => hnd'.1 (by rw [e]; exact List.mem_map.mpr ⟨pb, hpb, rfl⟩)
              simp [hqa, hne]]
            exact fpSum_zero hp0 t
          rw [hz, fpAdd_zero hp0]
        · simp only [hqa, ↓reduceIte, zero_fpAdd hp0]
          have hqt : q ∈ t.map Prod.fst := by
            rcases List.mem_cons.mp hq with rfl | h'; exact absurd rfl hqa; exact h'
          exact ih q hnd'.2 hqt g (fun pb hpb => hg pb (List.mem_cons_of_mem _ hpb))
    exact hsum_piv S qb.1 hS.nodup_pivots (List.mem_map.mpr ⟨qb, hqb, rfl⟩) _ (fun pb hpb => hS.delta pb hpb qb hqb)
  -- Contract `T(x, y, z)` with `w(x)` over `x ∈ A`: the `L1` slices VANISH identically, leaving a
  -- diagonal matrix `M(y, z) = w(y) * c(y) * δ_{y = z}` on `P × P` of rank `|P|` spanned by `|L2| + |L3|` rank-1 matrices!
  let P := S.map Prod.fst
  have hP_sub : ∀ y ∈ P, y ∈ A := by
    intro y hy; rcases List.mem_map.mp hy with ⟨pb, hpb, rfl⟩; exact hS.mem_xs pb hpb
  -- Apply `exists_pivoted_basis_fp` to `P` against `L2.map Prod.fst` to get `S2` with `|P| ≤ |L2| + |S2|`!
  obtain ⟨S2, hS2, hlen2⟩ := exists_pivoted_basis_fp hp P hS.nodup_pivots (L2.map Prod.fst)
  -- For EVERY `qb ∈ S2`, contracting `M(y, z)` with `qb.2(y)` over `y ∈ P` kills ALL `L2` slices,
  -- leaving `f_qb(z) = (qb.2 z) * w(z) * c(z)` as a linear combination of the `|L3|` vectors `s.1` (`s ∈ L3`)!
  -- Wait: on `z ∈ P`, `f_qb` evaluated at the pivots `rb.1` (`rb ∈ S2`) is `δ_{rb = qb} * w(qb.1) * c(qb.1)`!
  -- Now apply `exists_pivoted_basis_fp` to `Q := S2.map Prod.fst` against `L3.map Prod.fst`!
  let Q := S2.map Prod.fst
  obtain ⟨S3, hS3, hlen3⟩ := exists_pivoted_basis_fp hp Q hS2.nodup_pivots (L3.map Prod.fst)
  -- Show `S3 = []`! Suppose `rb ∈ S3`; then `rb.1 ∈ Q`, so `rb.1 = qb.1` for some `qb ∈ S2`, and `qb.1 ∈ P`!
  -- Compute `∑_{z ∈ Q} rb.2(z) * (∑_{y ∈ P} qb.2(y) * M(y, z))` in TWO ways:
  -- Way 1 (from `M = L2 + L3`): `L2` killed by `qb.2` on `P`, `L3` killed by `rb.2` on `Q` → `= 0`!
  -- Way 2 (from `M(y, z) = w(y) * c(y) * δ_{y = z}`): `= w(qb.1) * c(qb.1) = 1 * c(qb.1) ≠ 0`! CONTRADICTION!!
  have hS3_nil : S3.length = 0 := by
    cases hS3eq : S3 with
    | nil => rfl
    | cons rb tail =>
      exfalso
      have hrb : rb ∈ S3 := by rw [hS3eq]; exact List.mem_cons_self ..
      have hrbQ : rb.1 ∈ Q := hS3.mem_xs rb hrb
      rcases List.mem_map.mp hrbQ with ⟨qb, hqbS2, hqb1⟩
      have hqbP : qb.1 ∈ P := hS2.mem_xs qb hqbS2
      rcases List.mem_map.mp hqbP with ⟨pb, hpbS, hpb1⟩
      have hqbA : qb.1 ∈ A := by rw [← hpb1]; exact hS.mem_xs pb hpbS
      let M (y z : α) : Fin p :=
        fpAdd (fpSum hp0 L2 (fun s => fpMul (s.1 y) (fpSum hp0 A (fun x => fpMul (w x) (s.2 x z)))))
              (fpSum hp0 L3 (fun s => fpMul (s.1 z) (fpSum hp0 A (fun x => fpMul (w x) (s.2 x y)))))
      -- Way 1: `∑_{z ∈ Q} rb.2(z) * (∑_{y ∈ P} qb.2(y) * M(y, z)) = 0`!
      have hWay1 : fpSum hp0 Q (fun z => fpMul (rb.2 z) (fpSum hp0 P (fun y => fpMul (qb.2 y) (M y z)))) = fpZero p hp0 := by
        have hM_split : ∀ z, fpSum hp0 P (fun y => fpMul (qb.2 y) (M y z)) =
            fpSum hp0 L3 (fun s => fpMul (s.1 z) (fpSum hp0 P (fun y => fpMul (qb.2 y) (fpSum hp0 A (fun x => fpMul (w x) (s.2 x y)))))) := by
          intro z
          dsimp only [M]
          rw [fpSum_congr hp0 P _ _ (fun y _ => fpMul_add ..), fpSum_add hp0]
          have hL2_zero : fpSum hp0 P (fun y => fpMul (qb.2 y) (fpSum hp0 L2 (fun s => fpMul (s.1 y) (fpSum hp0 A (fun x => fpMul (w x) (s.2 x z)))))) = fpZero p hp0 := by
            rw [fpSum_congr hp0 P _ _ (fun y _ => (fpSum_mul_left hp0 L2 _ _).symm), fpSum_swap hp0]
            have hz : ∀ s ∈ L2, fpSum hp0 P (fun y => fpMul (qb.2 y) (fpMul (s.1 y) (fpSum hp0 A (fun x => fpMul (w x) (s.2 x z))))) = fpZero p hp0 := by
              intro s hs
              rw [fpSum_congr hp0 P _ _ (fun y _ => (fpMul_assoc ..).symm), fpSum_mul_right hp0,
                  hS2.orth qb hqbS2 s.1 (List.mem_map.mpr ⟨s, hs, rfl⟩), zero_fpMul hp0]
            rw [fpSum_congr hp0 L2 _ _ hz, fpSum_zero hp0]
          rw [hL2_zero, zero_fpAdd hp0]
          rw [fpSum_congr hp0 P _ _ (fun y _ => (fpSum_mul_left hp0 L3 _ _).symm), fpSum_swap hp0]
          refine fpSum_congr hp0 L3 _ _ fun s _ => ?_
          rw [← fpSum_mul_left hp0]
          exact fpSum_congr hp0 P _ _ (fun y _ => by rw [← fpMul_assoc, fpMul_comm (qb.2 y), fpMul_assoc])
        rw [fpSum_congr hp0 Q _ _ (fun z _ => by rw [hM_split z]),
            fpSum_congr hp0 Q _ _ (fun z _ => (fpSum_mul_left hp0 L3 _ _).symm), fpSum_swap hp0]
        have hz3 : ∀ s ∈ L3, fpSum hp0 Q (fun z => fpMul (rb.2 z) (fpMul (s.1 z)
            (fpSum hp0 P (fun y => fpMul (qb.2 y) (fpSum hp0 A (fun x => fpMul (w x) (s.2 x y))))))) = fpZero p hp0 := by
          intro s hs
          rw [fpSum_congr hp0 Q _ _ (fun z _ => (fpMul_assoc ..).symm), fpSum_mul_right hp0,
              hS3.orth rb hrb s.1 (List.mem_map.mpr ⟨s, hs, rfl⟩), zero_fpMul hp0]
        rw [fpSum_congr hp0 L3 _ _ hz3, fpSum_zero hp0]
      -- Way 2: Show `M y z = if y = z then fpMul (w y) (c y) else 0` for all `y, z ∈ A`!
      have hM_diag : ∀ y ∈ A, ∀ z ∈ A, M y z = if y = z then fpMul (w y) (c y) else fpZero p hp0 := by
        intro y hy z hz
        have hsum_T : fpSum hp0 A (fun x => fpMul (w x) (if x = y ∧ y = z then c x else fpZero p hp0)) =
                      if y = z then fpMul (w y) (c y) else fpZero p hp0 := by
          by_cases hyz : y = z
          · subst hyz; simp only [and_true, ↓reduceIte]
            have hc' : ∀ x ∈ A, fpMul (w x) (if x = y then c x else fpZero p hp0) =
                if x = y then fpMul (w x) (c x) else fpZero p hp0 := by
              intro x _; split; rfl; exact fpMul_zero hp0 _
            rw [fpSum_congr hp0 A _ _ hc', fpSum_single hp0 A hnd y hy]
          · simp only [hyz, and_false, ↓reduceIte]
            rw [fpSum_congr hp0 A _ (fun _ => fpZero p hp0) (fun x _ => fpMul_zero hp0 _), fpSum_zero hp0]
        rw [← hsum_T]
        rw [fpSum_congr hp0 A _ _ (fun x hx => by rw [← hT x hx y hy z hz])]
        rw [fpSum_congr hp0 A _ _ (fun x _ => by rw [fpMul_add, fpMul_add]), fpSum_add hp0, fpSum_add hp0]
        have hL1_z : fpSum hp0 A (fun x => fpMul (w x) (fpSum hp0 L1 (fun s => fpMul (s.1 x) (s.2 y z)))) = fpZero p hp0 := by
          rw [fpSum_congr hp0 A _ _ (fun x _ => (fpSum_mul_left hp0 L1 _ _).symm), fpSum_swap hp0]
          have hz1 : ∀ s ∈ L1, fpSum hp0 A (fun x => fpMul (w x) (fpMul (s.1 x) (s.2 y z))) = fpZero p hp0 := by
            intro s hs; rw [fpSum_congr hp0 A _ _ (fun x _ => (fpMul_assoc ..).symm), fpSum_mul_right hp0,
              hw_orth s hs, zero_fpMul hp0]
          rw [fpSum_congr hp0 L1 _ _ hz1, fpSum_zero hp0]
        rw [hL1_z, zero_fpAdd hp0]
        dsimp only [M]
        congr 1
        · rw [fpSum_congr hp0 A _ _ (fun x _ => (fpSum_mul_left hp0 L2 _ _).symm), fpSum_swap hp0]
          refine fpSum_congr hp0 L2 _ _ fun s _ => ?_
          rw [← fpSum_mul_left hp0]
          exact fpSum_congr hp0 A _ _ (fun x _ => by rw [← fpMul_assoc, fpMul_comm (s.1 y) (w x), fpMul_assoc])
        · rw [fpSum_congr hp0 A _ _ (fun x _ => (fpSum_mul_left hp0 L3 _ _).symm), fpSum_swap hp0]
          refine fpSum_congr hp0 L3 _ _ fun s _ => ?_
          rw [← fpSum_mul_left hp0]
          exact fpSum_congr hp0 A _ _ (fun x _ => by rw [← fpMul_assoc, fpMul_comm (s.1 z) (w x), fpMul_assoc])
      -- Evaluate `hWay1` using `hM_diag`:
      have hQ_sub_P : ∀ z ∈ Q, z ∈ P := by
        intro z hz; rcases List.mem_map.mp hz with ⟨q', hq', rfl⟩; exact hS2.mem_xs q' hq'
      have hinner_eval : ∀ z ∈ Q, fpSum hp0 P (fun y => fpMul (qb.2 y) (M y z)) =
          if z = qb.1 then fpMul (w qb.1) (c qb.1) else fpZero p hp0 := by
        intro z hz
        have hzP : z ∈ P := hQ_sub_P z hz
        have hzA : z ∈ A := hP_sub z hzP
        have hc' : ∀ y ∈ P, fpMul (qb.2 y) (M y z) = if y = z then fpMul (qb.2 y) (fpMul (w y) (c y)) else fpZero p hp0 := by
          intro y hy
          rw [hM_diag y (hP_sub y hy) z hzA]
          split; rfl; exact fpMul_zero hp0 _
        rw [fpSum_congr hp0 P _ _ hc', fpSum_single hp0 P hS.nodup_pivots z hzP]
        rcases List.mem_map.mp hz with ⟨q', hq', rfl⟩
        rw [hS2.delta qb hqbS2 q' hq']
        by_cases hqz : q'.1 = qb.1
        · rw [hqz]; simp only [↓reduceIte, one_fpMul hp1]
        · simp [hqz, zero_fpMul hp0]
      rw [fpSum_congr hp0 Q _ _ (fun z hz => by rw [hinner_eval z hz])] at hWay1
      have houter : fpSum hp0 Q (fun z => fpMul (rb.2 z) (if z = qb.1 then fpMul (w qb.1) (c qb.1) else fpZero p hp0)) =
                    fpMul (rb.2 qb.1) (fpMul (w qb.1) (c qb.1)) := by
        have hc' : ∀ z ∈ Q, fpMul (rb.2 z) (if z = qb.1 then fpMul (w qb.1) (c qb.1) else fpZero p hp0) =
            if z = qb.1 then fpMul (rb.2 z) (fpMul (w qb.1) (c qb.1)) else fpZero p hp0 := by
          intro z _; split; rfl; exact fpMul_zero hp0 _
        rw [fpSum_congr hp0 Q _ _ hc', fpSum_single hp0 Q hS2.nodup_pivots qb.1 (hqb1 ▸ hrbQ)]
      rw [houter, hqb1, hS3.delta rb hrb rb hrb] at hWay1
      simp only [↓reduceIte, one_fpMul hp1] at hWay1
      rw [← hqb1, ← hpb1, hw_piv pb hpbS, one_fpMul hp1] at hWay1
      have hcz : (c pb.1).val = 0 := congrArg Fin.val hWay1
      exact hc pb.1 (hpb1 ▸ hqbA) hcz
  have hP_len : P.length = S.length := List.length_map ..
  have hQ_len : Q.length = S2.length := List.length_map ..
  simp only [List.length_map] at hlen1 hlen2 hlen3
  omega

/-! ### Part 4: All-Odd-Prime Ellenberg–Gijswijt Cap/3-AP Theorem & Uniform Exponential Decay -/

abbrev FpVec (p n : Nat) := Fin n → Fin p

def allFinVecs (m : Nat) : ∀ n : Nat, List (Fin n → Fin m)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    (List.finRange m).flatMap fun c =>
      (allFinVecs m n).map fun v i =>
        match i with
        | ⟨0, _⟩ => c
        | ⟨j + 1, hj⟩ => v ⟨j, Nat.lt_of_succ_lt_succ hj⟩

def finVecDecEq {m : Nat} : ∀ (n : Nat) (u v : Fin n → Fin m), Decidable (u = v)
  | 0, _, _ => isTrue (by funext i; exact Fin.elim0 i)
  | n + 1, u, v =>
    match decEq (u 0) (v 0) with
    | isFalse hne => isFalse (fun h => hne (congrFun h 0))
    | isTrue h0 =>
      match finVecDecEq n (fun i => u i.succ) (fun i => v i.succ) with
      | isFalse htail => isFalse (fun h => htail (by funext i; exact congrFun h i.succ))
      | isTrue htail => isTrue (by
          funext i; cases i using Fin.cases with
          | zero => exact h0
          | succ j => exact congrFun htail j)

instance {m n : Nat} : DecidableEq (Fin n → Fin m) := finVecDecEq n

theorem allFinVecs_length (m : Nat) : ∀ n, (allFinVecs m n).length = m ^ n
  | 0 => rfl
  | n + 1 => by
    unfold allFinVecs
    have hfl : ∀ (cs : List (Fin m)), (cs.flatMap (fun c => (allFinVecs m n).map (fun (v : Fin n → Fin m) (i : Fin (n + 1)) =>
        match i with | ⟨0, _⟩ => c | ⟨j + 1, hj⟩ => v ⟨j, Nat.lt_of_succ_lt_succ hj⟩))).length = cs.length * m ^ n := by
      intro cs; induction cs with
      | nil => simp
      | cons _ t ih =>
        rw [List.flatMap_cons, List.length_append, List.length_map, allFinVecs_length m n, ih,
            List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hfl, List.length_finRange, Nat.pow_succ, Nat.mul_comm]

theorem allFinVecs_nodup (m : Nat) : ∀ n, (allFinVecs m n).Nodup
  | 0 => by simp [allFinVecs]
  | n + 1 => by
    have ih := allFinVecs_nodup m n
    unfold allFinVecs
    have hcons_inj : ∀ (c1 c2 : Fin m) (v1 v2 : Fin n → Fin m),
        (fun i : Fin (n + 1) => match i with | ⟨0, _⟩ => c1 | ⟨j + 1, hj⟩ => v1 ⟨j, Nat.lt_of_succ_lt_succ hj⟩) =
        (fun i : Fin (n + 1) => match i with | ⟨0, _⟩ => c2 | ⟨j + 1, hj⟩ => v2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩) →
        c1 = c2 ∧ v1 = v2 := by
      intro c1 c2 v1 v2 hEq
      exact ⟨congrFun hEq ⟨0, Nat.zero_lt_succ n⟩, funext fun ⟨j, hj⟩ => congrFun hEq ⟨j + 1, Nat.succ_lt_succ hj⟩⟩
    have hflat : ∀ (cs : List (Fin m)), cs.Nodup →
        (cs.flatMap (fun c => (allFinVecs m n).map (fun (v : Fin n → Fin m) (i : Fin (n + 1)) =>
          match i with | ⟨0, _⟩ => c | ⟨j + 1, hj⟩ => v ⟨j, Nat.lt_of_succ_lt_succ hj⟩))).Nodup := by
      intro cs hcs
      induction cs with
      | nil => simp
      | cons c cs ihcs =>
        obtain ⟨hc_not, hcs_nd⟩ := List.nodup_cons.mp hcs
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨nodup_map_of_injOn ih (fun _ _ _ _ h => (hcons_inj c c _ _ h).2), ihcs hcs_nd, ?_⟩
        intro x hx y hy hxy; subst hxy
        rcases List.mem_map.mp hx with ⟨v1, _, rfl⟩
        rcases List.mem_flatMap.mp hy with ⟨c2, hc2, hy2⟩
        rcases List.mem_map.mp hy2 with ⟨v2, _, hEq⟩
        exact hc_not ((hcons_inj c2 c v2 v1 hEq).1 ▸ hc2)
    exact hflat (List.finRange m) (List.nodup_finRange m)

theorem allFinVecs_mem (m : Nat) : ∀ (n : Nat) (v : Fin n → Fin m), v ∈ allFinVecs m n
  | 0, v => by
    have hv : v = fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
    rw [hv]; exact List.Mem.head _
  | n + 1, v => by
    unfold allFinVecs
    rw [List.mem_flatMap]
    refine ⟨v ⟨0, Nat.zero_lt_succ n⟩, List.mem_finRange _, ?_⟩
    rw [List.mem_map]
    refine ⟨fun j => v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, allFinVecs_mem m n _, ?_⟩
    funext ⟨i, hi⟩; cases i <;> rfl

/-- Total degree of an exponent vector `e : Fin n → Fin p`. -/
def vecDeg {p : Nat} : ∀ {n : Nat}, (Fin n → Fin p) → Nat
  | 0, _ => 0
  | n + 1, e => (e 0).val + vecDeg (fun i : Fin n => e i.succ)

/-- Exact Ellenberg–Gijswijt monomial count `M_p(n) = |{e ∈ {0..p-1}ⁿ : ∑ e_i ≤ (p - 1) * n / 3}|`. -/
def lowDegVecs (p n : Nat) : List (FpVec p n) :=
  (allFinVecs p n).filter (fun e => decide (vecDeg e ≤ ((p - 1) * n) / 3))

def capMonomCount (p n : Nat) : Nat := (lowDegVecs p n).length

/-- Monomial evaluation `∏_{i < n} x_i^{e_i}` in `𝔽_p`. -/
def evalMonom {p : Nat} (hp : 1 < p) : ∀ {n : Nat}, FpVec p n → FpVec p n → Fin p
  | 0, _, _ => fpOne p hp
  | n + 1, e, x => fpMul (fpPow hp (x 0) (e 0).val) (evalMonom hp (fun i : Fin n => e i.succ) (fun i : Fin n => x i.succ))

/-- Product of 1D 3-AP indicator coefficients `∏_{i < n} ind3APCoeff(a_i, b_i, c_i)`. -/
def prodIndCoeff {p : Nat} (hp : 1 < p) : ∀ {n : Nat}, FpVec p n → FpVec p n → FpVec p n → Fin p
  | 0, _, _, _ => fpOne p hp
  | n + 1, a, b, c =>
      fpMul (ind3APCoeff p hp (a 0) (b 0) (c 0))
            (prodIndCoeff hp (fun i : Fin n => a i.succ) (fun i : Fin n => b i.succ) (fun i : Fin n => c i.succ))

theorem prodIndCoeff_deg_bound {p : Nat} (hp : 1 < p) :
    ∀ {n : Nat} (a b c : FpVec p n),
      (prodIndCoeff hp a b c).val ≠ 0 → vecDeg a + vecDeg b + vecDeg c ≤ (p - 1) * n
  | 0, _, _, _, _ => by simp [vecDeg]
  | n + 1, a, b, c, hne => by
    unfold prodIndCoeff at hne
    have h1 : (ind3APCoeff p hp (a 0) (b 0) (c 0)).val ≠ 0 := by
      intro h0; apply hne; rw [show ind3APCoeff p hp (a 0) (b 0) (c 0) = fpZero p (by omega) from Fin.ext h0, zero_fpMul (by omega)]; rfl
    have h2 : (prodIndCoeff hp (fun i : Fin n => a i.succ) (fun i : Fin n => b i.succ) (fun i : Fin n => c i.succ)).val ≠ 0 := by
      intro h0; apply hne; rw [show prodIndCoeff hp .. = fpZero p (by omega) from Fin.ext h0, fpMul_zero (by omega)]; rfl
    have hhead := ind3APCoeff_support hp (a 0) (b 0) (c 0) h1
    have htail := prodIndCoeff_deg_bound hp (fun i : Fin n => a i.succ) (fun i : Fin n => b i.succ) (fun i : Fin n => c i.succ) h2
    simp only [vecDeg, Nat.mul_succ]; omega

theorem fp_vec_3ap_indicator_expand {p : Nat} (hp : IsPrimeNat p) :
    ∀ {n : Nat} (x y z : FpVec p n),
      let hp0 : 0 < p := by have := hp.1; omega
      let hp1 : 1 < p := by have := hp.1; omega
      (if (∀ i : Fin n, fpAdd (x i) (y i) = fpAdd (z i) (z i)) then fpOne p hp1 else fpZero p hp0) =
      fpSum hp0 (allFinVecs p n) fun a =>
        fpSum hp0 (allFinVecs p n) fun b =>
          fpSum hp0 (allFinVecs p n) fun c =>
            fpMul (prodIndCoeff hp1 a b c) (fpMul (evalMonom hp1 a x) (fpMul (evalMonom hp1 b y) (evalMonom hp1 c z))) := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hp1 : 1 < p := by have := hp.1; omega
  intro n
  induction n with
  | zero =>
    intro x y z
    have hall : ∀ i : Fin 0, fpAdd (x i) (y i) = fpAdd (z i) (z i) := fun i => Fin.elim0 i
    simp [allFinVecs, fpSum, prodIndCoeff, evalMonom, fpMul_one hp1, fpAdd_zero hp0, hall]
  | succ n ih =>
    intro x y z
    let x' : FpVec p n := fun i => x i.succ
    let y' : FpVec p n := fun i => y i.succ
    let z' : FpVec p n := fun i => z i.succ
    have hsplit_cond :
        (if (∀ i : Fin (n + 1), fpAdd (x i) (y i) = fpAdd (z i) (z i)) then fpOne p hp1 else fpZero p hp0) =
        fpMul (if fpAdd (x 0) (y 0) = fpAdd (z 0) (z 0) then fpOne p hp1 else fpZero p hp0)
              (if (∀ i : Fin n, fpAdd (x' i) (y' i) = fpAdd (z' i) (z' i)) then fpOne p hp1 else fpZero p hp0) := by
      by_cases h0 : fpAdd (x 0) (y 0) = fpAdd (z 0) (z 0) <;>
      by_cases ht : ∀ i : Fin n, fpAdd (x' i) (y' i) = fpAdd (z' i) (z' i)
      · have hall : ∀ i : Fin (n + 1), fpAdd (x i) (y i) = fpAdd (z i) (z i) := by
          intro i; cases i using Fin.cases with | zero => exact h0 | succ j => exact ht j
        simp [h0, ht, hall, fpMul_one hp1]
      · have hnot : ¬ ∀ i : Fin (n + 1), fpAdd (x i) (y i) = fpAdd (z i) (z i) := fun h => ht (fun j => h j.succ)
        simp [h0, ht, hnot, fpMul_zero hp0]
      · have hnot : ¬ ∀ i : Fin (n + 1), fpAdd (x i) (y i) = fpAdd (z i) (z i) := fun h => h0 (h 0)
        simp [h0, ht, hnot, zero_fpMul hp0]
      · have hnot : ¬ ∀ i : Fin (n + 1), fpAdd (x i) (y i) = fpAdd (z i) (z i) := fun h => h0 (h 0)
        simp [h0, ht, hnot, zero_fpMul hp0]
    have h0exp := fp_3ap_indicator_expand hp (x 0) (y 0) (z 0)
    dsimp only at h0exp ⊢
    rw [hsplit_cond, h0exp, ih x' y' z']
    -- Factor `allFinVecs p (n + 1)` as `List.finRange p × allFinVecs p n`!
    have hsum_cons : ∀ (F : FpVec p (n + 1) → Fin p),
        fpSum hp0 (allFinVecs p (n + 1)) F =
        fpSum hp0 (List.finRange p) fun c0 =>
          fpSum hp0 (allFinVecs p n) fun v =>
            F (fun i => match i with | ⟨0, _⟩ => c0 | ⟨j + 1, hj⟩ => v ⟨j, Nat.lt_of_succ_lt_succ hj⟩) := by
      intro F
      have heq : allFinVecs p (n + 1) = (List.finRange p).flatMap fun c0 =>
          (allFinVecs p n).map fun v i =>
            match i with | ⟨0, _⟩ => c0 | ⟨j + 1, hj⟩ => v ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := rfl
      rw [heq, fpSum_flatMap hp0]
      exact fpSum_congr hp0 _ _ _ (fun c0 _ => fpSum_map hp0 ..)
    -- Push the product of two triple sums into one 6-fold sum and reassociate!
    rw [← fpSum_mul_right hp0]
    conv => rhs; rw [hsum_cons]
    refine fpSum_congr hp0 _ _ _ fun a0 _ => ?_
    rw [← fpSum_mul_right hp0]
    conv => rhs; rw [fpSum_congr hp0 _ _ _ (fun a' _ => hsum_cons _), fpSum_swap hp0]
    refine fpSum_congr hp0 _ _ _ fun b0 _ => ?_
    rw [← fpSum_mul_right hp0]
    conv => rhs; rw [fpSum_congr hp0 _ _ _ (fun a' _ => fpSum_congr hp0 _ _ _ (fun b' _ => hsum_cons _)),
                     fpSum_congr hp0 _ _ _ (fun a' _ => fpSum_swap hp0 _ _ _), fpSum_swap hp0]
    refine fpSum_congr hp0 _ _ _ fun c0 _ => ?_
    rw [← fpSum_mul_left hp0]
    refine fpSum_congr hp0 _ _ _ fun a' _ => ?_
    rw [← fpSum_mul_left hp0]
    refine fpSum_congr hp0 _ _ _ fun b' _ => ?_
    rw [← fpSum_mul_left hp0]
    refine fpSum_congr hp0 _ _ _ fun c' _ => ?_
    -- Show exact algebraic equality of the 1D × nD product!
    simp only [prodIndCoeff, evalMonom]
    have h4 : ∀ u1 u2 v1 v2 : Fin p, fpMul (fpMul u1 u2) (fpMul v1 v2) = fpMul (fpMul u1 v1) (fpMul u2 v2) := by
      intro u1 u2 v1 v2
      rw [fpMul_assoc, fpMul_assoc]; congr 1
      rw [← fpMul_assoc u2, fpMul_comm u2 v1, fpMul_assoc]
    rw [h4]; congr 1
    rw [h4]; congr 1
    exact h4 ..

/-- 3-AP-free subset predicate on `𝔽_p^n` (`x + y = 2z ⇒ x = y`). -/
def Is3APFreeFp {p n : Nat} (A : FpVec p n → Prop) : Prop :=
  ∀ x y z : FpVec p n, A x → A y → A z → (∀ i : Fin n, fpAdd (x i) (y i) = fpAdd (z i) (z i)) → x = y

/-- **UNCONDITIONAL ALL-ODD-PRIME ELLENBERG–GIJSWIJT EXACT MONOMIAL BOUND (`∀ p odd prime, ∀ n`):**
    For EVERY odd prime `p`, EVERY dimension `n`, and EVERY duplicate-free 3-AP-free list `A ⊆ 𝔽_p^n`,
    `A.length ≤ 3 * capMonomCount p n`! -/
theorem ellenberg_gijswijt_all_odd_prime_exact {p : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1)
    (n : Nat) (A : List (FpVec p n)) (hnd : A.Nodup) (hfree : Is3APFreeFp (fun v => v ∈ A)) :
    A.length ≤ 3 * capMonomCount p n := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hp1 : 1 < p := by have := hp.1; omega
  let d := ((p - 1) * n) / 3
  let low := lowDegVecs p n
  let L1 : List ((FpVec p n → Fin p) × (FpVec p n → FpVec p n → Fin p)) :=
    low.map fun a => (evalMonom hp1 a, fun y z =>
      fpSum hp0 (allFinVecs p n) fun b => fpSum hp0 (allFinVecs p n) fun c =>
        fpMul (prodIndCoeff hp1 a b c) (fpMul (evalMonom hp1 b y) (evalMonom hp1 c z)))
  let L2 : List ((FpVec p n → Fin p) × (FpVec p n → FpVec p n → Fin p)) :=
    low.map fun b => (evalMonom hp1 b, fun x z =>
      fpSum hp0 (allFinVecs p n) fun a => fpSum hp0 (allFinVecs p n) fun c =>
        if vecDeg a ≤ d then fpZero p hp0
        else fpMul (prodIndCoeff hp1 a b c) (fpMul (evalMonom hp1 a x) (evalMonom hp1 c z)))
  let L3 : List ((FpVec p n → Fin p) × (FpVec p n → FpVec p n → Fin p)) :=
    low.map fun c => (evalMonom hp1 c, fun x y =>
      fpSum hp0 (allFinVecs p n) fun a => fpSum hp0 (allFinVecs p n) fun b =>
        if vecDeg a ≤ d ∨ vecDeg b ≤ d then fpZero p hp0
        else fpMul (prodIndCoeff hp1 a b c) (fpMul (evalMonom hp1 a x) (evalMonom hp1 b y)))
  have hslice := slice_rank_diag_fp hp A hnd L1 L2 L3 (fun _ => fpOne p hp1)
    (fun _ _ => by simp [fpOne]) ?_
  · have hl1 : L1.length = capMonomCount p n := List.length_map ..
    have hl2 : L2.length = capMonomCount p n := List.length_map ..
    have hl3 : L3.length = capMonomCount p n := List.length_map ..
    omega
  · intro x hx y hy z hz
    -- First show RHS = `if (∀ i, x_i + y_i = 2 z_i) then 1 else 0`:
    have hdiag : (if x = y ∧ y = z then fpOne p hp1 else fpZero p hp0) =
                 (if (∀ i : Fin n, fpAdd (x i) (y i) = fpAdd (z i) (z i)) then fpOne p hp1 else fpZero p hp0) := by
      by_cases hxy : x = y ∧ y = z
      · rcases hxy with ⟨rfl, rfl⟩; simp
      · have hnot : ¬ ∀ i : Fin n, fpAdd (x i) (y i) = fpAdd (z i) (z i) := by
          intro hmid
          have heqxy : x = y := hfree x y z hx hy hz hmid
          apply hxy; refine ⟨heqxy, ?_⟩
          subst heqxy; funext i
          have h2 : (2 * (x i).val) % p = (2 * (z i).val) % p := by
            have := congrArg Fin.val (hmid i)
            simp only [fpAdd] at this; rwa [Nat.two_mul, Nat.two_mul]
          have h2nz : 2 % p ≠ 0 := by
            have hge3 : 3 ≤ p := by have := hp.1; omega
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          exact Fin.ext (prime_mul_cancel_left hp h2nz (x i).isLt (z i).isLt h2)
        simp [hxy, hnot]
    rw [hdiag, fp_vec_3ap_indicator_expand hp x y z]
    -- Partition every triple `(a, b, c)` with `prodIndCoeff ≠ 0` (so `deg(a)+deg(b)+deg(c) ≤ (p-1)*n`) into:
    -- Case 1: `deg(a) ≤ d`, Case 2: `deg(a) > d ∧ deg(b) ≤ d`, Case 3: `deg(a) > d ∧ deg(b) > d` (forces `deg(c) ≤ d`!)!
    have hfilt : ∀ (f : FpVec p n → Fin p),
        fpSum hp0 low f = fpSum hp0 (allFinVecs p n) (fun v => if vecDeg v ≤ d then f v else fpZero p hp0) := by
      intro f
      have haux : ∀ (l : List (FpVec p n)),
          fpSum hp0 (l.filter (fun v => decide (vecDeg v ≤ d))) f =
          fpSum hp0 l (fun v => if vecDeg v ≤ d then f v else fpZero p hp0) := by
        intro l; induction l with
        | nil => rfl
        | cons u t ih =>
          simp only [List.filter_cons, fpSum]
          by_cases hu : vecDeg u ≤ d
          · simp [hu, fpSum, ih]
          · simp [hu, ih, zero_fpAdd hp0]
      exact haux (allFinVecs p n)
    -- Rewrite each of the 3 `L_i` sums as full triple sums over `allFinVecs p n`:
    have hS1 : fpSum hp0 L1 (fun s => fpMul (s.1 x) (s.2 y z)) =
        fpSum hp0 (allFinVecs p n) fun a => fpSum hp0 (allFinVecs p n) fun b => fpSum hp0 (allFinVecs p n) fun c =>
          if vecDeg a ≤ d then fpMul (prodIndCoeff hp1 a b c) (fpMul (evalMonom hp1 a x) (fpMul (evalMonom hp1 b y) (evalMonom hp1 c z)))
          else fpZero p hp0 := by
      dsimp only [L1]; rw [fpSum_map hp0, hfilt]
      refine fpSum_congr hp0 _ _ _ fun a _ => ?_
      by_cases ha : vecDeg a ≤ d
      · simp only [ha, ↓reduceIte]
        rw [← fpSum_mul_left hp0]
        refine fpSum_congr hp0 _ _ _ fun b _ => ?_
        rw [← fpSum_mul_left hp0]
        refine fpSum_congr hp0 _ _ _ fun c _ => ?_
        rw [← fpMul_assoc, fpMul_comm (evalMonom hp1 a x), fpMul_assoc]
      · simp only [ha, ↓reduceIte]
        rw [fpSum_congr hp0 _ _ (fun _ => fpZero p hp0) (fun _ _ => fpSum_zero hp0 _), fpSum_zero hp0]
    have hS2 : fpSum hp0 L2 (fun s => fpMul (s.1 y) (s.2 x z)) =
        fpSum hp0 (allFinVecs p n) fun a => fpSum hp0 (allFinVecs p n) fun b => fpSum hp0 (allFinVecs p n) fun c =>
          if ¬(vecDeg a ≤ d) ∧ vecDeg b ≤ d then
            fpMul (prodIndCoeff hp1 a b c) (fpMul (evalMonom hp1 a x) (fpMul (evalMonom hp1 b y) (evalMonom hp1 c z)))
          else fpZero p hp0 := by
      dsimp only [L2]; rw [fpSum_map hp0, hfilt]
      have hpull : ∀ b, (if vecDeg b ≤ d then
            fpMul (evalMonom hp1 b y) (fpSum hp0 (allFinVecs p n) fun a => fpSum hp0 (allFinVecs p n) fun c =>
              if vecDeg a ≤ d then fpZero p hp0
              else fpMul (prodIndCoeff hp1 a b c) (fpMul (evalMonom hp1 a x) (evalMonom hp1 c z))) else fpZero p hp0) =
          fpSum hp0 (allFinVecs p n) fun a => fpSum hp0 (allFinVecs p n) fun c =>
            if ¬(vecDeg a ≤ d) ∧ vecDeg b ≤ d then
              fpMul (prodIndCoeff hp1 a b c) (fpMul (evalMonom hp1 a x) (fpMul (evalMonom hp1 b y) (evalMonom hp1 c z)))
            else fpZero p hp0 := by
        intro b
        by_cases hb : vecDeg b ≤ d
        · simp only [hb, and_true, ↓reduceIte]
          rw [← fpSum_mul_left hp0]
          refine fpSum_congr hp0 _ _ _ fun a _ => ?_
          rw [← fpSum_mul_left hp0]
          refine fpSum_congr hp0 _ _ _ fun c _ => ?_
          by_cases ha : vecDeg a ≤ d
          · simp [ha, fpMul_zero hp0]
          · simp only [ha, not_false_eq_true, ↓reduceIte]
            rw [← fpMul_assoc, fpMul_comm (evalMonom hp1 b y), fpMul_assoc]; congr 1
            rw [← fpMul_assoc, fpMul_comm (evalMonom hp1 b y) (evalMonom hp1 a x), fpMul_assoc]
        · simp only [hb, and_false, ↓reduceIte]
          rw [fpSum_congr hp0 _ _ (fun _ => fpZero p hp0) (fun _ _ => fpSum_zero hp0 _), fpSum_zero hp0]
      rw [fpSum_congr hp0 _ _ _ (fun b _ => hpull b), fpSum_swap hp0]
    have hS3 : fpSum hp0 L3 (fun s => fpMul (s.1 z) (s.2 x y)) =
        fpSum hp0 (allFinVecs p n) fun a => fpSum hp0 (allFinVecs p n) fun b => fpSum hp0 (allFinVecs p n) fun c =>
          if ¬(vecDeg a ≤ d) ∧ ¬(vecDeg b ≤ d) ∧ vecDeg c ≤ d then
            fpMul (prodIndCoeff hp1 a b c) (fpMul (evalMonom hp1 a x) (fpMul (evalMonom hp1 b y) (evalMonom hp1 c z)))
          else fpZero p hp0 := by
      dsimp only [L3]; rw [fpSum_map hp0, hfilt]
      have hpull : ∀ c, (if vecDeg c ≤ d then
            fpMul (evalMonom hp1 c z) (fpSum hp0 (allFinVecs p n) fun a => fpSum hp0 (allFinVecs p n) fun b =>
              if vecDeg a ≤ d ∨ vecDeg b ≤ d then fpZero p hp0
              else fpMul (prodIndCoeff hp1 a b c) (fpMul (evalMonom hp1 a x) (evalMonom hp1 b y))) else fpZero p hp0) =
          fpSum hp0 (allFinVecs p n) fun a => fpSum hp0 (allFinVecs p n) fun b =>
            if ¬(vecDeg a ≤ d) ∧ ¬(vecDeg b ≤ d) ∧ vecDeg c ≤ d then
              fpMul (prodIndCoeff hp1 a b c) (fpMul (evalMonom hp1 a x) (fpMul (evalMonom hp1 b y) (evalMonom hp1 c z)))
            else fpZero p hp0 := by
        intro c
        by_cases hc : vecDeg c ≤ d
        · simp only [hc, and_true, ↓reduceIte]
          rw [← fpSum_mul_left hp0]
          refine fpSum_congr hp0 _ _ _ fun a _ => ?_
          rw [← fpSum_mul_left hp0]
          refine fpSum_congr hp0 _ _ _ fun b _ => ?_
          by_cases hab : vecDeg a ≤ d ∨ vecDeg b ≤ d
          · have hnot : ¬(¬vecDeg a ≤ d ∧ ¬vecDeg b ≤ d) := by rcases hab with h | h <;> simp [h]
            simp only [hab, hnot, ↓reduceIte, fpMul_zero hp0]
          · have hna : ¬vecDeg a ≤ d := fun h => hab (Or.inl h)
            have hnb : ¬vecDeg b ≤ d := fun h => hab (Or.inr h)
            simp only [hna, hnb, or_self, not_false_eq_true, and_self, ↓reduceIte]
            rw [fpMul_comm (evalMonom hp1 c z), fpMul_assoc, fpMul_assoc]
        · simp only [hc, and_false, ↓reduceIte]
          rw [fpSum_congr hp0 _ _ (fun _ => fpZero p hp0) (fun _ _ => fpSum_zero hp0 _), fpSum_zero hp0]
      rw [fpSum_congr hp0 _ _ _ (fun c _ => hpull c), fpSum_swap hp0]
      exact fpSum_congr hp0 _ _ _ (fun a _ => fpSum_swap hp0 ..)
    rw [hS1, hS2, hS3]
    have hadd3 : ∀ (F G : FpVec p n → FpVec p n → FpVec p n → Fin p),
        fpAdd (fpSum hp0 (allFinVecs p n) fun a => fpSum hp0 (allFinVecs p n) fun b => fpSum hp0 (allFinVecs p n) fun c => F a b c)
              (fpSum hp0 (allFinVecs p n) fun a => fpSum hp0 (allFinVecs p n) fun b => fpSum hp0 (allFinVecs p n) fun c => G a b c) =
        fpSum hp0 (allFinVecs p n) fun a => fpSum hp0 (allFinVecs p n) fun b => fpSum hp0 (allFinVecs p n) fun c => fpAdd (F a b c) (G a b c) := by
      intro F G
      rw [← fpSum_add hp0]
      refine fpSum_congr hp0 _ _ _ fun a _ => ?_
      rw [← fpSum_add hp0]
      refine fpSum_congr hp0 _ _ _ fun b _ => (fpSum_add hp0 ..).symm
    rw [hadd3, hadd3]
    refine fpSum_congr hp0 _ _ _ fun a _ => fpSum_congr hp0 _ _ _ fun b _ => fpSum_congr hp0 _ _ _ fun c _ => ?_
    by_cases ha : vecDeg a ≤ d
    · simp [ha, fpAdd_zero hp0]
    · by_cases hb : vecDeg b ≤ d
      · simp [ha, hb, zero_fpAdd hp0, fpAdd_zero hp0]
      · by_cases hc : vecDeg c ≤ d
        · simp [ha, hb, hc, zero_fpAdd hp0]
        · simp only [ha, hb, hc, and_false, ↓reduceIte, zero_fpAdd hp0]
          -- Since `vecDeg a > d, vecDeg b > d, vecDeg c > d`, `vecDeg a + vecDeg b + vecDeg c ≥ 3*d + 3 > (p-1)*n`,
          -- so `prodIndCoeff hp1 a b c = 0`!
          have h0 : (prodIndCoeff hp1 a b c).val = 0 := by
            by_cases h' : (prodIndCoeff hp1 a b c).val = 0
            · exact h'
            · exfalso; have hle := prodIndCoeff_deg_bound hp1 a b c h'
              dsimp only [d] at ha hb hc; omega
          rw [show prodIndCoeff hp1 a b c = fpZero p hp0 from Fin.ext h0, zero_fpMul hp0]

/-! ### Part 5: Elementary Bernoulli Generating-Function Bound & Uniform Exponential Decay (`∀ p ≥ 3`) -/

theorem bernoulli_nat (a : Nat) : ∀ k, 1 + k * a ≤ (1 + a) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := bernoulli_nat a k
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
    have h1 : (1 + k * a) * a = a + k * a * a := by rw [Nat.add_mul, Nat.one_mul]
    have h2 : (1 + k * a) * 1 + (1 + k * a) * a ≤ (1 + a) ^ k + (1 + a) ^ k * a := by
      have hm := Nat.mul_le_mul_right a ih
      omega
    have h3 : (k + 1) * a = k * a + a := by rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Strict monotonicity of `((p - 1)/p)^p`: `(p - 1)^p * (p + 1)^{p + 1} ≤ p^{2*p + 1}` for all `p ≥ 2`! -/
theorem one_sub_inv_pow_mono : ∀ p, 2 ≤ p → (p - 1) ^ p * (p + 1) ^ (p + 1) ≤ p ^ (2 * p + 1) := by
  intro p hp
  -- Apply Bernoulli to `(p^2)^p = ((p^2 - 1) + 1)^p`: wait — even cleaner:
  -- `((p - 1) * (p + 1)) = p^2 - 1`, so LHS = `(p^2 - 1)^p * (p + 1)`!
  -- Multiply both sides by `1`, and show `(p^2 - 1)^p * (p + 1) ≤ p^(2*p + 1)`!
  -- Wait: `(p^2)^p = ((p^2 - 1) + 1)^p ≥ (p^2 - 1)^p + p * (p^2 - 1)^(p - 1)` (binomial first 2 terms!)
  -- `= (p^2 - 1)^(p - 1) * (p^2 - 1 + p)`!
  -- Multiply by `p`: `p * (p^2)^p ≥ (p^2 - 1)^(p - 1) * (p^3 + p^2 - p) ≥ (p^2 - 1)^(p - 1) * (p^3 + p^2 - p - 1) = (p^2 - 1)^p * (p + 1)`!!
  have hbinom : ∀ (x k : Nat), 1 ≤ k → x ^ k + k * x ^ (k - 1) ≤ (x + 1) ^ k := by
    intro x k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _
      cases k with
      | zero => simp
      | succ r =>
        have hrec := ih (by omega)
        simp only [Nat.add_sub_cancel] at hrec ⊢
        rw [Nat.pow_succ (x + 1), Nat.mul_add, Nat.mul_one]
        have hm := Nat.mul_le_mul_right x hrec
        rw [Nat.add_mul, ← Nat.pow_succ, Nat.mul_assoc, ← Nat.pow_succ] at hm
        have hpos : x ^ (r + 1) ≤ (x + 1) ^ (r + 1) := Nat.pow_le_pow_left (by omega) _
        have hr2 : (r + 1 + 1) * x ^ (r + 1) = (r + 1) * x ^ (r + 1) + x ^ (r + 1) := by rw [Nat.add_mul, Nat.one_mul]
        change x ^ (r + 1 + 1) + (r + 1) * x ^ (r + 1) ≤ (x + 1) ^ (r + 1) * x at hm
        omega
  have h1 : (p - 1) * (p + 1) = p * p - 1 := by
    have : (p - 1) * (p + 1) + 1 = p * p := by
      have ha : (p - 1) * p + 1 * p = p * p := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hb : (p - 1) * (p + 1) = (p - 1) * p + (p - 1) := by rw [Nat.mul_add, Nat.mul_one]
      omega
    omega
  have h2 : (p * p - 1) ^ p + p * (p * p - 1) ^ (p - 1) ≤ (p * p) ^ p := by
    have hb := hbinom (p * p - 1) p (by omega)
    have hpp : p * p - 1 + 1 = p * p := by have : 4 ≤ p * p := Nat.mul_le_mul hp hp; omega
    rwa [hpp] at hb
  have h3 : (p * p - 1) ^ p * (p + 1) ≤ p * ((p * p - 1) ^ p + p * (p * p - 1) ^ (p - 1)) := by
    have hfac : (p * p - 1) ^ p = (p * p - 1) ^ (p - 1) * (p * p - 1) := by
      rw [← Nat.pow_succ]; congr 1; omega
    have h4 : (p * p - 1) * (p + 1) ≤ p * (p * p - 1 + p) := by
      have : 4 ≤ p * p := Nat.mul_le_mul hp hp
      have ha : (p * p - 1) * (p + 1) + 1 * (p + 1) = p * p * (p + 1) := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hb : p * (p * p - 1 + p) + p = p * (p * p + p) := by
        calc p * (p * p - 1 + p) + p = p * (p * p - 1 + p) + p * 1 := by rw [Nat.mul_one]
          _ = p * (p * p - 1 + p + 1) := (Nat.mul_add ..).symm
          _ = p * (p * p + p) := by congr 1; omega
      have hc : p * p * (p + 1) = p * (p * p + p) := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      omega
    have hm := Nat.mul_le_mul_left ((p * p - 1) ^ (p - 1)) h4
    rw [← Nat.mul_assoc, ← hfac] at hm
    have hrhs : (p * p - 1) ^ (p - 1) * (p * (p * p - 1 + p)) =
                p * ((p * p - 1) ^ p + p * (p * p - 1) ^ (p - 1)) := by
      rw [hfac, Nat.mul_add, Nat.mul_add]; grind
    omega
  have h4 := Nat.mul_le_mul_left p h2
  have hlhs : (p - 1) ^ p * (p + 1) ^ (p + 1) = (p * p - 1) ^ p * (p + 1) := by
    rw [Nat.pow_succ (p + 1), ← Nat.mul_assoc, ← Nat.mul_pow, h1]
  have hrhs : p * (p * p) ^ p = p ^ (2 * p + 1) := by
    have : p * p = p ^ 2 := by simp [Nat.pow_succ]
    rw [this, ← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]
  omega

theorem one_sub_inv_pow_ge_10 : ∀ p, 10 ≤ p → 348 * p ^ p ≤ 1000 * (p - 1) ^ p := by
  intro p hp
  have haux : ∀ k, 348 * (10 + k) ^ (10 + k) ≤ 1000 * (9 + k) ^ (10 + k) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      -- Use `one_sub_inv_pow_mono (10 + k)`: `(9 + k)^(10 + k) * (11 + k)^(11 + k) ≤ (10 + k)^(2*(10+k)+1)`!
      let q := 10 + k
      have hmono := one_sub_inv_pow_mono q (by omega)
      have hqm1 : q - 1 = 9 + k := by omega
      have hqp1 : q + 1 = 11 + k := by omega
      rw [hqm1, hqp1] at hmono
      -- Multiply `ih` by `(q + 1)^(q + 1)` and cancel `(9 + k)^q * q^q`? Better: multiply target by `q^q * (9+k)^q`!
      -- Actually from `ih`: `348 * q^q ≤ 1000 * (9+k)^q`, and from `hmono`: `(9+k)^q * (q+1)^(q+1) ≤ q^q * q^(q+1)`!
      -- Wait: `348 * (q+1)^(q+1) * (9+k)^q ≤ 348 * q^q * q^(q+1) ≤ 1000 * (9+k)^q * q^(q+1)`!!
      -- Cancel `(9 + k)^q > 0`!! OH HOW CLEAN!!
      have hpos : 0 < (9 + k) ^ q := Nat.pow_pos (by omega)
      have h2q : 2 * q + 1 = q + (q + 1) := by omega
      rw [h2q, Nat.pow_add q] at hmono
      have hstep1 : 348 * (q + 1) ^ (q + 1) * (9 + k) ^ q ≤ 348 * (q ^ q * q ^ (q + 1)) := by
        have hm := Nat.mul_le_mul_left 348 hmono
        have h11 : 11 + k = q + 1 := by dsimp only [q]; omega
        rw [h11] at hm
        calc 348 * (q + 1) ^ (q + 1) * (9 + k) ^ q = 348 * ((9 + k) ^ q * (q + 1) ^ (q + 1)) := by ac_rfl
          _ ≤ 348 * (q ^ q * q ^ (q + 1)) := hm
      have hstep2 : 348 * (q ^ q * q ^ (q + 1)) ≤ 1000 * q ^ (q + 1) * (9 + k) ^ q := by
        have := Nat.mul_le_mul_right (q ^ (q + 1)) ih
        grind
      have hfin := Nat.le_of_mul_le_mul_right (Nat.le_trans hstep1 hstep2) hpos
      have h1 : 10 + (k + 1) = q + 1 := by omega
      have h2 : 9 + (k + 1) = q := by omega
      rw [h1, h2]; exact hfin
  have hk := haux (p - 10)
  have h1 : 10 + (p - 10) = p := by omega
  have h2 : 9 + (p - 10) = p - 1 := by omega
  rw [h1, h2] at hk; exact hk

/-- **UNIVERSAL ALL-`p ≥ 3` ELLENBERG–GIJSWIJT BASE INEQUALITY (ZERO FLOATS, ZERO MATHLIB):**
    `5 * (p^p - (p - 1)^p)^3 ≤ 4 * (p - 1)^{p - 1} * p^{2*p + 1}` for EVERY `p ≥ 3`! -/
theorem all_p_eg_base_ineq : ∀ p, 3 ≤ p →
    5 * (p ^ p - (p - 1) ^ p) ^ 3 ≤ 4 * (p - 1) ^ (p - 1) * p ^ (2 * p + 1) := by
  intro p hp
  by_cases hsmall : p < 10
  · have hc : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hge10 : 10 ≤ p := by omega
    have h348 := one_sub_inv_pow_ge_10 p hge10
    have hle_pp : (p - 1) ^ p ≤ p ^ p := Nat.pow_le_pow_left (by omega) p
    have hdiff : 1000 * (p ^ p - (p - 1) ^ p) ≤ 652 * p ^ p := by
      rw [Nat.mul_sub_left_distrib]; omega
    have hcube := Nat.pow_le_pow_left hdiff 3
    rw [Nat.mul_pow, Nat.mul_pow] at hcube
    have hpm1_ge : 348 * p ^ (p - 1) ≤ 1000 * (p - 1) ^ (p - 1) := by
      have h1 : (p - 1) ^ p ≤ p * (p - 1) ^ (p - 1) := by
        have : p = (p - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_right _ (by omega)
      have h2 : 348 * (p ^ (p - 1) * p) ≤ 1000 * ((p - 1) ^ (p - 1) * p) := by
        have hp_eq : p ^ p = p ^ (p - 1) * p := by
          rw [← Nat.pow_succ]; congr 1; omega
        rw [hp_eq] at h348; grind
      exact Nat.le_of_mul_le_mul_right (by grind : (348 * p ^ (p - 1)) * p ≤ (1000 * (p - 1) ^ (p - 1)) * p) (by omega)
    have hnum : 5 * 652 ^ 3 ≤ 4 * 1000 ^ 2 * 348 := by decide
    have hpow3 : (p ^ p) ^ 3 = p ^ (p - 1) * p ^ (2 * p + 1) := by
      rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
    have hbig : 1000 ^ 3 * (5 * (p ^ p - (p - 1) ^ p) ^ 3) ≤
                1000 ^ 3 * (4 * (p - 1) ^ (p - 1) * p ^ (2 * p + 1)) := by
      calc 1000 ^ 3 * (5 * (p ^ p - (p - 1) ^ p) ^ 3)
          = 5 * (1000 ^ 3 * (p ^ p - (p - 1) ^ p) ^ 3) := by grind
        _ ≤ 5 * (652 ^ 3 * (p ^ p) ^ 3) := Nat.mul_le_mul_left 5 hcube
        _ = (5 * 652 ^ 3) * (p ^ (p - 1) * p ^ (2 * p + 1)) := by rw [hpow3]; grind
        _ ≤ (4 * 1000 ^ 2 * 348) * (p ^ (p - 1) * p ^ (2 * p + 1)) := Nat.mul_le_mul_right _ hnum
        _ = 4 * 1000 ^ 2 * (348 * p ^ (p - 1)) * p ^ (2 * p + 1) := by grind
        _ ≤ 4 * 1000 ^ 2 * (1000 * (p - 1) ^ (p - 1)) * p ^ (2 * p + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpm1_ge)
        _ = 1000 ^ 3 * (4 * (p - 1) ^ (p - 1) * p ^ (2 * p + 1)) := by
              have : 1000 ^ 2 * 1000 = 1000 ^ 3 := by decide
              grind
    exact Nat.le_of_mul_le_mul_left hbig (by decide)

/-- Exact generating-function upper bound on `capMonomCount p n` for ALL `p ≥ 2` and ALL `n`! -/
theorem capMonomCount_cube_le {p : Nat} (hp : 2 ≤ p) (n : Nat) :
    (capMonomCount p n) ^ 3 * (p - 1) ^ ((p - 1) * n) * p ^ (2 * (p - 1) * n) ≤
    (p ^ p - (p - 1) ^ p) ^ (3 * n) := by
  let d := ((p - 1) * n) / 3
  -- Define weight `W(e) := (p - 1)^(vecDeg e) * p^((p - 1)*n - vecDeg e)` for `e : FpVec p n`!
  let W : ∀ {m : Nat}, FpVec p m → Nat := fun {m} e => (p - 1) ^ (vecDeg e) * p ^ ((p - 1) * m - vecDeg e)
  have hdeg_le : ∀ {m : Nat} (e : FpVec p m), vecDeg e ≤ (p - 1) * m := by
    intro m; induction m with
    | zero => intro _; simp [vecDeg]
    | succ m ih =>
      intro e; simp only [vecDeg, Nat.mul_succ]
      have h0 := (e 0).isLt; have ht := ih (fun i => e i.succ); omega
  -- Exact telescoping 1D sum `∑_{j=0}^{p-1} (p-1)^j * p^(p-1-j) = p^p - (p-1)^p`!
  have h1D : ∀ (k : Nat) (hk : k ≤ p),
      ((List.range k).map (fun j => (p - 1) ^ j * p ^ (p - 1 - j))).sum + (p - 1) ^ k * p ^ (p - k) = p ^ p := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have hrec := ih (by omega)
      have hstep : (p - 1) ^ k * p ^ (p - 1 - k) + (p - 1) ^ (k + 1) * p ^ (p - (k + 1)) = (p - 1) ^ k * p ^ (p - k) := by
        have h1 : p - k = (p - 1 - k) + 1 := by omega
        have h2 : p - (k + 1) = p - 1 - k := by omega
        rw [h1, h2, Nat.pow_succ p, Nat.pow_succ (p - 1)]
        have h3 : (p - 1) ^ k * p ^ (p - 1 - k) + (p - 1) ^ k * (p - 1) * p ^ (p - 1 - k) =
                  (p - 1) ^ k * (1 + (p - 1)) * p ^ (p - 1 - k) := by grind
        rw [h3, show 1 + (p - 1) = p by omega]; grind
      omega
  have h1D_fin : ((List.finRange p).map (fun j : Fin p => (p - 1) ^ j.val * p ^ (p - 1 - j.val))).sum = p ^ p - (p - 1) ^ p := by
    have htop := h1D p (Nat.le_refl p)
    rw [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at htop
    have hmap : (List.finRange p).map (fun j : Fin p => (p - 1) ^ j.val * p ^ (p - 1 - j.val)) =
                (List.range p).map (fun j => (p - 1) ^ j * p ^ (p - 1 - j)) := by
      apply List.ext_getElem; simp
      intro i h1 h2; simp [List.getElem_finRange, List.getElem_range]
    rw [hmap]; omega
  -- Exact nD product sum: `∑_{e ∈ allFinVecs p n} W(e) = (p^p - (p-1)^p)^n`!
  have hnD : ∀ m, ((allFinVecs p m).map (fun e => W e)).sum = (p ^ p - (p - 1) ^ p) ^ m := by
    intro m; induction m with
    | zero => simp [allFinVecs, W, vecDeg]
    | succ m ih =>
      unfold allFinVecs
      have hfl : ∀ (cs : List (Fin p)),
          ((cs.flatMap fun c => (allFinVecs p m).map fun v =>
            (fun i : Fin (m + 1) => match i with | ⟨0, _⟩ => c | ⟨j + 1, hj⟩ => v ⟨j, Nat.lt_of_succ_lt_succ hj⟩)).map (fun e => W e)).sum =
          (cs.map (fun c => (p - 1) ^ c.val * p ^ (p - 1 - c.val))).sum * ((allFinVecs p m).map (fun e => W e)).sum := by
        intro cs; induction cs with
        | nil => simp
        | cons c t ihc =>
          rw [List.flatMap_cons, List.map_append, List.sum_append, ihc, List.map_cons, List.sum_cons, Nat.add_mul]
          congr 1
          rw [List.map_map]
          have hmul_sum : ∀ (l : List (FpVec p m)) (k : Nat) (f : FpVec p m → Nat),
              (l.map (fun v => k * f v)).sum = k * (l.map f).sum := by
            intro l k f; induction l with | nil => simp | cons _ _ ih' => simp [ih', Nat.mul_add]
          rw [← hmul_sum]
          congr 1; apply List.map_congr_left
          intro v _; dsimp only [Function.comp_def, W]
          have hv_deg : vecDeg (fun i : Fin (m + 1) => match i with | ⟨0, _⟩ => c | ⟨j + 1, hj⟩ => v ⟨j, Nat.lt_of_succ_lt_succ hj⟩) =
              c.val + vecDeg v := rfl
          rw [hv_deg]
          have hvle := hdeg_le v; have hclt := c.isLt
          have hexp : (p - 1) * (m + 1) - (c.val + vecDeg v) = (p - 1 - c.val) + ((p - 1) * m - vecDeg v) := by
            rw [Nat.mul_succ]; omega
          rw [Nat.pow_add, hexp, Nat.pow_add]; grind
      rw [hfl, h1D_fin, ih, Nat.pow_succ, Nat.mul_comm]
  -- Lower bound each `e ∈ lowDegVecs p n` by `(p - 1)^d * p^((p - 1)*n - d) ≤ W(e)`!
  have hlow_lb : ∀ e ∈ lowDegVecs p n, (p - 1) ^ d * p ^ ((p - 1) * n - d) ≤ W e := by
    intro e he
    have hde : vecDeg e ≤ d := of_decide_eq_true (List.mem_filter.mp he).2
    have hdle : d ≤ (p - 1) * n := by dsimp only [d]; omega
    dsimp only [W]
    have hsplit1 : (p - 1) ^ d = (p - 1) ^ (vecDeg e) * (p - 1) ^ (d - vecDeg e) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hsplit2 : p ^ ((p - 1) * n - vecDeg e) = p ^ (d - vecDeg e) * p ^ ((p - 1) * n - d) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hsplit1, hsplit2]
    have hmono : (p - 1) ^ (d - vecDeg e) ≤ p ^ (d - vecDeg e) := Nat.pow_le_pow_left (by omega) _
    have hm := Nat.mul_le_mul_left ((p - 1) ^ vecDeg e) (Nat.mul_le_mul_right (p ^ ((p - 1) * n - d)) hmono)
    grind
  have hfilt_le : ((lowDegVecs p n).map (fun e => W e)).sum ≤ ((allFinVecs p n).map (fun e => W e)).sum := by
    have haux : ∀ (l : List (FpVec p n)) (q : FpVec p n → Bool),
        ((l.filter q).map (fun e => W e)).sum ≤ (l.map (fun e => W e)).sum := by
      intro l q; induction l with
      | nil => simp
      | cons u t ih => simp only [List.filter_cons]; cases q u <;> simp <;> omega
    exact haux (allFinVecs p n) _
  have hconst_le : capMonomCount p n * ((p - 1) ^ d * p ^ ((p - 1) * n - d)) ≤ ((lowDegVecs p n).map (fun e => W e)).sum := by
    have haux : ∀ (l : List (FpVec p n)) (c : Nat), (∀ e ∈ l, c ≤ W e) → l.length * c ≤ (l.map (fun e => W e)).sum := by
      intro l c; induction l with
      | nil => intro _; simp
      | cons u t ih =>
        intro h; simp only [List.length_cons, Nat.add_mul, Nat.one_mul, List.map_cons, List.sum_cons]
        have h1 := h u (List.mem_cons_self ..); have h2 := ih (fun v hv => h v (List.mem_cons_of_mem _ hv)); omega
    exact haux (lowDegVecs p n) _ hlow_lb
  have h1 := Nat.le_trans hconst_le (Nat.le_trans hfilt_le (by rw [hnD n]; exact Nat.le_refl _))
  -- Cube `h1` and compare `(p - 1)^((p-1)*n) * p^(2*(p-1)*n) ≤ ((p-1)^d * p^((p-1)*n - d))^3`!
  have hcube := Nat.pow_le_pow_left h1 3
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hcube
  have h3d_le : 3 * d ≤ (p - 1) * n := by dsimp only [d]; omega
  have hdle : d ≤ (p - 1) * n := by dsimp only [d]; omega
  have hgap : (p - 1) ^ ((p - 1) * n) * p ^ (2 * (p - 1) * n) ≤ (p - 1) ^ (d * 3) * p ^ (((p - 1) * n - d) * 3) := by
    have hrem : (p - 1) * n = d * 3 + ((p - 1) * n - d * 3) := by omega
    have hrem2 : ((p - 1) * n - d) * 3 = ((p - 1) * n - d * 3) + 2 * (p - 1) * n := by
      rw [Nat.sub_mul]; have : 2 * (p - 1) * n = 2 * ((p - 1) * n) := Nat.mul_assoc ..; omega
    have hL : (p - 1) ^ ((p - 1) * n) = (p - 1) ^ (d * 3) * (p - 1) ^ ((p - 1) * n - d * 3) := by
      rw [← Nat.pow_add, ← hrem]
    have hR : p ^ (((p - 1) * n - d) * 3) = p ^ ((p - 1) * n - d * 3) * p ^ (2 * (p - 1) * n) := by
      rw [hrem2, Nat.pow_add]
    rw [hL, hR]
    have hmono : (p - 1) ^ ((p - 1) * n - d * 3) ≤ p ^ ((p - 1) * n - d * 3) := Nat.pow_le_pow_left (by omega) _
    have hm := Nat.mul_le_mul_left ((p - 1) ^ (d * 3)) (Nat.mul_le_mul_right (p ^ (2 * (p - 1) * n)) hmono)
    grind
  have hstep := Nat.mul_le_mul_left ((capMonomCount p n) ^ 3) hgap
  rw [Nat.mul_comm n 3] at hcube
  grind

/-- **UNCONDITIONAL ALL-ODD-PRIME ELLENBERG–GIJSWIJT EXPONENTIAL DECAY (`∀ p odd prime, ∀ n`):**
    For EVERY odd prime `p ≥ 3`, EVERY dimension `n`, and EVERY duplicate-free 3-AP-free `A ⊆ 𝔽_p^n`:
      `5^n · |A|³ ≤ 27 · 4^n · p^{3n}` (i.e. `|A| ≤ 3 · (0.9284 · p)^n ≪ p^n`)! -/
theorem ellenberg_gijswijt_all_odd_prime_exp {p : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1)
    (n : Nat) (A : List (FpVec p n)) (hnd : A.Nodup) (hfree : Is3APFreeFp (fun v => v ∈ A)) :
    5 ^ n * A.length ^ 3 ≤ 27 * 4 ^ n * p ^ (3 * n) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hex := ellenberg_gijswijt_all_odd_prime_exact hp hodd n A hnd hfree
  have hA3 : A.length ^ 3 ≤ 27 * (capMonomCount p n) ^ 3 := by
    have h := Nat.pow_le_pow_left hex 3
    rw [Nat.mul_pow, show (3 : Nat) ^ 3 = 27 by decide] at h; exact h
  have hbase := Nat.pow_le_pow_left (all_p_eg_base_ineq p hp3) n
  have hM := capMonomCount_cube_le (by omega : 2 ≤ p) n
  let W := (p - 1) ^ ((p - 1) * n) * p ^ (2 * (p - 1) * n)
  have hWpos : 0 < W := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hM5 : (5 ^ n * (capMonomCount p n) ^ 3) * W ≤ (4 ^ n * p ^ (3 * n)) * W := by
    calc (5 ^ n * (capMonomCount p n) ^ 3) * W
        = 5 ^ n * ((capMonomCount p n) ^ 3 * (p - 1) ^ ((p - 1) * n) * p ^ (2 * (p - 1) * n)) := by dsimp only [W]; grind
      _ ≤ 5 ^ n * (p ^ p - (p - 1) ^ p) ^ (3 * n) := Nat.mul_le_mul_left _ hM
      _ = (5 * (p ^ p - (p - 1) ^ p) ^ 3) ^ n := by rw [Nat.mul_pow, ← Nat.pow_mul]
      _ ≤ (4 * (p - 1) ^ (p - 1) * p ^ (2 * p + 1)) ^ n := hbase
      _ = (4 ^ n * p ^ (3 * n)) * W := by
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
          have hp_split : p ^ ((2 * p + 1) * n) = p ^ (3 * n) * p ^ (2 * (p - 1) * n) := by
            rw [← Nat.pow_add]; congr 1
            have : 2 * (p - 1) + 3 = 2 * p + 1 := by omega
            rw [← Nat.add_mul, Nat.add_comm 3, this]
          rw [hp_split]; dsimp only [W]; grind
  have hM5' := Nat.le_of_mul_le_mul_right hM5 hWpos
  calc 5 ^ n * A.length ^ 3
      ≤ 5 ^ n * (27 * (capMonomCount p n) ^ 3) := Nat.mul_le_mul_left _ hA3
    _ = 27 * (5 ^ n * (capMonomCount p n) ^ 3) := by grind
    _ ≤ 27 * (4 ^ n * p ^ (3 * n)) := Nat.mul_le_mul_left 27 hM5'
    _ = 27 * 4 ^ n * p ^ (3 * n) := by grind

/-! ### Part 6: Universal Composite `(ℤ/(m·p)ℤ)ⁿ`, `(ℤ/2pℤ)ⁿ` CRT, & Product-Group `(ℤ/(p·q)ℤ)ⁿ` Transfer (`M18`, `F10`, `B01`) -/

abbrev ZModVec (M n : Nat) := Fin n → Fin M

def zmAdd {M n : Nat} (hM : 0 < M) (x y : ZModVec M n) : ZModVec M n :=
  fun i => ⟨((x i).val + (y i).val) % M, Nat.mod_lt _ hM⟩

def zmScale {M n : Nat} (hM : 0 < M) (t : Nat) (d : ZModVec M n) : ZModVec M n :=
  fun i => ⟨(t * (d i).val) % M, Nat.mod_lt _ hM⟩

def zmTerm {M n : Nat} (hM : 0 < M) (x d : ZModVec M n) (t : Nat) : ZModVec M n :=
  zmAdd hM x (zmScale hM t d)

def Is3APFreeZMod {M n : Nat} (hM : 0 < M) (A : ZModVec M n → Bool) : Prop :=
  ∀ x d : ZModVec M n, d ≠ (fun _ => ⟨0, hM⟩) →
    ¬ (A x = true ∧ A (zmTerm hM x d 1) = true ∧ A (zmTerm hM x d 2) = true)

def ProperKAPFree {M n : Nat} (hM : 0 < M) (k : Nat) (A : ZModVec M n → Bool) : Prop :=
  ∀ x d : ZModVec M n,
    (∀ t < k, A (zmTerm hM x d t) = true) →
    (∀ t1 t2, t1 < k → t2 < k → t1 ≠ t2 → zmTerm hM x d t1 ≠ zmTerm hM x d t2) → False

/-- **THEOREM M18-1 (UNCONDITIONAL ALL-COMPOSITE `(ℤ/(m·p)ℤ)ⁿ` 3-AP EXPONENTIAL DECAY):**
    For EVERY `m ≥ 1`, EVERY odd prime `p ≥ 3`, EVERY dimension `n`, and EVERY 3-AP-free
    subset `A ⊆ (ℤ/(m·p)ℤ)ⁿ` (simultaneously covering ALL `(ℤ/2pℤ)ⁿ`, `(ℤ/3mℤ)ⁿ`, `(ℤ/5mℤ)ⁿ`,
    `(ℤ/pqℤ)ⁿ`, and EVERY composite modulus with an odd prime factor!):
      `5^n · |A|³ ≤ 27 · 4^n · (m · p)^{3n}` (`|A| / (m·p)^n ≤ 3 · 0.9284^n`)! -/
theorem composite_mp_3ap_unconditional_exp_decay {m p : Nat} (hm : 0 < m)
    (hp : IsPrimeNat p) (hodd : p % 2 = 1) (n : Nat)
    (A : ZModVec (m * p) n → Bool) (hfree : Is3APFreeZMod (Nat.mul_pos hm (by have := hp.1; omega)) A) :
    5 ^ n * ((allFinVecs (m * p) n).countP A) ^ 3 ≤ 27 * 4 ^ n * (m * p) ^ (3 * n) := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hmp : 0 < m * p := Nat.mul_pos hm hp0
  -- Partition `(ℤ/(m·p)ℤ)^n` into the `m^n` cosets `c + m · v` (`c ∈ {0..m-1}^n`, `v ∈ 𝔽_p^n`)!
  let lift (c : ZModVec m n) (v : FpVec p n) : ZModVec (m * p) n :=
    fun i => ⟨(c i).val + m * (v i).val, by
      have hc := (c i).isLt; have hv := (v i).isLt
      have : m * (v i).val + m ≤ m * p := by
        rw [show m * (v i).val + m = m * ((v i).val + 1) by rw [Nat.mul_add, Nat.mul_one]]
        exact Nat.mul_le_mul_left m hv
      omega⟩
  have hlift_inj : ∀ c1 c2 v1 v2, lift c1 v1 = lift c2 v2 → c1 = c2 ∧ v1 = v2 := by
    intro c1 c2 v1 v2 hEq
    constructor
    · funext i
      have hi := congrArg Fin.val (congrFun hEq i)
      dsimp only [lift] at hi
      have h1 : ((c1 i).val + m * (v1 i).val) % m = (c1 i).val := by
        rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (c1 i).isLt]
      have h2 : ((c2 i).val + m * (v2 i).val) % m = (c2 i).val := by
        rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (c2 i).isLt]
      exact Fin.ext (by rw [← h1, hi, h2])
    · funext i
      have hi := congrArg Fin.val (congrFun hEq i)
      dsimp only [lift] at hi
      have h1 : ((c1 i).val + m * (v1 i).val) / m = (v1 i).val := by
        rw [Nat.add_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (c1 i).isLt, Nat.add_zero]
      have h2 : ((c2 i).val + m * (v2 i).val) / m = (v2 i).val := by
        rw [Nat.add_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (c2 i).isLt, Nat.add_zero]
      exact Fin.ext (by rw [← h1, hi, h2])
  -- Each coset `A_c := {v ∈ 𝔽_p^n : A (lift c v) = true}` is 3-AP-free in `𝔽_p^n`!
  have hcoset_free : ∀ c : ZModVec m n,
      Is3APFreeFp (fun v => v ∈ (allFinVecs p n).filter (fun v => A (lift c v))) := by
    intro c x y z hx hy hz hmid
    by_cases hxy : x = y
    · exact hxy
    · exfalso
      have hAx := (List.mem_filter.mp hx).2
      have hAy := (List.mem_filter.mp hy).2
      have hAz := (List.mem_filter.mp hz).2
      -- Step `d_fp = z - x` in `𝔽_p^n`, lifted to `d = m * d_fp` in `(ℤ/(m·p)ℤ)^n`!
      let d_fp : FpVec p n := fun i => fpSub (z i) (x i)
      let d : ZModVec (m * p) n := fun i => ⟨m * (d_fp i).val, Nat.mul_lt_mul_of_pos_left (d_fp i).isLt hm⟩
      have hd_nz : d ≠ (fun _ => ⟨0, hmp⟩) := by
        intro hd0; apply hxy; funext i
        have hi := congrArg Fin.val (congrFun hd0 i)
        dsimp only [d] at hi
        have hdf0 : (d_fp i).val = 0 := by
          by_cases h : (d_fp i).val = 0; exact h
          exfalso; have := Nat.mul_pos hm (Nat.pos_of_ne_zero h); omega
        have hxz : x i = z i := by
          have h1 : fpSub (z i) (x i) = fpZero p hp0 := Fin.ext hdf0
          have h2 := congrArg (fun u => fpAdd u (x i)) h1
          unfold fpSub at h2
          rw [fpAdd_assoc, fpAdd_comm (fpNeg (x i)), fpAdd_neg hp0, fpAdd_zero hp0, zero_fpAdd hp0] at h2
          exact h2.symm
        have h2 := hmid i
        rw [hxz] at h2
        have h3 := congrArg (fun u => fpAdd (fpNeg (z i)) u) h2
        rw [← fpAdd_assoc, ← fpAdd_assoc, fpAdd_comm (fpNeg (z i)), fpAdd_neg hp0, zero_fpAdd hp0, zero_fpAdd hp0] at h3
        rw [hxz, h3]
      have ht1 : zmTerm hmp (lift c x) d 1 = lift c z := by
        funext i; apply Fin.ext
        simp only [zmTerm, zmAdd, zmScale, lift, d, Nat.one_mul]
        have hadd : ((x i).val + (d_fp i).val) % p = (z i).val := by
          have h1 : fpAdd (x i) (d_fp i) = z i := by
            dsimp only [d_fp]; unfold fpSub
            rw [fpAdd_comm, fpAdd_assoc, fpAdd_comm (fpNeg (x i)), fpAdd_neg hp0, fpAdd_zero hp0]
          exact congrArg Fin.val h1
        have hdm := Nat.div_add_mod ((x i).val + (d_fp i).val) p
        have hrew : (c i).val + m * (x i).val + (m * (d_fp i).val) % (m * p) =
                    (c i).val + m * (z i).val + ((x i).val + (d_fp i).val) / p * (m * p) := by
          rw [Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left (d_fp i).isLt hm)]
          have : m * (x i).val + m * (d_fp i).val = m * ((x i).val + (d_fp i).val) := (Nat.mul_add ..).symm
          rw [← hadd]; grind
        rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
        have hc := (c i).isLt; have hzi := (z i).isLt
        have : m * (z i).val + m ≤ m * p := by
          rw [show m * (z i).val + m = m * ((z i).val + 1) by rw [Nat.mul_add, Nat.mul_one]]
          exact Nat.mul_le_mul_left m hzi
        omega
      have ht2 : zmTerm hmp (lift c x) d 2 = lift c y := by
        funext i; apply Fin.ext
        simp only [zmTerm, zmAdd, zmScale, lift, d]
        have hadd : ((x i).val + 2 * (d_fp i).val) % p = (y i).val := by
          have h1 : fpAdd (x i) (fpAdd (d_fp i) (d_fp i)) = y i := by
            dsimp only [d_fp]; unfold fpSub
            have hx1 : fpAdd (x i) (fpAdd (fpAdd (z i) (fpNeg (x i))) (fpAdd (z i) (fpNeg (x i)))) =
                       fpAdd (fpAdd (z i) (z i)) (fpNeg (x i)) := by
              rw [← fpAdd_assoc, fpAdd_comm (x i), fpAdd_assoc (z i), fpAdd_comm (fpNeg (x i)),
                  fpAdd_neg hp0, fpAdd_zero hp0, ← fpAdd_assoc]
            rw [hx1, ← hmid i, fpAdd_comm (x i), fpAdd_assoc, fpAdd_neg hp0, fpAdd_zero hp0]
          have h2 := congrArg Fin.val h1
          simp only [fpAdd] at h2
          rw [Nat.add_mod_mod] at h2
          rw [Nat.two_mul]; exact h2
        have hmod2 : ((c i).val + m * (x i).val + (2 * (m * (d_fp i).val)) % (m * p)) % (m * p) =
                     ((c i).val + m * ((x i).val + 2 * (d_fp i).val)) % (m * p) := by
          rw [Nat.add_mod_mod]; congr 1; grind
        rw [hmod2]
        have hdm := Nat.div_add_mod ((x i).val + 2 * (d_fp i).val) p
        have hrew : (c i).val + m * ((x i).val + 2 * (d_fp i).val) =
                    (c i).val + m * (y i).val + ((x i).val + 2 * (d_fp i).val) / p * (m * p) := by
          rw [← hadd]; grind
        rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
        have hc := (c i).isLt; have hyi := (y i).isLt
        have : m * (y i).val + m ≤ m * p := by
          rw [show m * (y i).val + m = m * ((y i).val + 1) by rw [Nat.mul_add, Nat.mul_one]]
          exact Nat.mul_le_mul_left m hyi
        omega
      exact hfree (lift c x) d hd_nz ⟨hAx, ht1 ▸ hAz, ht2 ▸ hAy⟩
  -- Every coset has size `≤ 3 * capMonomCount p n`, so total `|A| ≤ m^n * (3 * capMonomCount p n)`!
  -- Show `(allFinVecs (m*p) n).countP A ≤ m^n * (3 * capMonomCount p n)` via injection into `flatMap`!
  let L_all := (allFinVecs m n).flatMap (fun c => ((allFinVecs p n).filter (fun v => A (lift c v))).map (lift c))
  have hsub : ∀ z ∈ (allFinVecs (m * p) n).filter A, z ∈ L_all := by
    intro z hz
    have hAz := (List.mem_filter.mp hz).2
    let c : ZModVec m n := fun i => ⟨(z i).val % m, Nat.mod_lt _ hm⟩
    let v : FpVec p n := fun i => ⟨(z i).val / m, Nat.div_lt_of_lt_mul (by have := (z i).isLt; omega)⟩
    have hcv : lift c v = z := by
      funext i; apply Fin.ext; dsimp only [lift, c, v]; exact Nat.mod_add_div (z i).val m
    rw [List.mem_flatMap]
    refine ⟨c, allFinVecs_mem m n c, List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨allFinVecs_mem p n v, hcv ▸ hAz⟩, hcv⟩⟩
  have hlen_le := nodup_length_le_of_subset ((allFinVecs_nodup (m * p) n).filter A) hsub
  have hL_le : L_all.length ≤ m ^ n * (3 * capMonomCount p n) := by
    have haux : ∀ (cs : List (ZModVec m n)),
        (cs.flatMap (fun c => ((allFinVecs p n).filter (fun v => A (lift c v))).map (lift c))).length ≤
        cs.length * (3 * capMonomCount p n) := by
      intro cs; induction cs with
      | nil => simp
      | cons c t ih =>
        rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.add_mul, Nat.one_mul]
        have h1 := ellenberg_gijswijt_all_odd_prime_exact hp hodd n _ ((allFinVecs_nodup p n).filter _) (hcoset_free c)
        omega
    have h := haux (allFinVecs m n); rwa [allFinVecs_length m n] at h
  have hcnt : (allFinVecs (m * p) n).countP A = ((allFinVecs (m * p) n).filter A).length := by
    have haux : ∀ {α : Type} (l : List α) (q : α → Bool), l.countP q = (l.filter q).length := by
      intro α l q; induction l with | nil => rfl | cons x t ih => simp only [List.countP_cons, List.filter_cons]; cases q x <;> simp [ih]
    exact haux _ _
  have hcard_le : (allFinVecs (m * p) n).countP A ≤ m ^ n * (3 * capMonomCount p n) := by omega
  -- Cube and apply `all_p_eg_base_ineq` + `capMonomCount_cube_le`!
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hbase := Nat.pow_le_pow_left (all_p_eg_base_ineq p hp3) n
  have hM := capMonomCount_cube_le (by omega : 2 ≤ p) n
  let W := (p - 1) ^ ((p - 1) * n) * p ^ (2 * (p - 1) * n)
  have hWpos : 0 < W := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hM5 : (5 ^ n * (capMonomCount p n) ^ 3) * W ≤ (4 ^ n * p ^ (3 * n)) * W := by
    calc (5 ^ n * (capMonomCount p n) ^ 3) * W
        = 5 ^ n * ((capMonomCount p n) ^ 3 * (p - 1) ^ ((p - 1) * n) * p ^ (2 * (p - 1) * n)) := by dsimp only [W]; grind
      _ ≤ 5 ^ n * (p ^ p - (p - 1) ^ p) ^ (3 * n) := Nat.mul_le_mul_left _ hM
      _ = (5 * (p ^ p - (p - 1) ^ p) ^ 3) ^ n := by rw [Nat.mul_pow, ← Nat.pow_mul]
      _ ≤ (4 * (p - 1) ^ (p - 1) * p ^ (2 * p + 1)) ^ n := hbase
      _ = (4 ^ n * p ^ (3 * n)) * W := by
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
          have hp_split : p ^ ((2 * p + 1) * n) = p ^ (3 * n) * p ^ (2 * (p - 1) * n) := by
            rw [← Nat.pow_add]; congr 1
            have : 2 * (p - 1) + 3 = 2 * p + 1 := by omega
            rw [← Nat.add_mul, Nat.add_comm 3, this]
          rw [hp_split]; dsimp only [W]; grind
  have hM5' := Nat.le_of_mul_le_mul_right hM5 hWpos
  have hcube := Nat.pow_le_pow_left hcard_le 3
  rw [Nat.mul_pow, Nat.mul_pow, show (3 : Nat) ^ 3 = 27 by decide, ← Nat.pow_mul, Nat.mul_comm n 3] at hcube
  calc 5 ^ n * ((allFinVecs (m * p) n).countP A) ^ 3
      ≤ 5 ^ n * (m ^ (3 * n) * (27 * (capMonomCount p n) ^ 3)) := Nat.mul_le_mul_left _ hcube
    _ = 27 * m ^ (3 * n) * (5 ^ n * (capMonomCount p n) ^ 3) := by grind
    _ ≤ 27 * m ^ (3 * n) * (4 ^ n * p ^ (3 * n)) := Nat.mul_le_mul_left _ hM5'
    _ = 27 * 4 ^ n * (m * p) ^ (3 * n) := by rw [Nat.mul_pow]; grind

/-- **COROLLARY (`(ℤ/2pℤ)ⁿ` ALL-ODD-PRIME 3-AP EXPONENTIAL DECAY):**
    Unconditional all-dimension exponential decay in `(ℤ/2pℤ)ⁿ` for EVERY odd prime `p ≥ 3`! -/
theorem z2p_3ap_unconditional_exp_decay {p : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1) (n : Nat)
    (A : ZModVec (2 * p) n → Bool) (hfree : Is3APFreeZMod (by have := hp.1; omega) A) :
    5 ^ n * ((allFinVecs (2 * p) n).countP A) ^ 3 ≤ 27 * 4 ^ n * (2 * p) ^ (3 * n) :=
  composite_mp_3ap_unconditional_exp_decay (by decide : 0 < 2) hp hodd n A hfree

/-- Explicit all-odd-`p` CRT isomorphism `(ℤ/2pℤ)ⁿ ≅ 𝔽_2^n × 𝔽_p^n`:
    `crt2p(a, b) = (p * a + (p + 1) * b) % (2 * p)` (requires ZERO modular inversions!). -/
def crt2pCoord {p : Nat} (hp : 0 < p) (a : Fin 2) (b : Fin p) : Fin (2 * p) :=
  ⟨(p * a.val + (p + 1) * b.val) % (2 * p), Nat.mod_lt _ (by omega)⟩

def crt2p {p n : Nat} (hp : 0 < p) (a : ZModVec 2 n) (b : FpVec p n) : ZModVec (2 * p) n :=
  fun i => crt2pCoord hp (a i) (b i)

theorem crt2pCoord_proj {p : Nat} (hp : 0 < p) (hodd : p % 2 = 1) (a : Fin 2) (b : Fin p) :
    (crt2pCoord hp a b).val % 2 = a.val ∧ (crt2pCoord hp a b).val % p = b.val := by
  unfold crt2pCoord
  have h2dvd : 2 ∣ 2 * p := Nat.dvd_mul_right 2 p
  have hpdvd : p ∣ 2 * p := Nat.dvd_mul_left p 2
  constructor
  · rw [Nat.mod_mod_of_dvd _ h2dvd, Nat.add_mod, Nat.mul_mod p, hodd, Nat.one_mul,
        Nat.mul_mod (p + 1), show (p + 1) % 2 = 0 by omega, Nat.zero_mul, Nat.zero_mod,
        Nat.add_zero, Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt a.isLt]
  · rw [Nat.mod_mod_of_dvd _ hpdvd, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add,
        Nat.mod_mod, Nat.mul_mod (p + 1), show (p + 1) % p = 1 % p by rw [Nat.add_comm, Nat.add_mod_right],
        ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt b.isLt]

theorem crt2p_inj {p n : Nat} (hp : 0 < p) (hodd : p % 2 = 1)
    {a1 a2 : ZModVec 2 n} {b1 b2 : FpVec p n} (h : crt2p hp a1 b1 = crt2p hp a2 b2) :
    a1 = a2 ∧ b1 = b2 := by
  constructor <;> funext i <;> apply Fin.ext
  · have h1 := (crt2pCoord_proj hp hodd (a1 i) (b1 i)).1
    have h2 := (crt2pCoord_proj hp hodd (a2 i) (b2 i)).1
    have hi := congrArg Fin.val (congrFun h i)
    rw [← h1, ← h2]; exact congrArg (· % 2) hi
  · have h1 := (crt2pCoord_proj hp hodd (a1 i) (b1 i)).2
    have h2 := (crt2pCoord_proj hp hodd (a2 i) (b2 i)).2
    have hi := congrArg Fin.val (congrFun h i)
    rw [← h1, ← h2]; exact congrArg (· % p) hi

/-- **THEOREM M18-2 (ALL-ODD-PRIME `(ℤ/2pℤ)ⁿ` PROPER `k`-AP CRT FIBER REDUCTION, `∀ p odd prime, ∀ k ≤ p`):**
    If `A ⊆ (ℤ/2pℤ)ⁿ` avoids proper `k`-APs (`3 ≤ k ≤ p`), then for EVERY pair of distinct
    `a ≠ a' ∈ 𝔽_2^n`, the fiber intersection `A_a ∩ A_{a'} ⊆ 𝔽_p^n` avoids all nontrivial `k`-APs! -/
theorem z2p_crt_proper_kap_fiber_reduction {p n k : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1)
    (hk : k ≤ p) (A : ZModVec (2 * p) n → Bool)
    (hfree : ProperKAPFree (by have := hp.1; omega) k A)
    (a a' : ZModVec 2 n) :
    ∀ x d : FpVec p n, d ≠ (fun _ => ⟨0, by have := hp.1; omega⟩) →
      ¬ (∀ t < k,
          let pt : FpVec p n := fun i => ⟨((x i).val + t * (d i).val) % p, Nat.mod_lt _ (by have := hp.1; omega)⟩
          A (crt2p (by have := hp.1; omega) a pt) = true ∧ A (crt2p (by have := hp.1; omega) a' pt) = true) := by
  have hp0 : 0 < p := by have := hp.1; omega
  have h2p : 0 < 2 * p := by omega
  intro x d hdnz hall
  let d2 : ZModVec 2 n := fun i => ⟨((a' i).val + (a i).val) % 2, Nat.mod_lt _ (by decide)⟩
  let x0 : ZModVec (2 * p) n := crt2p hp0 a x
  let d0 : ZModVec (2 * p) n := crt2p hp0 d2 d
  -- Term `t` of `x0 + t * d0` in `(ℤ/2pℤ)^n` equals `crt2p (if t%2=0 then a else a') (x + t*d)`!
  have hterm : ∀ t : Nat,
      zmTerm h2p x0 d0 t =
      crt2p hp0 (if t % 2 = 0 then a else a')
        (fun i => ⟨((x i).val + t * (d i).val) % p, Nat.mod_lt _ hp0⟩) := by
    intro t; funext i
    -- Prove equality in `Fin (2*p)` by CRT (equal mod 2 AND mod p)!
    have hcrt_uniq : ∀ u v : Fin (2 * p), u.val % 2 = v.val % 2 → u.val % p = v.val % p → u = v := by
      intro u v h2 hp'
      apply Fin.ext
      -- Since `p` is odd, `2 ∣ (u - v)` and `p ∣ (u - v)` implies `2 * p ∣ (u - v)`!
      have haux : ∀ r s : Nat, r < 2 * p → s < 2 * p → s ≤ r → r % 2 = s % 2 → r % p = s % p → r = s := by
        intro r s hr hs hle h2e hpe
        have hd2 : 2 ∣ r - s := by omega
        have hdp : p ∣ r - s := by
          have hsub : (r - s) % p = 0 := by
            have h1 : (r - s + s) % p = s % p := by rw [Nat.sub_add_cancel hle, hpe]
            have h2' : ((r - s) % p + s) % p = (0 + s) % p := by
              rw [Nat.add_mod ((r - s) % p), Nat.mod_mod, ← Nat.add_mod, h1, Nat.zero_add]
            exact mod_add_cancel_right hp0 (Nat.mod_lt _ hp0) hp0 h2'
          exact Nat.dvd_of_mod_eq_zero hsub
        have hcop : Nat.Coprime 2 p := by
          unfold Nat.Coprime
          have hg := Nat.gcd_dvd_left 2 p
          have hle2 : Nat.gcd 2 p ≤ 2 := Nat.le_of_dvd (by decide) hg
          have hg0 : Nat.gcd 2 p ≠ 0 := by intro h0; rw [h0] at hg; simp at hg
          have hg2 : Nat.gcd 2 p ≠ 2 := by
            intro h2'; have : 2 ∣ p := h2' ▸ Nat.gcd_dvd_right 2 p; omega
          omega
        have hd2p : 2 * p ∣ r - s := hcop.mul_dvd_of_dvd_of_dvd hd2 hdp
        rcases hd2p with ⟨q, hq⟩
        cases q with | zero => omega | succ q' => have : 2 * p * (q' + 1) = 2 * p * q' + 2 * p := Nat.mul_succ ..; omega
      rcases Nat.le_total u.val v.val with h | h
      · exact (haux v.val u.val v.isLt u.isLt h h2.symm hp'.symm).symm
      · exact haux u.val v.val u.isLt v.isLt h h2 hp'
    apply hcrt_uniq
    · -- Mod 2 check:
      have h2dvd : 2 ∣ 2 * p := Nat.dvd_mul_right 2 p
      have hL : (zmTerm h2p x0 d0 t i).val % 2 = ((a i).val + t * ((a' i).val + (a i).val)) % 2 := by
        simp only [zmTerm, zmAdd, zmScale, x0, d0, crt2p]
        rw [Nat.mod_mod_of_dvd _ h2dvd, Nat.add_mod, (crt2pCoord_proj hp0 hodd (a i) (x i)).1,
            Nat.mod_mod_of_dvd _ h2dvd, Nat.mul_mod, (crt2pCoord_proj hp0 hodd (d2 i) (d i)).1]
        dsimp only [d2]; rw [Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.add_mod_mod]
      have hR : (crt2p hp0 (if t % 2 = 0 then a else a') (fun i => ⟨((x i).val + t * (d i).val) % p, Nat.mod_lt _ hp0⟩) i).val % 2 =
                ((if t % 2 = 0 then a else a') i).val :=
        (crt2pCoord_proj hp0 hodd ..).1
      rw [hL, hR]
      have ha_lt := (a i).isLt; have ha'_lt := (a' i).isLt
      by_cases ht : t % 2 = 0
      · simp only [ht, ↓reduceIte]
        rw [Nat.add_mod, Nat.mul_mod t, ht, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ha_lt]
      · simp only [ht, ↓reduceIte]
        have ht1 : t % 2 = 1 := by omega
        rw [Nat.add_mod, Nat.mul_mod t, ht1, Nat.one_mul, Nat.mod_mod, ← Nat.add_mod]
        omega
    · -- Mod p check:
      have hpdvd : p ∣ 2 * p := Nat.dvd_mul_left p 2
      have hL : (zmTerm h2p x0 d0 t i).val % p = ((x i).val + t * (d i).val) % p := by
        simp only [zmTerm, zmAdd, zmScale, x0, d0, crt2p]
        rw [Nat.mod_mod_of_dvd _ hpdvd, Nat.add_mod, (crt2pCoord_proj hp0 hodd (a i) (x i)).2,
            Nat.mod_mod_of_dvd _ hpdvd, Nat.mul_mod, (crt2pCoord_proj hp0 hodd (d2 i) (d i)).2,
            Nat.mod_mul_mod, Nat.add_mod_mod]
      have hR : (crt2p hp0 (if t % 2 = 0 then a else a') (fun i => ⟨((x i).val + t * (d i).val) % p, Nat.mod_lt _ hp0⟩) i).val % p =
                ((x i).val + t * (d i).val) % p :=
        (crt2pCoord_proj hp0 hodd ..).2
      rw [hL, hR]
  apply hfree x0 d0
  · intro t ht
    rw [hterm t]
    by_cases hte : t % 2 = 0
    · simp only [hte, ↓reduceIte]; exact (hall t ht).1
    · simp only [hte, ↓reduceIte]; exact (hall t ht).2
  · intro t1 t2 ht1 ht2 hne heq
    rw [hterm t1, hterm t2] at heq
    have hfp := (crt2p_inj hp0 hodd heq).2
    -- Since `d ≠ 0`, pick coordinate `i` with `(d i).val ≠ 0`; `(x_i + t1 d_i) ≡ (x_i + t2 d_i) mod p` forces `t1 = t2`!
    have hex : ∃ i : Fin n, (d i).val ≠ 0 := by
      apply Classical.byContradiction; intro hno
      apply hdnz; funext i; apply Fin.ext
      by_cases h0 : (d i).val = 0; exact h0; exact False.elim (hno ⟨i, h0⟩)
    obtain ⟨i, hdi⟩ := hex
    have hi := congrArg Fin.val (congrFun hfp i)
    have hcancel := mod_add_cancel_right hp0 (Nat.mod_lt (t1 * (d i).val) hp0) (Nat.mod_lt (t2 * (d i).val) hp0) (z := (x i).val) (by
      rw [Nat.mod_add_mod, Nat.add_comm (t1 * (d i).val), Nat.mod_add_mod, Nat.add_comm (t2 * (d i).val)]
      exact hi)
    rw [Nat.mul_comm t1, Nat.mul_comm t2] at hcancel
    have hdi0 : (d i).val % p ≠ 0 := by rw [Nat.mod_eq_of_lt (d i).isLt]; exact hdi
    exact hne (prime_mul_cancel_left hp hdi0 (by omega) (by omega) hcancel)

/-- **THEOREM M18-3 (UNIVERSAL PRODUCT-GROUP `(ℤ/(p·q)ℤ)ⁿ` CAP / PROPER `k`-AP FIBER TRANSFER):**
    For EVERY `p, q ≥ 2`, EVERY `n`, EVERY `k`, and EVERY proper `k`-AP-free `A ⊆ (ℤ/(p·q)ℤ)ⁿ`:
    if every proper `k`-AP-free subset of `(ℤ/qℤ)ⁿ` has size `≤ B_q`, then `|A| ≤ p^n · B_q`!
    (Immediately transfers bounds across `(ℤ/15ℤ)ⁿ`, `(ℤ/21ℤ)ⁿ`, `(ℤ/35ℤ)ⁿ`, and ALL product groups!) -/
theorem product_group_pq_kap_transfer {p q n k Bq : Nat} (hp : 0 < p) (hq : 0 < q)
    (hBq : ∀ B : ZModVec q n → Bool, ProperKAPFree hq k B → (allFinVecs q n).countP B ≤ Bq)
    (A : ZModVec (p * q) n → Bool) (hfree : ProperKAPFree (Nat.mul_pos hp hq) k A) :
    (allFinVecs (p * q) n).countP A ≤ p ^ n * Bq := by
  have hpq : 0 < p * q := Nat.mul_pos hp hq
  let lift (c : ZModVec p n) (v : ZModVec q n) : ZModVec (p * q) n :=
    fun i => ⟨(c i).val + p * (v i).val, by
      have hc := (c i).isLt; have hv := (v i).isLt
      have : p * (v i).val + p ≤ p * q := by
        rw [show p * (v i).val + p = p * ((v i).val + 1) by rw [Nat.mul_add, Nat.mul_one]]
        exact Nat.mul_le_mul_left p hv
      omega⟩
  have hcoset : ∀ c : ZModVec p n, ProperKAPFree hq k (fun v => A (lift c v)) := by
    intro c x d hall hdist
    let x0 := lift c x
    let d0 : ZModVec (p * q) n := fun i => ⟨p * (d i).val, Nat.mul_lt_mul_of_pos_left (d i).isLt hp⟩
    have htm : ∀ t, zmTerm hpq x0 d0 t = lift c (zmTerm hq x d t) := by
      intro t; funext i; apply Fin.ext
      simp only [zmTerm, zmAdd, zmScale, lift, x0, d0]
      have h1 : ((c i).val + p * (x i).val + (t * (p * (d i).val)) % (p * q)) % (p * q) =
                ((c i).val + p * ((x i).val + t * (d i).val)) % (p * q) := by
        rw [Nat.add_mod_mod]; congr 1; grind
      rw [h1]
      have hdm := Nat.div_add_mod ((x i).val + t * (d i).val) q
      have hrew : (c i).val + p * ((x i).val + t * (d i).val) =
                  (c i).val + p * (((x i).val + t * (d i).val) % q) + ((x i).val + t * (d i).val) / q * (p * q) := by
        grind
      rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
      · congr 2; rw [Nat.add_mod_mod]
      · have hc := (c i).isLt; have hmod := Nat.mod_lt ((x i).val + t * (d i).val) hq
        have : p * (((x i).val + t * (d i).val) % q) + p ≤ p * q := by
          rw [show p * (((x i).val + t * (d i).val) % q) + p = p * (((x i).val + t * (d i).val) % q + 1) by rw [Nat.mul_add, Nat.mul_one]]
          exact Nat.mul_le_mul_left p hmod
        omega
    apply hfree x0 d0
    · intro t ht; rw [htm t]; exact hall t ht
    · intro t1 t2 ht1 ht2 hne heq
      rw [htm t1, htm t2] at heq
      apply hdist t1 t2 ht1 ht2 hne
      funext i; apply Fin.ext
      have hi := congrArg Fin.val (congrFun heq i)
      dsimp only [lift] at hi
      have h1 : ((c i).val + p * (zmTerm hq x d t1 i).val) / p = (zmTerm hq x d t1 i).val := by
        rw [Nat.add_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt (c i).isLt, Nat.add_zero]
      have h2 : ((c i).val + p * (zmTerm hq x d t2 i).val) / p = (zmTerm hq x d t2 i).val := by
        rw [Nat.add_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt (c i).isLt, Nat.add_zero]
      rw [← h1, hi, h2]
  let L_all := (allFinVecs p n).flatMap (fun c => ((allFinVecs q n).filter (fun v => A (lift c v))).map (lift c))
  have hsub : ∀ z ∈ (allFinVecs (p * q) n).filter A, z ∈ L_all := by
    intro z hz
    have hAz := (List.mem_filter.mp hz).2
    let c : ZModVec p n := fun i => ⟨(z i).val % p, Nat.mod_lt _ hp⟩
    let v : ZModVec q n := fun i => ⟨(z i).val / p, Nat.div_lt_of_lt_mul (by have := (z i).isLt; omega)⟩
    have hcv : lift c v = z := by funext i; apply Fin.ext; dsimp only [lift, c, v]; exact Nat.mod_add_div (z i).val p
    rw [List.mem_flatMap]
    exact ⟨c, allFinVecs_mem p n c, List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨allFinVecs_mem q n v, hcv ▸ hAz⟩, hcv⟩⟩
  have hlen_le := nodup_length_le_of_subset ((allFinVecs_nodup (p * q) n).filter A) hsub
  have hcnt : ∀ {α : Type} (l : List α) (f : α → Bool), l.countP f = (l.filter f).length := by
    intro α l f; induction l with | nil => rfl | cons x t ih => simp only [List.countP_cons, List.filter_cons]; cases f x <;> simp [ih]
  have hL_le : L_all.length ≤ p ^ n * Bq := by
    have haux : ∀ (cs : List (ZModVec p n)),
        (cs.flatMap (fun c => ((allFinVecs q n).filter (fun v => A (lift c v))).map (lift c))).length ≤ cs.length * Bq := by
      intro cs; induction cs with
      | nil => simp
      | cons c t ih =>
        rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.add_mul, Nat.one_mul, ← hcnt]
        have h1 := hBq (fun v => A (lift c v)) (hcoset c)
        omega
    have h := haux (allFinVecs p n); rwa [allFinVecs_length p n] at h
  rw [hcnt]; omega

/-! ### Part 7: General Prime-`p` Heisenberg Group `Heis₃(𝔽_p)` & Exact `Heis₃(𝔽_5)` Witness (`|W| = 25`) -/

/-- Element of the 3D Heisenberg group `Heis₃(𝔽_p)` over `𝔽_p = Fin p`. -/
structure Heis3 (p : Nat) where
  x : Fin p
  y : Fin p
  z : Fin p
deriving DecidableEq

def heisOne (p : Nat) (hp : 0 < p) : Heis3 p := ⟨⟨0, hp⟩, ⟨0, hp⟩, ⟨0, hp⟩⟩

def heisMul {p : Nat} (hp : 0 < p) (u v : Heis3 p) : Heis3 p :=
  ⟨⟨(u.x.val + v.x.val) % p, Nat.mod_lt _ hp⟩,
   ⟨(u.y.val + v.y.val) % p, Nat.mod_lt _ hp⟩,
   ⟨(u.z.val + v.z.val + u.x.val * v.y.val) % p, Nat.mod_lt _ hp⟩⟩

def heisInv {p : Nat} (hp : 0 < p) (u : Heis3 p) : Heis3 p :=
  ⟨⟨(p - u.x.val) % p, Nat.mod_lt _ hp⟩,
   ⟨(p - u.y.val) % p, Nat.mod_lt _ hp⟩,
   ⟨((p - u.z.val) + u.x.val * u.y.val) % p, Nat.mod_lt _ hp⟩⟩

theorem heis_mul_assoc {p : Nat} (hp : 0 < p) (u v w : Heis3 p) :
    heisMul hp (heisMul hp u v) w = heisMul hp u (heisMul hp v w) := by
  unfold heisMul
  congr 1
  · apply Fin.ext; simp only; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  · apply Fin.ext; simp only; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  · apply Fin.ext; simp only
    have hL : ((u.z.val + v.z.val + u.x.val * v.y.val) % p + w.z.val + ((u.x.val + v.x.val) % p) * w.y.val) % p =
              (u.z.val + v.z.val + u.x.val * v.y.val + w.z.val + (u.x.val + v.x.val) * w.y.val) % p := by
      calc ((u.z.val + v.z.val + u.x.val * v.y.val) % p + w.z.val + ((u.x.val + v.x.val) % p) * w.y.val) % p
          = (((u.z.val + v.z.val + u.x.val * v.y.val) % p + w.z.val) % p + (((u.x.val + v.x.val) % p) * w.y.val) % p) % p := Nat.add_mod ..
        _ = ((u.z.val + v.z.val + u.x.val * v.y.val + w.z.val) % p + ((u.x.val + v.x.val) * w.y.val) % p) % p := by
            congr 1; exact (congrArg (· + _) (Nat.mod_add_mod ..)).trans (congrArg (_ + ·) (Nat.mod_mul_mod ..))
        _ = (u.z.val + v.z.val + u.x.val * v.y.val + w.z.val + (u.x.val + v.x.val) * w.y.val) % p := (Nat.add_mod ..).symm
    have hR : (u.z.val + (v.z.val + w.z.val + v.x.val * w.y.val) % p + u.x.val * ((v.y.val + w.y.val) % p)) % p =
              (u.z.val + (v.z.val + w.z.val + v.x.val * w.y.val) + u.x.val * (v.y.val + w.y.val)) % p := by
      calc (u.z.val + (v.z.val + w.z.val + v.x.val * w.y.val) % p + u.x.val * ((v.y.val + w.y.val) % p)) % p
          = ((u.z.val + (v.z.val + w.z.val + v.x.val * w.y.val) % p) % p + (u.x.val * ((v.y.val + w.y.val) % p)) % p) % p := Nat.add_mod ..
        _ = ((u.z.val + (v.z.val + w.z.val + v.x.val * w.y.val)) % p + (u.x.val * (v.y.val + w.y.val)) % p) % p := by
            congr 1; exact (congrArg (· + _) (Nat.add_mod_mod ..)).trans (congrArg (_ + ·) (Nat.mul_mod_mod ..))
        _ = (u.z.val + (v.z.val + w.z.val + v.x.val * w.y.val) + u.x.val * (v.y.val + w.y.val)) % p := (Nat.add_mod ..).symm
    rw [hL, hR]; congr 1; grind

theorem heis_one_mul {p : Nat} (hp : 0 < p) (u : Heis3 p) : heisMul hp (heisOne p hp) u = u := by
  cases u with | mk x y z =>
  unfold heisMul heisOne; congr 1 <;> apply Fin.ext <;> simp [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt, Nat.mod_eq_of_lt z.isLt]

theorem heis_mul_one {p : Nat} (hp : 0 < p) (u : Heis3 p) : heisMul hp u (heisOne p hp) = u := by
  cases u with | mk x y z =>
  unfold heisMul heisOne; congr 1 <;> apply Fin.ext <;> simp [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt, Nat.mod_eq_of_lt z.isLt]

theorem heis_mul_inv {p : Nat} (hp : 0 < p) (u : Heis3 p) : heisMul hp u (heisInv hp u) = heisOne p hp := by
  unfold heisMul heisInv heisOne
  congr 1
  · apply Fin.ext; simp only; rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt u.x.isLt), Nat.mod_self]
  · apply Fin.ext; simp only; rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt u.y.isLt), Nat.mod_self]
  · apply Fin.ext; simp only
    have h1 : (u.z.val + ((p - u.z.val) + u.x.val * u.y.val) % p + u.x.val * ((p - u.y.val) % p)) % p =
              (u.z.val + (p - u.z.val) + u.x.val * u.y.val + u.x.val * (p - u.y.val)) % p := by
      calc (u.z.val + ((p - u.z.val) + u.x.val * u.y.val) % p + u.x.val * ((p - u.y.val) % p)) % p
          = ((u.z.val + ((p - u.z.val) + u.x.val * u.y.val) % p) % p + (u.x.val * ((p - u.y.val) % p)) % p) % p := Nat.add_mod ..
        _ = ((u.z.val + ((p - u.z.val) + u.x.val * u.y.val)) % p + (u.x.val * (p - u.y.val)) % p) % p := by
            congr 1; exact (congrArg (· + _) (Nat.add_mod_mod ..)).trans (congrArg (_ + ·) (Nat.mul_mod_mod ..))
        _ = (u.z.val + ((p - u.z.val) + u.x.val * u.y.val) + u.x.val * (p - u.y.val)) % p := (Nat.add_mod ..).symm
        _ = (u.z.val + (p - u.z.val) + u.x.val * u.y.val + u.x.val * (p - u.y.val)) % p := by congr 1; omega
    rw [h1, Nat.add_sub_of_le (Nat.le_of_lt u.z.isLt)]
    have h2 : p + u.x.val * u.y.val + u.x.val * (p - u.y.val) = (1 + u.x.val) * p := by
      have : u.x.val * u.y.val + u.x.val * (p - u.y.val) = u.x.val * p := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt u.y.isLt)]
      rw [Nat.add_assoc, this, Nat.add_mul, Nat.one_mul]
    rw [h2, Nat.mul_mod_left]

/-- **NON-ABELIAN COMMUTATOR WITNESS (`∀ p ≥ 2`):** `(1,0,0) * (0,1,0) ≠ (0,1,0) * (1,0,0)` in `Heis₃(𝔽_p)`! -/
theorem heis_nonabelian_all_p {p : Nat} (hp : 2 ≤ p) :
    let hp0 : 0 < p := by omega
    let g1 : Heis3 p := ⟨⟨1, by omega⟩, ⟨0, hp0⟩, ⟨0, hp0⟩⟩
    let g2 : Heis3 p := ⟨⟨0, hp0⟩, ⟨1, by omega⟩, ⟨0, hp0⟩⟩
    heisMul hp0 g1 g2 ≠ heisMul hp0 g2 g1 := by
  intro hp0 g1 g2 heq
  have hz := congrArg (fun u => u.z.val) heq
  simp [heisMul, g1, g2, Nat.mod_eq_of_lt (show 1 < p by omega)] at hz

/-- Right-3-AP-free subset of `Heis₃(𝔽_p)`: no `g, h` (`h ≠ 1`) with `g, g*h, g*h² ∈ A`. -/
def IsRight3APFreeHeis {p : Nat} (hp : 0 < p) (A : Heis3 p → Bool) : Prop :=
  ∀ g h : Heis3 p, h ≠ heisOne p hp →
    ¬ (A g = true ∧ A (heisMul hp g h) = true ∧ A (heisMul hp (heisMul hp g h) h) = true)

def cardHeis3 {p : Nat} (A : Heis3 p → Bool) : Nat :=
  ((List.finRange p).map fun x =>
    ((List.finRange p).map fun y =>
      (List.finRange p).countP fun z => A ⟨x, y, z⟩).sum).sum

/-- **THEOREM M18-4 (GENERAL PRIME-`p` HEISENBERG CENTER-COSET FIBER AVERAGING UPPER BOUND):**
    For EVERY prime `p ≥ 3`, EVERY right-3-AP-free subset `A ⊆ Heis₃(𝔽_p)` intersects EVERY
    center coset `{(x, y, z) : z ∈ 𝔽_p}` in a 3-AP-free subset of `𝔽_p`, proving `|A| ≤ p² · B₁`
    whenever every 3-AP-free subset of `𝔽_p` has size `≤ B₁`! -/
theorem heis3_center_coset_3ap_ub {p B1 : Nat} (hp : 0 < p)
    (hB1 : ∀ S : Fin p → Bool,
      (∀ z dz : Fin p, dz.val ≠ 0 →
        ¬ (S z = true ∧ S ⟨(z.val + dz.val) % p, Nat.mod_lt _ hp⟩ = true ∧
           S ⟨(z.val + 2 * dz.val) % p, Nat.mod_lt _ hp⟩ = true)) →
      (List.finRange p).countP S ≤ B1)
    (A : Heis3 p → Bool) (hfree : IsRight3APFreeHeis hp A) :
    cardHeis3 A ≤ p * p * B1 := by
  have hfiber : ∀ x y : Fin p, (List.finRange p).countP (fun z => A ⟨x, y, z⟩) ≤ B1 := by
    intro x y
    apply hB1
    intro z dz hdz ⟨h0, h1, h2⟩
    let g : Heis3 p := ⟨x, y, z⟩
    let h : Heis3 p := ⟨⟨0, hp⟩, ⟨0, hp⟩, dz⟩
    have hne : h ≠ heisOne p hp := by
      intro heq; exact hdz (congrArg (fun u => u.z.val) heq)
    have hm1 : heisMul hp g h = ⟨x, y, ⟨(z.val + dz.val) % p, Nat.mod_lt _ hp⟩⟩ := by
      unfold heisMul g h; congr 1
      · apply Fin.ext; simp [Nat.mod_eq_of_lt x.isLt]
      · apply Fin.ext; simp [Nat.mod_eq_of_lt y.isLt]
    have hm2 : heisMul hp (heisMul hp g h) h = ⟨x, y, ⟨(z.val + 2 * dz.val) % p, Nat.mod_lt _ hp⟩⟩ := by
      rw [hm1]; unfold heisMul h; congr 1
      · apply Fin.ext; simp [Nat.mod_eq_of_lt x.isLt]
      · apply Fin.ext; simp [Nat.mod_eq_of_lt y.isLt]
      · apply Fin.ext; simp only [Nat.mul_zero, Nat.add_zero]
        rw [Nat.mod_add_mod]; congr 1; omega
    exact hfree g h hne ⟨h0, hm1 ▸ h1, hm2 ▸ h2⟩
  have hsum_le : ∀ {α : Type} (l : List α) (f : α → Nat) (c : Nat),
      (∀ a ∈ l, f a ≤ c) → (l.map f).sum ≤ l.length * c := by
    intro α l f c; induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := h a (List.mem_cons_self ..); have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)); omega
  unfold cardHeis3
  have houter := hsum_le (List.finRange p)
    (fun x => ((List.finRange p).map (fun y => (List.finRange p).countP (fun z => A ⟨x, y, z⟩))).sum) (p * B1)
    (fun x _ => by
      have hi := hsum_le (List.finRange p) (fun y => (List.finRange p).countP (fun z => A ⟨x, y, z⟩)) B1 (fun y _ => hfiber x y)
      rwa [List.length_finRange] at hi)
  rw [List.length_finRange, ← Nat.mul_assoc] at houter
  exact houter

/-- Pure-kernel 25-point right-3-AP-free witness in `Heis₃(𝔽_5)` (encoded as `(x*5 + y)*5 + z`). -/
def heisF5Witness25List : List Nat :=
  [6, 25, 27, 33, 34, 35, 37, 53, 64, 66, 68, 71, 74, 77, 78, 85, 89, 93, 99, 105, 107, 116, 117, 120, 121]

def heisF5Witness25 (u : Heis3 5) : Bool :=
  heisF5Witness25List.contains ((u.x.val * 5 + u.y.val) * 5 + u.z.val)

def checkHeisF5Free (A : Heis3 5 → Bool) : Bool :=
  (List.finRange 5).all fun x1 => (List.finRange 5).all fun y1 => (List.finRange 5).all fun z1 =>
  (List.finRange 5).all fun x2 => (List.finRange 5).all fun y2 => (List.finRange 5).all fun z2 =>
    if x2.val == 0 && y2.val == 0 && z2.val == 0 then true
    else
      let g : Heis3 5 := ⟨x1, y1, z1⟩
      let h : Heis3 5 := ⟨x2, y2, z2⟩
      !(A g && A (heisMul (by decide) g h) && A (heisMul (by decide) (heisMul (by decide) g h) h))

/-- **THEOREM M18-5 (EXPLICIT `Heis₃(𝔽_5)` BOUNDS `25 ≤ r₃(Heis₃(𝔽_5)) ≤ 50`):**
    1. Pure-kernel 25-point right-3-AP-free witness `heisF5Witness25` (strictly beating both
       `r₃(𝔽_5)³ = 8` AND quotient-product `r₃(𝔽_5²) · r₃(𝔽_5) = 20`!), AND
    2. Pure-kernel universal upper bound `|A| ≤ 50` via center-coset fiber averaging + `r₃(𝔽_5) = 2`! -/
theorem heis3_F5_bounds_25_to_50 :
    (IsRight3APFreeHeis (by decide : 0 < 5) heisF5Witness25 ∧ cardHeis3 heisF5Witness25 = 25) ∧
    (∀ A : Heis3 5 → Bool, IsRight3APFreeHeis (by decide : 0 < 5) A → cardHeis3 A ≤ 50) := by
  constructor
  · have hchk : checkHeisF5Free heisF5Witness25 = true := by decide +kernel
    refine ⟨?_, by decide +kernel⟩
    intro g h hne ⟨h0, h1, h2⟩
    unfold checkHeisF5Free at hchk
    have hall := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk g.x (List.mem_finRange _))
        g.y (List.mem_finRange _)) g.z (List.mem_finRange _))
        h.x (List.mem_finRange _)) h.y (List.mem_finRange _)) h.z (List.mem_finRange _)
    have hnot0 : (h.x.val == 0 && h.y.val == 0 && h.z.val == 0) = false := by
      cases h' : (h.x.val == 0 && h.y.val == 0 && h.z.val == 0)
      · rfl
      · exfalso; apply hne
        simp only [Bool.and_eq_true, beq_iff_eq] at h'
        rcases h' with ⟨⟨hx0, hy0⟩, hz0⟩
        cases h; unfold heisOne; congr 1
        · exact Fin.ext hx0
        · exact Fin.ext hy0
        · exact Fin.ext hz0
    simp only [hnot0, Bool.false_eq_true, ↓reduceIte, h0, h1, h2] at hall
    cases hall
  · intro A hfree
    have hr3_5 : ∀ S : Fin 5 → Bool,
        (∀ z dz : Fin 5, dz.val ≠ 0 →
          ¬ (S z = true ∧ S ⟨(z.val + dz.val) % 5, Nat.mod_lt _ (by decide)⟩ = true ∧
             S ⟨(z.val + 2 * dz.val) % 5, Nat.mod_lt _ (by decide)⟩ = true)) →
        (List.finRange 5).countP S ≤ 2 := by
      intro S hS
      -- Exhaust all 32 subsets `S : Fin 5 → Bool` via their 5-bit truth values!
      have hbool : ∀ b0 b1 b2 b3 b4 : Bool,
          (let f : Fin 5 → Bool := fun i => match i.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4
           (List.finRange 5).all (fun z => (List.finRange 5).all fun dz =>
             if dz.val == 0 then true else !(f z && f ⟨(z.val + dz.val) % 5, Nat.mod_lt _ (by decide)⟩ &&
               f ⟨(z.val + 2 * dz.val) % 5, Nat.mod_lt _ (by decide)⟩)) = true →
           (List.finRange 5).countP f ≤ 2) := by decide
      have heq : S = fun i => match i.val with
          | 0 => S 0 | 1 => S 1 | 2 => S 2 | 3 => S 3 | _ => S 4 := by
        funext ⟨v, hv⟩
        have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
      have hok : ((List.finRange 5).all fun z => (List.finRange 5).all fun dz =>
          if dz.val == 0 then true else !(S z && S ⟨(z.val + dz.val) % 5, Nat.mod_lt _ (by decide)⟩ &&
            S ⟨(z.val + 2 * dz.val) % 5, Nat.mod_lt _ (by decide)⟩)) = true := by
        rw [List.all_eq_true]; intro z _; rw [List.all_eq_true]; intro dz _
        by_cases hdz : dz.val = 0
        · simp [hdz]
        · simp only [beq_false_of_ne hdz, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
          cases h0 : S z <;> cases h1 : S ⟨(z.val + dz.val) % 5, Nat.mod_lt _ (by decide)⟩ <;>
            cases h2 : S ⟨(z.val + 2 * dz.val) % 5, Nat.mod_lt _ (by decide)⟩
          all_goals (try rfl)
          exfalso; exact hS z dz hdz ⟨h0, h1, h2⟩
      rw [heq] at hok ⊢
      exact hbool (S 0) (S 1) (S 2) (S 3) (S 4) hok
    exact heis3_center_coset_3ap_ub (by decide : 0 < 5) hr3_5 A hfree

end CampaignV65.CompositeHeisenberg
