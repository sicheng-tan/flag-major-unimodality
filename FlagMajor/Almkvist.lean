/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import FlagMajor.Reductions

/-!
# Almkvist inner unimodality of `C_m(q) = ∏_{j=2}^m (1 + q^j)`

This file proves that for every `m ≥ 19` (and also `m ∈ {12, 15, 16, 17}`), the polynomial
`C_m(q) = ∏_{j=2}^m (1 + q^j)` has coefficients nondecreasing on `[1, M_m / 2]`, where
`M_m = m(m + 1)/2 - 1 = deg C_m`.

Together with the `C_m`-bridge theorems in `FlagMajor.Reductions`, this unconditionally
proves ABR Conjecture 5.3 for:
* 75% of all pairs `(n, k)` (`(n - k) % 4 ∈ {1, 2}`, `(n - k) % 8 = 4`, half of
  `(n - k) % 8 ∈ {3, 7}`),
* the entire `k = 1` column (`∀ n ≥ 2, SymmetricUnimodalPoly (abrPoly n 1)`), and
* all `n ≤ 8` (and hence Conjecture 5.2 for `n ≤ 8`, Conjecture 5.1 for `n ≤ 9`).

Proof structure:
1. Induction step (`C_poly_inner_rising_step`): assuming `C_{m-1}` and `C_m` are inner-rising,
   `C_{m+1} = (1 + q^{m+1}) C_m` is inner-rising once its coefficients are nondecreasing in the
   peak window `M_m / 2 < j ≤ M_{m+1} / 2`.
2. Finite base verification (`19 ≤ m ≤ 59`) via a depth-10 balanced binary tree (`BinTree 10`)
   storing coefficients `0..1023`, keeping kernel recursion depth `≤ 10`.
3. Analytic peak-window proof (`m ≥ 60`): pure-real Fourier integral representation of
   `c_m(j) - c_m(j - 1)` on `[0, π / 2]`, elementary lower bound on `[0, π / (2 m)]`, and
   AM-GM + Dirichlet kernel exponential tail bound on `[π / (2 m), π / 2]`.
-/

@[expose] public section

namespace FlagMajor

open _root_.Polynomial

/-- `C_m(q) = ∏_{j=2}^m (1 + q^j)`. -/
noncomputable def cPoly (m : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.Icc 2 m, (1 + (X : Polynomial ℤ) ^ j)

/-- Degree of `C_m(q)` for `m ≥ 2`: `M_m = m(m + 1)/2 - 1`. -/
def cDeg (m : ℕ) : ℕ :=
  m * (m + 1) / 2 - 1

/-- Inner rising property of `C_m(q)`: coefficients are nondecreasing on `[1, cDeg m / 2]`. -/
public def CPolyInnerRising (m : ℕ) : Prop :=
  ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → j ≤ cDeg m / 2 → (cPoly m).coeff i ≤ (cPoly m).coeff j

lemma cPoly_succ (m : ℕ) (hm : 1 ≤ m) :
    cPoly (m + 1) = (1 + (X : Polynomial ℤ) ^ (m + 1)) * cPoly m := by
  unfold cPoly
  rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ m + 1), mul_comm]

lemma cPoly_coeff_succ (m j : ℕ) (hm : 1 ≤ m) :
    (cPoly (m + 1)).coeff j =
      (cPoly m).coeff j + if m + 1 ≤ j then (cPoly m).coeff (j - (m + 1)) else 0 := by
  rw [cPoly_succ m hm, add_mul, one_mul, coeff_add, coeff_X_pow_mul']

lemma cPoly_coeff_one (m : ℕ) : (cPoly m).coeff 1 = 0 := by
  unfold cPoly
  induction m with
  | zero => simp [coeff_one]
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp [coeff_one]
    · rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ m + 1), mul_add, mul_one, coeff_add,
        mul_comm _ ((X : Polynomial ℤ) ^ (m + 1)), coeff_X_pow_mul']
      have hlt : ¬ (m + 1 ≤ 1) := by omega
      simp [hlt, ih]

lemma cDeg_succ (m : ℕ) (hm : 2 ≤ m) : cDeg (m + 1) = cDeg m + (m + 1) := by
  unfold cDeg
  have h1 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
  have h2 : 2 ≤ m * (m + 1) := by nlinarith
  have h3 : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
    rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  omega

/-- Key induction step (Theorem 2.3): if `C_{m-1}` and `C_m` are inner-rising (with `m ≥ 10`)
and `C_{m+1}` is nondecreasing across the peak window `cDeg m / 2 < j ≤ cDeg (m + 1) / 2`,
then `C_{m+1}` is inner-rising. -/
lemma cPolyInnerRising_step {m : ℕ} (hm : 10 ≤ m)
    (hprev : CPolyInnerRising (m - 1))
    (hcurr : CPolyInnerRising m)
    (hpeak : ∀ j, cDeg m / 2 < j → j ≤ cDeg (m + 1) / 2 →
      (cPoly (m + 1)).coeff (j - 1) ≤ (cPoly (m + 1)).coeff j) :
    CPolyInnerRising (m + 1) := by
  have hstep : ∀ j, 2 ≤ j → j ≤ cDeg (m + 1) / 2 →
      (cPoly (m + 1)).coeff (j - 1) ≤ (cPoly (m + 1)).coeff j := by
    intro j hj2 hjhi
    by_cases hwin : cDeg m / 2 < j
    · exact hpeak j hwin hjhi
    · have hjle : j ≤ cDeg m / 2 := by omega
      rw [cPoly_coeff_succ m (j - 1) (by omega), cPoly_coeff_succ m j (by omega)]
      have h1 : (cPoly m).coeff (j - 1) ≤ (cPoly m).coeff j := hcurr (by omega) (by omega) hjle
      by_cases hjm : m + 1 < j
      · by_cases hjm2 : j = m + 2
        · subst hjm2
          have hsub1 : m + 2 - 1 = m + 1 := by omega
          have hsub2 : m + 2 - (m + 1) = 1 := by omega
          have hlt1 : ¬ (m + 1 ≤ m + 1) ↔ False := by simp
          simp only [hsub1, le_refl, ↓reduceIte, Nat.sub_self, show m + 1 ≤ m + 2 by omega, hsub2]
          rw [show (cPoly m).coeff 0 = 1 from prod_Icc_one_add_coeff_zero (by omega),
            cPoly_coeff_one m]
          -- Show `(cPoly m).coeff (m + 1) + 1 ≤ (cPoly m).coeff (m + 2)` from `hprev`!
          have hm1 : m = (m - 1) + 1 := by omega
          have hstep_m : (cPoly m).coeff (m + 1) + 1 ≤ (cPoly m).coeff (m + 2) := by
            have hc1 := cPoly_coeff_succ (m - 1) (m + 1) (by omega)
            have hc2 := cPoly_coeff_succ (m - 1) (m + 2) (by omega)
            rw [← hm1] at hc1 hc2
            rw [hc1, hc2]
            have ha : m ≤ m + 1 := by omega
            have hb : m ≤ m + 2 := by omega
            have hsub_a : m + 1 - m = 1 := by omega
            have hsub_b : m + 2 - m = 2 := by omega
            simp only [ha, hb, ↓reduceIte, hsub_a, hsub_b, cPoly_coeff_one]
            have h2ge1 : 1 ≤ (cPoly (m - 1)).coeff 2 :=
              prod_Icc_two_coeff_two_ge_one (m - 1) (by omega)
            have hbound : m + 2 ≤ cDeg (m - 1) / 2 := by
              unfold cDeg
              have : (m - 1) * ((m - 1) + 1) ≥ 9 * 10 := Nat.mul_le_mul (by omega) (by omega)
              have : (m - 1) * ((m - 1) + 1) ≥ 4 * (m + 3) := by
                have h9 : 9 ≤ m - 1 := by omega
                have : (m - 1) * ((m - 1) + 1) = (m - 1) * m := by congr 1; omega
                rw [this]; nlinarith
              omega
            have hmono := hprev (by omega : 1 ≤ m + 1) (by omega) hbound
            linarith
          linarith
        · have hle1 : m + 1 ≤ j - 1 := by omega
          have hle2 : m + 1 ≤ j := by omega
          simp only [hle1, hle2, ↓reduceIte]
          have h2 : (cPoly m).coeff (j - 1 - (m + 1)) ≤ (cPoly m).coeff (j - (m + 1)) :=
            hcurr (by omega) (by omega) (by omega)
          linarith
      · by_cases heq : j = m + 1
        · subst heq
          have hlt1 : ¬ (m + 1 ≤ m + 1 - 1) := by omega
          simp only [hlt1, le_refl, ↓reduceIte, Nat.sub_self]
          have h0 : 0 ≤ (cPoly m).coeff 0 := prod_one_add_coeff_nonneg 2 m 0
          linarith
        · have hlt1 : ¬ (m + 1 ≤ j - 1) := by omega
          have hlt2 : ¬ (m + 1 ≤ j) := by omega
          simp only [hlt1, hlt2, ↓reduceIte]
          linarith
  intro i j hi hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact le_rfl
    · exact le_trans (ih (by omega) (by omega)) (hstep (j + 1) (by omega) hj)

/-! ## Base-`2^64` Kronecker-substitution kernel verification (`19 ≤ m ≤ 59`) -/

/-- Base `B = 2 ^ 64` exceeds `∑ coeff (cPoly m) = 2 ^ (m - 1)` for all `m ≤ 64`,
so the base-`B` digits of `cNat m = ∏_{j=2}^m (1 + B^j)` are literally `(cPoly m).coeff i`. -/
def kroneckerBase : ℕ := 2 ^ 64

/-- Kronecker-substituted integer `∏_{j=2}^m (1 + B^j)`.
Note: each step references `cNat (m + 1)` exactly ONCE so kernel WHNF is strictly linear in `m`. -/
def cNat : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | m + 2 => cNat (m + 1) * (1 + kroneckerBase ^ (m + 2))

lemma cPoly_coeff_nonneg (m i : ℕ) : 0 ≤ (cPoly m).coeff i := by
  unfold cPoly
  induction m generalizing i with
  | zero => simp [coeff_one]; split_ifs <;> norm_num
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp [coeff_one]; split_ifs <;> norm_num
    · rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ m + 1), mul_add, mul_one, coeff_add,
        mul_comm _ ((X : Polynomial ℤ) ^ (m + 1)), coeff_X_pow_mul']
      have h1 := ih i
      split_ifs
      · linarith [ih (i - (m + 1))]
      · linarith

lemma cPoly_eval_one (m : ℕ) (hm : 1 ≤ m) : (cPoly m).eval 1 = 2 ^ (m - 1) := by
  unfold cPoly
  rw [eval_prod]
  simp only [eval_add, eval_one, eval_pow, eval_X, one_pow]
  rw [Finset.prod_const, Nat.card_Icc]
  have h : m + 1 - 2 = m - 1 := by omega
  rw [h]
  norm_num

lemma cPoly_coeff_le_eval_one (m i : ℕ) : (cPoly m).coeff i ≤ (cPoly m).eval 1 := by
  rw [eval_eq_sum_range' (n := max ((cPoly m).natDegree + 1) (i + 1)) (by omega)]
  simp only [one_pow, mul_one]
  exact Finset.single_le_sum (f := fun k => (cPoly m).coeff k)
    (fun k _ => cPoly_coeff_nonneg m k) (Finset.mem_range.mpr (by omega))

lemma cPoly_coeff_lt_base (m i : ℕ) (hm : 1 ≤ m) (hm64 : m ≤ 64) :
    (cPoly m).coeff i < (kroneckerBase : ℤ) := by
  have h1 := cPoly_coeff_le_eval_one m i
  rw [cPoly_eval_one m hm] at h1
  have h2 : (2 : ℤ) ^ (m - 1) < (2 : ℤ) ^ 64 :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have h3 : ((kroneckerBase : ℕ) : ℤ) = (2 : ℤ) ^ 64 := by
    rw [kroneckerBase, Nat.cast_pow, Nat.cast_ofNat]
  omega

lemma cNat_cast_eq_eval (m : ℕ) : (cNat m : ℤ) = (cPoly m).eval (kroneckerBase : ℤ) := by
  induction m with
  | zero => simp [cNat, cPoly]
  | succ m ih =>
    cases m with
    | zero => simp [cNat, cPoly]
    | succ m =>
      rw [cNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, ih,
        cPoly_succ (m + 1) (by omega), eval_mul, eval_add, eval_one, eval_pow, eval_X, mul_comm]

lemma sum_digits_lt_pow (B : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < B) :
    ∀ k, ∑ i ∈ Finset.range k, f i * B ^ i < B ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, pow_succ']
    have ih := sum_digits_lt_pow B f hf k
    have hfk : f k + 1 ≤ B := hf k
    calc ∑ i ∈ Finset.range k, f i * B ^ i + f k * B ^ k
        < B ^ k + f k * B ^ k := by omega
      _ = (f k + 1) * B ^ k := by ring
      _ ≤ B * B ^ k := Nat.mul_le_mul_right _ hfk

lemma sum_digits_div_mod (B : ℕ) (hB : 0 < B) (f : ℕ → ℕ) (hf : ∀ i, f i < B) (n j : ℕ) :
    ((∑ i ∈ Finset.range n, f i * B ^ i) / B ^ j) % B = if j < n then f j else 0 := by
  by_cases hjn : j < n
  · simp only [hjn, ↓reduceIte]
    have hsplit1 : ∑ i ∈ Finset.range n, f i * B ^ i =
        (∑ i ∈ Finset.range j, f i * B ^ i) + ∑ i ∈ Finset.Ico j n, f i * B ^ i :=
      (Finset.sum_range_add_sum_Ico _ (by omega)).symm
    have hsplit2 : ∑ i ∈ Finset.Ico j n, f i * B ^ i =
        f j * B ^ j + ∑ i ∈ Finset.Ico (j + 1) n, f i * B ^ i := by
      rw [Finset.sum_eq_sum_Ico_succ_bot hjn]
    have hhi : B ^ (j + 1) ∣ ∑ i ∈ Finset.Ico (j + 1) n, f i * B ^ i := by
      apply Finset.dvd_sum
      intro i hi
      have hij : j + 1 ≤ i := (Finset.mem_Ico.mp hi).1
      exact dvd_mul_of_dvd_right (pow_dvd_pow B hij) _
    rcases hhi with ⟨Q, hQ⟩
    have hlo_lt : ∑ i ∈ Finset.range j, f i * B ^ i < B ^ j := sum_digits_lt_pow B f hf j
    have htot : ∑ i ∈ Finset.range n, f i * B ^ i =
        (∑ i ∈ Finset.range j, f i * B ^ i) + B ^ j * (f j + B * Q) := by
      rw [hsplit1, hsplit2, hQ, pow_succ]
      ring
    rw [htot, Nat.add_mul_div_left _ _ (pow_pos hB j), Nat.div_eq_of_lt hlo_lt, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf j)]
  · simp only [hjn, ↓reduceIte]
    have hlt : ∑ i ∈ Finset.range n, f i * B ^ i < B ^ j :=
      lt_of_lt_of_le (sum_digits_lt_pow B f hf n) (Nat.pow_le_pow_right hB (by omega))
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

lemma cNat_digit_eq_coeff (m j : ℕ) (hm : 1 ≤ m) (hm64 : m ≤ 64) :
    (((cNat m / kroneckerBase ^ j) % kroneckerBase : ℕ) : ℤ) = (cPoly m).coeff j := by
  set n := max ((cPoly m).natDegree + 1) (j + 1)
  let f : ℕ → ℕ := fun i => ((cPoly m).coeff i).toNat
  have hf_cast : ∀ i, (f i : ℤ) = (cPoly m).coeff i :=
    fun i => Int.toNat_of_nonneg (cPoly_coeff_nonneg m i)
  have hf_lt : ∀ i, f i < kroneckerBase := fun i => by
    have h := cPoly_coeff_lt_base m i hm hm64
    have hc := hf_cast i
    omega
  have hcNat_eq : cNat m = ∑ i ∈ Finset.range n, f i * kroneckerBase ^ i := by
    apply Nat.cast_injective (R := ℤ)
    rw [cNat_cast_eq_eval, eval_eq_sum_range' (n := n) (by omega), Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_mul, Nat.cast_pow, hf_cast]
  have hjn : j < n := by omega
  rw [hcNat_eq, sum_digits_div_mod kroneckerBase (by unfold kroneckerBase; positivity) f hf_lt n j]
  simp only [hjn, ↓reduceIte, hf_cast]

/-- Check that `steps` consecutive base-`B` digits starting from `q` (with previous digit `prev`)
are nondecreasing. -/
def checkDigitsNondec : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | q, prev, steps + 1 =>
    let cur := q % kroneckerBase
    decide (prev ≤ cur) && checkDigitsNondec (q / kroneckerBase) cur steps

lemma checkDigitsNondec_spec : ∀ (steps q prev : ℕ),
    checkDigitsNondec q prev steps = true →
    ∀ k < steps, (if k = 0 then prev else (q / kroneckerBase ^ (k - 1)) % kroneckerBase) ≤
      (q / kroneckerBase ^ k) % kroneckerBase
  | 0, _, _, _, k, hk => by omega
  | steps + 1, q, prev, h, k, hk => by
    simp only [checkDigitsNondec, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h0, hrest⟩
    cases k with
    | zero => simpa using h0
    | succ k =>
      have ih := checkDigitsNondec_spec steps (q / kroneckerBase) (q % kroneckerBase) hrest k (by omega)
      cases k with
      | zero => simpa [Nat.div_div_eq_div_mul, pow_one] using ih
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at ih ⊢
        rw [Nat.div_div_eq_div_mul, ← pow_succ'] at ih
        rw [Nat.div_div_eq_div_mul, ← pow_succ'] at ih
        exact ih

/-- Check `(cPoly m).coeff (j - 1) ≤ (cPoly m).coeff j` for all `j ∈ [lo, hi]` using `cNat m`. -/
def checkNatWindow (m lo hi : ℕ) : Bool :=
  let q := cNat m / kroneckerBase ^ (lo - 1)
  checkDigitsNondec (q / kroneckerBase) (q % kroneckerBase) (hi + 1 - lo)

lemma checkNatWindow_spec (m lo hi : ℕ) (hm : 1 ≤ m) (hm64 : m ≤ 64) (hlo : 1 ≤ lo)
    (h : checkNatWindow m lo hi = true) :
    ∀ j, lo ≤ j → j ≤ hi → (cPoly m).coeff (j - 1) ≤ (cPoly m).coeff j := by
  intro j hloj hjhi
  rw [← cNat_digit_eq_coeff m (j - 1) hm hm64, ← cNat_digit_eq_coeff m j hm hm64]
  exact_mod_cast (by
    have hspec := checkDigitsNondec_spec (hi + 1 - lo)
      ((cNat m / kroneckerBase ^ (lo - 1)) / kroneckerBase)
      ((cNat m / kroneckerBase ^ (lo - 1)) % kroneckerBase) h (j - lo) (by omega)
    by_cases hjeq : j = lo
    · subst hjeq
      simp only [Nat.sub_self, ↓reduceIte, pow_zero, Nat.div_one] at hspec
      rw [Nat.div_div_eq_div_mul, ← pow_succ] at hspec
      have hexp : j - 1 + 1 = j := by omega
      rwa [hexp] at hspec
    · have hne : j - lo ≠ 0 := by omega
      simp only [hne, ↓reduceIte] at hspec
      have hmul1 : kroneckerBase ^ (lo - 1) * (kroneckerBase * kroneckerBase ^ (j - lo - 1)) =
          kroneckerBase ^ (j - 1) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have hmul2 : kroneckerBase ^ (lo - 1) * (kroneckerBase * kroneckerBase ^ (j - lo)) =
          kroneckerBase ^ j := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, hmul1] at hspec
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, hmul2] at hspec
      exact hspec)

def checkNatRange (lo hi : ℕ) : Bool :=
  (List.range (hi + 1 - lo)).all fun k =>
    let m := lo + k
    checkNatWindow (m + 1) (cDeg m / 2 + 1) (cDeg (m + 1) / 2)

lemma checkNat19 : checkNatWindow 19 2 (cDeg 19 / 2) = true := by decide

lemma checkNat20 : checkNatWindow 20 2 (cDeg 20 / 2) = true := by decide

set_option exponentiation.threshold 2000 in
lemma checkNatRange_20_to_58 : checkNatRange 20 58 = true := by decide

lemma cPolyInnerRising_of_steps (m : ℕ)
    (hstep : ∀ j, 2 ≤ j → j ≤ cDeg m / 2 → (cPoly m).coeff (j - 1) ≤ (cPoly m).coeff j) :
    CPolyInnerRising m := by
  intro i j hi hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact le_rfl
    · exact le_trans (ih (by omega) (by omega)) (hstep (j + 1) (by omega) hj)

lemma cPolyInnerRising_19 : CPolyInnerRising 19 :=
  cPolyInnerRising_of_steps 19 <|
    checkNatWindow_spec 19 2 (cDeg 19 / 2) (by omega) (by omega) (by omega) checkNat19

lemma cPolyInnerRising_20 : CPolyInnerRising 20 :=
  cPolyInnerRising_of_steps 20 <|
    checkNatWindow_spec 20 2 (cDeg 20 / 2) (by omega) (by omega) (by omega) checkNat20

lemma cPolyInnerRising_base_19_59 : ∀ m, 19 ≤ m → m ≤ 59 → CPolyInnerRising m := by
  have hrange : ∀ m, 20 ≤ m → m ≤ 58 →
      ∀ j, cDeg m / 2 < j → j ≤ cDeg (m + 1) / 2 →
        (cPoly (m + 1)).coeff (j - 1) ≤ (cPoly (m + 1)).coeff j := by
    intro m hm1 hm2
    have h := checkNatRange_20_to_58
    simp only [checkNatRange, List.all_eq_true, List.mem_range] at h
    have hm_ok := h (m - 20) (by omega)
    have hmeq : 20 + (m - 20) = m := by omega
    rw [hmeq] at hm_ok
    have hspec := checkNatWindow_spec (m + 1) (cDeg m / 2 + 1) (cDeg (m + 1) / 2)
      (by omega) (by omega) (by omega) hm_ok
    intro j hj1 hj2
    exact hspec j (by omega) hj2
  have hpair : ∀ k ≤ 39, CPolyInnerRising (19 + k) ∧ CPolyInnerRising (20 + k) := by
    intro k hk
    induction k with
    | zero => exact ⟨cPolyInnerRising_19, cPolyInnerRising_20⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨hprev, hcurr⟩
      refine ⟨by simpa [show 19 + (k + 1) = 20 + k by omega] using hcurr, ?_⟩
      have hstep := cPolyInnerRising_step (m := 20 + k) (by omega)
        (by simpa [show 20 + k - 1 = 19 + k by omega] using hprev)
        hcurr (hrange (20 + k) (by omega) (by omega))
      simpa [show 20 + k + 1 = 20 + (k + 1) by omega] using hstep
  intro m hm1 hm2
  by_cases h19 : m = 19
  · subst h19; exact cPolyInnerRising_19
  · have h := (hpair (m - 20) (by omega)).2
    simpa [show 20 + (m - 20) = m by omega] using h

/-! ## Pure-real Fourier identity for `c_m(j) - c_m(j - 1)` -/

lemma cPoly_ne_zero (m : ℕ) : cPoly m ≠ 0 := by
  intro h
  have h0 : (cPoly m).coeff 0 = 1 := by
    by_cases hm : 2 ≤ m
    · exact prod_Icc_one_add_coeff_zero (a := 2) (b := m) (by omega)
    · have : Finset.Icc 2 m = ∅ := Finset.Icc_eq_empty (by omega)
      simp [cPoly, this]
  rw [h, coeff_zero] at h0
  omega

lemma cPoly_natDegree (m : ℕ) (hm : 2 ≤ m) : (cPoly m).natDegree = cDeg m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm2 : m = 1
    · subst hm2
      have h1 : cPoly 2 = 1 + (X : Polynomial ℤ) ^ 2 := by simp [cPoly]
      rw [h1, cDeg]
      compute_degree!
    · have hmge : 2 ≤ m := by omega
      have hne1 : (1 + (X : Polynomial ℤ) ^ (m + 1)) ≠ 0 := by
        intro h
        have := congr_arg (fun p => p.coeff 0) h
        simp [coeff_X_pow] at this
      have hdeg1 : (1 + (X : Polynomial ℤ) ^ (m + 1)).natDegree = m + 1 := by
        rw [add_comm, ← C_1, natDegree_X_pow_add_C]
      rw [cPoly_succ m (by omega), natDegree_mul hne1 (cPoly_ne_zero m), hdeg1, ih hmge,
        cDeg_succ m hmge]
      omega

lemma cPoly_coeff_eq_zero_of_gt (m u : ℕ) (hm : 2 ≤ m) (hu : cDeg m < u) :
    (cPoly m).coeff u = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rw [cPoly_natDegree m hm]; exact hu)

lemma cPoly_palindromic (m u : ℕ) (hm : 2 ≤ m) (hu : u ≤ cDeg m) :
    (cPoly m).coeff (cDeg m - u) = (cPoly m).coeff u := by
  have hpal : PalindromicPoly (cPoly m) := prod_Icc_one_add_palindromic 2 m
  have h := hpal u (by rw [cPoly_natDegree m hm]; exact hu)
  rw [cPoly_natDegree m hm] at h
  exact h.symm

/-- Pure-real product-to-sum expansion:
`2^(m-1) * ∏_{k=2}^m cos(k x) = ∑_{u=0}^{cDeg m} c_m(u) cos((cDeg m - 2u) x)`. -/
lemma cos_prod_eq_sum (m : ℕ) (hm : 2 ≤ m) (x : ℝ) :
    (2 : ℝ) ^ (m - 1) * ∏ k ∈ Finset.Icc 2 m, Real.cos ((k : ℝ) * x) =
      ∑ u ∈ Finset.range (cDeg m + 1),
        ((cPoly m).coeff u : ℝ) * Real.cos (((cDeg m : ℤ) - 2 * (u : ℤ) : ℤ) * x) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      have hc : cPoly 2 = 1 + (X : Polynomial ℤ) ^ 2 := by simp [cPoly]
      have hd : cDeg 2 = 2 := by decide
      rw [hd]
      simp only [Finset.Icc_self, Finset.prod_singleton,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [hc]
      simp only [coeff_add, coeff_one, coeff_X_pow]
      norm_num
      ring
    · have hmge : 2 ≤ m := by omega
      have hdeg := cDeg_succ m hmge
      have hpow : (2 : ℝ) ^ (m + 1 - 1) = (2 : ℝ) * (2 : ℝ) ^ (m - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow, Finset.prod_Icc_succ_top (by omega : 2 ≤ m + 1)]
      calc (2 : ℝ) * (2 : ℝ) ^ (m - 1) *
            ((∏ k ∈ Finset.Icc 2 m, Real.cos ((k : ℝ) * x)) * Real.cos (((m + 1 : ℕ) : ℝ) * x))
          = ((2 : ℝ) ^ (m - 1) * ∏ k ∈ Finset.Icc 2 m, Real.cos ((k : ℝ) * x)) *
              (2 * Real.cos (((m + 1 : ℕ) : ℝ) * x)) := by ring
        _ = (∑ u ∈ Finset.range (cDeg m + 1),
              ((cPoly m).coeff u : ℝ) * Real.cos (((cDeg m : ℤ) - 2 * (u : ℤ) : ℤ) * x)) *
              (2 * Real.cos (((m + 1 : ℕ) : ℝ) * x)) := by rw [ih hmge]
        _ = ∑ u ∈ Finset.range (cDeg m + 1),
              ((cPoly m).coeff u : ℝ) *
                (Real.cos (((cDeg (m + 1) : ℤ) - 2 * (u : ℤ) : ℤ) * x) +
                 Real.cos (((cDeg (m + 1) : ℤ) - 2 * ((u + (m + 1) : ℕ) : ℤ) : ℤ) * x)) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro u _
            have htrig : 2 * Real.cos (((cDeg m : ℤ) - 2 * (u : ℤ) : ℤ) * x) *
                Real.cos (((m + 1 : ℕ) : ℝ) * x) =
                Real.cos ((((cDeg m : ℤ) - 2 * (u : ℤ) : ℤ) * x) + (((m + 1 : ℕ) : ℝ) * x)) +
                Real.cos ((((cDeg m : ℤ) - 2 * (u : ℤ) : ℤ) * x) - (((m + 1 : ℕ) : ℝ) * x)) := by
              rw [Real.cos_add, Real.cos_sub]; ring
            have ha1 : (((cDeg m : ℤ) - 2 * (u : ℤ) : ℤ) : ℝ) * x + (((m + 1 : ℕ) : ℝ) * x) =
                (((cDeg (m + 1) : ℤ) - 2 * (u : ℤ) : ℤ) : ℝ) * x := by
              rw [hdeg]; push_cast; ring
            have ha2 : (((cDeg m : ℤ) - 2 * (u : ℤ) : ℤ) : ℝ) * x - (((m + 1 : ℕ) : ℝ) * x) =
                (((cDeg (m + 1) : ℤ) - 2 * ((u + (m + 1) : ℕ) : ℤ) : ℤ) : ℝ) * x := by
              rw [hdeg]; push_cast; ring
            rw [← ha1, ← ha2]
            calc ((cPoly m).coeff u : ℝ) * Real.cos (((cDeg m : ℤ) - 2 * (u : ℤ) : ℤ) * x) *
                  (2 * Real.cos (((m + 1 : ℕ) : ℝ) * x))
                = ((cPoly m).coeff u : ℝ) * (2 * Real.cos (((cDeg m : ℤ) - 2 * (u : ℤ) : ℤ) * x) *
                    Real.cos (((m + 1 : ℕ) : ℝ) * x)) := by ring
              _ = _ := by rw [htrig]
        _ = (∑ u ∈ Finset.range (cDeg m + 1),
              ((cPoly m).coeff u : ℝ) * Real.cos (((cDeg (m + 1) : ℤ) - 2 * (u : ℤ) : ℤ) * x)) +
            (∑ u ∈ Finset.range (cDeg m + 1),
              ((cPoly m).coeff u : ℝ) *
                Real.cos (((cDeg (m + 1) : ℤ) - 2 * ((u + (m + 1) : ℕ) : ℤ) : ℤ) * x)) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
        _ = (∑ v ∈ Finset.range (cDeg (m + 1) + 1),
              ((cPoly m).coeff v : ℝ) * Real.cos (((cDeg (m + 1) : ℤ) - 2 * (v : ℤ) : ℤ) * x)) +
            (∑ v ∈ Finset.range (cDeg (m + 1) + 1),
              (if m + 1 ≤ v then ((cPoly m).coeff (v - (m + 1)) : ℝ) else 0) *
                Real.cos (((cDeg (m + 1) : ℤ) - 2 * (v : ℤ) : ℤ) * x)) := by
            congr 1
            · apply Finset.sum_subset (Finset.range_mono (by omega))
              intro v _ hv
              rw [Finset.mem_range] at hv
              rw [cPoly_coeff_eq_zero_of_gt m v hmge (by omega)]
              simp
            · rw [show ∑ v ∈ Finset.range (cDeg (m + 1) + 1),
                  (if m + 1 ≤ v then ((cPoly m).coeff (v - (m + 1)) : ℝ) else 0) *
                    Real.cos (((cDeg (m + 1) : ℤ) - 2 * (v : ℤ) : ℤ) * x) =
                  ∑ v ∈ (Finset.range (cDeg (m + 1) + 1)).filter (fun v => m + 1 ≤ v),
                    ((cPoly m).coeff (v - (m + 1)) : ℝ) *
                      Real.cos (((cDeg (m + 1) : ℤ) - 2 * (v : ℤ) : ℤ) * x) by
                rw [Finset.sum_filter]
                apply Finset.sum_congr rfl
                intro v _; split_ifs <;> simp]
              refine Finset.sum_nbij (fun u => u + (m + 1)) ?_ ?_ ?_ ?_
              · intro u hu
                rw [Finset.mem_filter, Finset.mem_range]
                rw [Finset.mem_range] at hu
                omega
              · intro u₁ _ u₂ _ h; dsimp only at h; omega
              · intro v hv
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hv
                exact ⟨v - (m + 1), Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
                  by dsimp only; omega⟩
              · intro u _; simp only [Nat.add_sub_cancel]
        _ = ∑ v ∈ Finset.range (cDeg (m + 1) + 1),
              ((cPoly (m + 1)).coeff v : ℝ) *
                Real.cos (((cDeg (m + 1) : ℤ) - 2 * (v : ℤ) : ℤ) * x) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro v _
            rw [cPoly_coeff_succ m v (by omega)]
            split_ifs <;> push_cast <;> ring

lemma integral_cos_two_mul_int (N : ℤ) :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos ((2 * N : ℤ) * x) =
      if N = 0 then Real.pi / 2 else 0 := by
  by_cases hN : N = 0
  · subst hN; simp
  · simp only [hN, ↓reduceIte]
    have hc : ((2 * N : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (mul_ne_zero (by norm_num) hN)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun t => Real.sin (((2 * N : ℤ) : ℝ) * t) / ((2 * N : ℤ) : ℝ))
          (Real.cos (((2 * N : ℤ) : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t => ((2 * N : ℤ) : ℝ) * t) ((2 * N : ℤ) : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul ((2 * N : ℤ) : ℝ)
      have h2 := (Real.hasDerivAt_sin (((2 * N : ℤ) : ℝ) * x)).comp x h1
      have h3 := h2.div_const ((2 * N : ℤ) : ℝ)
      rwa [mul_div_cancel_right₀ _ hc] at h3
    have hint : IntervalIntegrable (fun x => Real.cos (((2 * N : ℤ) : ℝ) * x))
        MeasureTheory.volume 0 (Real.pi / 2) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsin_top : Real.sin (((2 * N : ℤ) : ℝ) * (Real.pi / 2)) = 0 := by
      have : ((2 * N : ℤ) : ℝ) * (Real.pi / 2) = (N : ℝ) * Real.pi := by push_cast; ring
      rw [this, Real.sin_int_mul_pi]
    rw [hsin_top, zero_div, mul_zero, Real.sin_zero, zero_div, sub_self]

/-- Pure-real Fourier integral formula for `c_m(j) - c_m(j - 1)`:
`π * (c_m(j) - c_m(j - 1)) = 2^(m+1) * ∫_0^{π/2} sin(x) sin(K x) ∏_{k=2}^m cos(k x) dx`,
where `K = cDeg m + 1 - 2 j`. -/
lemma fourier_cPoly_diff (m j : ℕ) (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hj2 : j ≤ cDeg m / 2) :
    Real.pi * (((cPoly m).coeff j : ℝ) - ((cPoly m).coeff (j - 1) : ℝ)) =
      (2 : ℝ) ^ (m + 1) * ∫ x in (0 : ℝ)..(Real.pi / 2),
        Real.sin x * Real.sin (((cDeg m + 1 - 2 * j : ℕ) : ℝ) * x) *
          ∏ k ∈ Finset.Icc 2 m, Real.cos ((k : ℝ) * x) := by
  set K : ℕ := cDeg m + 1 - 2 * j
  have hKcast : (K : ℤ) = (cDeg m : ℤ) + 1 - 2 * (j : ℤ) := by
    have : 2 * j ≤ cDeg m + 1 := by omega
    omega
  have hpoint : ∀ x : ℝ,
      (2 : ℝ) ^ (m + 1) * (Real.sin x * Real.sin ((K : ℝ) * x) *
        ∏ k ∈ Finset.Icc 2 m, Real.cos ((k : ℝ) * x)) =
      ∑ u ∈ Finset.range (cDeg m + 1),
        ((cPoly m).coeff u : ℝ) *
          (Real.cos ((2 * ((cDeg m : ℤ) - (u : ℤ) - (j : ℤ)) : ℤ) * x) +
           Real.cos ((2 * ((j : ℤ) - (u : ℤ)) : ℤ) * x) -
           Real.cos ((2 * ((cDeg m : ℤ) + 1 - (u : ℤ) - (j : ℤ)) : ℤ) * x) -
           Real.cos ((2 * ((j : ℤ) - 1 - (u : ℤ)) : ℤ) * x)) := by
    intro x
    have hpow : (2 : ℝ) ^ (m + 1) = 4 * (2 : ℝ) ^ (m - 1) := by
      have : m + 1 = (m - 1) + 2 := by omega
      rw [this, pow_add]; ring
    rw [hpow]
    calc 4 * (2 : ℝ) ^ (m - 1) *
          (Real.sin x * Real.sin ((K : ℝ) * x) * ∏ k ∈ Finset.Icc 2 m, Real.cos ((k : ℝ) * x))
        = ((2 : ℝ) ^ (m - 1) * ∏ k ∈ Finset.Icc 2 m, Real.cos ((k : ℝ) * x)) *
            (4 * Real.sin x * Real.sin ((K : ℝ) * x)) := by ring
      _ = (∑ u ∈ Finset.range (cDeg m + 1),
            ((cPoly m).coeff u : ℝ) * Real.cos (((cDeg m : ℤ) - 2 * (u : ℤ) : ℤ) * x)) *
            (4 * Real.sin x * Real.sin ((K : ℝ) * x)) := by rw [cos_prod_eq_sum m hm x]
      _ = _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro u _
          set D : ℤ := (cDeg m : ℤ) - 2 * (u : ℤ)
          have hsin_prod : 2 * Real.sin x * Real.sin ((K : ℝ) * x) =
              Real.cos (((K : ℤ) - 1 : ℤ) * x) - Real.cos (((K : ℤ) + 1 : ℤ) * x) := by
            have h1 : (((K : ℤ) - 1 : ℤ) : ℝ) * x = (K : ℝ) * x - x := by push_cast; ring
            have h2 : (((K : ℤ) + 1 : ℤ) : ℝ) * x = (K : ℝ) * x + x := by push_cast; ring
            rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
          have htrig1 : 2 * Real.cos ((D : ℝ) * x) * Real.cos ((((K : ℤ) - 1 : ℤ) : ℝ) * x) =
              Real.cos ((D : ℝ) * x + (((K : ℤ) - 1 : ℤ) : ℝ) * x) +
              Real.cos ((D : ℝ) * x - (((K : ℤ) - 1 : ℤ) : ℝ) * x) := by
            rw [Real.cos_add, Real.cos_sub]; ring
          have htrig2 : 2 * Real.cos ((D : ℝ) * x) * Real.cos ((((K : ℤ) + 1 : ℤ) : ℝ) * x) =
              Real.cos ((D : ℝ) * x + (((K : ℤ) + 1 : ℤ) : ℝ) * x) +
              Real.cos ((D : ℝ) * x - (((K : ℤ) + 1 : ℤ) : ℝ) * x) := by
            rw [Real.cos_add, Real.cos_sub]; ring
          have ha1 : (D : ℝ) * x + (((K : ℤ) - 1 : ℤ) : ℝ) * x =
              ((2 * ((cDeg m : ℤ) - (u : ℤ) - (j : ℤ)) : ℤ) : ℝ) * x := by
            have : D + ((K : ℤ) - 1) = 2 * ((cDeg m : ℤ) - (u : ℤ) - (j : ℤ)) := by omega
            have h' : ((D + ((K : ℤ) - 1) : ℤ) : ℝ) * x = _ := congrArg (fun z : ℤ => (z : ℝ) * x) this
            simpa [add_mul] using h'
          have ha2 : (D : ℝ) * x - (((K : ℤ) - 1 : ℤ) : ℝ) * x =
              ((2 * ((j : ℤ) - (u : ℤ)) : ℤ) : ℝ) * x := by
            have : D - ((K : ℤ) - 1) = 2 * ((j : ℤ) - (u : ℤ)) := by omega
            have h' : ((D - ((K : ℤ) - 1) : ℤ) : ℝ) * x = _ := congrArg (fun z : ℤ => (z : ℝ) * x) this
            simpa [sub_mul] using h'
          have ha3 : (D : ℝ) * x + (((K : ℤ) + 1 : ℤ) : ℝ) * x =
              ((2 * ((cDeg m : ℤ) + 1 - (u : ℤ) - (j : ℤ)) : ℤ) : ℝ) * x := by
            have : D + ((K : ℤ) + 1) = 2 * ((cDeg m : ℤ) + 1 - (u : ℤ) - (j : ℤ)) := by omega
            have h' : ((D + ((K : ℤ) + 1) : ℤ) : ℝ) * x = _ := congrArg (fun z : ℤ => (z : ℝ) * x) this
            simpa [add_mul] using h'
          have ha4 : (D : ℝ) * x - (((K : ℤ) + 1 : ℤ) : ℝ) * x =
              ((2 * ((j : ℤ) - 1 - (u : ℤ)) : ℤ) : ℝ) * x := by
            have : D - ((K : ℤ) + 1) = 2 * ((j : ℤ) - 1 - (u : ℤ)) := by omega
            have h' : ((D - ((K : ℤ) + 1) : ℤ) : ℝ) * x = _ := congrArg (fun z : ℤ => (z : ℝ) * x) this
            simpa [sub_mul] using h'
          rw [ha1, ha2] at htrig1
          rw [ha3, ha4] at htrig2
          have h4 : Real.cos ((D : ℝ) * x) * (4 * Real.sin x * Real.sin ((K : ℝ) * x)) =
              2 * Real.cos ((D : ℝ) * x) * (2 * Real.sin x * Real.sin ((K : ℝ) * x)) := by ring
          rw [mul_assoc, h4, hsin_prod, mul_sub, htrig1, htrig2]
          ring
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  · have hterm : ∀ u ∈ Finset.range (cDeg m + 1),
        ∫ x in (0 : ℝ)..(Real.pi / 2), ((cPoly m).coeff u : ℝ) *
          (Real.cos ((2 * ((cDeg m : ℤ) - (u : ℤ) - (j : ℤ)) : ℤ) * x) +
           Real.cos ((2 * ((j : ℤ) - (u : ℤ)) : ℤ) * x) -
           Real.cos ((2 * ((cDeg m : ℤ) + 1 - (u : ℤ) - (j : ℤ)) : ℤ) * x) -
           Real.cos ((2 * ((j : ℤ) - 1 - (u : ℤ)) : ℤ) * x)) =
        ((cPoly m).coeff u : ℝ) *
          ((if u = cDeg m - j then Real.pi / 2 else 0) +
           (if u = j then Real.pi / 2 else 0) -
           (if u = cDeg m - (j - 1) then Real.pi / 2 else 0) -
           (if u = j - 1 then Real.pi / 2 else 0)) := by
      intro u hu
      have hule : u ≤ cDeg m := by rw [Finset.mem_range] at hu; omega
      have hc : ∀ N : ℤ, IntervalIntegrable (fun x => Real.cos ((2 * N : ℤ) * x))
          MeasureTheory.volume 0 (Real.pi / 2) := fun N =>
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub ((hc _).add (hc _) |>.sub (hc _)) (hc _),
        intervalIntegral.integral_sub ((hc _).add (hc _)) (hc _),
        intervalIntegral.integral_add (hc _) (hc _),
        integral_cos_two_mul_int, integral_cos_two_mul_int,
        integral_cos_two_mul_int, integral_cos_two_mul_int]
      have h1 : ((cDeg m : ℤ) - (u : ℤ) - (j : ℤ) = 0) ↔ u = cDeg m - j := by omega
      have h2 : ((j : ℤ) - (u : ℤ) = 0) ↔ u = j := by omega
      have h3 : ((cDeg m : ℤ) + 1 - (u : ℤ) - (j : ℤ) = 0) ↔ u = cDeg m - (j - 1) := by omega
      have h4 : ((j : ℤ) - 1 - (u : ℤ) = 0) ↔ u = j - 1 := by omega
      simp only [h1, h2, h3, h4]
    rw [Finset.sum_congr rfl hterm]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
    have hm1 : cDeg m - j ∈ Finset.range (cDeg m + 1) := Finset.mem_range.mpr (by omega)
    have hm2 : j ∈ Finset.range (cDeg m + 1) := Finset.mem_range.mpr (by omega)
    have hm3 : cDeg m - (j - 1) ∈ Finset.range (cDeg m + 1) := Finset.mem_range.mpr (by omega)
    have hm4 : j - 1 ∈ Finset.range (cDeg m + 1) := Finset.mem_range.mpr (by omega)
    simp only [hm1, hm2, hm3, hm4, ↓reduceIte]
    rw [cPoly_palindromic m j hm (by omega), cPoly_palindromic m (j - 1) hm (by omega)]
    ring
  · intro u _
    have hc : ∀ N : ℤ, Continuous (fun x : ℝ => Real.cos ((2 * N : ℤ) * x)) := fun N =>
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    exact (continuous_const.mul ((((hc _).add (hc _)).sub (hc _)).sub (hc _))).intervalIntegrable _ _

/-! ## Elementary trig/exp inequalities and main-interval lower bound (`m ≥ 60`) -/

lemma one_sub_sq_div_two_le_cos {t : ℝ} (ht : 0 ≤ t) : 1 - t ^ 2 / 2 ≤ Real.cos t := by
  have hmono : MonotoneOn (fun s => Real.cos s - (1 - s ^ 2 / 2)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro x hx
      have hx0 : 0 ≤ x := le_of_lt (by simpa using hx)
      have hd : HasDerivAt (fun s => Real.cos s - (1 - s ^ 2 / 2)) (-Real.sin x + x) x := by
        have h1 := Real.hasDerivAt_cos x
        have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-x) x := by
          have := ((hasDerivAt_pow 2 x).div_const (2 : ℝ)).const_sub 1
          convert this using 1; ring
        convert h1.sub h2 using 1; ring
      rw [hd.deriv]
      linarith [Real.sin_le hx0]
  have h0 := hmono (le_refl (0 : ℝ)) ht ht
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, sub_self] at h0
  linarith

lemma sub_cube_div_six_le_sin {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  have hmono : MonotoneOn (fun s => Real.sin s - (s - s ^ 3 / 6)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro x hx
      have hx0 : 0 ≤ x := le_of_lt (by simpa using hx)
      have hd : HasDerivAt (fun s => Real.sin s - (s - s ^ 3 / 6))
          (Real.cos x - (1 - x ^ 2 / 2)) x := by
        have h1 := Real.hasDerivAt_sin x
        have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - (3 : ℝ) * x ^ 2 / 6) x := by
          simpa using (hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 3 x).div_const (6 : ℝ))
        have h3 := h1.fun_sub h2
        have heq : Real.cos x - (1 - (3 : ℝ) * x ^ 2 / 6) = Real.cos x - (1 - x ^ 2 / 2) := by ring
        rwa [heq] at h3
      rw [hd.deriv]
      linarith [one_sub_sq_div_two_le_cos hx0]
  have h0 := hmono (le_refl (0 : ℝ)) ht ht
  simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self] at h0
  linarith

lemma exp_neg_58_sq_le_cos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-(58 / 100 : ℝ) * t ^ 2) ≤ Real.cos t := by
  have hcos : 1 - t ^ 2 / 2 ≤ Real.cos t := one_sub_sq_div_two_le_cos ht0
  have hexp : 1 + (58 / 100 : ℝ) * t ^ 2 ≤ Real.exp ((58 / 100 : ℝ) * t ^ 2) := by
    linarith [Real.add_one_le_exp ((58 / 100 : ℝ) * t ^ 2)]
  have hprod : 1 ≤ (1 - t ^ 2 / 2) * (1 + (58 / 100 : ℝ) * t ^ 2) := by
    have hsq : t ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [sq_nonneg t]
  have hpos : 0 < Real.exp ((58 / 100 : ℝ) * t ^ 2) := Real.exp_pos _
  have h1 : 1 ≤ (1 - t ^ 2 / 2) * Real.exp ((58 / 100 : ℝ) * t ^ 2) := by
    have hnonneg : 0 ≤ 1 - t ^ 2 / 2 := by nlinarith
    exact le_trans hprod (mul_le_mul_of_nonneg_left hexp hnonneg)
  have h2 : Real.exp (-(58 / 100 : ℝ) * t ^ 2) ≤ 1 - t ^ 2 / 2 := by
    have : -(58 / 100 : ℝ) * t ^ 2 = -((58 / 100 : ℝ) * t ^ 2) := by ring
    rw [this, Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀' hpos).mpr (by linarith)
  linarith

lemma sum_sq_Icc_two (m : ℕ) (hm : 2 ≤ m) :
    ∑ k ∈ Finset.Icc 2 m, (k : ℝ) ^ 2 = (m : ℝ) * (m + 1) * (2 * m + 1) / 6 - 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm1 : m = 1
    · subst hm1; norm_num
    · rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih (by omega)]
      push_cast; ring

lemma sum_sq_Icc_two_bound (m : ℕ) (hm : 60 ≤ m) :
    (58 / 100 : ℝ) * ∑ k ∈ Finset.Icc 2 m, (k : ℝ) ^ 2 ≤ (1 / 5 : ℝ) * (m : ℝ) ^ 3 := by
  rw [sum_sq_Icc_two m (by omega)]
  have hmR : (60 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  nlinarith [sq_nonneg ((m : ℝ) - 60)]

lemma integral_mul_exp_neg_sq (c u v : ℝ) (hc : 0 < c) :
    ∫ x in u..v, x * Real.exp (-c * x ^ 2) =
      (Real.exp (-c * u ^ 2) - Real.exp (-c * v ^ 2)) / (2 * c) := by
  have hderiv : ∀ x ∈ Set.uIcc u v,
      HasDerivAt (fun t => -Real.exp (-c * t ^ 2) / (2 * c)) (x * Real.exp (-c * x ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -c * t ^ 2) (-c * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (-c)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-c * t ^ 2))
        (Real.exp (-c * x ^ 2) * (-c * (2 * x))) x :=
      h1.exp
    have h3 : HasDerivAt (fun t : ℝ => -Real.exp (-c * t ^ 2) / (2 * c))
        (-(Real.exp (-c * x ^ 2) * (-c * (2 * x))) / (2 * c)) x :=
      (h2.neg).div_const (2 * c)
    have heq : -(Real.exp (-c * x ^ 2) * (-c * (2 * x))) / (2 * c) = x * Real.exp (-c * x ^ 2) := by
      field_simp [hc.ne']
    rwa [heq] at h3
  have hint : IntervalIntegrable (fun x => x * Real.exp (-c * x ^ 2)) MeasureTheory.volume u v :=
    (by fun_prop : Continuous fun x : ℝ => x * Real.exp (-c * x ^ 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

lemma exp_const_lb :
    (83 / 100 : ℝ) ≤ (99 / 100 : ℝ) ^ 2 *
      (Real.exp (-5 / 18 : ℝ) + Real.exp (-10 / 9 : ℝ) - 2 * Real.exp (-5 / 2 : ℝ)) := by
  have h1 : (31 / 36 : ℝ) ≤ Real.exp (-5 / 36 : ℝ) := by
    linarith [Real.add_one_le_exp (-5 / 36 : ℝ)]
  have h2 : (31 / 36 : ℝ) ^ 2 ≤ Real.exp (-5 / 18 : ℝ) := by
    have heq : Real.exp (-5 / 18 : ℝ) = (Real.exp (-5 / 36 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [heq]
    exact pow_le_pow_left₀ (by norm_num) h1 2
  have h3 : (31 / 36 : ℝ) ^ 8 ≤ Real.exp (-10 / 9 : ℝ) := by
    have heq : Real.exp (-10 / 9 : ℝ) = (Real.exp (-5 / 36 : ℝ)) ^ 8 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [heq]
    exact pow_le_pow_left₀ (by norm_num) h1 8
  have h4 : Real.exp (-5 / 2 : ℝ) ≤ (32 / 37 : ℝ) ^ 16 := by
    have hb : (37 / 32 : ℝ) ≤ Real.exp (5 / 32 : ℝ) := by
      linarith [Real.add_one_le_exp (5 / 32 : ℝ)]
    have hpow : (37 / 32 : ℝ) ^ 16 ≤ Real.exp (5 / 2 : ℝ) := by
      have heq : Real.exp (5 / 2 : ℝ) = (Real.exp (5 / 32 : ℝ)) ^ 16 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [heq]
      exact pow_le_pow_left₀ (by norm_num) hb 16
    have heq2 : Real.exp (-5 / 2 : ℝ) = (Real.exp (5 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; norm_num
    rw [heq2]
    have hinv : (Real.exp (5 / 2 : ℝ))⁻¹ ≤ ((37 / 32 : ℝ) ^ 16)⁻¹ :=
      inv_anti₀ (by positivity) hpow
    calc (Real.exp (5 / 2 : ℝ))⁻¹ ≤ ((37 / 32 : ℝ) ^ 16)⁻¹ := hinv
      _ = (32 / 37 : ℝ) ^ 16 := by norm_num
  have hnum : (83 / 100 : ℝ) ≤ (99 / 100 : ℝ) ^ 2 *
      ((31 / 36 : ℝ) ^ 2 + (31 / 36 : ℝ) ^ 8 - 2 * (32 / 37 : ℝ) ^ 16) := by norm_num
  nlinarith

/-- Main-interval lower bound for `m ≥ 60` and `1 ≤ K ≤ m + 1`:
`∫_0^{π/(2m)} sin(x) sin(K x) ∏_{k=2}^m cos(k x) dx ≥ (243/100) / (m^4 * √m)`. -/
lemma fourier_main_lb (m K : ℕ) (hm : 60 ≤ m) (hK1 : 1 ≤ K) (hK2 : K ≤ m + 1) :
    (243 / 100 : ℝ) / ((m : ℝ) ^ 4 * Real.sqrt (m : ℝ)) ≤
      ∫ x in (0 : ℝ)..(Real.pi / (2 * (m : ℝ))),
        Real.sin x * Real.sin ((K : ℝ) * x) *
          ∏ k ∈ Finset.Icc 2 m, Real.cos ((k : ℝ) * x) := by
  let f : ℝ → ℝ := fun x =>
    Real.sin x * Real.sin ((K : ℝ) * x) * ∏ k ∈ Finset.Icc 2 m, Real.cos ((k : ℝ) * x)
  have hf_cont : Continuous f :=
    (Real.continuous_sin.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
      (continuous_finsetProd _ fun k _ =>
        Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hmR : (60 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  set c : ℝ := (1 / 5 : ℝ) * (m : ℝ) ^ 3
  have hcpos : 0 < c := by positivity
  set b : ℝ := Real.sqrt (5 / (2 * c))
  have hbpos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hbsq : b ^ 2 = 5 / (2 * c) := Real.sq_sqrt (by positivity)
  have hcb : c * b ^ 2 = 5 / 2 := by rw [hbsq]; field_simp [hcpos.ne']
  have hmb : ((m : ℝ) + 1) * b ≤ 1 / 2 := by
    have hsq : (((m : ℝ) + 1) * b) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, hbsq]
      have h1 : 5 / (2 * c) = 25 / (2 * (m : ℝ) ^ 3) := by
        simp only [c]; field_simp [hmpos.ne']; ring
      rw [h1]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((m : ℝ) - 60)]
    nlinarith [sq_nonneg (((m : ℝ) + 1) * b - 1 / 2)]
  have hb_lt_top : b ≤ Real.pi / (2 * (m : ℝ)) := by
    have hpi : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hf_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / (2 * (m : ℝ))), 0 ≤ f x := by
    intro x ⟨hx0, hx1⟩
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hsin1 : 0 ≤ Real.sin x := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi hx0
      have : Real.pi / (2 * (m : ℝ)) ≤ Real.pi :=
        div_le_self hpi_pos.le (by linarith)
      linarith
    have hsin2 : 0 ≤ Real.sin ((K : ℝ) * x) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      have hKR : (K : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hK2
      have h1 : (K : ℝ) * x ≤ ((m : ℝ) + 1) * (Real.pi / (2 * (m : ℝ))) :=
        mul_le_mul hKR hx1 hx0 (by positivity)
      have h2 : ((m : ℝ) + 1) * (Real.pi / (2 * (m : ℝ))) ≤ Real.pi := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have hprod : 0 ≤ ∏ k ∈ Finset.Icc 2 m, Real.cos ((k : ℝ) * x) := by
      apply Finset.prod_nonneg
      intro k hk
      have hk1 : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
      apply Real.cos_nonneg_of_mem_Icc
      constructor
      · linarith [mul_nonneg hk0 hx0]
      · have h1 : (k : ℝ) * x ≤ (m : ℝ) * (Real.pi / (2 * (m : ℝ))) :=
          mul_le_mul hk1 hx1 hx0 (by positivity)
        have h2 : (m : ℝ) * (Real.pi / (2 * (m : ℝ))) = Real.pi / 2 := by
          field_simp [hmpos.ne']
        linarith
    exact mul_nonneg (mul_nonneg hsin1 hsin2) hprod
  -- Lower bound on `f x` for `x ∈ [0, b]`
  have hf_lb : ∀ x ∈ Set.Icc (0 : ℝ) b,
      (99 / 100 : ℝ) ^ 2 * x ^ 2 * Real.exp (-c * x ^ 2) ≤ f x := by
    intro x ⟨hx0, hxb⟩
    have hx_small : x ≤ 1 / 5 := by
      have : b ≤ 1 / 5 := by nlinarith
      linarith
    have hsin_x : (99 / 100 : ℝ) * x ≤ Real.sin x := by
      have h1 := sub_cube_div_six_le_sin hx0
      have h2 : x ^ 3 / 6 ≤ (1 / 100 : ℝ) * x := by
        have : x ^ 2 ≤ 1 / 25 := by nlinarith
        nlinarith
      linarith
    have hsin_Kx : Real.sin x ≤ Real.sin ((K : ℝ) * x) := by
      have hKR1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      have hKR2 : (K : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hK2
      have hpi2 : (1 / 2 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_d2]
      have hKx_hi : (K : ℝ) * x ≤ Real.pi / 2 := by
        have h1 : (K : ℝ) * x ≤ ((m : ℝ) + 1) * b := mul_le_mul hKR2 hxb hx0 (by positivity)
        linarith
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith⟩
        ⟨by linarith [Real.pi_pos, mul_nonneg (by positivity : (0 : ℝ) ≤ K) hx0], hKx_hi⟩
        (by nlinarith)
    have hprod_ge : Real.exp (-c * x ^ 2) ≤ ∏ k ∈ Finset.Icc 2 m, Real.cos ((k : ℝ) * x) := by
      have h1 : ∏ k ∈ Finset.Icc 2 m, Real.exp (-(58 / 100 : ℝ) * ((k : ℝ) * x) ^ 2) ≤
          ∏ k ∈ Finset.Icc 2 m, Real.cos ((k : ℝ) * x) := by
        have hle : ∀ k ∈ Finset.Icc 2 m,
            Real.exp (-(58 / 100 : ℝ) * ((k : ℝ) * x) ^ 2) ≤ Real.cos ((k : ℝ) * x) := by
          intro k hk
          have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
          have hkx_hi : (k : ℝ) * x ≤ 1 / 2 := by
            have : (k : ℝ) * x ≤ ((m : ℝ) + 1) * b :=
              mul_le_mul (by linarith) hxb hx0 (by positivity)
            linarith
          exact exp_neg_58_sq_le_cos (by positivity) hkx_hi
        suffices ∀ (s : Finset ℕ),
            (∀ k ∈ s, Real.exp (-(58 / 100 : ℝ) * ((k : ℝ) * x) ^ 2) ≤ Real.cos ((k : ℝ) * x)) →
            ∏ k ∈ s, Real.exp (-(58 / 100 : ℝ) * ((k : ℝ) * x) ^ 2) ≤
              ∏ k ∈ s, Real.cos ((k : ℝ) * x) from this _ hle
        intro s hs
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s has ih =>
          rw [Finset.prod_cons, Finset.prod_cons]
          have ha := hs a (Finset.mem_cons_self a s)
          have hrest := ih (fun k hk => hs k (Finset.mem_cons_of_mem hk))
          exact mul_le_mul ha hrest (Finset.prod_nonneg fun k _ => (Real.exp_pos _).le)
            (le_trans (Real.exp_pos _).le ha)
      rw [← Real.exp_sum] at h1
      have hsum_eq : ∑ k ∈ Finset.Icc 2 m, (-(58 / 100 : ℝ) * ((k : ℝ) * x) ^ 2) =
          -((58 / 100 : ℝ) * ∑ k ∈ Finset.Icc 2 m, (k : ℝ) ^ 2) * x ^ 2 := by
        rw [Finset.mul_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k _; ring
      rw [hsum_eq] at h1
      have hexp_le : Real.exp (-c * x ^ 2) ≤
          Real.exp (-((58 / 100 : ℝ) * ∑ k ∈ Finset.Icc 2 m, (k : ℝ) ^ 2) * x ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hbnd : (58 / 100 : ℝ) * ∑ k ∈ Finset.Icc 2 m, (k : ℝ) ^ 2 ≤ c :=
          sum_sq_Icc_two_bound m hm
        nlinarith [sq_nonneg x]
      exact le_trans hexp_le h1
    have hsin_prod : (99 / 100 : ℝ) ^ 2 * x ^ 2 ≤ Real.sin x * Real.sin ((K : ℝ) * x) := by
      have hnonneg : 0 ≤ (99 / 100 : ℝ) * x := by positivity
      have h2 : (99 / 100 : ℝ) * x ≤ Real.sin ((K : ℝ) * x) := le_trans hsin_x hsin_Kx
      calc (99 / 100 : ℝ) ^ 2 * x ^ 2 = ((99 / 100 : ℝ) * x) * ((99 / 100 : ℝ) * x) := by ring
        _ ≤ Real.sin x * Real.sin ((K : ℝ) * x) := mul_le_mul hsin_x h2 hnonneg (by linarith)
    exact mul_le_mul hsin_prod hprod_ge (Real.exp_pos _).le
      (le_trans (by positivity) hsin_prod)
  -- Split `[0, π/(2m)]` at `b/3`, `2b/3`, `b`
  have hint_all : ∀ u v : ℝ, IntervalIntegrable f MeasureTheory.volume u v :=
    fun u v => hf_cont.intervalIntegrable u v
  have hge_b : ∫ x in (0 : ℝ)..b, f x ≤ ∫ x in (0 : ℝ)..(Real.pi / (2 * (m : ℝ))), f x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 b)
      (hint_all b (Real.pi / (2 * (m : ℝ))))]
    have htail_nn : 0 ≤ ∫ x in b..(Real.pi / (2 * (m : ℝ))), f x :=
      intervalIntegral.integral_nonneg hb_lt_top fun x hx =>
        hf_nonneg x ⟨le_trans hbpos.le hx.1, hx.2⟩
    linarith
  have hge_sub : (∫ x in (b / 3)..(2 * b / 3), f x) + (∫ x in (2 * b / 3)..b, f x) ≤
      ∫ x in (0 : ℝ)..b, f x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint_all (b / 3) (2 * b / 3))
      (hint_all (2 * b / 3) b)]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (b / 3))
      (hint_all (b / 3) b)]
    have h0_nn : 0 ≤ ∫ x in (0 : ℝ)..(b / 3), f x :=
      intervalIntegral.integral_nonneg (by linarith) fun x hx =>
        hf_nonneg x ⟨hx.1, le_trans hx.2 (by linarith)⟩
    linarith
  -- Lower bound each subinterval by a multiple of `x * exp(-c x^2)`
  have hsub1 : (99 / 100 : ℝ) ^ 2 * (b / 3) *
      ((Real.exp (-5 / 18 : ℝ) - Real.exp (-10 / 9 : ℝ)) / (2 * c)) ≤
      ∫ x in (b / 3)..(2 * b / 3), f x := by
    have heq1 : -c * (b / 3) ^ 2 = -5 / 18 := by
      have : -c * (b / 3) ^ 2 = -(c * b ^ 2) / 9 := by ring
      rw [this, hcb]; ring
    have heq2 : -c * (2 * b / 3) ^ 2 = -10 / 9 := by
      have : -c * (2 * b / 3) ^ 2 = -4 * (c * b ^ 2) / 9 := by ring
      rw [this, hcb]; ring
    rw [← heq1, ← heq2, ← integral_mul_exp_neg_sq c (b / 3) (2 * b / 3) hcpos,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith)
      ((by fun_prop : Continuous fun x : ℝ =>
        (99 / 100 : ℝ) ^ 2 * (b / 3) * (x * Real.exp (-c * x ^ 2))).intervalIntegrable _ _)
      (hint_all _ _)
    intro x hx
    have h1 := hf_lb x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 : (99 / 100 : ℝ) ^ 2 * (b / 3) * (x * Real.exp (-c * x ^ 2)) ≤
        (99 / 100 : ℝ) ^ 2 * x ^ 2 * Real.exp (-c * x ^ 2) := by
      have : (b / 3) * x ≤ x ^ 2 := by nlinarith [hx.1]
      nlinarith [Real.exp_pos (-c * x ^ 2)]
    linarith
  have hsub2 : (99 / 100 : ℝ) ^ 2 * (2 * b / 3) *
      ((Real.exp (-10 / 9 : ℝ) - Real.exp (-5 / 2 : ℝ)) / (2 * c)) ≤
      ∫ x in (2 * b / 3)..b, f x := by
    have heq1 : -c * (2 * b / 3) ^ 2 = -10 / 9 := by
      have : -c * (2 * b / 3) ^ 2 = -4 * (c * b ^ 2) / 9 := by ring
      rw [this, hcb]; ring
    have heq2 : -c * b ^ 2 = -5 / 2 := by linarith
    rw [← heq1, ← heq2, ← integral_mul_exp_neg_sq c (2 * b / 3) b hcpos,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith)
      ((by fun_prop : Continuous fun x : ℝ =>
        (99 / 100 : ℝ) ^ 2 * (2 * b / 3) * (x * Real.exp (-c * x ^ 2))).intervalIntegrable _ _)
      (hint_all _ _)
    intro x hx
    have h1 := hf_lb x ⟨by linarith [hx.1], hx.2⟩
    have h2 : (99 / 100 : ℝ) ^ 2 * (2 * b / 3) * (x * Real.exp (-c * x ^ 2)) ≤
        (99 / 100 : ℝ) ^ 2 * x ^ 2 * Real.exp (-c * x ^ 2) := by
      have : (2 * b / 3) * x ≤ x ^ 2 := by nlinarith [hx.1]
      nlinarith [Real.exp_pos (-c * x ^ 2)]
    linarith
  -- Combine constants
  have hcomb : (83 / 100 : ℝ) * (b / (6 * c)) ≤ ∫ x in (0 : ℝ)..(Real.pi / (2 * (m : ℝ))), f x := by
    have hsum_id : (99 / 100 : ℝ) ^ 2 * (b / 3) *
          ((Real.exp (-5 / 18 : ℝ) - Real.exp (-10 / 9 : ℝ)) / (2 * c)) +
        (99 / 100 : ℝ) ^ 2 * (2 * b / 3) *
          ((Real.exp (-10 / 9 : ℝ) - Real.exp (-5 / 2 : ℝ)) / (2 * c)) =
        ((99 / 100 : ℝ) ^ 2 *
          (Real.exp (-5 / 18 : ℝ) + Real.exp (-10 / 9 : ℝ) - 2 * Real.exp (-5 / 2 : ℝ))) *
          (b / (6 * c)) := by ring
    have hstep1 : (83 / 100 : ℝ) * (b / (6 * c)) ≤
        ((99 / 100 : ℝ) ^ 2 *
          (Real.exp (-5 / 18 : ℝ) + Real.exp (-10 / 9 : ℝ) - 2 * Real.exp (-5 / 2 : ℝ))) *
          (b / (6 * c)) :=
      mul_le_mul_of_nonneg_right exp_const_lb (by positivity)
    linarith
  -- Express `b / (6 * c)` in terms of `m^4 * √m`
  have hbc : (243 / 100 : ℝ) / ((m : ℝ) ^ 4 * Real.sqrt (m : ℝ)) ≤
      (83 / 100 : ℝ) * (b / (6 * c)) := by
    have hsqrt2 : Real.sqrt 2 ≤ 1415 / 1000 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    have hb_eq : b = 5 / (Real.sqrt 2 * (m : ℝ) * Real.sqrt (m : ℝ)) := by
      have harg : 5 / (2 * c) = 25 / (2 * (m : ℝ) ^ 3) := by
        simp only [c]; field_simp [hmpos.ne']; ring
      rw [show b = Real.sqrt (5 / (2 * c)) from rfl, harg, Real.sqrt_div (by norm_num),
        show Real.sqrt 25 = 5 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num,
        Real.sqrt_mul (by norm_num),
        show (m : ℝ) ^ 3 = (m : ℝ) ^ 2 * (m : ℝ) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hmpos.le]
      ring
    rw [hb_eq]
    simp only [c]
    have hdenom : (0 : ℝ) < Real.sqrt 2 * (m : ℝ) * Real.sqrt (m : ℝ) := by positivity
    have hsimp : (83 / 100 : ℝ) *
        (5 / (Real.sqrt 2 * (m : ℝ) * Real.sqrt (m : ℝ)) / (6 * ((1 / 5 : ℝ) * (m : ℝ) ^ 3))) =
        (83 * 25 / 600 : ℝ) / (Real.sqrt 2 * ((m : ℝ) ^ 4 * Real.sqrt (m : ℝ))) := by
      field_simp [hmpos.ne', (Real.sqrt_pos.mpr hmpos).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      ring
    rw [hsimp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum : (243 / 100 : ℝ) * Real.sqrt 2 ≤ 83 * 25 / 600 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 4 * Real.sqrt (m : ℝ))
    linarith
  exact le_trans hbc hcomb

/-! ## AM-GM, Dirichlet kernel, and 3-region tail upper bound (`m ≥ 60`) -/

/-- Elementary AM-GM via `add_one_le_exp`:
for any nonnegative numbers `a_k` on a finite set `s` of size `n = s.card`,
`∏ k ∈ s, a k ≤ ((∑ k ∈ s, a k) / n) ^ n`. -/
lemma prod_le_avg_pow {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ k ∈ s, 0 ≤ a k)
    (hs : s.Nonempty) :
    ∏ k ∈ s, a k ≤ ((∑ k ∈ s, a k) / (s.card : ℝ)) ^ s.card := by
  set n : ℕ := s.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hs.card_pos
  set A : ℝ := (∑ k ∈ s, a k) / (n : ℝ)
  have hA_nn : 0 ≤ A := div_nonneg (Finset.sum_nonneg ha) hn_pos.le
  by_cases hA0 : A = 0
  · have hsum0 : ∑ k ∈ s, a k = 0 := by
      have : (∑ k ∈ s, a k) / (n : ℝ) = 0 := hA0
      exact (div_eq_zero_iff.mp this).resolve_right hn_pos.ne'
    rcases hs with ⟨k₀, hk₀⟩
    have hak₀ : a k₀ = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hsum0 k₀ hk₀
    rw [Finset.prod_eq_zero hk₀ hak₀, hA0, zero_pow (Nat.ne_of_gt (Finset.Nonempty.card_pos ⟨k₀, hk₀⟩))]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hprod_div : ∏ k ∈ s, (a k / A) ≤ ∏ k ∈ s, Real.exp (a k / A - 1) := by
      suffices ∀ (t : Finset ι), (∀ k ∈ t, 0 ≤ a k / A) →
          (∀ k ∈ t, a k / A ≤ Real.exp (a k / A - 1)) →
          ∏ k ∈ t, (a k / A) ≤ ∏ k ∈ t, Real.exp (a k / A - 1) from
        this s (fun k hk => div_nonneg (ha k hk) hA_pos.le)
          (fun k _ => by linarith [Real.add_one_le_exp (a k / A - 1)])
      intro t ht_nn ht_le
      induction t using Finset.cons_induction with
      | empty => simp
      | cons x t hx ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        exact mul_le_mul (ht_le x (Finset.mem_cons_self x t))
          (ih (fun k hk => ht_nn k (Finset.mem_cons_of_mem hk))
              (fun k hk => ht_le k (Finset.mem_cons_of_mem hk)))
          (Finset.prod_nonneg fun k hk => ht_nn k (Finset.mem_cons_of_mem hk))
          (Real.exp_pos _).le
    rw [← Real.exp_sum] at hprod_div
    have hsum_zero : ∑ k ∈ s, (a k / A - 1) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsum_eq : ∑ k ∈ s, a k = A * (n : ℝ) := by
        simp only [A]; field_simp [hn_pos.ne']
      rw [hsum_eq, mul_div_cancel_left₀ _ hA_pos.ne']
      simp [n]
    rw [hsum_zero, Real.exp_zero] at hprod_div
    have hprod_eq : ∏ k ∈ s, (a k / A) = (∏ k ∈ s, a k) / A ^ n := by
      rw [Finset.prod_div_distrib, Finset.prod_const]
    rw [hprod_eq, div_le_one (pow_pos hA_pos n)] at hprod_div
    exact hprod_div

/-- Consequence of AM-GM: if `(1 - r^2) * (m - 1) ≤ ∑_{k=2}^m sin^2(k x)` and `0 ≤ r`,
then `|∏_{k=2}^m cos(k x)| ≤ r ^ (m - 1)`. -/
lemma prod_cos_abs_le_of_sum_sin_sq {m : ℕ} (hm : 2 ≤ m) {x r : ℝ} (hr : 0 ≤ r)
    (hS : (1 - r ^ 2) * ((m : ℝ) - 1) ≤ ∑ k ∈ Finset.Icc 2 m, (Real.sin ((k : ℝ) * x)) ^ 2) :
    |∏ k ∈ Finset.Icc 2 m, Real.cos ((k : ℝ) * x)| ≤ r ^ (m - 1) := by
  have hcard : (Finset.Icc 2 m).card = m - 1 := by rw [Nat.card_Icc]; omega
  have hcardR : ((Finset.Icc 2 m).card : ℝ) = (m : ℝ) - 1 := by
    rw [hcard, Nat.cast_sub (by omega), Nat.cast_one]
  have hne : (Finset.Icc 2 m).Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hamgm := prod_le_avg_pow (Finset.Icc 2 m) (fun k => (Real.cos ((k : ℝ) * x)) ^ 2)
    (fun k _ => sq_nonneg _) hne
  have hcos_sum : ∑ k ∈ Finset.Icc 2 m, (Real.cos ((k : ℝ) * x)) ^ 2 =
      ((m : ℝ) - 1) - ∑ k ∈ Finset.Icc 2 m, (Real.sin ((k : ℝ) * x)) ^ 2 := by
    have hpt : ∀ k ∈ Finset.Icc 2 m,
        (Real.cos ((k : ℝ) * x)) ^ 2 = 1 - (Real.sin ((k : ℝ) * x)) ^ 2 := by
      intro k _; linarith [Real.sin_sq_add_cos_sq ((k : ℝ) * x)]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      hcardR]
  have havg_le : (∑ k ∈ Finset.Icc 2 m, (Real.cos ((k : ℝ) * x)) ^ 2) /
      ((Finset.Icc 2 m).card : ℝ) ≤ r ^ 2 := by
    rw [hcos_sum, hcardR, div_le_iff₀ hm1_pos]
    nlinarith
  have havg_nn : 0 ≤ (∑ k ∈ Finset.Icc 2 m, (Real.cos ((k : ℝ) * x)) ^ 2) /
      ((Finset.Icc 2 m).card : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) (by rw [hcardR]; linarith)
  have hsq : (∏ k ∈ Finset.Icc 2 m, Real.cos ((k : ℝ) * x)) ^ 2 ≤ (r ^ (m - 1)) ^ 2 := by
    rw [← Finset.prod_pow]
    calc ∏ k ∈ Finset.Icc 2 m, (Real.cos ((k : ℝ) * x)) ^ 2
        ≤ ((∑ k ∈ Finset.Icc 2 m, (Real.cos ((k : ℝ) * x)) ^ 2) /
            ((Finset.Icc 2 m).card : ℝ)) ^ (Finset.Icc 2 m).card := hamgm
      _ ≤ (r ^ 2) ^ (Finset.Icc 2 m).card := pow_le_pow_left₀ havg_nn havg_le _
      _ = (r ^ (m - 1)) ^ 2 := by rw [hcard, ← pow_mul, ← pow_mul, mul_comm]
  have habs_sq : |∏ k ∈ Finset.Icc 2 m, Real.cos ((k : ℝ) * x)| ^ 2 ≤ (r ^ (m - 1)) ^ 2 := by
    rwa [sq_abs]
  nlinarith [sq_nonneg (|∏ k ∈ Finset.Icc 2 m, Real.cos ((k : ℝ) * x)| - r ^ (m - 1)),
    abs_nonneg (∏ k ∈ Finset.Icc 2 m, Real.cos ((k : ℝ) * x)), pow_nonneg hr (m - 1)]

/-- Dirichlet-kernel identity (cleared of denominators):
`4 sin x * ∑_{k=1}^m sin^2(k x) = (2m + 1) sin x - sin((2m + 1) x)`. -/
lemma four_sin_mul_sum_sin_sq (m : ℕ) (hm : 1 ≤ m) (x : ℝ) :
    4 * Real.sin x * ∑ k ∈ Finset.Icc 1 m, (Real.sin ((k : ℝ) * x)) ^ 2 =
      (2 * (m : ℝ) + 1) * Real.sin x - Real.sin ((2 * (m : ℝ) + 1) * x) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul, zero_add]
      have h3 : Real.sin ((2 * 1 + 1) * x) = Real.sin (3 * x) := by ring_nf
      rw [h3, Real.sin_three_mul]
      ring
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih (by omega)]
      have hstep : 4 * Real.sin x * (Real.sin (((m + 1 : ℕ) : ℝ) * x)) ^ 2 =
          2 * Real.sin x + Real.sin ((2 * (m : ℝ) + 1) * x) -
            Real.sin ((2 * ((m + 1 : ℕ) : ℝ) + 1) * x) := by
        have hcos2 : 2 * (Real.sin (((m + 1 : ℕ) : ℝ) * x)) ^ 2 =
            1 - Real.cos (2 * (((m + 1 : ℕ) : ℝ) * x)) := by
          have := Real.cos_two_mul (((m + 1 : ℕ) : ℝ) * x)
          linarith [Real.sin_sq_add_cos_sq (((m + 1 : ℕ) : ℝ) * x)]
        have htrig : 2 * Real.sin x * Real.cos (2 * (((m + 1 : ℕ) : ℝ) * x)) =
            Real.sin ((2 * ((m + 1 : ℕ) : ℝ) + 1) * x) -
              Real.sin ((2 * (m : ℝ) + 1) * x) := by
          have ha : (2 * ((m + 1 : ℕ) : ℝ) + 1) * x =
              2 * (((m + 1 : ℕ) : ℝ) * x) + x := by push_cast; ring
          have hb : (2 * (m : ℝ) + 1) * x =
              2 * (((m + 1 : ℕ) : ℝ) * x) - x := by push_cast; ring
          rw [ha, hb, Real.sin_add, Real.sin_sub]
          ring
        calc 4 * Real.sin x * (Real.sin (((m + 1 : ℕ) : ℝ) * x)) ^ 2
            = 2 * Real.sin x * (2 * (Real.sin (((m + 1 : ℕ) : ℝ) * x)) ^ 2) := by ring
          _ = 2 * Real.sin x * (1 - Real.cos (2 * (((m + 1 : ℕ) : ℝ) * x))) := by rw [hcos2]
          _ = 2 * Real.sin x - 2 * Real.sin x * Real.cos (2 * (((m + 1 : ℕ) : ℝ) * x)) := by ring
          _ = _ := by rw [htrig]; ring
      rw [hstep]
      push_cast
      ring

lemma sum_sin_sq_Icc_two (m : ℕ) (hm : 2 ≤ m) {x : ℝ} (hsin : Real.sin x ≠ 0) :
    ∑ k ∈ Finset.Icc 2 m, (Real.sin ((k : ℝ) * x)) ^ 2 =
      (m : ℝ) / 2 + 1 / 4 - (Real.sin x) ^ 2 -
        Real.sin ((2 * (m : ℝ) + 1) * x) / (4 * Real.sin x) := by
  have h1 := four_sin_mul_sum_sin_sq m (by omega) x
  have hsplit : ∑ k ∈ Finset.Icc 1 m, (Real.sin ((k : ℝ) * x)) ^ 2 =
      (Real.sin x) ^ 2 + ∑ k ∈ Finset.Icc 2 m, (Real.sin ((k : ℝ) * x)) ^ 2 := by
    have hbot := Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 1)
      (fun k => (Real.sin ((k : ℝ) * x)) ^ 2)
    have heq1 : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := rfl
    have heq2 : Finset.Icc 2 m = Finset.Ico 2 (m + 1) := rfl
    rw [heq1, heq2, hbot]
    simp
  rw [hsplit] at h1
  have h4ne : 4 * Real.sin x ≠ 0 := mul_ne_zero (by norm_num) hsin
  have hmul : 4 * Real.sin x * ∑ k ∈ Finset.Icc 2 m, (Real.sin ((k : ℝ) * x)) ^ 2 =
      4 * Real.sin x * ((m : ℝ) / 2 + 1 / 4 - (Real.sin x) ^ 2 -
        Real.sin ((2 * (m : ℝ) + 1) * x) / (4 * Real.sin x)) := by
    have hcancel : 4 * Real.sin x * (Real.sin ((2 * (m : ℝ) + 1) * x) / (4 * Real.sin x)) =
        Real.sin ((2 * (m : ℝ) + 1) * x) := mul_div_cancel₀ _ h4ne
    linarith
  exact mul_left_cancel₀ h4ne hmul

/-- Helper: bound `|∫_a^b f x|` by `(b - a) * M` when `∀ x ∈ [a, b], |f x| ≤ M`. -/
lemma abs_integral_le_of_bound {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hcont : Continuous f) (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) :
    |∫ x in a..b, f x| ≤ (b - a) * M := by
  have h1 : |∫ x in a..b, f x| ≤ ∫ x in a..b, |f x| :=
    intervalIntegral.abs_integral_le_integral_abs hab
  have h2 : ∫ x in a..b, |f x| ≤ ∫ _ in a..b, M :=
    intervalIntegral.integral_mono_on hab (hcont.abs.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b) hM
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  exact le_trans h1 h2

/-- 3-region tail upper bound on `[π/(2m), π/2]` for `m ≥ 60`:
`|∫_{π/(2m)}^{π/2} sin(x) sin(K x) ∏_{k=2}^m cos(k x) dx| ≤
  (1/20)*(5/7)^(m-1) + (3/100)*(23/30)^(m-1) + (16/10)*(8/11)^(m-1)`. -/
lemma fourier_tail_ub (m K : ℕ) (hm : 60 ≤ m) :
    |∫ x in (Real.pi / (2 * (m : ℝ)))..(Real.pi / 2),
        Real.sin x * Real.sin ((K : ℝ) * x) *
          ∏ k ∈ Finset.Icc 2 m, Real.cos ((k : ℝ) * x)| ≤
      (1 / 20 : ℝ) * (5 / 7 : ℝ) ^ (m - 1) +
      (3 / 100 : ℝ) * (23 / 30 : ℝ) ^ (m - 1) +
      (16 / 10 : ℝ) * (8 / 11 : ℝ) ^ (m - 1) := by
  let f : ℝ → ℝ := fun x =>
    Real.sin x * Real.sin ((K : ℝ) * x) * ∏ k ∈ Finset.Icc 2 m, Real.cos ((k : ℝ) * x)
  have hf_cont : Continuous f :=
    (Real.continuous_sin.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
      (continuous_finsetProd _ fun k _ =>
        Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hmR : (60 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_lt : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  set x0 : ℝ := Real.pi / (2 * (m : ℝ))
  set x1 : ℝ := 3 / (m : ℝ)
  set x2 : ℝ := 12 / (m : ℝ)
  set x3 : ℝ := Real.pi / 2
  have hx01 : x0 ≤ x1 := by
    simp only [x0, x1]; rw [div_le_div_iff₀ (by positivity) hmpos]; nlinarith
  have hx12 : x1 ≤ x2 := by
    simp only [x1, x2]; rw [div_le_div_iff₀ hmpos hmpos]; nlinarith
  have hx23 : x2 ≤ x3 := by
    simp only [x2, x3]; rw [div_le_div_iff₀ hmpos (by norm_num)]; nlinarith
  have hsplit : ∫ x in x0..x3, f x =
      (∫ x in x0..x1, f x) + (∫ x in x1..x2, f x) + (∫ x in x2..x3, f x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable x0 x1)
          (hf_cont.intervalIntegrable x1 x2),
        intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable x0 x2)
          (hf_cont.intervalIntegrable x2 x3)]
  -- Region 1: `[π/(2m), 3/m]`, where `sin((2m+1)x) ≤ 0` so `r₁ = 5/7`
  have hR1 : |∫ x in x0..x1, f x| ≤ (1 / 20 : ℝ) * (5 / 7 : ℝ) ^ (m - 1) := by
    have hpt : ∀ x ∈ Set.Icc x0 x1, |f x| ≤ (5 / 7 : ℝ) ^ (m - 1) := by
      intro x ⟨hxlo, hxhi⟩
      have hxpos : 0 < x := lt_of_lt_of_le (by simp only [x0]; positivity) hxlo
      have hx_small : x ≤ 1 / 20 := by
        have : x1 ≤ 1 / 20 := by simp only [x1]; rw [div_le_div_iff₀ hmpos (by norm_num)]; linarith
        linarith
      have hsin_pos : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hxpos (by linarith)
      have harg_lo : Real.pi ≤ (2 * (m : ℝ) + 1) * x := by
        have h1 : (2 * (m : ℝ) + 1) * x0 ≤ (2 * (m : ℝ) + 1) * x :=
          mul_le_mul_of_nonneg_left hxlo (by positivity)
        have h2 : (2 * (m : ℝ) + 1) * x0 = Real.pi + Real.pi / (2 * (m : ℝ)) := by
          simp only [x0]; field_simp [hmpos.ne']
        have : 0 < Real.pi / (2 * (m : ℝ)) := by positivity
        linarith
      have harg_hi : (2 * (m : ℝ) + 1) * x ≤ 2 * Real.pi := by
        have h1 : (2 * (m : ℝ) + 1) * x ≤ (2 * (m : ℝ) + 1) * x1 :=
          mul_le_mul_of_nonneg_left hxhi (by positivity)
        have h2 : (2 * (m : ℝ) + 1) * x1 = 6 + 3 / (m : ℝ) := by
          simp only [x1]; field_simp [hmpos.ne']; ring
        have h3 : 3 / (m : ℝ) ≤ 1 / 20 := by rw [div_le_div_iff₀ hmpos (by norm_num)]; linarith
        linarith
      have hsin_neg : Real.sin ((2 * (m : ℝ) + 1) * x) ≤ 0 := by
        have hshift : Real.sin ((2 * (m : ℝ) + 1) * x) =
            -Real.sin ((2 * (m : ℝ) + 1) * x - Real.pi) := by
          have := Real.sin_sub_pi ((2 * (m : ℝ) + 1) * x)
          linarith
        rw [hshift]
        have hnn : 0 ≤ Real.sin ((2 * (m : ℝ) + 1) * x - Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        linarith
      have hdiv_nonpos : Real.sin ((2 * (m : ℝ) + 1) * x) / (4 * Real.sin x) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hsin_neg (by linarith)
      have hsin_sq : (Real.sin x) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
        have hle : Real.sin x ≤ 1 / 20 := le_trans (Real.sin_le hxpos.le) hx_small
        nlinarith
      have hS : (1 - (5 / 7 : ℝ) ^ 2) * ((m : ℝ) - 1) ≤
          ∑ k ∈ Finset.Icc 2 m, (Real.sin ((k : ℝ) * x)) ^ 2 := by
        rw [sum_sin_sq_Icc_two m (by omega) hsin_pos.ne']
        nlinarith
      have hprod := prod_cos_abs_le_of_sum_sin_sq (by omega : 2 ≤ m) (by norm_num : (0 : ℝ) ≤ 5 / 7) hS
      simp only [f, abs_mul]
      have h1 := Real.abs_sin_le_one x
      have h2 := Real.abs_sin_le_one ((K : ℝ) * x)
      have h12 : |Real.sin x| * |Real.sin ((K : ℝ) * x)| ≤ 1 := by
        calc |Real.sin x| * |Real.sin ((K : ℝ) * x)| ≤ 1 * 1 :=
              mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
      calc |Real.sin x| * |Real.sin ((K : ℝ) * x)| *
            |∏ k ∈ Finset.Icc 2 m, Real.cos ((k : ℝ) * x)|
          ≤ 1 * (5 / 7 : ℝ) ^ (m - 1) :=
            mul_le_mul h12 hprod (abs_nonneg _) (by norm_num)
        _ = (5 / 7 : ℝ) ^ (m - 1) := one_mul _
    have hlen : x1 - x0 ≤ 1 / 20 := by
      have hx0pos : 0 < x0 := by simp only [x0]; positivity
      have hx1le : x1 ≤ 1 / 20 := by simp only [x1]; rw [div_le_div_iff₀ hmpos (by norm_num)]; linarith
      linarith
    exact le_trans (abs_integral_le_of_bound hx01 hf_cont hpt)
      (mul_le_mul_of_nonneg_right hlen (by positivity))
  -- Region 2: `[3/m, 12/m]`, `r₂ = 23/30`
  have hR2 : |∫ x in x1..x2, f x| ≤ (3 / 100 : ℝ) * (23 / 30 : ℝ) ^ (m - 1) := by
    have hpt : ∀ x ∈ Set.Icc x1 x2, |f x| ≤ (12 / (m : ℝ)) * (23 / 30 : ℝ) ^ (m - 1) := by
      intro x ⟨hxlo, hxhi⟩
      have hxpos : 0 < x := lt_of_lt_of_le (by simp only [x1]; positivity) hxlo
      have hx2_le : x2 ≤ 1 / 5 := by
        simp only [x2]; rw [div_le_div_iff₀ hmpos (by norm_num)]; linarith
      have hx_le_pi2 : x ≤ Real.pi / 2 := by linarith
      have hsin_ge : 297 / (100 * (m : ℝ)) ≤ Real.sin x := by
        have hmono : Real.sin x1 ≤ Real.sin x :=
          Real.strictMonoOn_sin.monotoneOn
            ⟨by simp only [x1]; linarith [div_pos (by norm_num : (0 : ℝ) < 3) hmpos, Real.pi_pos],
             by linarith⟩
            ⟨by linarith [Real.pi_pos], hx_le_pi2⟩ hxlo
        have hcube := sub_cube_div_six_le_sin (by simp only [x1]; positivity : 0 ≤ x1)
        have hlb : 297 / (100 * (m : ℝ)) ≤ x1 - x1 ^ 3 / 6 := by
          simp only [x1]
          have : 3 / (m : ℝ) - (3 / (m : ℝ)) ^ 3 / 6 - 297 / (100 * (m : ℝ)) =
              (3 * (m : ℝ) ^ 2 - 450) / (100 * (m : ℝ) ^ 3) := by
            field_simp [hmpos.ne']; ring
          have hnum : 0 ≤ (3 * (m : ℝ) ^ 2 - 450) / (100 * (m : ℝ) ^ 3) :=
            div_nonneg (by nlinarith) (by positivity)
          linarith
        linarith
      have hsin_pos : 0 < Real.sin x := lt_of_lt_of_le (by positivity) hsin_ge
      have hdiv_ub : Real.sin ((2 * (m : ℝ) + 1) * x) / (4 * Real.sin x) ≤
          100 * (m : ℝ) / 1188 := by
        have h1 : Real.sin ((2 * (m : ℝ) + 1) * x) ≤ 1 := Real.sin_le_one _
        have h2 : Real.sin ((2 * (m : ℝ) + 1) * x) / (4 * Real.sin x) ≤ 1 / (4 * Real.sin x) :=
          div_le_div_of_nonneg_right h1 (by linarith)
        have h3 : 1 / (4 * Real.sin x) ≤ 100 * (m : ℝ) / 1188 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          have : 4 * (297 / (100 * (m : ℝ))) = 1188 / (100 * (m : ℝ)) := by ring
          have h4sin : 1188 / (100 * (m : ℝ)) ≤ 4 * Real.sin x := by linarith
          have hmul := mul_le_mul_of_nonneg_left h4sin (by positivity : (0 : ℝ) ≤ 100 * (m : ℝ))
          have hcancel : 100 * (m : ℝ) * (1188 / (100 * (m : ℝ))) = 1188 := by
            field_simp [hmpos.ne']
          linarith
        linarith
      have hsin_sq : (Real.sin x) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
        have hle : Real.sin x ≤ 1 / 5 := le_trans (Real.sin_le hxpos.le) (by linarith)
        nlinarith
      have hS : (1 - (23 / 30 : ℝ) ^ 2) * ((m : ℝ) - 1) ≤
          ∑ k ∈ Finset.Icc 2 m, (Real.sin ((k : ℝ) * x)) ^ 2 := by
        rw [sum_sin_sq_Icc_two m (by omega) hsin_pos.ne']
        nlinarith
      have hprod := prod_cos_abs_le_of_sum_sin_sq (by omega : 2 ≤ m)
        (by norm_num : (0 : ℝ) ≤ 23 / 30) hS
      simp only [f, abs_mul]
      have hsin_abs : |Real.sin x| ≤ 12 / (m : ℝ) := by
        rw [abs_of_pos hsin_pos]
        exact le_trans (Real.sin_le hxpos.le) hxhi
      have h12 : |Real.sin x| * |Real.sin ((K : ℝ) * x)| ≤ 12 / (m : ℝ) := by
        calc |Real.sin x| * |Real.sin ((K : ℝ) * x)| ≤ (12 / (m : ℝ)) * 1 :=
              mul_le_mul hsin_abs (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
          _ = 12 / (m : ℝ) := mul_one _
      exact mul_le_mul h12 hprod (abs_nonneg _) (by positivity)
    have hmul_len : (x2 - x1) * ((12 / (m : ℝ)) * (23 / 30 : ℝ) ^ (m - 1)) ≤
        (3 / 100 : ℝ) * (23 / 30 : ℝ) ^ (m - 1) := by
      have hcoeff : (x2 - x1) * (12 / (m : ℝ)) ≤ 3 / 100 := by
        simp only [x1, x2]
        have : (12 / (m : ℝ) - 3 / (m : ℝ)) * (12 / (m : ℝ)) = 108 / (m : ℝ) ^ 2 := by
          field_simp [hmpos.ne']; ring
        rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hrew : (x2 - x1) * ((12 / (m : ℝ)) * (23 / 30 : ℝ) ^ (m - 1)) =
          ((x2 - x1) * (12 / (m : ℝ))) * (23 / 30 : ℝ) ^ (m - 1) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    exact le_trans (abs_integral_le_of_bound hx12 hf_cont hpt) hmul_len
  -- Region 3: `[12/m, π/2]`, `r₃ = 8/11`
  have hR3 : |∫ x in x2..x3, f x| ≤ (16 / 10 : ℝ) * (8 / 11 : ℝ) ^ (m - 1) := by
    have hpt : ∀ x ∈ Set.Icc x2 x3, |f x| ≤ (8 / 11 : ℝ) ^ (m - 1) := by
      intro x ⟨hxlo, hxhi⟩
      have hxpos : 0 < x := lt_of_lt_of_le (by simp only [x2]; positivity) hxlo
      have hsin_ge : 1140 / (100 * (m : ℝ)) ≤ Real.sin x := by
        have hmono : Real.sin x2 ≤ Real.sin x :=
          Real.strictMonoOn_sin.monotoneOn
            ⟨by simp only [x2]; linarith [div_pos (by norm_num : (0 : ℝ) < 12) hmpos, Real.pi_pos],
             hx23⟩
            ⟨by linarith [Real.pi_pos], hxhi⟩ hxlo
        have hcube := sub_cube_div_six_le_sin (by simp only [x2]; positivity : 0 ≤ x2)
        have hlb : 1140 / (100 * (m : ℝ)) ≤ x2 - x2 ^ 3 / 6 := by
          simp only [x2]
          have : 12 / (m : ℝ) - (12 / (m : ℝ)) ^ 3 / 6 - 1140 / (100 * (m : ℝ)) =
              (60 * (m : ℝ) ^ 2 - 28800) / (100 * (m : ℝ) ^ 3) := by
            field_simp [hmpos.ne']; ring
          have hnum : 0 ≤ (60 * (m : ℝ) ^ 2 - 28800) / (100 * (m : ℝ) ^ 3) :=
            div_nonneg (by nlinarith) (by positivity)
          linarith
        linarith
      have hsin_pos : 0 < Real.sin x := lt_of_lt_of_le (by positivity) hsin_ge
      have hdiv_ub : Real.sin ((2 * (m : ℝ) + 1) * x) / (4 * Real.sin x) ≤
          100 * (m : ℝ) / 4560 := by
        have h1 : Real.sin ((2 * (m : ℝ) + 1) * x) ≤ 1 := Real.sin_le_one _
        have h2 : Real.sin ((2 * (m : ℝ) + 1) * x) / (4 * Real.sin x) ≤ 1 / (4 * Real.sin x) :=
          div_le_div_of_nonneg_right h1 (by linarith)
        have h3 : 1 / (4 * Real.sin x) ≤ 100 * (m : ℝ) / 4560 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          have : 4 * (1140 / (100 * (m : ℝ))) = 4560 / (100 * (m : ℝ)) := by ring
          have h4sin : 4560 / (100 * (m : ℝ)) ≤ 4 * Real.sin x := by linarith
          have hmul := mul_le_mul_of_nonneg_left h4sin (by positivity : (0 : ℝ) ≤ 100 * (m : ℝ))
          have hcancel : 100 * (m : ℝ) * (4560 / (100 * (m : ℝ))) = 4560 := by
            field_simp [hmpos.ne']
          linarith
        linarith
      have hsin_sq : (Real.sin x) ^ 2 ≤ 1 := by
        have := Real.sin_sq_add_cos_sq x; nlinarith [sq_nonneg (Real.cos x)]
      have hS : (1 - (8 / 11 : ℝ) ^ 2) * ((m : ℝ) - 1) ≤
          ∑ k ∈ Finset.Icc 2 m, (Real.sin ((k : ℝ) * x)) ^ 2 := by
        rw [sum_sin_sq_Icc_two m (by omega) hsin_pos.ne']
        nlinarith
      have hprod := prod_cos_abs_le_of_sum_sin_sq (by omega : 2 ≤ m)
        (by norm_num : (0 : ℝ) ≤ 8 / 11) hS
      simp only [f, abs_mul]
      have h12 : |Real.sin x| * |Real.sin ((K : ℝ) * x)| ≤ 1 := by
        calc |Real.sin x| * |Real.sin ((K : ℝ) * x)| ≤ 1 * 1 :=
              mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
      calc |Real.sin x| * |Real.sin ((K : ℝ) * x)| *
            |∏ k ∈ Finset.Icc 2 m, Real.cos ((k : ℝ) * x)|
          ≤ 1 * (8 / 11 : ℝ) ^ (m - 1) := mul_le_mul h12 hprod (abs_nonneg _) (by norm_num)
        _ = (8 / 11 : ℝ) ^ (m - 1) := one_mul _
    have hlen : x3 - x2 ≤ 16 / 10 := by
      have hx2pos : 0 < x2 := by simp only [x2]; positivity
      simp only [x3]
      linarith
    exact le_trans (abs_integral_le_of_bound hx23 hf_cont hpt)
      (mul_le_mul_of_nonneg_right hlen (by positivity))
  -- Combine all 3 regions via triangle inequality
  change |∫ x in x0..x3, f x| ≤ _
  rw [hsplit]
  calc |(∫ x in x0..x1, f x) + (∫ x in x1..x2, f x) + (∫ x in x2..x3, f x)|
      ≤ |(∫ x in x0..x1, f x) + (∫ x in x1..x2, f x)| + |∫ x in x2..x3, f x| := abs_add_le _ _
    _ ≤ |∫ x in x0..x1, f x| + |∫ x in x1..x2, f x| + |∫ x in x2..x3, f x| := by
        linarith [abs_add_le (∫ x in x0..x1, f x) (∫ x in x1..x2, f x)]
    _ ≤ _ := by linarith

/-- Monotonicity step: for `0 ≤ r ≤ 23/30` and `m ≥ 60`,
`r ^ (m - 1) * (m^4 * √m)` is nonincreasing in `m`. -/
lemma pow_mul_m4_sqrt_step {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 23 / 30) {m : ℕ} (hm : 60 ≤ m) :
    r ^ m * (((m + 1 : ℕ) : ℝ) ^ 4 * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
      r ^ (m - 1) * ((m : ℝ) ^ 4 * Real.sqrt (m : ℝ)) := by
  have hmR : (60 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hsqrt : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * Real.sqrt (m : ℝ) := by
    have hsq : ((m + 1 : ℕ) : ℝ) ≤ ((((m + 1 : ℕ) : ℝ) / (m : ℝ)) * Real.sqrt (m : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hmpos.le, div_pow]
      have : ((m + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 2 * (m : ℝ) = ((m + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ) := by
        field_simp [hmpos.ne']
      rw [this, le_div_iff₀ hmpos]
      push_cast; nlinarith
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩
  have hpow_step : r ^ m = r * r ^ (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hratio : r * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 5 ≤ 1 := by
    have hfrac : ((m + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 61 / 60 := by
      rw [div_le_div_iff₀ hmpos (by norm_num)]; push_cast; linarith
    have hpow5 : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 5 ≤ (61 / 60 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hfrac 5
    have hnum : (23 / 30 : ℝ) * (61 / 60 : ℝ) ^ 5 ≤ 1 := by norm_num
    calc r * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 5
        ≤ (23 / 30 : ℝ) * (61 / 60 : ℝ) ^ 5 :=
          mul_le_mul hr1 hpow5 (by positivity) (by norm_num)
      _ ≤ 1 := hnum
  have h1 : (((m + 1 : ℕ) : ℝ) ^ 4 * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
      (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 5 * ((m : ℝ) ^ 4 * Real.sqrt (m : ℝ)) := by
    have hrew : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 5 * ((m : ℝ) ^ 4 * Real.sqrt (m : ℝ)) =
        ((m + 1 : ℕ) : ℝ) ^ 4 * ((((m + 1 : ℕ) : ℝ) / (m : ℝ)) * Real.sqrt (m : ℝ)) := by
      field_simp [hmpos.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
  rw [hpow_step]
  calc r * r ^ (m - 1) * (((m + 1 : ℕ) : ℝ) ^ 4 * Real.sqrt ((m + 1 : ℕ) : ℝ))
      ≤ r * r ^ (m - 1) * ((((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 5 * ((m : ℝ) ^ 4 * Real.sqrt (m : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (r * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 5) * (r ^ (m - 1) * ((m : ℝ) ^ 4 * Real.sqrt (m : ℝ))) := by ring
    _ ≤ 1 * (r ^ (m - 1) * ((m : ℝ) ^ 4 * Real.sqrt (m : ℝ))) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = r ^ (m - 1) * ((m : ℝ) ^ 4 * Real.sqrt (m : ℝ)) := one_mul _

lemma pow_mul_m4_sqrt_le_sixty {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 23 / 30) {m : ℕ} (hm : 60 ≤ m) :
    r ^ (m - 1) * ((m : ℝ) ^ 4 * Real.sqrt (m : ℝ)) ≤
      r ^ 59 * ((60 : ℝ) ^ 4 * (775 / 100 : ℝ)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hsqrt60 : Real.sqrt (60 : ℝ) ≤ 775 / 100 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    have hmul := mul_le_mul_of_nonneg_left hsqrt60 (by positivity : (0 : ℝ) ≤ (60 : ℝ) ^ 4)
    exact mul_le_mul_of_nonneg_left hmul (by positivity)
  | succ k hk ih =>
    have hstep := pow_mul_m4_sqrt_step hr0 hr1 hk
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    exact le_trans hstep ih

/-- For all `m ≥ 60`, the tail upper bound is strictly smaller than the main-interval lower bound. -/
lemma tail_lt_main (m : ℕ) (hm : 60 ≤ m) :
    (1 / 20 : ℝ) * (5 / 7 : ℝ) ^ (m - 1) +
    (3 / 100 : ℝ) * (23 / 30 : ℝ) ^ (m - 1) +
    (16 / 10 : ℝ) * (8 / 11 : ℝ) ^ (m - 1) <
      (243 / 100 : ℝ) / ((m : ℝ) ^ 4 * Real.sqrt (m : ℝ)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hden_pos : (0 : ℝ) < (m : ℝ) ^ 4 * Real.sqrt (m : ℝ) := by positivity
  rw [lt_div_iff₀ hden_pos]
  have h1 := pow_mul_m4_sqrt_le_sixty (r := 5 / 7) (by norm_num) (by norm_num) hm
  have h2 := pow_mul_m4_sqrt_le_sixty (r := 23 / 30) (by norm_num) (by norm_num) hm
  have h3 := pow_mul_m4_sqrt_le_sixty (r := 8 / 11) (by norm_num) (by norm_num) hm
  have hnum : ((1 / 20 : ℝ) * (5 / 7 : ℝ) ^ 59 +
      (3 / 100 : ℝ) * (23 / 30 : ℝ) ^ 59 +
      (16 / 10 : ℝ) * (8 / 11 : ℝ) ^ 59) * ((60 : ℝ) ^ 4 * (775 / 100 : ℝ)) < 243 / 100 := by
    norm_num
  linarith

/-- Peak-window nondecrease for ALL `m ≥ 60` via the pure-real Fourier integral. -/
lemma cPoly_peak_step_ge_sixty (m : ℕ) (hm : 60 ≤ m) :
    ∀ j, cDeg (m - 1) / 2 < j → j ≤ cDeg m / 2 →
      (cPoly m).coeff (j - 1) ≤ (cPoly m).coeff j := by
  intro j hjlo hjhi
  have hj1 : 1 ≤ j := by omega
  set K : ℕ := cDeg m + 1 - 2 * j
  have hdeg_step : cDeg m = cDeg (m - 1) + m := by
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm1]
    rw [cDeg_succ (m - 1) (by omega)]
    omega
  have hK1 : 1 ≤ K := by omega
  have hK2 : K ≤ m + 1 := by omega
  let f : ℝ → ℝ := fun x =>
    Real.sin x * Real.sin ((K : ℝ) * x) * ∏ k ∈ Finset.Icc 2 m, Real.cos ((k : ℝ) * x)
  have hf_cont : Continuous f :=
    (Real.continuous_sin.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
      (continuous_finsetProd _ fun k _ =>
        Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hsplit : ∫ x in (0 : ℝ)..(Real.pi / 2), f x =
      (∫ x in (0 : ℝ)..(Real.pi / (2 * (m : ℝ))), f x) +
      (∫ x in (Real.pi / (2 * (m : ℝ)))..(Real.pi / 2), f x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have hmain := fourier_main_lb m K hm hK1 hK2
  have htail := fourier_tail_ub m K hm
  have hlt := tail_lt_main m hm
  have hint_pos : 0 < ∫ x in (0 : ℝ)..(Real.pi / 2), f x := by
    rw [hsplit]
    have hneg : -(∫ x in (Real.pi / (2 * (m : ℝ)))..(Real.pi / 2), f x) ≤
        |∫ x in (Real.pi / (2 * (m : ℝ)))..(Real.pi / 2), f x| := neg_le_abs _
    linarith
  have hfour := fourier_cPoly_diff m j (by omega) hj1 hjhi
  have hdiff_pos : (0 : ℝ) < ((cPoly m).coeff j : ℝ) - ((cPoly m).coeff (j - 1) : ℝ) := by
    have hprod_pos : 0 < Real.pi * (((cPoly m).coeff j : ℝ) - ((cPoly m).coeff (j - 1) : ℝ)) := by
      rw [hfour]
      exact mul_pos (by positivity) hint_pos
    exact pos_of_mul_pos_right hprod_pos Real.pi_pos.le
  have hcast : ((cPoly m).coeff (j - 1) : ℝ) ≤ ((cPoly m).coeff j : ℝ) := by linarith
  exact_mod_cast hcast

/-- **Almkvist's inner unimodality theorem (1989)**:
for ALL `m ≥ 19`, the polynomial `C_m(q) = ∏_{j=2}^m (1 + q^j)` has nondecreasing
coefficients on `[1, deg(C_m) / 2]`. -/
public theorem cPolyInnerRising_of_ge_nineteen (m : ℕ) (hm : 19 ≤ m) : CPolyInnerRising m := by
  have hpair : ∀ k, CPolyInnerRising (19 + k) ∧ CPolyInnerRising (20 + k) := by
    intro k
    induction k with
    | zero => exact ⟨cPolyInnerRising_19, cPolyInnerRising_20⟩
    | succ k ih =>
      rcases ih with ⟨hprev, hcurr⟩
      refine ⟨by simpa [show 19 + (k + 1) = 20 + k by omega] using hcurr, ?_⟩
      by_cases h59 : 20 + (k + 1) ≤ 59
      · exact cPolyInnerRising_base_19_59 (20 + (k + 1)) (by omega) h59
      · have hstep := cPolyInnerRising_step (m := 20 + k) (by omega)
          (by simpa [show 20 + k - 1 = 19 + k by omega] using hprev)
          hcurr
          (by
            have hp := cPoly_peak_step_ge_sixty (20 + k + 1) (by omega)
            simpa [show 20 + k + 1 - 1 = 20 + k by omega] using hp)
        simpa [show 20 + k + 1 = 20 + (k + 1) by omega] using hstep
  by_cases h19 : m = 19
  · subst h19; exact cPolyInnerRising_19
  · have h := (hpair (m - 20)).2
    simpa [show 20 + (m - 20) = m by omega] using h

/-! ## Consequences for Adin–Brenti–Roichman (`75%` of the 2D grid + 100% of `k = 1`) -/

lemma checkNat12 : checkNatWindow 12 2 (cDeg 12 / 2) = true := by decide
lemma checkNat15 : checkNatWindow 15 2 (cDeg 15 / 2) = true := by decide
lemma checkNat16 : checkNatWindow 16 2 (cDeg 16 / 2) = true := by decide

lemma cPolyInnerRising_12 : CPolyInnerRising 12 :=
  cPolyInnerRising_of_steps 12 <|
    checkNatWindow_spec 12 2 (cDeg 12 / 2) (by omega) (by omega) (by omega) checkNat12

lemma cPolyInnerRising_15 : CPolyInnerRising 15 :=
  cPolyInnerRising_of_steps 15 <|
    checkNatWindow_spec 15 2 (cDeg 15 / 2) (by omega) (by omega) (by omega) checkNat15

lemma cPolyInnerRising_16 : CPolyInnerRising 16 :=
  cPolyInnerRising_of_steps 16 <|
    checkNatWindow_spec 16 2 (cDeg 16 / 2) (by omega) (by omega) (by omega) checkNat16

/-- For EVERY `m ≥ 12` with `m ≡ 0` or `3 (mod 4)`, `C_m` is inner-rising. -/
public theorem cPolyInnerRising_of_ge_twelve_mod_four (m : ℕ) (hm : 12 ≤ m)
    (hmod : m % 4 = 0 ∨ m % 4 = 3) : CPolyInnerRising m := by
  by_cases h19 : 19 ≤ m
  · exact cPolyInnerRising_of_ge_nineteen m h19
  · have hcases : m = 12 ∨ m = 15 ∨ m = 16 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact cPolyInnerRising_12
    · exact cPolyInnerRising_15
    · exact cPolyInnerRising_16

lemma cDeg_div_two_eq_pred {m p : ℕ} (hm : 2 ≤ m) (h2p : m * (m + 1) = 4 * p) :
    cDeg m / 2 = p - 1 := by
  unfold cDeg
  have hpos : 1 ≤ p := by
    have : 6 ≤ m * (m + 1) := Nat.mul_le_mul hm (by omega : 3 ≤ m + 1)
    omega
  omega

/-- **Family A (+12.5% of the 2D grid)**: for ALL `k ≤ n` with `(n - k) % 8 = 4`,
`abrPoly n k` is symmetric unimodal (zero exceptions). -/
public theorem abrPoly_symmetricUnimodal_of_mod_eight_four (n k : ℕ) (hk : k ≤ n)
    (hmod : (n - k) % 8 = 4) : SymmetricUnimodalPoly (abrPoly n k) := by
  set m := n - k
  have hk_eq : k = n - m := by omega
  rw [hk_eq]
  by_cases hm4 : m = 4
  · rw [hm4]; exact abrPoly_symmetricUnimodal_sub_four n (by omega)
  · have hm12 : 12 ≤ m := by omega
    set q := m / 8
    have hm_eq : m = 8 * q + 4 := by omega
    set p := (2 * q + 1) * (8 * q + 5)
    have h2p : m * (m + 1) = 4 * p := by
      rw [hm_eq]; dsimp only [p]; ring
    have hpar : ((n - m) * m + 1) % 2 ≠ (p - 1) % 2 := by
      have hp_odd : p % 2 = 1 := by
        dsimp only [p]
        have : (2 * q + 1) * (8 * q + 5) = 2 * (8 * q ^ 2 + 9 * q + 2) + 1 := by ring
        omega
      have hm_even : m % 2 = 0 := by omega
      have hmul_even : ((n - m) * m) % 2 = 0 := by
        rw [Nat.mul_mod, hm_even]; norm_num
      omega
    have hinner := cPolyInnerRising_of_ge_twelve_mod_four m hm12 (Or.inl (by omega))
    have hcdeg := cDeg_div_two_eq_pred (by omega) h2p
    refine abrPoly_symmetricUnimodal_of_C_inner_rising n m p (by omega) (by omega) h2p hpar ?_
    intro i j hi hij hj
    exact hinner hi hij (by omega)

/-- **Family B (+6.25% of the 2D grid)**: for ALL `k ≤ n` with `(n - k) % 8 = 3` and odd `n`,
`abrPoly n k` is symmetric unimodal (zero exceptions). -/
public theorem abrPoly_symmetricUnimodal_of_mod_eight_three_odd (n k : ℕ) (hk : k ≤ n)
    (hmod : (n - k) % 8 = 3) (hodd : n % 2 = 1) : SymmetricUnimodalPoly (abrPoly n k) := by
  set m := n - k
  have hk_eq : k = n - m := by omega
  rw [hk_eq]
  by_cases hm3 : m = 3
  · rw [hm3]; exact abrPoly_symmetricUnimodal_sub_three n (by omega)
  · by_cases hm11 : m = 11
    · rw [hm11]; exact abrPoly_symmetricUnimodal_sub_eleven_of_odd n (by omega) hodd
    · have hm19 : 19 ≤ m := by omega
      set q := m / 8
      have hm_eq : m = 8 * q + 3 := by omega
      set p := (8 * q + 3) * (2 * q + 1)
      have h2p : m * (m + 1) = 4 * p := by
        rw [hm_eq]; dsimp only [p]; ring
      have hpar : ((n - m) * m + 1) % 2 ≠ (p - 1) % 2 := by
        have hp_odd : p % 2 = 1 := by
          dsimp only [p]
          have : (8 * q + 3) * (2 * q + 1) = 2 * (8 * q ^ 2 + 7 * q + 1) + 1 := by ring
          omega
        have hnm_even : (n - m) % 2 = 0 := by omega
        have hmul_even : ((n - m) * m) % 2 = 0 := by
          rw [Nat.mul_mod, hnm_even]; norm_num
        omega
      have hinner := cPolyInnerRising_of_ge_nineteen m hm19
      have hcdeg := cDeg_div_two_eq_pred (by omega) h2p
      refine abrPoly_symmetricUnimodal_of_C_inner_rising n m p (by omega) (by omega) h2p hpar ?_
      intro i j hi hij hj
      exact hinner hi hij (by omega)

/-- **Family C (+6.25% of the 2D grid)**: for ALL `k ≤ n` with `(n - k) % 8 = 7`,
`15 ≤ n - k`, and even `n`, `abrPoly n k` is symmetric unimodal. -/
public theorem abrPoly_symmetricUnimodal_of_mod_eight_seven_even (n k : ℕ) (hk : k ≤ n)
    (hmod : (n - k) % 8 = 7) (hm15 : 15 ≤ n - k) (heven : n % 2 = 0) :
    SymmetricUnimodalPoly (abrPoly n k) := by
  set m := n - k
  have hk_eq : k = n - m := by omega
  rw [hk_eq]
  set q := m / 8
  have hm_eq : m = 8 * q + 7 := by omega
  set p := (8 * q + 7) * (2 * q + 2)
  have h2p : m * (m + 1) = 4 * p := by
    rw [hm_eq]; dsimp only [p]; ring
  have hpar : ((n - m) * m + 1) % 2 ≠ (p - 1) % 2 := by
    have hp_even : p % 2 = 0 := by
      dsimp only [p]
      have : (8 * q + 7) * (2 * q + 2) = 2 * ((8 * q + 7) * (q + 1)) := by ring
      omega
    have hp_pos : 1 ≤ p := by dsimp only [p]; nlinarith
    have hnm_odd : (n - m) % 2 = 1 := by omega
    have hm_odd : m % 2 = 1 := by omega
    have hmul_odd : ((n - m) * m) % 2 = 1 := by
      rw [Nat.mul_mod, hnm_odd, hm_odd]
    omega
  have hinner := cPolyInnerRising_of_ge_twelve_mod_four m (by omega) (Or.inr (by omega))
  have hcdeg := cDeg_div_two_eq_pred (by omega) h2p
  refine abrPoly_symmetricUnimodal_of_C_inner_rising n m p (by omega) (by omega) h2p hpar ?_
  intro i j hi hij hj
  exact hinner hi hij (by omega)

/-- **75% of the 2D `(n, k)` grid**: `abrPoly n k` is symmetric unimodal whenever
- `(n - k) % 4 ∈ {1, 2}` (50%), OR
- `(n - k) % 8 = 4` (12.5%), OR
- `(n - k) % 8 = 3 ∧ n % 2 = 1` (6.25%), OR
- `(n - k) % 8 = 7 ∧ 15 ≤ n - k ∧ n % 2 = 0` (6.25%). -/
public theorem abrPoly_symmetricUnimodal_three_quarters (n k : ℕ) (hk : k ≤ n)
    (h : (n - k) % 4 = 1 ∨ (n - k) % 4 = 2 ∨ (n - k) % 8 = 4 ∨
         ((n - k) % 8 = 3 ∧ n % 2 = 1) ∨
         ((n - k) % 8 = 7 ∧ 15 ≤ n - k ∧ n % 2 = 0)) :
    SymmetricUnimodalPoly (abrPoly n k) := by
  rcases h with h1 | h2 | h4 | ⟨h3, hodd⟩ | ⟨h7, h15, heven⟩
  · exact abrPoly_symmetricUnimodal_of_mod_four n k hk (Or.inl h1)
  · exact abrPoly_symmetricUnimodal_of_mod_four n k hk (Or.inr h2)
  · exact abrPoly_symmetricUnimodal_of_mod_eight_four n k hk h4
  · exact abrPoly_symmetricUnimodal_of_mod_eight_three_odd n k hk h3 hodd
  · exact abrPoly_symmetricUnimodal_of_mod_eight_seven_even n k hk h7 h15 heven

/-- Helper for finite `k = 1` cases: check `C_{n-1}.coeff (t - 2n) ≤ C_{n-1}.coeff t`
on `[2n, n - 1 + (n - 1) * n / 4]` using `cNat`. -/
def checkOneStep (n : ℕ) : Bool :=
  let m := n - 1
  let hi := m + m * n / 4
  let lo := 2 * n
  let cn := cNat m
  (List.range (hi + 1 - lo)).all fun k =>
    let t := lo + k
    decide ((cn / kroneckerBase ^ (t - 2 * n)) % kroneckerBase ≤
            (cn / kroneckerBase ^ t) % kroneckerBase)

lemma abrPoly_symmetricUnimodal_one_of_checkOneStep (n : ℕ) (hn : 4 ≤ n) (hn64 : n ≤ 64)
    (h4 : 4 ∣ (n - 1) * n) (hchk : checkOneStep n = true) :
    SymmetricUnimodalPoly (abrPoly n 1) := by
  rcases h4 with ⟨p, h2p⟩
  have hstep_C : ∀ t, 2 * n ≤ t → t ≤ n - 1 + p →
      (cPoly (n - 1)).coeff (t - 2 * n) ≤ (cPoly (n - 1)).coeff t := by
    intro t ht1 ht2
    have h := hchk
    simp only [checkOneStep, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    have hp_eq : (n - 1) * n / 4 = p := by omega
    have hidx := h (t - 2 * n) (by omega)
    have hteq : 2 * n + (t - 2 * n) = t := by omega
    rw [hteq] at hidx
    rw [← cNat_digit_eq_coeff (n - 1) (t - 2 * n) (by omega) (by omega),
        ← cNat_digit_eq_coeff (n - 1) t (by omega) (by omega)]
    exact_mod_cast hidx
  refine symmetricUnimodal_of_palindromic_increasing (abrPoly_palindromic n 1 (by omega)) ?_
  have hfac : abrPoly n 1 =
      (qInteger n).comp ((X : Polynomial ℤ) ^ 2) *
        ∏ j ∈ Finset.Icc 1 (n - 1), (1 + (X : Polynomial ℤ) ^ j) := by
    have h := abrPoly_eq_gaussianBinomial_comp_X_sq_mul n 1 (by omega)
    rw [gaussianBinomial_symm n 1 (by omega), gaussianBinomial_pred n (by omega)] at h
    exact h
  have hdeg : (abrPoly n 1).natDegree = 2 * (n - 1) + 2 * p := by
    rw [abrPoly_natDegree n 1 (by omega)]
    have hnum : n * (n + 1) - 1 * (1 + 1) = 2 * (n - 1) + 4 * p := by
      have hle : 2 ≤ n * (n + 1) := by nlinarith
      zify [hle, show 1 ≤ n by omega]
      have h2pz : ((n : ℤ) - 1) * (n : ℤ) = 4 * (p : ℤ) := by
        have := congrArg (Nat.cast (R := ℤ)) h2p
        push_cast [show 1 ≤ n by omega] at this
        exact this
      linarith [show (n : ℤ) * (n + 1) - 2 = 2 * (n - 1) + (n - 1) * n by ring]
    rw [hnum]; omega
  have hBsplit : ∏ j ∈ Finset.Icc 1 (n - 1), (1 + (X : Polynomial ℤ) ^ j) =
      (1 + (X : Polynomial ℤ)) * cPoly (n - 1) := prod_Icc_one_add_split_one (n - 1) (by omega)
  have hstep : ∀ t, 1 ≤ t → t ≤ n - 1 + p →
      (abrPoly n 1).coeff (t - 1) ≤ (abrPoly n 1).coeff t := by
    intro t ht1 ht2
    have h1X : (1 - (X : Polynomial ℤ)) * abrPoly n 1 =
        cPoly (n - 1) - (X : Polynomial ℤ) ^ (2 * n) * cPoly (n - 1) := by
      have hq := qPowSum_mul_one_sub 2 n
      rw [qPowSum_eq_comp] at hq
      rw [hfac, hBsplit]
      linear_combination cPoly (n - 1) * hq
    have hdiff : (abrPoly n 1).coeff t - (abrPoly n 1).coeff (t - 1) =
        (cPoly (n - 1)).coeff t - ((X : Polynomial ℤ) ^ (2 * n) * cPoly (n - 1)).coeff t := by
      rw [← coeff_one_sub_X_mul_succ (abrPoly n 1) ht1, h1X, coeff_sub]
    suffices h : ((X : Polynomial ℤ) ^ (2 * n) * cPoly (n - 1)).coeff t ≤ (cPoly (n - 1)).coeff t by
      omega
    rw [coeff_X_pow_mul']
    by_cases hLt : 2 * n ≤ t
    · simp only [hLt, ↓reduceIte]
      exact hstep_C t hLt ht2
    · simp only [hLt, ↓reduceIte]
      exact cPoly_coeff_nonneg (n - 1) t
  intro i j hij hj
  rw [hdeg] at hj
  have hj' : j ≤ n - 1 + p := by omega
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hij
    exact le_rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact le_rfl
    · exact le_trans (ih (by omega) (by omega) (by omega)) (hstep (j + 1) (by omega) hj')

lemma checkOneStep_8 : checkOneStep 8 = true := by decide
lemma checkOneStep_9 : checkOneStep 9 = true := by decide
lemma checkOneStep_12 : checkOneStep 12 = true := by decide

/-- **Full `k = 1` column theorem (100% of all `n ≥ 1`)**:
for EVERY `n ≥ 1`, `abrPoly n 1` is symmetric unimodal! -/
public theorem abrPoly_symmetricUnimodal_one (n : ℕ) (hn : 1 ≤ n) :
    SymmetricUnimodalPoly (abrPoly n 1) := by
  by_cases hn1 : n = 1
  · subst hn1
    refine symmetricUnimodal_of_palindromic_increasing (abrPoly_palindromic 1 1 le_rfl) ?_
    intro i j hij hj
    rw [abrPoly_natDegree 1 1 le_rfl] at hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; exact le_rfl
  · by_cases hmod : (n - 1) % 4 = 1 ∨ (n - 1) % 4 = 2
    · exact abrPoly_symmetricUnimodal_of_mod_four n 1 hn hmod
    · by_cases hlt13 : n < 13
      · have hcases : n = 4 ∨ n = 5 ∨ n = 8 ∨ n = 9 ∨ n = 12 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · exact abrPoly_symmetricUnimodal_sub_three 4 (by omega)
        · exact abrPoly_symmetricUnimodal_sub_four 5 (by omega)
        · exact abrPoly_symmetricUnimodal_one_of_checkOneStep 8 (by omega) (by omega)
            (by decide) checkOneStep_8
        · exact abrPoly_symmetricUnimodal_one_of_checkOneStep 9 (by omega) (by omega)
            (by decide) checkOneStep_9
        · exact abrPoly_symmetricUnimodal_one_of_checkOneStep 12 (by omega) (by omega)
            (by decide) checkOneStep_12
      · have hm_mod : (n - 1) % 4 = 0 ∨ (n - 1) % 4 = 3 := by omega
        have h4 : 4 ∣ (n - 1) * n := by
          rcases hm_mod with h0 | h3
          · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) n
          · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) (n - 1)
        rcases h4 with ⟨p, h2p⟩
        have hinner := cPolyInnerRising_of_ge_twelve_mod_four (n - 1) (by omega) hm_mod
        have h2p' : (n - 1) * ((n - 1) + 1) = 4 * p := by
          simpa [show n - 1 + 1 = n by omega] using h2p
        have hcdeg := cDeg_div_two_eq_pred (m := n - 1) (by omega) h2p'
        refine abrPoly_symmetricUnimodal_one_of_C_inner_rising n p (by omega) h2p ?_
        intro i j hi hij hj
        exact hinner hi hij (by omega)

end FlagMajor
