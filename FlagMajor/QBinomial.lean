/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import FlagMajor.Sl2Unimodal
public import FlagMajor.Unimodal

/-!
# q-analogs: `[n]_q`, `[n]!_q`, and Gaussian binomials

Mathlib does not yet provide q-binomials (see the TODO in
`Mathlib.RingTheory.Polynomial.Pochhammer`), so we define them here as
polynomials in `ℤ[X]`.
-/

@[expose] public section

namespace FlagMajor

open _root_.Polynomial

/-- The q-integer `[n]_q = 1 + X + ⋯ + X^{n-1}` (and `[0]_q = 0`). -/
public noncomputable def qInteger (n : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range n, X ^ i

@[simp] public lemma qInteger_zero : qInteger 0 = 0 := by
  simp [qInteger]

@[simp] public lemma qInteger_one : qInteger 1 = 1 := by
  simp [qInteger]

public lemma qInteger_succ (n : ℕ) :
    qInteger (n + 1) = qInteger n + X ^ n := by
  simp [qInteger, Finset.sum_range_succ]

/-- The q-factorial `[n]!_q = ∏_{i=1}^n [i]_q`. -/
public noncomputable def qFactorial : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 => qFactorial n * qInteger (n + 1)

/-- Gaussian binomial coefficient as a polynomial, via Pascal's identity. -/
public noncomputable def gaussianBinomial : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _k + 1 => 0
  | n + 1, k + 1 =>
      X ^ (k + 1) * gaussianBinomial n (k + 1) + gaussianBinomial n k

@[simp] public lemma gaussianBinomial_right_zero (n : ℕ) : gaussianBinomial n 0 = 1 := by
  cases n <;> rfl

@[simp] public lemma gaussianBinomial_zero_succ (k : ℕ) : gaussianBinomial 0 (k + 1) = 0 := rfl

lemma gaussianBinomial_eq_zero_of_lt {n k : ℕ} (h : n < k) : gaussianBinomial n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [show gaussianBinomial (n + 1) (k + 1) =
        X ^ (k + 1) * gaussianBinomial n (k + 1) + gaussianBinomial n k from rfl]
      rw [ih (by omega), ih (by omega)]
      simp

lemma gaussianBinomial_self (n : ℕ) : gaussianBinomial n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show gaussianBinomial (n + 1) (n + 1) =
      X ^ (n + 1) * gaussianBinomial n (n + 1) + gaussianBinomial n n from rfl]
    rw [gaussianBinomial_eq_zero_of_lt (Nat.lt_succ_self n), ih]
    simp

lemma gaussianBinomial_pred (n : ℕ) (hn : 0 < n) :
    gaussianBinomial n (n - 1) = qInteger n := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simp [qInteger]
    | succ n ih =>
      simp only [Nat.add_sub_cancel]
      rw [show gaussianBinomial (n + 2) (n + 1) =
        X ^ (n + 1) * gaussianBinomial (n + 1) (n + 1) + gaussianBinomial (n + 1) n from rfl]
      have ih' : gaussianBinomial (n + 1) n = qInteger (n + 1) := by
        simpa [Nat.add_sub_cancel] using ih (Nat.succ_pos n)
      rw [gaussianBinomial_self, ih', mul_one, qInteger_succ (n + 1), add_comm]

/-- The ABR polynomial
\[
P_{n,k}(q) = \binom{n}{k}_q \prod_{j=k+1}^n (1 + q^j).
\] -/
public noncomputable def abrPoly (n k : ℕ) : Polynomial ℤ :=
  gaussianBinomial n k *
    ∏ j ∈ Finset.Icc (k + 1) n, (1 + X ^ j)

lemma sum_range_mul_one_add (n : ℕ) :
    ((∑ i ∈ Finset.range n, (X : Polynomial ℤ) ^ i) * (1 + X ^ n) : Polynomial ℤ) =
      ∑ i ∈ Finset.range (2 * n), X ^ i := by
  rw [mul_add, mul_one, Finset.sum_mul]
  have hshift : ∑ i ∈ Finset.range n, (X : Polynomial ℤ) ^ i * X ^ n =
      ∑ i ∈ Finset.range n, X ^ (i + n) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_add]
  rw [hshift]
  cases n with
  | zero => simp
  | succ n =>
    classical
    let s₁ : Finset ℕ := Finset.range (n + 1)
    let s₂ : Finset ℕ := Finset.image (fun i => i + (n + 1)) (Finset.range (n + 1))
    have hdisj : Disjoint s₁ s₂ := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [s₁, s₂, Finset.mem_range, Finset.mem_image] at ha hb
      rcases hb with ⟨i, -, rfl⟩
      omega
    have hunion : s₁ ∪ s₂ = Finset.range (2 * (n + 1)) := by
      ext a
      simp only [s₁, s₂, Finset.mem_union, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro (ha | ⟨i, hi, rfl⟩)
        · omega
        · omega
      · intro ha
        by_cases hlt : a < n + 1
        · exact Or.inl hlt
        · refine Or.inr ⟨a - (n + 1), ?_, ?_⟩
          · omega
          · omega
    have himage : ∑ i ∈ s₂, (X : Polynomial ℤ) ^ i =
        ∑ i ∈ Finset.range (n + 1), X ^ (i + (n + 1)) := by
      rw [Finset.sum_image]
      intro i hi j hj hij
      exact Nat.add_right_cancel hij
    rw [← hunion, Finset.sum_union hdisj, himage]

/-- Easy endpoint: `P_{n,n-1}(q) = [n]_q (1 + q^n) = ∑_{i=0}^{2n-1} q^i`. -/
public lemma abrPoly_eq_sum_of_pred (n : ℕ) (hn : 0 < n) :
    abrPoly n (n - 1) = ∑ i ∈ Finset.range (2 * n), X ^ i := by
  have hprod : ∏ j ∈ Finset.Icc n n, ((1 : Polynomial ℤ) + X ^ j) = 1 + X ^ n := by
    have hset : Finset.Icc n n = {n} := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_singleton]
      omega
    rw [hset, Finset.prod_singleton]
  have hk : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  simp only [abrPoly, hk, hprod, gaussianBinomial_pred n hn, qInteger]
  exact sum_range_mul_one_add n

public theorem abrPoly_symmetricUnimodal_pred (n : ℕ) (hn : 0 < n) :
    SymmetricUnimodalPoly (abrPoly n (n - 1)) := by
  rw [abrPoly_eq_sum_of_pred n hn]
  have h2 : 2 * n = (2 * n - 1) + 1 := by omega
  rw [h2]
  exact symmetricUnimodal_X_pow_sum (2 * n - 1)

/-- The `k = 0` case: `∏_{j=1}^n (1 + q^j)` is symmetric unimodal.

This is classical (Hughes, via `sl_2`; Stanley, via hard Lefschetz; Odlyzko–Richmond,
analytically). It is not a consequence of `symmetricUnimodal_X_pow_sum`: the factors
`1 + X^j` for `j ≥ 2` are themselves not unimodal. -/
public theorem abrPoly_symmetricUnimodal_zero (n : ℕ) :
    SymmetricUnimodalPoly (abrPoly n 0) := by
  simp only [abrPoly, gaussianBinomial_right_zero, one_mul, zero_add]
  exact prod_one_add_symmetricUnimodal n

end FlagMajor
