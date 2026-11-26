/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Tactic.Ring
public import FlagMajor.CoeffList
public import FlagMajor.QBinomial
public import FlagMajor.Sl2Unimodal
public import FlagMajor.Unimodal

/-!
# Elementary reductions and infinite families for ABR Conjecture 5.3

Conjecture 5.3 asserts that
`abrPoly n k = gaussianBinomial n k * ∏_{j=k+1}^n (1 + X^j)` is symmetric and unimodal for `k < n`.
(An unconditional proof for all `k ≤ n` via homogeneous Kähler Hard Lefschetz and Kostant
cohomology is given in `FlagMajor.BettiIdentity`; this file develops the elementary algebraic and
`sl₂` reductions.)

Key results proved here:

* Index symmetry `C(n,k) = C(n,n-k)` is `gaussianBinomial_symm`, from the
  product formula `gaussianBinomial_mul_prod_one_sub`. The quotient identity
  and the `q`-Pascal recurrence are proved alongside coefficient palindromicity
  (`gaussianBinomial_palindromic`, `abrPoly_palindromic`). Both Sylvester's theorem
  (`gaussianBinomial_symmetricUnimodal`) and Hughes's theorem (`k = 0`,
  `abrPoly_symmetricUnimodal_zero`) are proved via Proctor's unsigned `sl₂`
  triples (`Sl2Unimodal.lean`) using `Mathlib.Algebra.Lie.Sl2`.
* Unimodality of a palindromic polynomial reduces to its rising half
  (`symmetricUnimodal_of_palindromic_increasing`).
* `k = n - 1` is `abrPoly_symmetricUnimodal_pred`, and `k = 0` is
  `abrPoly_symmetricUnimodal_zero` (via `prod_one_add_symmetricUnimodal`).
* Stanley's product theorem is `symmetricUnimodalPoly_mul`.
* The `q^2`-factorization (`abrPoly_eq_gaussianBinomial_comp_X_sq_mul`) resolves
  all pairs with `(n - k) % 4 ∈ {1, 2}` (50% of the `(n, k)` grid), and the `C_m`-bridge
  framework connects to `FlagMajor.Almkvist` to cover 75% of the grid plus `k = 1`.

Notes on why naive elementary routes alone do not immediately cover `0 < k < n - 1`:

* Stanley's product theorem needs both factors unimodal.
  `∏_{j=k+1}^n (1 + X^j)` is not: `n = 3, k = 1` gives `1 + X^2 + X^3 + X^5`.
* Log-concavity and real-rootedness are strictly stronger and fail:
  `P_{4,1}` is unimodal but not log-concave.
* There is no symmetry `P_{n,k} = P_{n, n-k}`. The Gaussian factor has it;
  the product `∏_{j=k+1}^n (1 + X^j)` does not.
-/

@[expose] public section

namespace FlagMajor

open _root_.Polynomial

/-- `∏_{j=a}^b (1 + X^j)` is palindromic. -/
public lemma prod_Icc_one_add_palindromic (a b : ℕ) :
    PalindromicPoly (∏ j ∈ Finset.Icc a b, (1 + (X : Polynomial ℤ) ^ j)) := by
  refine palindromicPoly_prod _ _ ?_
  intro j _
  exact palindromicPoly_one_add_X_pow j

/-- Coefficients of `P_{n,k}` are nonnegative.

This is the combinatorial reading: inversion weights of `k`-subsets, multiplied
by the subset generating function `∏_{j=k+1}^n (1 + X^j)`. It is also the
inductive consequence of the `q`-Pascal recurrence with nonnegative summands.
Stanley's product theorem needs it; palindromicity does not. -/
lemma one_add_X_pow_coeff_nonneg (j i : ℕ) :
    0 ≤ (1 + (X : Polynomial ℤ) ^ j).coeff i := by
  rw [coeff_add, coeff_one, coeff_X_pow]
  split_ifs <;> decide

lemma mul_coeff_nonneg {p q : Polynomial ℤ}
    (hp : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i) (i : ℕ) :
    0 ≤ (p * q).coeff i := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)

lemma prod_one_add_coeff_nonneg (a b i : ℕ) :
    0 ≤ (∏ j ∈ Finset.Icc a b, (1 + (X : Polynomial ℤ) ^ j)).coeff i := by
  suffices ∀ d a b i, b + 1 - a = d →
      0 ≤ (∏ j ∈ Finset.Icc a b, (1 + (X : Polynomial ℤ) ^ j)).coeff i by
    exact this (b + 1 - a) a b i rfl
  intro d
  induction d with
  | zero =>
    intro a b i h
    have hlt : b < a := by omega
    rw [Finset.Icc_eq_empty_of_lt hlt, Finset.prod_empty, coeff_one]
    split_ifs <;> decide
  | succ d ih =>
    intro a b i h
    have hle : a ≤ b := by omega
    rw [← Finset.insert_Icc_add_one_left_eq_Icc hle, Finset.prod_insert (by simp)]
    exact mul_coeff_nonneg (fun t => one_add_X_pow_coeff_nonneg a t)
      (fun t => ih (a + 1) b t (by omega)) i

lemma gaussianBinomial_coeff_nonneg (n k i : ℕ) : 0 ≤ (gaussianBinomial n k).coeff i := by
  induction n generalizing k i with
  | zero =>
    cases k <;> cases i <;> simp [gaussianBinomial, coeff_one, coeff_zero]
  | succ n ih =>
    cases k with
    | zero =>
      cases i <;> simp [gaussianBinomial, coeff_one]
    | succ k =>
      rw [show gaussianBinomial (n + 1) (k + 1) =
          X ^ (k + 1) * gaussianBinomial n (k + 1) + gaussianBinomial n k from rfl,
        coeff_add, coeff_X_pow_mul']
      apply add_nonneg
      · by_cases hi : k + 1 ≤ i
        · simpa [hi] using ih (k + 1) (i - (k + 1))
        · simp [hi]
      · exact ih k i

public theorem abrPoly_coeff_nonneg (n k i : ℕ) : 0 ≤ (abrPoly n k).coeff i := by
  rw [abrPoly]
  exact mul_coeff_nonneg (fun t => gaussianBinomial_coeff_nonneg n k t)
    (fun t => prod_one_add_coeff_nonneg (k + 1) n t) i

/-- Product formula for the Gaussian binomial, proved from `q`-Pascal.

`C(n,k) * ∏_{i=1}^k (1 - X^i) = ∏_{i=n-k+1}^n (1 - X^i)`.
The two sides are polynomials, so this is the usual ratio of `q`-Pochhammer
symbols without leaving `ℤ[X]`. Symmetry `C(n,k) = C(n,n-k)` and the quotient
form of `abrPoly` are corollaries; neither is Sylvester's unimodality. -/
public theorem gaussianBinomial_mul_prod_one_sub (n k : ℕ) (hk : k ≤ n) :
    gaussianBinomial n k * ∏ i ∈ Finset.Icc 1 k, (1 - (X : Polynomial ℤ) ^ i) =
      ∏ i ∈ Finset.Icc (n - k + 1) n, (1 - X ^ i) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    simp [gaussianBinomial_right_zero]
  | succ n ih =>
    cases k with
    | zero =>
      rw [gaussianBinomial_right_zero,
        Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1), Finset.prod_empty,
        show (n + 1) - 0 + 1 = n + 2 by omega,
        Finset.Icc_eq_empty_of_lt (by omega : n + 1 < n + 2), Finset.prod_empty]
      simp
    | succ k =>
      have hk' : k ≤ n := Nat.le_of_lt_succ hk
      rw [show gaussianBinomial (n + 1) (k + 1) =
        X ^ (k + 1) * gaussianBinomial n (k + 1) + gaussianBinomial n k from rfl]
      have hsplit : ∏ i ∈ Finset.Icc 1 (k + 1), (1 - (X : Polynomial ℤ) ^ i) =
          (∏ i ∈ Finset.Icc 1 k, (1 - X ^ i)) * (1 - X ^ (k + 1)) :=
        Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1) _
      by_cases hle : k + 1 ≤ n
      · have hIH0 := ih k hk'
        have hIH1 := ih (k + 1) hle
        rw [show n - (k + 1) + 1 = n - k by omega] at hIH1
        rw [hsplit]
        have hbot : ∏ i ∈ Finset.Icc (n - k) n, (1 - (X : Polynomial ℤ) ^ i) =
            (1 - X ^ (n - k)) * ∏ i ∈ Finset.Icc (n - k + 1) n, (1 - X ^ i) := by
          have hmem : n - k ∉ Finset.Icc (n - k + 1) n := by simp
          rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : n - k ≤ n),
            Finset.prod_insert hmem]
        calc
          (X ^ (k + 1) * gaussianBinomial n (k + 1) + gaussianBinomial n k) *
              ((∏ i ∈ Finset.Icc 1 k, (1 - (X : Polynomial ℤ) ^ i)) *
                (1 - X ^ (k + 1)))
            = X ^ (k + 1) * (gaussianBinomial n (k + 1) *
                ((∏ i ∈ Finset.Icc 1 k, (1 - X ^ i)) * (1 - X ^ (k + 1)))) +
              (gaussianBinomial n k * ∏ i ∈ Finset.Icc 1 k, (1 - X ^ i)) *
                (1 - X ^ (k + 1)) := by ring
          _ = X ^ (k + 1) * ∏ i ∈ Finset.Icc (n - k) n, (1 - X ^ i) +
              (∏ i ∈ Finset.Icc (n - k + 1) n, (1 - X ^ i)) *
                (1 - X ^ (k + 1)) := by rw [← hsplit, hIH1, hIH0]
          _ = X ^ (k + 1) * ((1 - X ^ (n - k)) *
                ∏ i ∈ Finset.Icc (n - k + 1) n, (1 - X ^ i)) +
              (∏ i ∈ Finset.Icc (n - k + 1) n, (1 - X ^ i)) *
                (1 - X ^ (k + 1)) := by rw [hbot]
          _ = (X ^ (k + 1) * (1 - X ^ (n - k)) + (1 - X ^ (k + 1))) *
              ∏ i ∈ Finset.Icc (n - k + 1) n, (1 - X ^ i) := by ring
          _ = (1 - X ^ (n + 1)) *
              ∏ i ∈ Finset.Icc (n - k + 1) n, (1 - X ^ i) := by
                congr 1
                rw [mul_sub, ← pow_add]
                have hexp : (k + 1) + (n - k) = n + 1 := by omega
                rw [hexp]
                ring
          _ = ∏ i ∈ Finset.Icc ((n + 1) - (k + 1) + 1) (n + 1), (1 - X ^ i) := by
                rw [mul_comm, show n - k + 1 = (n + 1) - (k + 1) + 1 by omega]
                exact (Finset.prod_Icc_succ_top (by omega : (n + 1) - (k + 1) + 1 ≤ n + 1) _).symm
      · have hk0 : k = n := by omega
        rw [hk0, gaussianBinomial_eq_zero_of_lt (Nat.lt_succ_self n), gaussianBinomial_self]
        simp

lemma prod_Icc_split (n k : ℕ) (hk : k ≤ n) (f : ℕ → Polynomial ℤ) :
    (∏ i ∈ Finset.Icc 1 k, f i) * ∏ i ∈ Finset.Icc (k + 1) n, f i =
      ∏ i ∈ Finset.Icc 1 n, f i := by
  have hunion : Finset.Icc 1 k ∪ Finset.Icc (k + 1) n = Finset.Icc 1 n := by
    ext i
    simp only [Finset.mem_union, Finset.mem_Icc]
    constructor
    · rintro (h | h) <;> omega
    · intro h
      by_cases hi : i ≤ k
      · left
        omega
      · right
        omega
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) n) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_Icc] at hi hj
    omega
  rw [← hunion, Finset.prod_union hdisj]

lemma prod_one_sub_coeff_zero (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 n, (1 - (X : Polynomial ℤ) ^ i)).coeff 0 = 1 := by
  induction n with
  | zero =>
    simp [coeff_one]
  | succ n ih =>
    rw [← prod_Icc_split (n + 1) n (Nat.le_succ n) (fun i => 1 - (X : Polynomial ℤ) ^ i),
      coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    have hfac : (∏ i ∈ Finset.Icc (n + 1) (n + 1), (1 - (X : Polynomial ℤ) ^ i)) =
        1 - X ^ (n + 1) := by
      rw [Finset.Icc_self, Finset.prod_singleton]
    rw [hfac, ih]
    simp [coeff_sub, coeff_one, coeff_X_pow]

lemma natDegree_one_sub_X_pow {j : ℕ} (hj : 0 < j) :
    (1 - (X : Polynomial ℤ) ^ j).natDegree = j := by
  have hlt : (1 : Polynomial ℤ).natDegree < ((X : Polynomial ℤ) ^ j).natDegree := by
    simp [hj]
  rw [natDegree_sub_eq_right_of_natDegree_lt hlt, natDegree_X_pow]

lemma reverse_one_sub_X_pow {j : ℕ} (hj : 0 < j) :
    (1 - (X : Polynomial ℤ) ^ j).reverse = -(1 - (X : Polynomial ℤ) ^ j) := by
  have hdeg := natDegree_one_sub_X_pow hj
  ext i
  rw [coeff_reverse, coeff_neg, coeff_sub, coeff_sub, coeff_one, coeff_X_pow, hdeg]
  by_cases hi : i ≤ j
  · rw [revAt_le hi, coeff_one, coeff_X_pow]
    by_cases hi0 : i = 0
    · simp [hi0, Nat.ne_of_gt hj, Nat.ne_of_lt hj]
    · by_cases hij : i = j
      · simp [hij, Nat.ne_of_gt hj, Nat.ne_of_lt hj]
      · have hsub0 : j - i ≠ 0 := by omega
        have hsubj : j - i ≠ j := by omega
        simp [hi0, hij, hsub0, hsubj]
  · rw [revAt_eq_self_of_lt (Nat.lt_of_not_le hi), coeff_one, coeff_X_pow]
    have hi0 : i ≠ 0 := by omega
    have hij : i ≠ j := by omega
    simp [hi0, hij]

lemma reverse_prod_one_sub {s : Finset ℕ} (hs : ∀ j ∈ s, 0 < j) :
    (∏ j ∈ s, (1 - (X : Polynomial ℤ) ^ j)).reverse =
      (-1 : Polynomial ℤ) ^ s.card * ∏ j ∈ s, (1 - (X : Polynomial ℤ) ^ j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (palindromicPoly_iff_reverse 1).mp palindromicPoly_one
  | insert a s ha ih =>
    have ha0 : 0 < a := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ j ∈ s, 0 < j := fun j hj => hs j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert ha, reverse_mul_of_domain, reverse_one_sub_X_pow ha0, ih hs',
      Finset.card_insert_of_notMem ha, pow_succ]
    ring

/-- Coefficient palindrome of `C(n,k)`, proved by taking `reverse` of
`gaussianBinomial_mul_prod_one_sub`. -/
public theorem gaussianBinomial_palindromic (n k : ℕ) (hk : k ≤ n) :
    PalindromicPoly (gaussianBinomial n k) := by
  rw [palindromicPoly_iff_reverse]
  let P₁ : Polynomial ℤ := ∏ i ∈ Finset.Icc 1 k, (1 - (X : Polynomial ℤ) ^ i)
  let P₂ : Polynomial ℤ := ∏ i ∈ Finset.Icc (n - k + 1) n, (1 - (X : Polynomial ℤ) ^ i)
  have hmul : gaussianBinomial n k * P₁ = P₂ := gaussianBinomial_mul_prod_one_sub n k hk
  have hrev1 : P₁.reverse = (-1 : Polynomial ℤ) ^ k * P₁ := by
    have hcard : (Finset.Icc 1 k).card = k := by simp
    simpa [P₁, hcard] using
      reverse_prod_one_sub (s := Finset.Icc 1 k) (fun j hj => by
        have := (Finset.mem_Icc.mp hj).1; omega)
  have hrev2 : P₂.reverse = (-1 : Polynomial ℤ) ^ k * P₂ := by
    have hcard : (Finset.Icc (n - k + 1) n).card = k := by
      rw [Nat.card_Icc]
      omega
    simpa [P₂, hcard] using
      reverse_prod_one_sub (s := Finset.Icc (n - k + 1) n) (fun j hj => by
        have := (Finset.mem_Icc.mp hj).1; omega)
  have hP₁_ne : P₁ ≠ 0 := by
    intro h
    have hc := prod_one_sub_coeff_zero k
    rw [show (∏ i ∈ Finset.Icc 1 k, (1 - (X : Polynomial ℤ) ^ i)) = P₁ from rfl, h, coeff_zero] at hc
    exact one_ne_zero hc.symm
  have hsign_ne : (-1 : Polynomial ℤ) ^ k ≠ 0 := pow_ne_zero k (by simp)
  have hrev := congrArg Polynomial.reverse hmul
  rw [reverse_mul_of_domain, hrev1, hrev2, ← hmul] at hrev
  apply mul_right_cancel₀ (mul_ne_zero hsign_ne hP₁_ne)
  calc
    (gaussianBinomial n k).reverse * ((-1 : Polynomial ℤ) ^ k * P₁)
      = (-1 : Polynomial ℤ) ^ k * (gaussianBinomial n k * P₁) := hrev
    _ = gaussianBinomial n k * ((-1 : Polynomial ℤ) ^ k * P₁) := by ring

/-- Both factors of `abrPoly` are palindromic, hence so is their product. -/
public theorem abrPoly_palindromic (n k : ℕ) (hk : k ≤ n) :
    PalindromicPoly (abrPoly n k) := by
  unfold abrPoly
  exact palindromicPoly_mul (gaussianBinomial_palindromic n k hk)
    (prod_Icc_one_add_palindromic (k + 1) n)

/-- `C(n,k) = C(n, n - k)`. This is index symmetry, not the coefficient palindrome. -/
public theorem gaussianBinomial_symm (n k : ℕ) (hk : k ≤ n) :
    gaussianBinomial n k = gaussianBinomial n (n - k) := by
  let f : ℕ → Polynomial ℤ := fun i => 1 - X ^ i
  have hk' : n - k ≤ n := Nat.sub_le n k
  have hne : ∏ i ∈ Finset.Icc 1 n, f i ≠ 0 := by
    intro h
    have hc := prod_one_sub_coeff_zero n
    rw [h, coeff_zero] at hc
    exact one_ne_zero hc.symm
  have h1 := gaussianBinomial_mul_prod_one_sub n k hk
  have h2 := gaussianBinomial_mul_prod_one_sub n (n - k) hk'
  rw [show n - (n - k) + 1 = k + 1 by omega] at h2
  apply mul_right_cancel₀ hne
  calc
    gaussianBinomial n k * ∏ i ∈ Finset.Icc 1 n, f i
      = gaussianBinomial n k *
          ((∏ i ∈ Finset.Icc 1 k, f i) * ∏ i ∈ Finset.Icc (k + 1) n, f i) := by
            rw [← prod_Icc_split n k hk f]
    _ = (gaussianBinomial n k * ∏ i ∈ Finset.Icc 1 k, f i) *
          ∏ i ∈ Finset.Icc (k + 1) n, f i := by ring
    _ = (∏ i ∈ Finset.Icc (n - k + 1) n, f i) * ∏ i ∈ Finset.Icc (k + 1) n, f i := by
          rw [h1]
    _ = (∏ i ∈ Finset.Icc (k + 1) n, f i) * ∏ i ∈ Finset.Icc (n - k + 1) n, f i := by ring
    _ = (gaussianBinomial n (n - k) * ∏ i ∈ Finset.Icc 1 (n - k), f i) *
          ∏ i ∈ Finset.Icc (n - k + 1) n, f i := by rw [← h2]
    _ = gaussianBinomial n (n - k) *
          ((∏ i ∈ Finset.Icc 1 (n - k), f i) * ∏ i ∈ Finset.Icc (n - k + 1) n, f i) := by
            ring
    _ = gaussianBinomial n (n - k) * ∏ i ∈ Finset.Icc 1 n, f i := by
          rw [prod_Icc_split n (n - k) hk' f]

/-- Polynomial form of the quotient expression.

As rational functions,
`P_{n,k}(q) = ∏_{j=k+1}^n (1 - q^{2j}) / ∏_{i=1}^{n-k} (1 - q^i)`.
Clearing the denominator gives this identity. For `k = 0` it is the
generating function `F_{2,n}` of Almkvist's conjecture. For `k > 0` the
numerator starts at `2(k+1)` rather than at `2`, so the Fourier estimate in
Mao–Shi–Zhu does not apply unchanged. -/
public theorem abrPoly_mul_prod_one_sub (n k : ℕ) (hk : k ≤ n) :
    abrPoly n k * ∏ i ∈ Finset.Icc 1 (n - k), (1 - (X : Polynomial ℤ) ^ i) =
      ∏ j ∈ Finset.Icc (k + 1) n, (1 - X ^ (2 * j)) := by
  rw [abrPoly, gaussianBinomial_symm n k hk]
  have hmul := gaussianBinomial_mul_prod_one_sub n (n - k) (Nat.sub_le n k)
  rw [show n - (n - k) + 1 = k + 1 by omega] at hmul
  calc
    (gaussianBinomial n (n - k) *
        ∏ j ∈ Finset.Icc (k + 1) n, (1 + (X : Polynomial ℤ) ^ j)) *
        ∏ i ∈ Finset.Icc 1 (n - k), (1 - X ^ i)
      = (∏ j ∈ Finset.Icc (k + 1) n, (1 + X ^ j)) *
          (gaussianBinomial n (n - k) * ∏ i ∈ Finset.Icc 1 (n - k), (1 - X ^ i)) := by ring
    _ = (∏ j ∈ Finset.Icc (k + 1) n, (1 + X ^ j)) *
          ∏ j ∈ Finset.Icc (k + 1) n, (1 - X ^ j) := by rw [hmul]
    _ = ∏ j ∈ Finset.Icc (k + 1) n, (1 + X ^ j) * (1 - X ^ j) := by
          rw [Finset.prod_mul_distrib]
    _ = ∏ j ∈ Finset.Icc (k + 1) n, (1 - X ^ (2 * j)) := by
          refine Finset.prod_congr rfl ?_
          intro j _
          have hexp : (X : Polynomial ℤ) ^ j * X ^ j = X ^ (2 * j) := by
            rw [← pow_add, show j + j = 2 * j by omega]
          rw [← hexp]
          ring

lemma natDegree_prod_one_sub_pow {s : Finset ℕ} (f : ℕ → ℕ) (hs : ∀ j ∈ s, 0 < f j) :
    (∏ j ∈ s, (1 - (X : Polynomial ℤ) ^ (f j))).natDegree = ∑ j ∈ s, f j ∧
      (∏ j ∈ s, (1 - (X : Polynomial ℤ) ^ (f j))) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : 0 < f a := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ j ∈ s, 0 < f j := fun j hj => hs j (Finset.mem_insert_of_mem hj)
    obtain ⟨hdeg, hne⟩ := ih hs'
    have hfa_ne : (1 - (X : Polynomial ℤ) ^ (f a)) ≠ 0 := by
      intro h
      have hc : (1 - (X : Polynomial ℤ) ^ (f a)).coeff 0 = 1 := by
        simp [coeff_sub, coeff_one, coeff_X_pow, Nat.ne_of_lt ha0]
      rw [h, coeff_zero] at hc
      exact one_ne_zero hc.symm
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨?_, mul_ne_zero hfa_ne hne⟩
    rw [natDegree_mul hfa_ne hne, natDegree_one_sub_X_pow ha0, hdeg]

lemma two_mul_sum_Icc (a b : ℕ) (hab : a ≤ b) :
    2 * ∑ i ∈ Finset.Icc (a + 1) b, i = b * (b + 1) - a * (a + 1) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    simp
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h
      simp
    · have hab' : a ≤ b := by omega
      rw [Finset.sum_Icc_succ_top (by omega : a + 1 ≤ b + 1), mul_add, ih hab']
      have hle : a * (a + 1) ≤ b * (b + 1) := Nat.mul_le_mul hab' (Nat.succ_le_succ hab')
      have hstep : (b + 1) * (b + 1 + 1) = b * (b + 1) + 2 * (b + 1) := by ring
      omega

/-- Degree of `P_{n,k}`, proved by taking `natDegree` of `abrPoly_mul_prod_one_sub`. -/
public theorem abrPoly_natDegree (n k : ℕ) (hk : k ≤ n) :
    (abrPoly n k).natDegree =
      k * (n - k) + (n * (n + 1) - k * (k + 1)) / 2 := by
  have hmul := abrPoly_mul_prod_one_sub n k hk
  obtain ⟨hd1, hne1⟩ :=
    natDegree_prod_one_sub_pow (s := Finset.Icc 1 (n - k)) (fun i => i) (fun j hj => by
      have := (Finset.mem_Icc.mp hj).1; omega)
  obtain ⟨hd2, hne2⟩ :=
    natDegree_prod_one_sub_pow (s := Finset.Icc (k + 1) n) (fun j => 2 * j) (fun j hj => by
      have := (Finset.mem_Icc.mp hj).1; omega)
  have habr_ne : abrPoly n k ≠ 0 := by
    intro h
    rw [h, zero_mul] at hmul
    exact hne2 hmul.symm
  have hdeg := congrArg Polynomial.natDegree hmul
  rw [natDegree_mul habr_ne hne1, hd1, hd2, ← Finset.mul_sum] at hdeg
  have hs1 : 2 * ∑ i ∈ Finset.Icc 1 (n - k), i = (n - k) * (n - k + 1) := by
    simpa using two_mul_sum_Icc 0 (n - k) (Nat.zero_le _)
  have hs2 : 2 * ∑ j ∈ Finset.Icc (k + 1) n, j = n * (n + 1) - k * (k + 1) :=
    two_mul_sum_Icc k n hk
  have halg : 2 * (k * (n - k)) + (n - k) * (n - k + 1) = n * (n + 1) - k * (k + 1) := by
    have hle : k * (k + 1) ≤ n * (n + 1) := Nat.mul_le_mul hk (Nat.succ_le_succ hk)
    zify [hk, hle]
    ring
  have hdiv : (n * (n + 1) - k * (k + 1)) / 2 = ∑ j ∈ Finset.Icc (k + 1) n, j := by
    rw [← hs2, Nat.mul_div_right _ (by decide : 0 < 2)]
  omega

/-- Degree of the Gaussian binomial `C(n, k)` is `k * (n - k)`. -/
public theorem gaussianBinomial_natDegree (n k : ℕ) (hk : k ≤ n) :
    (gaussianBinomial n k).natDegree = k * (n - k) := by
  have hmul := gaussianBinomial_mul_prod_one_sub n k hk
  obtain ⟨hd1, hne1⟩ :=
    natDegree_prod_one_sub_pow (s := Finset.Icc 1 k) (fun i => i) (fun j hj => by
      have := (Finset.mem_Icc.mp hj).1; omega)
  obtain ⟨hd2, hne2⟩ :=
    natDegree_prod_one_sub_pow (s := Finset.Icc (n - k + 1) n) (fun i => i) (fun j hj => by
      have := (Finset.mem_Icc.mp hj).1; omega)
  have hgb_ne : gaussianBinomial n k ≠ 0 := by
    intro h
    rw [h, zero_mul] at hmul
    exact hne2 hmul.symm
  have hdeg := congrArg Polynomial.natDegree hmul
  rw [natDegree_mul hgb_ne hne1, hd1, hd2] at hdeg
  have hs1 : 2 * ∑ i ∈ Finset.Icc 1 k, i = k * (k + 1) := by
    simpa using two_mul_sum_Icc 0 k (Nat.zero_le _)
  have hs2 : 2 * ∑ i ∈ Finset.Icc (n - k + 1) n, i = n * (n + 1) - (n - k) * (n - k + 1) :=
    two_mul_sum_Icc (n - k) n (Nat.sub_le n k)
  have halg : 2 * (k * (n - k)) + k * (k + 1) = n * (n + 1) - (n - k) * (n - k + 1) := by
    have hle : (n - k) * (n - k + 1) ≤ n * (n + 1) :=
      Nat.mul_le_mul (Nat.sub_le n k) (Nat.succ_le_succ (Nat.sub_le n k))
    zify [hk, hle]
    ring
  omega

lemma subsetWeight_map_succ {n : ℕ} (T : Finset (Fin n)) :
    subsetWeight (T.map (Fin.succEmb n)) = subsetWeight T + T.card := by
  unfold subsetWeight
  rw [Finset.sum_map]
  simp only [Fin.coe_succEmb, Fin.val_succ, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    mul_one]

lemma sum_filter_card_subsetWeight (n k : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
      (X : Polynomial ℤ) ^ (subsetWeight S) =
    (X : Polynomial ℤ) ^ (k * (k + 1) / 2) * gaussianBinomial n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have hset : (Finset.univ : Finset (Finset (Fin 0))).filter (fun S => S.card = 0) = {∅} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Finset.card_eq_zero]
      rw [hset]
      simp [subsetWeight]
    | succ k =>
      have hset : (Finset.univ : Finset (Finset (Fin 0))).filter (fun S => S.card = k + 1) = ∅ := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rw [Finset.eq_empty_of_isEmpty S]
        simp
      rw [hset]
      simp
  | succ n ih =>
    cases k with
    | zero =>
      have hset :
          (Finset.univ : Finset (Finset (Fin (n + 1)))).filter (fun S => S.card = 0) = {∅} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Finset.card_eq_zero]
      rw [hset]
      simp [subsetWeight]
    | succ k =>
      let F := (Finset.univ : Finset (Finset (Fin (n + 1)))).filter (fun S => S.card = k + 1)
      have hpart : F = F.filter (fun S => (0 : Fin (n + 1)) ∉ S) ∪
          F.filter (fun S => (0 : Fin (n + 1)) ∈ S) := by
        ext S
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      have hdisj : Disjoint (F.filter (fun S => (0 : Fin (n + 1)) ∉ S))
          (F.filter (fun S => (0 : Fin (n + 1)) ∈ S)) := by
        rw [Finset.disjoint_left]
        intro S h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact h1.2 h2.2
      change ∑ S ∈ F, (X : Polynomial ℤ) ^ (subsetWeight S) = _
      rw [hpart, Finset.sum_union hdisj]
      have h0not :
          ∑ S ∈ F.filter (fun S => (0 : Fin (n + 1)) ∉ S),
            (X : Polynomial ℤ) ^ (subsetWeight S) =
          (X : Polynomial ℤ) ^ (k + 1) *
            ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card = k + 1),
              (X : Polynomial ℤ) ^ (subsetWeight T) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun T _ => T.map (Fin.succEmb n)) ?_ ?_ ?_ ?_ |>.symm
        · intro T hT
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
          refine ⟨by simpa using hT, ?_⟩
          simp only [Finset.mem_map]
          rintro ⟨x, _, hx⟩
          exact Fin.succ_ne_zero x hx
        · intro T₁ _ T₂ _ h
          ext x
          have hx := Finset.ext_iff.mp h x.succ
          simpa using hx
        · intro S hS
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hS
          refine ⟨Finset.univ.filter (fun x : Fin n => x.succ ∈ S), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hcard : ((Finset.univ.filter (fun x : Fin n => x.succ ∈ S)).map (Fin.succEmb n)).card =
                S.card := by
              congr 1
              ext y
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨x, hx, rfl⟩; exact hx
              · intro hy
                refine Fin.cases ?_ (fun x hx => ⟨x, hx, rfl⟩) y hy
                intro h0; exact (hS.2 h0).elim
            simpa [hS.1] using hcard
          · ext y
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨x, hx, rfl⟩; exact hx
            · intro hy
              refine Fin.cases ?_ (fun x hx => ⟨x, hx, rfl⟩) y hy
              intro h0; exact (hS.2 h0).elim
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
          rw [subsetWeight_map_succ, hT, ← pow_add, add_comm]
      have h0in :
          ∑ S ∈ F.filter (fun S => (0 : Fin (n + 1)) ∈ S),
            (X : Polynomial ℤ) ^ (subsetWeight S) =
          (X : Polynomial ℤ) ^ (k + 1) *
            ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T => T.card = k),
              (X : Polynomial ℤ) ^ (subsetWeight T) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun T _ => insert (0 : Fin (n + 1)) (T.map (Fin.succEmb n)))
          ?_ ?_ ?_ ?_ |>.symm
        · intro T hT
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
          have h0m : (0 : Fin (n + 1)) ∉ T.map (Fin.succEmb n) := by
            simp only [Finset.mem_map]
            rintro ⟨x, _, hx⟩
            exact Fin.succ_ne_zero x hx
          refine ⟨?_, Finset.mem_insert_self _ _⟩
          rw [Finset.card_insert_of_notMem h0m, Finset.card_map, hT]
        · intro T₁ _ T₂ _ h
          ext x
          have hx := Finset.ext_iff.mp h x.succ
          simpa [Fin.succ_ne_zero] using hx
        · intro S hS
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hS
          refine ⟨Finset.univ.filter (fun x : Fin n => x.succ ∈ S), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have h0m : (0 : Fin (n + 1)) ∉
                (Finset.univ.filter (fun x : Fin n => x.succ ∈ S)).map (Fin.succEmb n) := by
              simp only [Finset.mem_map]
              rintro ⟨x, _, hx⟩
              exact Fin.succ_ne_zero x hx
            have heq : insert (0 : Fin (n + 1))
                ((Finset.univ.filter (fun x : Fin n => x.succ ∈ S)).map (Fin.succEmb n)) = S := by
              ext y
              simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
                true_and]
              constructor
              · rintro (rfl | ⟨x, hx, rfl⟩)
                · exact hS.2
                · exact hx
              · intro hy
                refine Fin.cases (fun _ => Or.inl rfl) (fun x hx => Or.inr ⟨x, hx, rfl⟩) y hy
            have hcard := congrArg Finset.card heq
            rw [Finset.card_insert_of_notMem h0m, Finset.card_map, hS.1] at hcard
            omega
          · ext y
            simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · rintro (rfl | ⟨x, hx, rfl⟩)
              · exact hS.2
              · exact hx
            · intro hy
              refine Fin.cases (fun _ => Or.inl rfl) (fun x hx => Or.inr ⟨x, hx, rfl⟩) y hy
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
          have h0m : (0 : Fin (n + 1)) ∉ T.map (Fin.succEmb n) := by
            simp only [Finset.mem_map]
            rintro ⟨x, _, hx⟩
            exact Fin.succ_ne_zero x hx
          have hw : subsetWeight (insert (0 : Fin (n + 1)) (T.map (Fin.succEmb n))) =
              subsetWeight T + (k + 1) := by
            unfold subsetWeight
            rw [Finset.sum_insert h0m]
            have hmap := subsetWeight_map_succ T
            unfold subsetWeight at hmap
            rw [hmap, hT]
            simp only [Fin.val_zero]
            omega
          rw [hw, ← pow_add, add_comm]
      rw [h0not, h0in, ih (k + 1), ih k]
      have htri : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
        have h1 : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
        have h2 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
        omega
      rw [show gaussianBinomial (n + 1) (k + 1) =
        X ^ (k + 1) * gaussianBinomial n (k + 1) + gaussianBinomial n k from rfl]
      rw [htri, pow_add]
      ring

/-- **Sylvester's theorem (via `sl₂`)**: the Gaussian binomial `C(n, k)` is symmetric
unimodal of degree `k * (n - k)`. -/
public theorem gaussianBinomial_symmetricUnimodal (n k : ℕ) (hk : k ≤ n) :
    SymmetricUnimodalPoly (gaussianBinomial n k) := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [gaussianBinomial_right_zero]
    simpa using symmetricUnimodal_X_pow_sum 0
  by_cases hkn : k = n
  · subst hkn
    rw [gaussianBinomial_self]
    simpa using symmetricUnimodal_X_pow_sum 0
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have hk_lt : k < n := lt_of_le_of_ne hk hkn
  refine symmetricUnimodal_of_palindromic_increasing (gaussianBinomial_palindromic n k hk) ?_
  have hdeg : (gaussianBinomial n k).natDegree = k * (n - k) := gaussianBinomial_natDegree n k hk
  let s : ℕ := k * (k + 1) / 2
  have h2s : 2 * s = k * (k + 1) := by
    have hdiv : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
    omega
  have hcoeff : ∀ t, (gaussianBinomial n k).coeff t =
      ((Finset.univ.filter fun S : {S : Finset (Fin n) // S.card = k} =>
        subsetWeight S.1 = s + t).card : ℤ) := by
    intro t
    have hsum := congrArg (fun p : Polynomial ℤ => p.coeff (s + t))
      (sum_filter_card_subsetWeight n k)
    rw [add_comm s t, coeff_X_pow_mul] at hsum
    rw [← hsum, finsetSum_coeff]
    simp_rw [coeff_X_pow, add_comm t s]
    rw [Finset.card_filter, Nat.cast_sum]
    symm
    refine Finset.sum_bij (fun (S : {S : Finset (Fin n) // S.card = k}) _ => S.1)
      (fun S _ => by simp [S.2])
      (fun _ _ _ _ h => Subtype.ext h)
      (fun S hS => ⟨⟨S, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
      (fun S _ => by
        by_cases h : subsetWeight S.1 = s + t
        · simp [h]
        · simp [h, Ne.symm h])
  intro i j hij hj
  rw [hdeg] at hj
  rw [hcoeff i, hcoeff j]
  have h2j : 2 * (s + j) ≤ k * (n + 1) := by
    have h1 : 2 * j ≤ k * (n - k) := by omega
    have h2 : k * (k + 1) + k * (n - k) = k * (n + 1) := by
      rw [← mul_add]
      congr 1
      omega
    omega
  exact_mod_cast card_filter_subsetCard_rising hk_pos hk_lt (Nat.add_le_add_left hij s) h2j

/-- Recurrence from `q`-Pascal
`C(n,k) = X^k C(n-1,k) + C(n-1,k-1)`.

```
(1 + X^k) P_{n,k}
  = (1 + X^n) (X^k (1 + X^k) P_{n-1,k} + P_{n-1,k-1})
```

`abrPoly (n-1) (n-1)` is the empty product `1`, so the identity still holds at
`k = n - 1`. It supports an induction on `n`, but the factor `1 + X^k` on the
left means unimodality of the two smaller polynomials does not transfer by a
formal sum. The coefficient form of this identity is the relation an inductive
proof has to use. -/
public theorem abrPoly_recurrence (n k : ℕ) (hk0 : 0 < k) (hkn : k < n) :
    (1 + (X : Polynomial ℤ) ^ k) * abrPoly n k =
      (1 + X ^ n) *
        (X ^ k * (1 + X ^ k) * abrPoly (n - 1) k + abrPoly (n - 1) (k - 1)) := by
  cases n with
  | zero => omega
  | succ n =>
    cases k with
    | zero => omega
    | succ k =>
      rw [abrPoly, abrPoly, abrPoly,
        show gaussianBinomial (n + 1) (k + 1) =
          X ^ (k + 1) * gaussianBinomial n (k + 1) + gaussianBinomial n k from rfl]
      have htop : ∏ j ∈ Finset.Icc (k + 2) (n + 1), (1 + (X : Polynomial ℤ) ^ j) =
          (∏ j ∈ Finset.Icc (k + 2) n, (1 + X ^ j)) * (1 + X ^ (n + 1)) :=
        Finset.prod_Icc_succ_top (by omega : k + 2 ≤ n + 1) _
      have hbot : ∏ j ∈ Finset.Icc (k + 1) n, (1 + (X : Polynomial ℤ) ^ j) =
          (1 + X ^ (k + 1)) * ∏ j ∈ Finset.Icc (k + 2) n, (1 + X ^ j) := by
        have hmem : k + 1 ∉ Finset.Icc (k + 2) n := by simp
        rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : k + 1 ≤ n),
          show k + 1 + 1 = k + 2 by omega, Finset.prod_insert hmem]
      simp only [Nat.add_sub_cancel]
      rw [show k + 1 + 1 = k + 2 by omega, htop, hbot]
      ring

/-- Centered flat block `X^r + X^{r+1} + ⋯ + X^{N-r}` symmetric about `N / 2`. -/
noncomputable def symBlock (N r : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.Icc r (N - r), X ^ t

lemma coeff_symBlock (N r i : ℕ) :
    (symBlock N r).coeff i = if r ≤ i ∧ i ≤ N - r then 1 else 0 := by
  rw [symBlock, finsetSum_coeff]
  simp_rw [coeff_X_pow, eq_comm]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_Icc]

lemma symmetricUnimodalPoly_rising {p : Polynomial ℤ} (hp : SymmetricUnimodalPoly p) :
    ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ p.natDegree / 2 → p.coeff i ≤ p.coeff j := by
  rcases hp with ⟨hpal, m, hm, hup, hdown⟩
  intro i j hij hj
  by_cases hjm : j ≤ m
  · exact hup hij hjm
  · have hni : p.coeff (p.natDegree - i) ≤ p.coeff (p.natDegree - j) :=
      hdown (by omega) (by omega) (by omega)
    rw [← hpal i (by omega), ← hpal j (by omega)] at hni
    exact hni

lemma sum_diff_range (f : ℕ → ℤ) (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), (if r = 0 then f 0 else f r - f (r - 1)) = f k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp

lemma eq_sum_symBlock {p : Polynomial ℤ} (hp : SymmetricUnimodalPoly p) :
    p = ∑ r ∈ Finset.range (p.natDegree / 2 + 1),
      C (if r = 0 then p.coeff 0 else p.coeff r - p.coeff (r - 1)) * symBlock p.natDegree r := by
  ext i
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_symBlock, mul_ite, mul_one, mul_zero]
  by_cases hi : i ≤ p.natDegree
  · let k := min i (p.natDegree - i)
    have hk : k ≤ p.natDegree / 2 := by omega
    have hfilter :
        ∑ r ∈ Finset.range (p.natDegree / 2 + 1),
          (if r ≤ i ∧ i ≤ p.natDegree - r then
            (if r = 0 then p.coeff 0 else p.coeff r - p.coeff (r - 1)) else 0) =
        ∑ r ∈ Finset.range (k + 1),
          (if r = 0 then p.coeff 0 else p.coeff r - p.coeff (r - 1)) := by
      rw [← Finset.sum_filter]
      congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilter, sum_diff_range]
    by_cases hle : i ≤ p.natDegree - i
    · simp [k, min_eq_left hle]
    · simp only [k, min_eq_right (Nat.le_of_not_le hle)]
      exact hp.1 i hi
  · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_le hi)]
    symm
    apply Finset.sum_eq_zero
    intro r _
    have hnot : ¬ (r ≤ i ∧ i ≤ p.natDegree - r) := by omega
    simp [hnot]

lemma symBlock_mul_coeff_eq_card (N r M s t : ℕ) :
    (symBlock N r * symBlock M s).coeff t =
      (((Finset.range (t + 1)).filter
        (fun a => r ≤ a ∧ a ≤ N - r ∧ a + s ≤ t ∧ t ≤ a + (M - s))).card : ℤ) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (symBlock N r).coeff a * (symBlock M s).coeff b)]
  simp_rw [coeff_symBlock]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro a ha
  have hat : a ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  by_cases h : r ≤ a ∧ a ≤ N - r ∧ a + s ≤ t ∧ t ≤ a + (M - s)
  · have h1 : r ≤ a ∧ a ≤ N - r := ⟨h.1, h.2.1⟩
    have h2 : s ≤ t - a ∧ t - a ≤ M - s := by omega
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h]
    simp
  · have hnot : ¬ ((r ≤ a ∧ a ≤ N - r) ∧ (s ≤ t - a ∧ t - a ≤ M - s)) := by omega
    rw [ite_eq_right h, Nat.cast_zero]
    by_cases h1 : r ≤ a ∧ a ≤ N - r
    · have h2 : ¬ (s ≤ t - a ∧ t - a ≤ M - s) := fun h2 => hnot ⟨h1, h2⟩
      rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

lemma symBlock_mul_step_le {N r M s t : ℕ}
    (hr : 2 * r ≤ N) (hs : 2 * s ≤ M) (ht : 2 * t < N + M) :
    (symBlock N r * symBlock M s).coeff t ≤ (symBlock N r * symBlock M s).coeff (t + 1) := by
  rw [symBlock_mul_coeff_eq_card, symBlock_mul_coeff_eq_card]
  norm_cast
  by_cases hleft : t < r + (M - s)
  · refine Finset.card_le_card_of_injOn (fun a => a) ?_ (fun _ _ _ _ h => h)
    intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha ⊢
    omega
  · have hright : t < (N - r) + s := by omega
    refine Finset.card_le_card_of_injOn (fun a => a + 1) ?_ (fun a _ b _ h => by dsimp at h; omega)
    intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha ⊢
    omega

/-- A product of symmetric unimodal polynomials with nonnegative coefficients
is symmetric unimodal (Stanley's product theorem).

This is the theorem ABR use to pass between Conjectures 5.1, 5.2 and 5.3.
It does not prove 5.3: `∏_{j=k+1}^n (1 + X^j)` is symmetric and nonnegative,
and it is not unimodal. -/
public theorem symmetricUnimodalPoly_mul {p q : Polynomial ℤ}
    (hp : SymmetricUnimodalPoly p) (hq : SymmetricUnimodalPoly q)
    (hp0 : ∀ i, 0 ≤ p.coeff i) (hq0 : ∀ i, 0 ≤ q.coeff i) :
    SymmetricUnimodalPoly (p * q) := by
  by_cases hpz : p = 0
  · subst hpz
    rw [zero_mul]
    exact ⟨fun i hi => by simp, ⟨0, by simp, fun _ _ _ _ => by simp, fun _ _ _ _ _ => by simp⟩⟩
  by_cases hqz : q = 0
  · subst hqz
    rw [mul_zero]
    exact ⟨fun i hi => by simp, ⟨0, by simp, fun _ _ _ _ => by simp, fun _ _ _ _ _ => by simp⟩⟩
  refine symmetricUnimodal_of_palindromic_increasing (palindromicPoly_mul hp.1 hq.1) ?_
  have hdeg : (p * q).natDegree = p.natDegree + q.natDegree := natDegree_mul hpz hqz
  have hstep : ∀ t, t + 1 ≤ (p * q).natDegree / 2 → (p * q).coeff t ≤ (p * q).coeff (t + 1) := by
    intro t ht
    have ht2 : 2 * t < p.natDegree + q.natDegree := by omega
    let dp : ℕ → ℤ := fun r => if r = 0 then p.coeff 0 else p.coeff r - p.coeff (r - 1)
    let dq : ℕ → ℤ := fun s => if s = 0 then q.coeff 0 else q.coeff s - q.coeff (s - 1)
    have hdp : ∀ r ∈ Finset.range (p.natDegree / 2 + 1), 0 ≤ dp r := by
      intro r hr
      have hr' : r ≤ p.natDegree / 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      by_cases hr0 : r = 0
      · simpa [dp, hr0] using hp0 0
      · simp only [dp, hr0, ite_false, sub_nonneg]
        exact symmetricUnimodalPoly_rising hp (Nat.sub_le r 1) hr'
    have hdq : ∀ s ∈ Finset.range (q.natDegree / 2 + 1), 0 ≤ dq s := by
      intro s hs
      have hs' : s ≤ q.natDegree / 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
      by_cases hs0 : s = 0
      · simpa [dq, hs0] using hq0 0
      · simp only [dq, hs0, ite_false, sub_nonneg]
        exact symmetricUnimodalPoly_rising hq (Nat.sub_le s 1) hs'
    have hexpand : p * q =
        ∑ r ∈ Finset.range (p.natDegree / 2 + 1),
          ∑ s ∈ Finset.range (q.natDegree / 2 + 1),
            C (dp r * dq s) * (symBlock p.natDegree r * symBlock q.natDegree s) := by
      conv_lhs => rw [eq_sum_symBlock hp, eq_sum_symBlock hq]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul]
      ring
    rw [hexpand, finsetSum_coeff, finsetSum_coeff]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [finsetSum_coeff, finsetSum_coeff]
    refine Finset.sum_le_sum fun s hs => ?_
    rw [coeff_C_mul, coeff_C_mul]
    have hrl : 2 * r ≤ p.natDegree := by
      have := Nat.le_of_lt_succ (Finset.mem_range.mp hr); omega
    have hsl : 2 * s ≤ q.natDegree := by
      have := Nat.le_of_lt_succ (Finset.mem_range.mp hs); omega
    exact mul_le_mul_of_nonneg_left (symBlock_mul_step_le hrl hsl ht2)
      (mul_nonneg (hdp r hr) (hdq s hs))
  intro i j hij hj
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hij
    exact le_rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact le_rfl
    · exact le_trans (ih (by omega) (by omega)) (hstep j hj)

section SmallCodimension

/-- Strided geometric sum `1 + X^d + X^{2d} + ⋯ + X^{d(m-1)}`. -/
noncomputable def qPowSum (d m : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range m, (X : Polynomial ℤ) ^ (d * i)

lemma qPowSum_mul_one_sub (d m : ℕ) :
    qPowSum d m * (1 - (X : Polynomial ℤ) ^ d) = 1 - (X : Polynomial ℤ) ^ (d * m) := by
  induction m with
  | zero => simp [qPowSum]
  | succ m ih =>
    unfold qPowSum at ih ⊢
    rw [Finset.sum_range_succ, add_mul, ih]
    have hpow : (X : Polynomial ℤ) ^ (d * m) * (X : Polynomial ℤ) ^ d =
        (X : Polynomial ℤ) ^ (d * (m + 1)) := by
      rw [← pow_add, mul_add, mul_one]
    linear_combination -hpow

lemma qPowSum_one_two_mul (m : ℕ) :
    qPowSum 1 (2 * m) = (1 + (X : Polynomial ℤ)) * qPowSum 2 m := by
  induction m with
  | zero => simp [qPowSum]
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    unfold qPowSum at ih ⊢
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, mul_add]
    simp only [one_mul, pow_add, pow_one]
    ring

lemma qPowSum_eq_comp (d m : ℕ) :
    qPowSum d m = (qInteger m).comp ((X : Polynomial ℤ) ^ d) := by
  unfold qPowSum qInteger
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.X_pow_comp, ← pow_mul]

lemma coeff_comp_X_sq (p : Polynomial ℤ) (t : ℕ) :
    (p.comp ((X : Polynomial ℤ) ^ 2)).coeff t = if t % 2 = 0 then p.coeff (t / 2) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial n a =>
    rw [Polynomial.monomial_comp, ← C_mul_X_pow_eq_monomial, coeff_C_mul, ← pow_mul,
      coeff_X_pow, coeff_C_mul, coeff_X_pow]
    by_cases ht : t % 2 = 0
    · simp only [ht, ↓reduceIte]
      by_cases h : t / 2 = n
      · subst h
        have h2 : 2 * (t / 2) = t := by omega
        simp [h2]
      · have h2 : t ≠ 2 * n := by omega
        simp [h, h2]
    · simp only [ht, ↓reduceIte]
      have h2 : t ≠ 2 * n := by omega
      simp [h2]

lemma coeff_one_add_X_mul_comp_X_sq (p : Polynomial ℤ) (t : ℕ) :
    ((1 + (X : Polynomial ℤ)) * p.comp ((X : Polynomial ℤ) ^ 2)).coeff t = p.coeff (t / 2) := by
  rw [add_mul, one_mul, coeff_add]
  cases t with
  | zero =>
    simp [coeff_comp_X_sq]
  | succ t =>
    rw [coeff_X_mul, coeff_comp_X_sq, coeff_comp_X_sq]
    by_cases ht : (t + 1) % 2 = 0
    · have ht' : t % 2 ≠ 0 := by omega
      simp [ht, ht']
    · have ht' : t % 2 = 0 := by omega
      have hdiv : (t + 1) / 2 = t / 2 := by omega
      simp [ht, ht', hdiv]

lemma symmetricUnimodal_one_add_X_mul_comp_X_sq {p : Polynomial ℤ}
    (hp : SymmetricUnimodalPoly p) (hne : p ≠ 0) :
    SymmetricUnimodalPoly ((1 + (X : Polynomial ℤ)) * p.comp ((X : Polynomial ℤ) ^ 2)) := by
  have h1X : (1 + (X : Polynomial ℤ)) ≠ 0 := by
    intro h
    have := congrArg (fun q : Polynomial ℤ => q.coeff 0) h
    simp at this
  have h1X_deg : (1 + (X : Polynomial ℤ)).natDegree = 1 := by
    rw [add_comm]
    exact natDegree_X_add_C 1
  have hcomp_deg : (p.comp ((X : Polynomial ℤ) ^ 2)).natDegree = 2 * p.natDegree := by
    rw [natDegree_comp, natDegree_X_pow, mul_comm]
  have hcomp_ne : p.comp ((X : Polynomial ℤ) ^ 2) ≠ 0 := by
    intro h
    have hc := congrArg (fun q : Polynomial ℤ => q.coeff (2 * p.natDegree)) h
    rw [coeff_comp_X_sq] at hc
    simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      coeff_zero] at hc
    exact hne (leadingCoeff_eq_zero.mp hc)
  have hdeg : ((1 + (X : Polynomial ℤ)) * p.comp ((X : Polynomial ℤ) ^ 2)).natDegree =
      2 * p.natDegree + 1 := by
    rw [natDegree_mul h1X hcomp_ne, h1X_deg, hcomp_deg, add_comm]
  have hpal : PalindromicPoly ((1 + (X : Polynomial ℤ)) * p.comp ((X : Polynomial ℤ) ^ 2)) := by
    intro t ht
    rw [hdeg] at ht ⊢
    rw [coeff_one_add_X_mul_comp_X_sq, coeff_one_add_X_mul_comp_X_sq]
    have hsub : (2 * p.natDegree + 1 - t) / 2 = p.natDegree - t / 2 := by omega
    rw [hsub]
    exact hp.1 (t / 2) (by omega)
  refine symmetricUnimodal_of_palindromic_increasing hpal ?_
  intro i j hij hj
  rw [hdeg] at hj
  rw [coeff_one_add_X_mul_comp_X_sq, coeff_one_add_X_mul_comp_X_sq]
  exact symmetricUnimodalPoly_rising hp (Nat.div_le_div_right hij) (by omega)

lemma qInteger_symmetricUnimodal {m : ℕ} (hm : 1 ≤ m) :
    SymmetricUnimodalPoly (qInteger m) := by
  unfold qInteger
  have h : m = (m - 1) + 1 := by omega
  rw [h]
  exact symmetricUnimodal_X_pow_sum (m - 1)

lemma qInteger_coeff_nonneg (m i : ℕ) : 0 ≤ (qInteger m).coeff i := by
  unfold qInteger
  rw [finsetSum_coeff]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [coeff_X_pow]
  split_ifs <;> omega

lemma qInteger_ne_zero {m : ℕ} (hm : 1 ≤ m) : qInteger m ≠ 0 := by
  intro h
  have hc := congrArg (fun q : Polynomial ℤ => q.coeff 0) h
  unfold qInteger at hc
  rw [finsetSum_coeff, coeff_zero] at hc
  have hsum : (∑ j ∈ Finset.range m, ((X : Polynomial ℤ) ^ j).coeff 0) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0; simp [coeff_X_pow, Ne.symm hj0]
    · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
  omega

/-- **Codimension 2 (`k = n - 2`)**: for every `n ≥ 2`,
`P_{n, n-2}(q) = (1 + q) * ([n-1]_{q^2} * [n]_{q^2})` is symmetric unimodal. -/
public theorem abrPoly_symmetricUnimodal_sub_two (n : ℕ) (hn : 2 ≤ n) :
    SymmetricUnimodalPoly (abrPoly n (n - 2)) := by
  have hmul := abrPoly_mul_prod_one_sub n (n - 2) (by omega)
  have hsub : n - (n - 2) = 2 := by omega
  have hsucc : (n - 2) + 1 = n - 1 := by omega
  rw [hsub, hsucc] at hmul
  have hIcc1 : Finset.Icc 1 2 = {1, 2} := by decide
  have hIcc2 : Finset.Icc (n - 1) n = {n - 1, n} := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hIcc1, hIcc2, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2),
    Finset.prod_pair (by omega : n - 1 ≠ n), pow_one] at hmul
  have hd_ne : (1 - (X : Polynomial ℤ)) * (1 - (X : Polynomial ℤ) ^ 2) ≠ 0 := by
    intro h
    have hc := congrArg (fun q : Polynomial ℤ => q.coeff 0) h
    simp [mul_coeff_zero] at hc
  have hfac : abrPoly n (n - 2) = qPowSum 1 (2 * (n - 1)) * qPowSum 2 n := by
    apply mul_right_cancel₀ hd_ne
    rw [hmul]
    have h1 := qPowSum_mul_one_sub 1 (2 * (n - 1))
    have h2 := qPowSum_mul_one_sub 2 n
    simp only [pow_one, one_mul] at h1
    linear_combination -qPowSum 2 n * (1 - (X : Polynomial ℤ) ^ 2) * h1 -
      (1 - (X : Polynomial ℤ) ^ (2 * (n - 1))) * h2
  rw [hfac, qPowSum_one_two_mul, mul_assoc, qPowSum_eq_comp, qPowSum_eq_comp, ← Polynomial.mul_comp]
  have hprod_su : SymmetricUnimodalPoly (qInteger (n - 1) * qInteger n) :=
    symmetricUnimodalPoly_mul (qInteger_symmetricUnimodal (by omega))
      (qInteger_symmetricUnimodal (by omega))
      (qInteger_coeff_nonneg (n - 1)) (qInteger_coeff_nonneg n)
  have hprod_ne : qInteger (n - 1) * qInteger n ≠ 0 :=
    mul_ne_zero (qInteger_ne_zero (by omega)) (qInteger_ne_zero (by omega))
  exact symmetricUnimodal_one_add_X_mul_comp_X_sq hprod_su hprod_ne

lemma coeff_qInteger (m i : ℕ) : (qInteger m).coeff i = if i < m then 1 else 0 := by
  unfold qInteger
  rw [finsetSum_coeff]
  simp_rw [coeff_X_pow]
  by_cases hi : i < m
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact (h (Finset.mem_range.mpr hi)).elim
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j < m := Finset.mem_range.mp hj
    simp [show i ≠ j by omega]

lemma coeff_qPowSum_two (a v : ℕ) :
    (qPowSum 2 a).coeff v = if v % 2 = 0 ∧ v < 2 * a then 1 else 0 := by
  rw [qPowSum_eq_comp, coeff_comp_X_sq, coeff_qInteger]
  by_cases hv : v % 2 = 0
  · by_cases hlt : v < 2 * a
    · have : v / 2 < a := by omega
      simp [hv, hlt, this]
    · have : ¬ v / 2 < a := by omega
      simp [hv, hlt, this]
  · simp [hv]

lemma coeff_qPowSum_3_mul_qPowSum_2 (m a u : ℕ) :
    (qPowSum 3 (2 * m) * qPowSum 2 a).coeff u =
      (((Finset.range (2 * m)).filter fun r =>
        3 * r ≤ u ∧ (u - 3 * r) % 2 = 0 ∧ u - 3 * r < 2 * a).card : ℤ) := by
  rw [show qPowSum 3 (2 * m) = ∑ r ∈ Finset.range (2 * m), (X : Polynomial ℤ) ^ (3 * r) from rfl]
  rw [Finset.sum_mul, finsetSum_coeff, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coeff_X_pow_mul']
  by_cases hle : 3 * r ≤ u
  · simp only [hle, ↓reduceIte, coeff_qPowSum_two, true_and]
    split_ifs <;> simp
  · simp [hle]

lemma coeff_one_sub_X_mul_succ (p : Polynomial ℤ) {s : ℕ} (hs : 1 ≤ s) :
    ((1 - (X : Polynomial ℤ)) * p).coeff s = p.coeff s - p.coeff (s - 1) := by
  rw [sub_mul, one_mul, coeff_sub]
  cases s with
  | zero => omega
  | succ s => simp [coeff_X_mul]

lemma prod_qPowSum_3_2_1_step_le {m a b s : ℕ}
    (hb : 3 * m ≤ b + 1) (hmod : a % 3 ≠ b % 3)
    (hs1 : 1 ≤ s) (hs2 : s ≤ 3 * m + a + b - 3) :
    (qPowSum 3 (2 * m) * qPowSum 2 a * qPowSum 1 (2 * b)).coeff (s - 1) ≤
      (qPowSum 3 (2 * m) * qPowSum 2 a * qPowSum 1 (2 * b)).coeff s := by
  let Q : Polynomial ℤ := qPowSum 3 (2 * m) * qPowSum 2 a
  let P : Polynomial ℤ := Q * qPowSum 1 (2 * b)
  have h1X : (1 - (X : Polynomial ℤ)) * P = Q - (X : Polynomial ℤ) ^ (2 * b) * Q := by
    have hq := qPowSum_mul_one_sub 1 (2 * b)
    simp only [pow_one, one_mul] at hq
    dsimp only [P]
    linear_combination Q * hq
  have hdiff : P.coeff s - P.coeff (s - 1) = Q.coeff s - ((X : Polynomial ℤ) ^ (2 * b) * Q).coeff s := by
    rw [← coeff_one_sub_X_mul_succ P hs1, h1X, coeff_sub]
  change P.coeff (s - 1) ≤ P.coeff s
  suffices h : ((X : Polynomial ℤ) ^ (2 * b) * Q).coeff s ≤ Q.coeff s by omega
  rw [coeff_X_pow_mul']
  by_cases hsb : 2 * b ≤ s
  · simp only [hsb, ↓reduceIte]
    dsimp only [Q]
    rw [coeff_qPowSum_3_mul_qPowSum_2, coeff_qPowSum_3_mul_qPowSum_2]
    norm_cast
    let f : ℕ → ℕ := fun r => if s % 2 = 0 then 2 * m - 2 - r else 2 * m - r
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr ⊢
      obtain ⟨hr_lt, hr_le, hr_even, hr_ub⟩ := hr
      by_cases hse : s % 2 = 0
      · have hr_even' : r % 2 = 0 := by omega
        have hfr : f r = 2 * m - 2 - r := ite_eq_left hse
        rw [hfr]
        have hnot_eq : 3 * r ≠ s - 2 * b ∨ s < 3 * m + a + b - 3 := by
          by_cases htop : s = 3 * m + a + b - 3
          · left
            intro heq
            omega
          · right; omega
        omega
      · have hr_odd : r % 2 = 1 := by omega
        have hfr : f r = 2 * m - r := ite_eq_right hse
        rw [hfr]
        omega
    · intro r₁ hr₁ r₂ hr₂ hfeq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
      dsimp only [f] at hfeq
      split_ifs at hfeq <;> omega
  · simp only [hsb, ↓reduceIte]
    dsimp only [Q]
    rw [coeff_qPowSum_3_mul_qPowSum_2]
    exact Nat.cast_nonneg _

lemma abrPoly_sub_three_eq_prod {n m a b : ℕ} (hn : 3 ≤ n)
    (hperm : (1 - (X : Polynomial ℤ) ^ (2 * (n - 2))) *
        (1 - (X : Polynomial ℤ) ^ (2 * (n - 1))) * (1 - (X : Polynomial ℤ) ^ (2 * n)) =
      (1 - (X : Polynomial ℤ) ^ (6 * m)) *
        (1 - (X : Polynomial ℤ) ^ (2 * a)) * (1 - (X : Polynomial ℤ) ^ (2 * b))) :
    abrPoly n (n - 3) = qPowSum 3 (2 * m) * qPowSum 2 a * qPowSum 1 (2 * b) := by
  have hmul := abrPoly_mul_prod_one_sub n (n - 3) (by omega)
  have hsub : n - (n - 3) = 3 := by omega
  have hsucc : (n - 3) + 1 = n - 2 := by omega
  rw [hsub, hsucc] at hmul
  have hIcc1 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hIcc2 : Finset.Icc (n - 2) n = {n - 2, n - 1, n} := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hIcc1, hIcc2] at hmul
  rw [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.prod_pair (by decide : (2 : ℕ) ≠ 3), pow_one] at hmul
  rw [Finset.prod_insert (by simp; omega : n - 2 ∉ ({n - 1, n} : Finset ℕ)),
    Finset.prod_pair (by omega : n - 1 ≠ n)] at hmul
  have hd_ne : (1 - (X : Polynomial ℤ)) *
      ((1 - (X : Polynomial ℤ) ^ 2) * (1 - (X : Polynomial ℤ) ^ 3)) ≠ 0 := by
    intro h
    have hc := congrArg (fun q : Polynomial ℤ => q.coeff 0) h
    simp [mul_coeff_zero] at hc
  apply mul_right_cancel₀ hd_ne
  rw [hmul, ← mul_assoc, hperm]
  have h1 := qPowSum_mul_one_sub 1 (2 * b)
  have h2 := qPowSum_mul_one_sub 2 a
  have h3 := qPowSum_mul_one_sub 3 (2 * m)
  simp only [pow_one, one_mul] at h1
  have h6 : 3 * (2 * m) = 6 * m := by ring
  rw [h6] at h3
  linear_combination
    -qPowSum 3 (2 * m) * qPowSum 2 a * (1 - (X : Polynomial ℤ) ^ 2) * (1 - (X : Polynomial ℤ) ^ 3) * h1 -
    qPowSum 3 (2 * m) * (1 - (X : Polynomial ℤ) ^ (2 * b)) * (1 - (X : Polynomial ℤ) ^ 3) * h2 -
    (1 - (X : Polynomial ℤ) ^ (2 * a)) * (1 - (X : Polynomial ℤ) ^ (2 * b)) * h3

/-- **Codimension 3 (`k = n - 3`)**: for every `n ≥ 3`,
`P_{n, n-3}(q)` factors as `[2m]_{q^3} * [a]_{q^2} * [2b]_q` where `{3m, a, b} = {n-2, n-1, n}`,
and is symmetric unimodal. -/
public theorem abrPoly_symmetricUnimodal_sub_three (n : ℕ) (hn : 3 ≤ n) :
    SymmetricUnimodalPoly (abrPoly n (n - 3)) := by
  refine symmetricUnimodal_of_palindromic_increasing (abrPoly_palindromic n (n - 3) (by omega)) ?_
  have hdeg : (abrPoly n (n - 3)).natDegree = 6 * n - 12 := by
    rw [abrPoly_natDegree n (n - 3) (by omega)]
    have hsub : n - (n - 3) = 3 := by omega
    have hsucc : (n - 3) + 1 = n - 2 := by omega
    have hnum : n * (n + 1) - (n - 3) * (n - 2) = 6 * n - 6 := by
      have hle : (n - 3) * (n - 2) ≤ n * (n + 1) := by
        exact Nat.mul_le_mul (by omega) (by omega)
      zify [hle, show 3 ≤ n by omega, show 2 ≤ n by omega, show 6 ≤ 6 * n by omega]
      ring
    rw [hsub, hsucc, hnum]
    omega
  have hstep : ∀ s, 1 ≤ s → s ≤ 3 * n - 6 →
      (abrPoly n (n - 3)).coeff (s - 1) ≤ (abrPoly n (n - 3)).coeff s := by
    intro s hs1 hs2
    let m : ℕ := n / 3
    have hmod3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod3 with hr0 | hr1 | hr2
    · have hfac : abrPoly n (n - 3) =
          qPowSum 3 (2 * m) * qPowSum 2 (3 * m - 2) * qPowSum 1 (2 * (3 * m - 1)) := by
        refine abrPoly_sub_three_eq_prod hn ?_
        have h1 : 2 * (n - 2) = 2 * (3 * m - 2) := by omega
        have h2 : 2 * (n - 1) = 2 * (3 * m - 1) := by omega
        have h3 : 2 * n = 6 * m := by omega
        rw [h1, h2, h3]; ring
      rw [hfac]
      exact prod_qPowSum_3_2_1_step_le (by omega) (by omega) hs1 (by omega)
    · have hfac : abrPoly n (n - 3) =
          qPowSum 3 (2 * m) * qPowSum 2 (3 * m - 1) * qPowSum 1 (2 * (3 * m + 1)) := by
        refine abrPoly_sub_three_eq_prod hn ?_
        have h1 : 2 * (n - 2) = 2 * (3 * m - 1) := by omega
        have h2 : 2 * (n - 1) = 6 * m := by omega
        have h3 : 2 * n = 2 * (3 * m + 1) := by omega
        rw [h1, h2, h3]; ring
      rw [hfac]
      exact prod_qPowSum_3_2_1_step_le (by omega) (by omega) hs1 (by omega)
    · have hfac : abrPoly n (n - 3) =
          qPowSum 3 (2 * m) * qPowSum 2 (3 * m + 1) * qPowSum 1 (2 * (3 * m + 2)) := by
        refine abrPoly_sub_three_eq_prod hn ?_
        have h1 : 2 * (n - 2) = 6 * m := by omega
        have h2 : 2 * (n - 1) = 2 * (3 * m + 1) := by omega
        have h3 : 2 * n = 2 * (3 * m + 2) := by omega
        rw [h1, h2, h3]
      rw [hfac]
      exact prod_qPowSum_3_2_1_step_le (by omega) (by omega) hs1 (by omega)
  intro i j hij hj
  rw [hdeg] at hj
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hij
    exact le_rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact le_rfl
    · exact le_trans (ih (by omega) (by omega)) (hstep (j + 1) (by omega) (by omega))

end SmallCodimension

section CompXSq

/-- Key `q^2`-factorization of `abrPoly n k`:
`P_{n,k}(q) = [n; k]_{q^2} * ∏_{j=1}^{n-k} (1 + q^j)`. -/
public theorem abrPoly_eq_gaussianBinomial_comp_X_sq_mul (n k : ℕ) (hk : k ≤ n) :
    abrPoly n k = (gaussianBinomial n k).comp ((X : Polynomial ℤ) ^ 2) *
      ∏ j ∈ Finset.Icc 1 (n - k), (1 + (X : Polynomial ℤ) ^ j) := by
  have hd_ne : (∏ j ∈ Finset.Icc 1 (n - k), (1 - (X : Polynomial ℤ) ^ j)) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 0) h
    rw [prod_one_sub_coeff_zero, coeff_zero] at hc
    exact one_ne_zero hc
  apply mul_right_cancel₀ hd_ne
  rw [abrPoly_mul_prod_one_sub n k hk, mul_assoc, ← Finset.prod_mul_distrib]
  have hsq : ∀ j ∈ Finset.Icc 1 (n - k),
      (1 + (X : Polynomial ℤ) ^ j) * (1 - (X : Polynomial ℤ) ^ j) =
        1 - ((X : Polynomial ℤ) ^ 2) ^ j := by
    intro j _
    rw [← pow_mul, mul_comm 2 j, pow_mul]
    ring
  rw [Finset.prod_congr rfl hsq]
  have hcomp_prod : ∀ s : Finset ℕ,
      (∏ j ∈ s, (1 - (X : Polynomial ℤ) ^ j)).comp ((X : Polynomial ℤ) ^ 2) =
        ∏ j ∈ s, (1 - ((X : Polynomial ℤ) ^ 2) ^ j) := by
    intro s
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Polynomial.sub_comp, Polynomial.one_comp]
  have hsub : n - (n - k) + 1 = k + 1 := by omega
  rw [← hcomp_prod, ← Polynomial.mul_comp, gaussianBinomial_symm n k hk,
    gaussianBinomial_mul_prod_one_sub n (n - k) (Nat.sub_le n k), hsub, hcomp_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_mul]

lemma palindromicPoly_comp_X_sq {p : Polynomial ℤ} (hp : PalindromicPoly p) :
    PalindromicPoly (p.comp ((X : Polynomial ℤ) ^ 2)) := by
  intro i hi
  have hdeg : (p.comp ((X : Polynomial ℤ) ^ 2)).natDegree = 2 * p.natDegree := by
    rw [natDegree_comp, natDegree_X_pow, mul_comm]
  rw [hdeg] at hi ⊢
  rw [coeff_comp_X_sq, coeff_comp_X_sq]
  by_cases h2 : i % 2 = 0
  · have h2' : (2 * p.natDegree - i) % 2 = 0 := by omega
    have hdiv : (2 * p.natDegree - i) / 2 = p.natDegree - i / 2 := by omega
    simp only [h2, h2', ↓reduceIte, hdiv]
    exact hp (i / 2) (by omega)
  · have h2' : (2 * p.natDegree - i) % 2 ≠ 0 := by omega
    simp only [h2, h2', ↓reduceIte]

lemma symBlock_odd_eq (p s : ℕ) (hs : s ≤ p) :
    symBlock (2 * p + 1) s =
      (X : Polynomial ℤ) ^ s * ((1 + (X : Polynomial ℤ)) *
        (qInteger (p + 1 - s)).comp ((X : Polynomial ℤ) ^ 2)) := by
  ext t
  rw [coeff_symBlock, coeff_X_pow_mul']
  by_cases hst : s ≤ t
  · simp only [hst, ↓reduceIte, coeff_one_add_X_mul_comp_X_sq, coeff_qInteger, true_and]
    by_cases ht : t ≤ 2 * p + 1 - s
    · have h2 : (t - s) / 2 < p + 1 - s := by omega
      simp only [ht, h2, ↓reduceIte]
    · have h2 : ¬ ((t - s) / 2 < p + 1 - s) := by omega
      simp only [ht, h2, ↓reduceIte]
  · simp only [hst, false_and, ↓reduceIte]

/-- If `A` and `B` are symmetric unimodal polynomials with nonnegative coefficients and
`B` has odd degree, then `A(X^2) * B(X)` is symmetric unimodal.

Proof: decompose `B` into centered flat blocks `symBlock (2p+1) s = X^s (1+X) [p+1-s]_{X^2}`
with nonnegative weights; then every summand `X^s (1+X) (A * [p+1-s])(X^2)` is symmetric
unimodal with the same center of symmetry `2 * A.natDegree + (2p + 1)`. -/
public theorem symmetricUnimodalPoly_comp_X_sq_mul_of_odd_natDegree
    {A B : Polynomial ℤ}
    (hA : SymmetricUnimodalPoly A) (hB : SymmetricUnimodalPoly B)
    (hA0 : ∀ i, 0 ≤ A.coeff i) (hB0 : ∀ i, 0 ≤ B.coeff i)
    (hodd : Odd B.natDegree) :
    SymmetricUnimodalPoly (A.comp ((X : Polynomial ℤ) ^ 2) * B) := by
  by_cases hAz : A = 0
  · subst hAz
    simp only [zero_comp, zero_mul]
    exact symmetricUnimodalPoly_zero
  obtain ⟨p, hp⟩ := hodd
  have hBne : B ≠ 0 := by
    intro h; subst h; simp at hp
  have hcomp_ne : A.comp ((X : Polynomial ℤ) ^ 2) ≠ 0 := by
    intro h
    have hc := congrArg (fun q : Polynomial ℤ => q.coeff (2 * A.natDegree)) h
    rw [coeff_comp_X_sq] at hc
    simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      coeff_zero] at hc
    exact hAz (leadingCoeff_eq_zero.mp hc)
  have hdeg : (A.comp ((X : Polynomial ℤ) ^ 2) * B).natDegree = 2 * A.natDegree + (2 * p + 1) := by
    rw [natDegree_mul hcomp_ne hBne, natDegree_comp, natDegree_X_pow, mul_comm, hp]
  have hpal : PalindromicPoly (A.comp ((X : Polynomial ℤ) ^ 2) * B) :=
    palindromicPoly_mul (palindromicPoly_comp_X_sq hA.1) hB.1
  refine symmetricUnimodal_of_palindromic_increasing hpal ?_
  have hstep : ∀ t, t + 1 ≤ A.natDegree + p →
      (A.comp ((X : Polynomial ℤ) ^ 2) * B).coeff t ≤
        (A.comp ((X : Polynomial ℤ) ^ 2) * B).coeff (t + 1) := by
    intro t ht
    rw [eq_sum_symBlock hB, Finset.mul_sum, finsetSum_coeff, finsetSum_coeff]
    have hdiv : B.natDegree / 2 = p := by omega
    rw [hdiv, hp]
    refine Finset.sum_le_sum fun s hs => ?_
    have hsp : s ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
    have hc_nonneg : 0 ≤ (if s = 0 then B.coeff 0 else B.coeff s - B.coeff (s - 1)) := by
      split_ifs with hs0
      · exact hB0 0
      · have hle := symmetricUnimodalPoly_rising hB (show s - 1 ≤ s by omega) (by omega)
        linarith
    rw [mul_left_comm, coeff_C_mul, coeff_C_mul]
    refine mul_le_mul_of_nonneg_left ?_ hc_nonneg
    rw [symBlock_odd_eq p s hsp]
    have hrearr : A.comp ((X : Polynomial ℤ) ^ 2) *
        ((X : Polynomial ℤ) ^ s * ((1 + (X : Polynomial ℤ)) *
          (qInteger (p + 1 - s)).comp ((X : Polynomial ℤ) ^ 2))) =
        (X : Polynomial ℤ) ^ s * ((1 + (X : Polynomial ℤ)) *
          (A * qInteger (p + 1 - s)).comp ((X : Polynomial ℤ) ^ 2)) := by
      rw [Polynomial.mul_comp]; ring
    rw [hrearr, coeff_X_pow_mul', coeff_X_pow_mul']
    set U : Polynomial ℤ := A * qInteger (p + 1 - s)
    have hU : SymmetricUnimodalPoly U :=
      symmetricUnimodalPoly_mul hA (qInteger_symmetricUnimodal (by omega))
        hA0 (qInteger_coeff_nonneg _)
    have hU0 : ∀ i, 0 ≤ U.coeff i := mul_coeff_nonneg hA0 (qInteger_coeff_nonneg _)
    have hq_deg : (qInteger (p + 1 - s)).natDegree = p - s := by
      unfold qInteger
      rw [natDegree_sum_range_X_pow (by omega)]
      omega
    have hU_deg : U.natDegree = A.natDegree + (p - s) := by
      rw [natDegree_mul hAz (qInteger_ne_zero (by omega)), hq_deg]
    by_cases hst : s ≤ t
    · have hst1 : s ≤ t + 1 := by omega
      simp only [hst, hst1, ↓reduceIte, coeff_one_add_X_mul_comp_X_sq]
      exact symmetricUnimodalPoly_rising hU (Nat.div_le_div_right (by omega)) (by omega)
    · by_cases hst1 : s ≤ t + 1
      · simp only [hst, hst1, ↓reduceIte, coeff_one_add_X_mul_comp_X_sq]
        exact hU0 _
      · simp only [hst, hst1, ↓reduceIte, le_rfl]
  intro i j hij hj
  rw [hdeg] at hj
  have hj' : j ≤ A.natDegree + p := by omega
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hij
    exact le_rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact le_rfl
    · exact le_trans (ih (by omega) (by omega) (by omega)) (hstep j hj')

/-- **Half-grid theorem (`n - k ≡ 1, 2 (mod 4)`)**: whenever `(n - k) % 4 = 1` or `(n - k) % 4 = 2`,
`∏_{j=1}^{n-k} (1 + X^j)` has odd degree `(n - k)(n - k + 1) / 2`, so `abrPoly n k` is
symmetric unimodal by `abrPoly_eq_gaussianBinomial_comp_X_sq_mul` and
`symmetricUnimodalPoly_comp_X_sq_mul_of_odd_natDegree`. -/
public theorem abrPoly_symmetricUnimodal_of_mod_four (n k : ℕ) (hk : k ≤ n)
    (hmod : (n - k) % 4 = 1 ∨ (n - k) % 4 = 2) :
    SymmetricUnimodalPoly (abrPoly n k) := by
  rw [abrPoly_eq_gaussianBinomial_comp_X_sq_mul n k hk]
  refine symmetricUnimodalPoly_comp_X_sq_mul_of_odd_natDegree
    (gaussianBinomial_symmetricUnimodal n k hk)
    (prod_one_add_symmetricUnimodal (n - k))
    (gaussianBinomial_coeff_nonneg n k)
    (prod_one_add_coeff_nonneg 1 (n - k)) ?_
  have hBdeg : (∏ j ∈ Finset.Icc 1 (n - k), (1 + (X : Polynomial ℤ) ^ j)).natDegree =
      (n - k) * (n - k + 1) / 2 := by
    have h0 := abrPoly_natDegree (n - k) 0 (Nat.zero_le _)
    have habr0 : abrPoly (n - k) 0 = ∏ j ∈ Finset.Icc 1 (n - k), (1 + (X : Polynomial ℤ) ^ j) := by
      simp [abrPoly]
    rw [habr0] at h0
    simpa using h0
  rw [hBdeg]
  set m := n - k
  have hm_odd : m * (m + 1) / 2 % 2 = 1 := by
    rcases hmod with h1 | h2
    · obtain ⟨q, hq⟩ : ∃ q, m = 4 * q + 1 := ⟨m / 4, by omega⟩
      have hcalc : m * (m + 1) / 2 = 2 * (4 * q * q + 3 * q) + 1 := by
        rw [hq]
        have hmul : (4 * q + 1) * (4 * q + 1 + 1) = 2 * (2 * (4 * q * q + 3 * q) + 1) := by ring
        rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      rw [hcalc]
      omega
    · obtain ⟨q, hq⟩ : ∃ q, m = 4 * q + 2 := ⟨m / 4, by omega⟩
      have hcalc : m * (m + 1) / 2 = 2 * (4 * q * q + 5 * q + 1) + 1 := by
        rw [hq]
        have hmul : (4 * q + 2) * (4 * q + 2 + 1) = 2 * (2 * (4 * q * q + 5 * q + 1) + 1) := by ring
        rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      rw [hcalc]
      omega
  exact Nat.odd_iff.mpr hm_odd

lemma symBlock_eq_X_pow_mul_qInteger (N r : ℕ) (hr : 2 * r ≤ N) :
    symBlock N r = (X : Polynomial ℤ) ^ r * qInteger (N + 1 - 2 * r) := by
  ext t
  rw [coeff_symBlock, coeff_X_pow_mul']
  by_cases hrt : r ≤ t
  · simp only [hrt, ↓reduceIte, coeff_qInteger, true_and]
    by_cases ht : t ≤ N - r
    · have h2 : t - r < N + 1 - 2 * r := by omega
      simp only [ht, h2, ↓reduceIte]
    · have h2 : ¬ (t - r < N + 1 - 2 * r) := by omega
      simp only [ht, h2, ↓reduceIte]
  · simp only [hrt, false_and, ↓reduceIte]

lemma coeff_C4 (u : ℕ) :
    (((1 + (X : Polynomial ℤ) ^ 2) * (1 + (X : Polynomial ℤ) ^ 3) *
      (1 + (X : Polynomial ℤ) ^ 4)) : Polynomial ℤ).coeff u =
    if u = 0 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9 then 1 else 0 := by
  have hexp : (1 + (X : Polynomial ℤ) ^ 2) * (1 + (X : Polynomial ℤ) ^ 3) *
      (1 + (X : Polynomial ℤ) ^ 4) =
      1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 9 := by ring
  rw [hexp]
  simp only [coeff_add, coeff_one, coeff_X_pow]
  rcases u with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | u <;> simp

lemma qInteger_comp_X_sq_mul_B4_step_le {L t : ℕ}
    (hLodd : L % 2 = 1) (ht1 : 1 ≤ t) (ht2 : t ≤ L + 4) :
    ((qInteger L).comp ((X : Polynomial ℤ) ^ 2) *
      ∏ j ∈ Finset.Icc 1 4, (1 + (X : Polynomial ℤ) ^ j)).coeff (t - 1) ≤
    ((qInteger L).comp ((X : Polynomial ℤ) ^ 2) *
      ∏ j ∈ Finset.Icc 1 4, (1 + (X : Polynomial ℤ) ^ j)).coeff t := by
  set B4 : Polynomial ℤ := ∏ j ∈ Finset.Icc 1 4, (1 + (X : Polynomial ℤ) ^ j)
  set C4 : Polynomial ℤ :=
    (1 + (X : Polynomial ℤ) ^ 2) * (1 + (X : Polynomial ℤ) ^ 3) * (1 + (X : Polynomial ℤ) ^ 4)
  have hB4 : B4 = (1 + (X : Polynomial ℤ)) * C4 := by
    have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    simp only [B4, C4, hIcc]
    rw [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.prod_pair (by decide : (3 : ℕ) ≠ 4), pow_one]
    ring
  set Q : Polynomial ℤ := (qInteger L).comp ((X : Polynomial ℤ) ^ 2) * B4
  have h1X : (1 - (X : Polynomial ℤ)) * Q = C4 - (X : Polynomial ℤ) ^ (2 * L) * C4 := by
    have hq := qPowSum_mul_one_sub 2 L
    rw [qPowSum_eq_comp] at hq
    dsimp only [Q]
    rw [hB4]
    linear_combination C4 * hq
  have hdiff : Q.coeff t - Q.coeff (t - 1) = C4.coeff t - ((X : Polynomial ℤ) ^ (2 * L) * C4).coeff t := by
    rw [← coeff_one_sub_X_mul_succ Q ht1, h1X, coeff_sub]
  change Q.coeff (t - 1) ≤ Q.coeff t
  suffices h : ((X : Polynomial ℤ) ^ (2 * L) * C4).coeff t ≤ C4.coeff t by omega
  rw [coeff_X_pow_mul']
  by_cases hLt : 2 * L ≤ t
  · simp only [hLt, ↓reduceIte, C4, coeff_C4]
    have ht_in : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
    have ht_cond : t = 0 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 9 := by omega
    simp only [ht_cond, ↓reduceIte]
    split_ifs <;> decide
  · simp only [hLt, ↓reduceIte, C4, coeff_C4]
    split_ifs <;> decide

/-- **Codimension 4 (`k = n - 4`)**: for every `n ≥ 4`, `P_{n, n-4}(q)` is symmetric unimodal.

Proof: by `abrPoly_eq_gaussianBinomial_comp_X_sq_mul`,
`P_{n, n-4}(q) = [n; n-4]_{q^2} * ∏_{j=1}^4 (1 + q^j)`.
The Gaussian binomial `[n; n-4]_x` has even degree `4(n-4)`, so every centered block in its
`symBlock` decomposition has odd length `L = 4(n-4) + 1 - 2r`, and each shifted summand
`X^{2r} * [L]_{X^2} * B_4(X)` is rising up to the common half-degree `4n - 11`. -/
public theorem abrPoly_symmetricUnimodal_sub_four (n : ℕ) (hn : 4 ≤ n) :
    SymmetricUnimodalPoly (abrPoly n (n - 4)) := by
  refine symmetricUnimodal_of_palindromic_increasing (abrPoly_palindromic n (n - 4) (by omega)) ?_
  have hsub : n - (n - 4) = 4 := by omega
  have hdeg : (abrPoly n (n - 4)).natDegree = 8 * n - 22 := by
    rw [abrPoly_natDegree n (n - 4) (by omega), hsub]
    have hsucc : (n - 4) + 1 = n - 3 := by omega
    have hnum : n * (n + 1) - (n - 4) * (n - 3) = 8 * n - 12 := by
      have hle : (n - 4) * (n - 3) ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
      zify [hle, show 4 ≤ n by omega, show 3 ≤ n by omega, show 12 ≤ 8 * n by omega]
      ring
    rw [hsucc, hnum]
    omega
  set A : Polynomial ℤ := gaussianBinomial n (n - 4)
  set B4 : Polynomial ℤ := ∏ j ∈ Finset.Icc 1 4, (1 + (X : Polynomial ℤ) ^ j)
  have hA : SymmetricUnimodalPoly A := gaussianBinomial_symmetricUnimodal n (n - 4) (by omega)
  have hA0 : ∀ i, 0 ≤ A.coeff i := gaussianBinomial_coeff_nonneg n (n - 4)
  have hAdeg : A.natDegree = 4 * (n - 4) := by
    rw [gaussianBinomial_natDegree n (n - 4) (by omega), hsub]
    ring
  have hfac : abrPoly n (n - 4) = A.comp ((X : Polynomial ℤ) ^ 2) * B4 := by
    simpa [A, B4, hsub] using abrPoly_eq_gaussianBinomial_comp_X_sq_mul n (n - 4) (by omega)
  have hstep : ∀ s, 1 ≤ s → s ≤ 4 * n - 11 →
      (abrPoly n (n - 4)).coeff (s - 1) ≤ (abrPoly n (n - 4)).coeff s := by
    intro s hs1 hs2
    rw [hfac, eq_sum_symBlock hA, Polynomial.sum_comp, Finset.sum_mul,
      finsetSum_coeff, finsetSum_coeff]
    have hdiv : A.natDegree / 2 = 2 * (n - 4) := by omega
    rw [hdiv, hAdeg]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr_le : r ≤ 2 * (n - 4) := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    have hc_nonneg : 0 ≤ (if r = 0 then A.coeff 0 else A.coeff r - A.coeff (r - 1)) := by
      split_ifs with hr0
      · exact hA0 0
      · have hle := symmetricUnimodalPoly_rising hA (show r - 1 ≤ r by omega) (by omega)
        linarith
    rw [Polynomial.mul_comp, Polynomial.C_comp, mul_assoc, coeff_C_mul, coeff_C_mul]
    refine mul_le_mul_of_nonneg_left ?_ hc_nonneg
    rw [symBlock_eq_X_pow_mul_qInteger (4 * (n - 4)) r (by omega),
      Polynomial.mul_comp, Polynomial.X_pow_comp, ← pow_mul, mul_assoc,
      coeff_X_pow_mul', coeff_X_pow_mul']
    set L : ℕ := 4 * (n - 4) + 1 - 2 * r
    have hLodd : L % 2 = 1 := by omega
    by_cases hrs : 2 * r < s
    · have h1 : 2 * r ≤ s - 1 := by omega
      have h2 : 2 * r ≤ s := by omega
      have hsub1 : s - 1 - 2 * r = (s - 2 * r) - 1 := by omega
      simp only [h1, h2, ↓reduceIte, hsub1]
      exact qInteger_comp_X_sq_mul_B4_step_le hLodd (by omega) (by omega)
    · by_cases heq : 2 * r = s
      · have h1 : ¬ (2 * r ≤ s - 1) := by omega
        have h2 : 2 * r ≤ s := by omega
        simp only [h1, h2, ↓reduceIte]
        refine mul_coeff_nonneg ?_ (prod_one_add_coeff_nonneg 1 4) _
        intro i
        rw [coeff_comp_X_sq]
        split_ifs
        · exact qInteger_coeff_nonneg _ _
        · exact le_rfl
      · have h1 : ¬ (2 * r ≤ s - 1) := by omega
        have h2 : ¬ (2 * r ≤ s) := by omega
        simp only [h1, h2, ↓reduceIte, le_rfl]
  intro i j hij hj
  rw [hdeg] at hj
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hij
    exact le_rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact le_rfl
    · exact le_trans (ih (by omega) (by omega)) (hstep (j + 1) (by omega) (by omega))

/-! ### General `C_m`-block framework for `m ≡ 0, 3 (mod 4)` -/

lemma prod_Icc_one_add_coeff_zero {a b : ℕ} (ha : 1 ≤ a) :
    (∏ j ∈ Finset.Icc a b, (1 + (X : Polynomial ℤ) ^ j)).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_prod]
  refine Finset.prod_eq_one fun j hj => ?_
  have hj1 : 1 ≤ j := le_trans ha (Finset.mem_Icc.mp hj).1
  simp [eval_add, eval_one, eval_pow, eval_X, zero_pow (by omega : j ≠ 0)]

lemma prod_Icc_one_add_split_one (m : ℕ) (hm : 1 ≤ m) :
    ∏ j ∈ Finset.Icc 1 m, (1 + (X : Polynomial ℤ) ^ j) =
      (1 + (X : Polynomial ℤ)) * ∏ j ∈ Finset.Icc 2 m, (1 + (X : Polynomial ℤ) ^ j) := by
  have hmem : (1 : ℕ) ∉ Finset.Icc 2 m := by simp
  rw [← Finset.insert_Icc_add_one_left_eq_Icc hm, show (1 : ℕ) + 1 = 2 by rfl,
    Finset.prod_insert hmem, pow_one]

lemma prod_Icc_two_natDegree (m p : ℕ) (hm : 2 ≤ m) (h2p : m * (m + 1) = 4 * p) :
    (∏ j ∈ Finset.Icc 2 m, (1 + (X : Polynomial ℤ) ^ j)).natDegree = 2 * p - 1 := by
  have hBdeg : (∏ j ∈ Finset.Icc 1 m, (1 + (X : Polynomial ℤ) ^ j)).natDegree = 2 * p := by
    have h0 := abrPoly_natDegree m 0 (Nat.zero_le m)
    have habr0 : abrPoly m 0 = ∏ j ∈ Finset.Icc 1 m, (1 + (X : Polynomial ℤ) ^ j) := by
      simp [abrPoly]
    rw [habr0] at h0
    have hdiv : m * (m + 1) / 2 = 2 * p := by omega
    simpa [hdiv] using h0
  have h1X_ne : (1 + (X : Polynomial ℤ)) ≠ 0 := by
    intro h; have := congrArg (fun q : Polynomial ℤ => q.coeff 0) h; simp at this
  have hC_ne : (∏ j ∈ Finset.Icc 2 m, (1 + (X : Polynomial ℤ) ^ j)) ≠ 0 := by
    intro h
    have hc := prod_Icc_one_add_coeff_zero (a := 2) (b := m) (by omega)
    rw [h, coeff_zero] at hc
    exact one_ne_zero hc.symm
  have h1X_deg : (1 + (X : Polynomial ℤ)).natDegree = 1 := by
    rw [add_comm]; exact natDegree_X_add_C 1
  rw [prod_Icc_one_add_split_one m (by omega), natDegree_mul h1X_ne hC_ne, h1X_deg] at hBdeg
  omega

lemma prod_Icc_two_coeff_two_ge_one (m : ℕ) (hm : 2 ≤ m) :
    1 ≤ (∏ j ∈ Finset.Icc 2 m, (1 + (X : Polynomial ℤ) ^ j)).coeff 2 := by
  have hmem : (2 : ℕ) ∉ Finset.Icc 3 m := by simp
  rw [← Finset.insert_Icc_add_one_left_eq_Icc hm, show (2 : ℕ) + 1 = 3 by rfl,
    Finset.prod_insert hmem, add_mul, one_mul, coeff_add, coeff_X_pow_mul']
  simp only [le_refl, ↓reduceIte, Nat.sub_self]
  rw [prod_Icc_one_add_coeff_zero (by omega)]
  have hnonneg := prod_one_add_coeff_nonneg 3 m 2
  linarith

/-- General block-step criterion for `m ≡ 0, 3 (mod 4)` (`m(m+1) = 4p`):
if every block `[L]_{X^2} * B_m(X)` of the parity `((n - m) * m + 1) % 2` satisfies
`C_m.coeff (t - 2L) ≤ C_m.coeff t` on `2L ≤ t ≤ L + p - 1`, then `abrPoly n (n - m)`
is symmetric unimodal. -/
public theorem abrPoly_symmetricUnimodal_of_block_C_step
    (n m p : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) (h2p : m * (m + 1) = 4 * p)
    (hstepC : ∀ L t : ℕ, 1 ≤ L → L % 2 = ((n - m) * m + 1) % 2 →
      2 * L ≤ t → t ≤ L + p - 1 →
      (∏ j ∈ Finset.Icc 2 m, (1 + (X : Polynomial ℤ) ^ j)).coeff (t - 2 * L) ≤
        (∏ j ∈ Finset.Icc 2 m, (1 + (X : Polynomial ℤ) ^ j)).coeff t) :
    SymmetricUnimodalPoly (abrPoly n (n - m)) := by
  refine symmetricUnimodal_of_palindromic_increasing (abrPoly_palindromic n (n - m) (by omega)) ?_
  have hsub : n - (n - m) = m := by omega
  set k : ℕ := n - m
  have hp_pos : 1 ≤ p := by
    have : 2 * 3 ≤ m * (m + 1) := Nat.mul_le_mul hm (by omega)
    omega
  have hdeg : (abrPoly n k).natDegree = 2 * (k * m) + 2 * p := by
    rw [abrPoly_natDegree n k (by omega), hsub]
    have hn_eq : n = k + m := by omega
    have hnum : n * (n + 1) - k * (k + 1) = 2 * (k * m) + 4 * p := by
      have hle : k * (k + 1) ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
      zify [hle]
      have h2pz : (m : ℤ) * ((m : ℤ) + 1) = 4 * (p : ℤ) := by exact_mod_cast h2p
      have hnz : (n : ℤ) = (k : ℤ) + (m : ℤ) := by exact_mod_cast hn_eq
      rw [hnz]
      linarith [show ((k : ℤ) + m) * (k + m + 1) - k * (k + 1) =
        2 * (k * m) + m * (m + 1) by ring]
    rw [hnum]
    omega
  set A : Polynomial ℤ := gaussianBinomial n k
  set B : Polynomial ℤ := ∏ j ∈ Finset.Icc 1 m, (1 + (X : Polynomial ℤ) ^ j)
  set C_m : Polynomial ℤ := ∏ j ∈ Finset.Icc 2 m, (1 + (X : Polynomial ℤ) ^ j)
  have hA : SymmetricUnimodalPoly A := gaussianBinomial_symmetricUnimodal n k (by omega)
  have hA0 : ∀ i, 0 ≤ A.coeff i := gaussianBinomial_coeff_nonneg n k
  have hAdeg : A.natDegree = k * m := by
    rw [gaussianBinomial_natDegree n k (by omega), hsub]
  have hfac : abrPoly n k = A.comp ((X : Polynomial ℤ) ^ 2) * B := by
    simpa [A, B, hsub] using abrPoly_eq_gaussianBinomial_comp_X_sq_mul n k (by omega)
  have hBsplit : B = (1 + (X : Polynomial ℤ)) * C_m := prod_Icc_one_add_split_one m (by omega)
  have hblock : ∀ L t : ℕ, 1 ≤ L → L % 2 = (k * m + 1) % 2 → 1 ≤ t → t ≤ L + p - 1 →
      ((qInteger L).comp ((X : Polynomial ℤ) ^ 2) * B).coeff (t - 1) ≤
        ((qInteger L).comp ((X : Polynomial ℤ) ^ 2) * B).coeff t := by
    intro L t hL1 hLpar ht1 ht2
    set Q : Polynomial ℤ := (qInteger L).comp ((X : Polynomial ℤ) ^ 2) * B
    have h1X : (1 - (X : Polynomial ℤ)) * Q = C_m - (X : Polynomial ℤ) ^ (2 * L) * C_m := by
      have hq := qPowSum_mul_one_sub 2 L
      rw [qPowSum_eq_comp] at hq
      dsimp only [Q]
      rw [hBsplit]
      linear_combination C_m * hq
    have hdiff : Q.coeff t - Q.coeff (t - 1) = C_m.coeff t - ((X : Polynomial ℤ) ^ (2 * L) * C_m).coeff t := by
      rw [← coeff_one_sub_X_mul_succ Q ht1, h1X, coeff_sub]
    change Q.coeff (t - 1) ≤ Q.coeff t
    suffices h : ((X : Polynomial ℤ) ^ (2 * L) * C_m).coeff t ≤ C_m.coeff t by omega
    rw [coeff_X_pow_mul']
    by_cases hLt : 2 * L ≤ t
    · simp only [hLt, ↓reduceIte]
      exact hstepC L t hL1 hLpar hLt ht2
    · simp only [hLt, ↓reduceIte]
      exact prod_one_add_coeff_nonneg 2 m t
  have hstep : ∀ s, 1 ≤ s → s ≤ k * m + p →
      (abrPoly n k).coeff (s - 1) ≤ (abrPoly n k).coeff s := by
    intro s hs1 hs2
    rw [hfac, eq_sum_symBlock hA, Polynomial.sum_comp, Finset.sum_mul,
      finsetSum_coeff, finsetSum_coeff, hAdeg]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr_le : r ≤ k * m / 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    have hc_nonneg : 0 ≤ (if r = 0 then A.coeff 0 else A.coeff r - A.coeff (r - 1)) := by
      split_ifs with hr0
      · exact hA0 0
      · have hle := symmetricUnimodalPoly_rising hA (show r - 1 ≤ r by omega) (by omega)
        linarith
    rw [Polynomial.mul_comp, Polynomial.C_comp, mul_assoc, coeff_C_mul, coeff_C_mul]
    refine mul_le_mul_of_nonneg_left ?_ hc_nonneg
    rw [symBlock_eq_X_pow_mul_qInteger (k * m) r (by omega),
      Polynomial.mul_comp, Polynomial.X_pow_comp, ← pow_mul, mul_assoc,
      coeff_X_pow_mul', coeff_X_pow_mul']
    set L : ℕ := k * m + 1 - 2 * r
    by_cases hrs : 2 * r < s
    · have h1 : 2 * r ≤ s - 1 := by omega
      have h2 : 2 * r ≤ s := by omega
      have hsub1 : s - 1 - 2 * r = (s - 2 * r) - 1 := by omega
      simp only [h1, h2, ↓reduceIte, hsub1]
      exact hblock L (s - 2 * r) (by omega) (by omega) (by omega) (by omega)
    · by_cases heq : 2 * r = s
      · have h1 : ¬ (2 * r ≤ s - 1) := by omega
        have h2 : 2 * r ≤ s := by omega
        simp only [h1, h2, ↓reduceIte]
        refine mul_coeff_nonneg ?_ (prod_one_add_coeff_nonneg 1 m) _
        intro i
        rw [coeff_comp_X_sq]
        split_ifs
        · exact qInteger_coeff_nonneg _ _
        · exact le_rfl
      · have h1 : ¬ (2 * r ≤ s - 1) := by omega
        have h2 : ¬ (2 * r ≤ s) := by omega
        simp only [h1, h2, ↓reduceIte, le_rfl]
  intro i j hij hj
  rw [hdeg] at hj
  have hj' : j ≤ k * m + p := by omega
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hij
    exact le_rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact le_rfl
    · exact le_trans (ih (by omega) (by omega) (by omega)) (hstep (j + 1) (by omega) hj')

/-- **Inner-unimodality bridge**: if `C_m = ∏_{j=2}^m (1 + X^j)` (`m(m+1) = 4p`) is
nondecreasing on `[1, p - 1]`, then `C_m.coeff (t - 2L) ≤ C_m.coeff t` holds for every
`L ≥ 1` with `L ≠ p - 1` and every `2L ≤ t ≤ L + p - 1`. -/
public lemma C_step_of_inner_rising (m p : ℕ) (hm : 2 ≤ m) (h2p : m * (m + 1) = 4 * p)
    (hinner : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → j ≤ p - 1 →
      (∏ r ∈ Finset.Icc 2 m, (1 + (X : Polynomial ℤ) ^ r)).coeff i ≤
        (∏ r ∈ Finset.Icc 2 m, (1 + (X : Polynomial ℤ) ^ r)).coeff j)
    {L t : ℕ} (hL1 : 1 ≤ L) (hLne : L ≠ p - 1) (hLt : 2 * L ≤ t) (ht : t ≤ L + p - 1) :
    (∏ r ∈ Finset.Icc 2 m, (1 + (X : Polynomial ℤ) ^ r)).coeff (t - 2 * L) ≤
      (∏ r ∈ Finset.Icc 2 m, (1 + (X : Polynomial ℤ) ^ r)).coeff t := by
  set C_m : Polynomial ℤ := ∏ r ∈ Finset.Icc 2 m, (1 + (X : Polynomial ℤ) ^ r)
  have hC0 : C_m.coeff 0 = 1 := prod_Icc_one_add_coeff_zero (by omega)
  have hC2 : 1 ≤ C_m.coeff 2 := prod_Icc_two_coeff_two_ge_one m hm
  have hCdeg : C_m.natDegree = 2 * p - 1 := prod_Icc_two_natDegree m p hm h2p
  have hCpal : PalindromicPoly C_m := prod_Icc_one_add_palindromic 2 m
  have hp_ge2 : 2 ≤ p := by
    have : 2 * 3 ≤ m * (m + 1) := Nat.mul_le_mul hm (by omega)
    omega
  by_cases htp : t ≤ p - 1
  · by_cases hz : t - 2 * L = 0
    · rw [hz, hC0]
      exact le_trans hC2 (hinner (by omega) (by omega) htp)
    · exact hinner (by omega) (by omega) htp
  · have htle : t ≤ 2 * p - 1 := by omega
    have hpal_eq : C_m.coeff t = C_m.coeff (2 * p - 1 - t) := by
      have h := hCpal t (by omega)
      rw [hCdeg] at h
      exact h
    rw [hpal_eq]
    by_cases hz : t - 2 * L = 0
    · rw [hz, hC0]
      have hL_lt : L ≤ p - 2 := by omega
      have hs2 : 2 ≤ 2 * p - 1 - t := by omega
      exact le_trans hC2 (hinner (by omega) hs2 (by omega))
    · exact hinner (by omega) (by omega) (by omega)

/-- Conditional parity family via Almkvist inner unimodality of `C_m`:
whenever `C_m` is nondecreasing on `[1, p - 1]` and `((n - m) * m + 1) % 2 ≠ (p - 1) % 2`,
`abrPoly n (n - m)` is symmetric unimodal.
In particular, this covers ALL `n ≥ m` for `m ≡ 4 (mod 8)`, all odd `n ≥ m` for `m ≡ 3 (mod 8)`,
and all even `n ≥ m` for `m ≡ 7 (mod 8)`. -/
public theorem abrPoly_symmetricUnimodal_of_C_inner_rising
    (n m p : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) (h2p : m * (m + 1) = 4 * p)
    (hpar : ((n - m) * m + 1) % 2 ≠ (p - 1) % 2)
    (hinner : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → j ≤ p - 1 →
      (∏ r ∈ Finset.Icc 2 m, (1 + (X : Polynomial ℤ) ^ r)).coeff i ≤
        (∏ r ∈ Finset.Icc 2 m, (1 + (X : Polynomial ℤ) ^ r)).coeff j) :
    SymmetricUnimodalPoly (abrPoly n (n - m)) := by
  refine abrPoly_symmetricUnimodal_of_block_C_step n m p hm hmn h2p ?_
  intro L t hL1 hLpar hLt ht
  exact C_step_of_inner_rising m p hm h2p hinner hL1 (by omega) hLt ht

/-- Conditional `k = 1` column theorem: for any `n ≥ 6` with `(n - 1) * n = 4 * p`,
if `C_{n - 1}` is nondecreasing on `[1, p - 1]` (true for all `n ≥ 13`), then
`abrPoly n 1` is symmetric unimodal. -/
public theorem abrPoly_symmetricUnimodal_one_of_C_inner_rising
    (n p : ℕ) (hn : 6 ≤ n) (h2p : (n - 1) * n = 4 * p)
    (hinner : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → j ≤ p - 1 →
      (∏ r ∈ Finset.Icc 2 (n - 1), (1 + (X : Polynomial ℤ) ^ r)).coeff i ≤
        (∏ r ∈ Finset.Icc 2 (n - 1), (1 + (X : Polynomial ℤ) ^ r)).coeff j) :
    SymmetricUnimodalPoly (abrPoly n 1) := by
  have hm_eq : n - 1 + 1 = n := by omega
  have h2p' : (n - 1) * ((n - 1) + 1) = 4 * p := by simpa [hm_eq] using h2p
  have hp_gt : n + 1 < p := by
    have : 5 * n ≤ (n - 1) * n := Nat.mul_le_mul_right n (by omega)
    omega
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
    rw [hnum]
    omega
  set C_m : Polynomial ℤ := ∏ j ∈ Finset.Icc 2 (n - 1), (1 + (X : Polynomial ℤ) ^ j)
  have hBsplit : ∏ j ∈ Finset.Icc 1 (n - 1), (1 + (X : Polynomial ℤ) ^ j) =
      (1 + (X : Polynomial ℤ)) * C_m := prod_Icc_one_add_split_one (n - 1) (by omega)
  have hstep : ∀ t, 1 ≤ t → t ≤ n - 1 + p →
      (abrPoly n 1).coeff (t - 1) ≤ (abrPoly n 1).coeff t := by
    intro t ht1 ht2
    have h1X : (1 - (X : Polynomial ℤ)) * abrPoly n 1 =
        C_m - (X : Polynomial ℤ) ^ (2 * n) * C_m := by
      have hq := qPowSum_mul_one_sub 2 n
      rw [qPowSum_eq_comp] at hq
      rw [hfac, hBsplit]
      linear_combination C_m * hq
    have hdiff : (abrPoly n 1).coeff t - (abrPoly n 1).coeff (t - 1) =
        C_m.coeff t - ((X : Polynomial ℤ) ^ (2 * n) * C_m).coeff t := by
      rw [← coeff_one_sub_X_mul_succ (abrPoly n 1) ht1, h1X, coeff_sub]
    suffices h : ((X : Polynomial ℤ) ^ (2 * n) * C_m).coeff t ≤ C_m.coeff t by omega
    rw [coeff_X_pow_mul']
    by_cases hLt : 2 * n ≤ t
    · simp only [hLt, ↓reduceIte]
      exact C_step_of_inner_rising (n - 1) p (by omega) h2p' hinner (by omega) (by omega) hLt (by omega)
    · simp only [hLt, ↓reduceIte]
      exact prod_one_add_coeff_nonneg 2 (n - 1) t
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

/-! ### Fast linear-time `C_m` verification and concrete infinite families (`m = 11, 12, 15`) -/

def addList : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: addList xs ys

lemma getD_addList : ∀ (a b : List ℤ) (i : ℕ),
    (addList a b).getD i 0 = a.getD i 0 + b.getD i 0
  | [], b, i => by simp [addList]
  | a, [], i => by cases a <;> simp [addList]
  | x :: xs, y :: ys, 0 => by simp [addList]
  | x :: xs, y :: ys, i + 1 => by
    simpa [addList, List.getD_cons_succ] using getD_addList xs ys i

lemma ofCoeff_addList (a b : List ℤ) :
    ofCoeff (addList a b) = ofCoeff a + ofCoeff b := by
  ext n
  rw [coeff_ofCoeff, coeff_add, coeff_ofCoeff, coeff_ofCoeff, getD_addList]

lemma ofCoeff_replicate_append (d : ℕ) (a : List ℤ) :
    ofCoeff (List.replicate d 0 ++ a) = (X : Polynomial ℤ) ^ d * ofCoeff a := by
  ext n
  rw [coeff_ofCoeff, coeff_X_pow_mul', coeff_ofCoeff]
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    cases n with
    | zero => simp
    | succ n =>
      simpa [List.replicate_succ, List.getD_cons_succ] using ih n

def prodOneAddFast (lo hi : ℕ) : List ℤ :=
  aux lo (hi + 1 - lo)
where
  aux : ℕ → ℕ → List ℤ
  | _, 0 => [1]
  | lo, d + 1 =>
    let rest := aux (lo + 1) d
    addList rest (List.replicate lo 0 ++ rest)

lemma ofCoeff_prodOneAddFast (lo hi : ℕ) :
    ofCoeff (prodOneAddFast lo hi) =
      ∏ j ∈ Finset.Icc lo hi, (1 + (X : Polynomial ℤ) ^ j) := by
  suffices ∀ d lo hi, hi + 1 - lo = d →
      ofCoeff (prodOneAddFast lo hi) = ∏ j ∈ Finset.Icc lo hi, (1 + (X : Polynomial ℤ) ^ j) by
    exact this (hi + 1 - lo) lo hi rfl
  intro d
  induction d with
  | zero =>
    intro lo hi h
    have hlt : hi < lo := by omega
    have h0 : hi + 1 - lo = 0 := by omega
    rw [prodOneAddFast, h0, prodOneAddFast.aux,
      Finset.Icc_eq_empty_iff.mpr (Nat.not_le_of_gt hlt), Finset.prod_empty]
    simp [ofCoeff]
  | succ d ih =>
    intro lo hi h
    have hle : lo ≤ hi := by omega
    have hfuel : hi + 1 - lo = (hi - lo) + 1 := by omega
    have hrec : hi - lo = hi + 1 - (lo + 1) := by omega
    rw [prodOneAddFast, hfuel, prodOneAddFast.aux, hrec, ← prodOneAddFast,
      ofCoeff_addList, ofCoeff_replicate_append, ih (lo + 1) hi (by omega),
      ← Finset.insert_Icc_add_one_left_eq_Icc hle, Finset.prod_insert (by simp)]
    ring

def listInnerRising (a : List ℤ) (hi : ℕ) : Bool :=
  go (a.drop 1) (hi - 1)
where
  go : List ℤ → ℕ → Bool
  | _, 0 => true
  | x :: y :: rest, k + 1 => decide (x ≤ y) && go (y :: rest) k
  | _, _ + 1 => false

lemma listInnerRising_go_spec : ∀ (l : List ℤ) (k : ℕ),
    listInnerRising.go l k = true →
    ∀ u, u < k → l.getD u 0 ≤ l.getD (u + 1) 0
  | _, 0, _, _, hu => by omega
  | [], _ + 1, h, _, _ => by simp [listInnerRising.go] at h
  | [_], _ + 1, h, _, _ => by simp [listInnerRising.go] at h
  | x :: y :: rest, k + 1, h, 0, _ => by
    simp only [listInnerRising.go, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa using h.1
  | x :: y :: rest, k + 1, h, u + 1, hu => by
    simp only [listInnerRising.go, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa [List.getD_cons_succ] using listInnerRising_go_spec (y :: rest) k h.2 u (by omega)

lemma C_inner_rising_of_list (m p : ℕ)
    (hcheck : listInnerRising (prodOneAddFast 2 m) (p - 1) = true) :
    ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → j ≤ p - 1 →
      (∏ r ∈ Finset.Icc 2 m, (1 + (X : Polynomial ℤ) ^ r)).coeff i ≤
        (∏ r ∈ Finset.Icc 2 m, (1 + (X : Polynomial ℤ) ^ r)).coeff j := by
  have hstep : ∀ u, 1 ≤ u → u + 1 ≤ p - 1 →
      (prodOneAddFast 2 m).getD u 0 ≤ (prodOneAddFast 2 m).getD (u + 1) 0 := by
    intro u hu1 hu2
    have h := listInnerRising_go_spec ((prodOneAddFast 2 m).drop 1) (p - 1 - 1) hcheck (u - 1) (by omega)
    have hd : ∀ (a : List ℤ) (t : ℕ), (a.drop 1).getD t 0 = a.getD (t + 1) 0 := by
      intro a t
      cases a with
      | nil => simp
      | cons x xs => simp
    rw [hd, hd] at h
    have h1 : u - 1 + 1 = u := by omega
    rwa [h1] at h
  rw [← ofCoeff_prodOneAddFast 2 m]
  intro i j hi hij hj
  rw [coeff_ofCoeff, coeff_ofCoeff]
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact le_rfl
    · exact le_trans (ih (by omega) (by omega)) (hstep j (by omega) hj)

def listOddBlockStep (a : List ℤ) (p : ℕ) : Bool :=
  (List.range (p / 2)).all fun k =>
    let L := 2 * k + 1
    (List.range (p - L)).all fun off =>
      let t := 2 * L + off
      decide (a.getD off 0 ≤ a.getD t 0)

lemma C_odd_block_step_of_list (m p : ℕ)
    (hcheck : listOddBlockStep (prodOneAddFast 2 m) p = true) :
    ∀ L t : ℕ, 1 ≤ L → L % 2 = 1 → 2 * L ≤ t → t ≤ L + p - 1 →
      (∏ r ∈ Finset.Icc 2 m, (1 + (X : Polynomial ℤ) ^ r)).coeff (t - 2 * L) ≤
        (∏ r ∈ Finset.Icc 2 m, (1 + (X : Polynomial ℤ) ^ r)).coeff t := by
  rw [← ofCoeff_prodOneAddFast 2 m]
  intro L t hL1 hLodd hLt ht
  rw [coeff_ofCoeff, coeff_ofCoeff]
  simp only [listOddBlockStep, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hcheck
  have hLk : L = 2 * (L / 2) + 1 := by omega
  have h1 : L / 2 < p / 2 := by omega
  have h2 : t - 2 * L < p - (2 * (L / 2) + 1) := by omega
  have hres := hcheck (L / 2) h1 (t - 2 * L) h2
  have ht_eq : 2 * (2 * (L / 2) + 1) + (t - 2 * L) = t := by omega
  rwa [ht_eq] at hres

/-- **Codimension 11 (odd `n ≥ 11`)**: `P_{n, n - 11}(q)` is symmetric unimodal for all odd `n ≥ 11`. -/
public theorem abrPoly_symmetricUnimodal_sub_eleven_of_odd (n : ℕ) (hn : 11 ≤ n) (hodd : n % 2 = 1) :
    SymmetricUnimodalPoly (abrPoly n (n - 11)) := by
  refine abrPoly_symmetricUnimodal_of_block_C_step n 11 33 (by omega) hn (by decide) ?_
  intro L t hL1 hLpar hLt ht
  have hLodd : L % 2 = 1 := by omega
  exact C_odd_block_step_of_list 11 33 (by decide) L t hL1 hLodd hLt ht

/-- **Codimension 12 (`k = n - 12`)**: for every `n ≥ 12`, `P_{n, n - 12}(q)` is symmetric unimodal. -/
public theorem abrPoly_symmetricUnimodal_sub_twelve (n : ℕ) (hn : 12 ≤ n) :
    SymmetricUnimodalPoly (abrPoly n (n - 12)) := by
  refine abrPoly_symmetricUnimodal_of_C_inner_rising n 12 39 (by omega) hn (by decide) (by omega) ?_
  exact C_inner_rising_of_list 12 39 (by decide)

/-- **Codimension 15 (even `n ≥ 16`)**: `P_{n, n - 15}(q)` is symmetric unimodal for all even `n ≥ 16`. -/
public theorem abrPoly_symmetricUnimodal_sub_fifteen_of_even (n : ℕ) (hn : 16 ≤ n) (heven : n % 2 = 0) :
    SymmetricUnimodalPoly (abrPoly n (n - 15)) := by
  refine abrPoly_symmetricUnimodal_of_C_inner_rising n 15 60 (by omega) (by omega) (by decide) (by omega) ?_
  exact C_inner_rising_of_list 15 60 (by decide)

end CompXSq

end FlagMajor
