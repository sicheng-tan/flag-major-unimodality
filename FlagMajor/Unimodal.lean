/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Unimodal and palindromic sequences / polynomials

Skeleton helpers for Adin–Brenti–Roichman flag-major unimodality conjectures.
-/

@[expose] public section

namespace FlagMajor
open Polynomial

/-- A sequence `a : ℕ → ℤ` (implicitly supported on `0..N`) is unimodal if it rises then falls. -/
def NatSeq.Unimodal (a : ℕ → ℤ) (N : ℕ) : Prop :=
  ∃ m ≤ N,
    (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ m → a i ≤ a j) ∧
    (∀ ⦃i j : ℕ⦄, m ≤ i → i ≤ j → j ≤ N → a j ≤ a i)

/-- Coefficient sequence of `p` is palindromic up to `N` (usually `N = p.natDegree`). -/
def NatSeq.Palindromic (a : ℕ → ℤ) (N : ℕ) : Prop :=
  ∀ i ≤ N, a i = a (N - i)

/-- Symmetric (palindromic) and unimodal on `{0,...,N}`. -/
def NatSeq.SymmetricUnimodal (a : ℕ → ℤ) (N : ℕ) : Prop :=
  NatSeq.Palindromic a N ∧ NatSeq.Unimodal a N

/-- Unimodality for an integer polynomial, reading coefficients up to `natDegree`. -/
def UnimodalPoly (p : Polynomial ℤ) : Prop :=
  NatSeq.Unimodal p.coeff p.natDegree

/-- Palindromicity of coefficients up to `natDegree`. -/
def PalindromicPoly (p : Polynomial ℤ) : Prop :=
  NatSeq.Palindromic p.coeff p.natDegree

/-- The target property in ABR Conjectures 5.1–5.3. -/
def SymmetricUnimodalPoly (p : Polynomial ℤ) : Prop :=
  PalindromicPoly p ∧ UnimodalPoly p

/-- Compatibility alias used by later files. -/
abbrev Polynomial.SymmetricUnimodal (p : Polynomial ℤ) : Prop :=
  SymmetricUnimodalPoly p

public lemma palindromicPoly_iff_reverse (p : Polynomial ℤ) : PalindromicPoly p ↔ p.reverse = p := by
  constructor
  · intro hp
    ext i
    rw [coeff_reverse]
    by_cases hi : i ≤ p.natDegree
    · rw [revAt_le hi]
      exact (hp i hi).symm
    · rw [revAt_eq_self_of_lt (Nat.lt_of_not_le hi)]
  · intro hp i hi
    have hrev : p.coeff i = p.reverse.coeff i := by simp [hp]
    rw [hrev, coeff_reverse, revAt_le hi]

public lemma palindromicPoly_mul {p q : Polynomial ℤ} (hp : PalindromicPoly p) (hq : PalindromicPoly q) :
    PalindromicPoly (p * q) := by
  rw [palindromicPoly_iff_reverse] at hp hq ⊢
  rw [reverse_mul_of_domain, hp, hq]

public lemma palindromicPoly_one : PalindromicPoly (1 : Polynomial ℤ) := by
  rw [palindromicPoly_iff_reverse]
  ext i
  by_cases hi : i = 0
  · simp [hi, coeff_reverse, natDegree_one, coeff_one]
  · simp [coeff_reverse, natDegree_one, revAt_eq_self_of_lt (Nat.pos_of_ne_zero hi), coeff_one, hi]

public lemma palindromicPoly_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (hf : ∀ i ∈ s, PalindromicPoly (f i)) : PalindromicPoly (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using palindromicPoly_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact palindromicPoly_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

public lemma palindromicPoly_one_add_X_pow (n : ℕ) :
    PalindromicPoly (1 + (X : Polynomial ℤ) ^ n) := by
  cases n with
  | zero =>
    rw [PalindromicPoly, NatSeq.Palindromic]
    intro i hi
    have hdeg : (1 + (X : Polynomial ℤ) ^ 0).natDegree = 0 := by
      simp [pow_zero]
    rw [hdeg] at hi
    have hi0 : i = 0 := by omega
    simp [hi0]
  | succ n =>
    rw [palindromicPoly_iff_reverse]
    ext i
    rw [coeff_reverse]
    have hdeg : (1 + (X : Polynomial ℤ) ^ (n + 1)).natDegree = n + 1 := by
      rw [natDegree_add_eq_right_of_natDegree_lt]
      · simp
      · simp
    rw [hdeg]
    by_cases hi : i ≤ n + 1
    · rw [revAt_le hi]
      have hcoeff : ∀ j, (1 + (X : Polynomial ℤ) ^ (n + 1)).coeff j =
          if j = 0 ∨ j = n + 1 then 1 else 0 := by
        intro j
        rw [coeff_add, coeff_one, coeff_X_pow]
        by_cases hj0 : j = 0
        · simp [hj0]
        · by_cases hjn : j = n + 1
          · simp [hjn]
          · simp [hjn]
      rw [hcoeff, hcoeff]
      by_cases hi0 : i = 0
      · simp [hi0]
      · by_cases hin : i = n + 1
        · simp [hin]
        · have hsub0 : n + 1 - i ≠ 0 := by omega
          have hsubn : n + 1 - i ≠ n + 1 := by omega
          simp [hi0, hin, hsub0, hsubn]
    · rw [revAt_eq_self_of_lt (Nat.lt_of_not_le hi)]

/-- Coefficient of the partial geometric series `∑_{j < n} X^j`. -/
lemma coeff_sum_range_X_pow (n i : ℕ) :
    (∑ j ∈ Finset.range n, (X : Polynomial ℤ) ^ j).coeff i = if i < n then 1 else 0 := by
  rw [finsetSum_coeff]
  by_cases hi : i < n
  · rw [Finset.sum_eq_single i]
    · simp [hi, coeff_X_pow]
    · intro j hj hji
      simp [coeff_X_pow, hji.symm]
    · intro hin
      exact (hin (Finset.mem_range.mpr hi)).elim
  · simp only [hi, ite_false]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : i ≠ j := by
      intro h
      exact hi (h ▸ Finset.mem_range.mp hj)
    simp [coeff_X_pow, hne]

lemma natDegree_sum_range_X_pow {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ Finset.range n, (X : Polynomial ℤ) ^ j).natDegree = n - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_sum_range_X_pow]
    have : ¬ N < n := by omega
    simp [this]
  · rw [coeff_sum_range_X_pow]
    simp [hn]

public lemma sum_range_X_pow_mul_one_add (n : ℕ) :
    (∑ i ∈ Finset.range n, (X : Polynomial ℤ) ^ i) * (1 + X ^ n) =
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

public lemma symmetricUnimodal_X_pow_sum (n : ℕ) :
    SymmetricUnimodalPoly (∑ i ∈ Finset.range (n + 1), (X : Polynomial ℤ) ^ i) := by
  have hn : 0 < n + 1 := Nat.succ_pos n
  have hdeg := natDegree_sum_range_X_pow hn
  constructor
  · intro i hi
    rw [hdeg] at hi ⊢
    rw [coeff_sum_range_X_pow, coeff_sum_range_X_pow]
    have hi1 : i < n + 1 := by omega
    have hi2 : n - i < n + 1 := by omega
    simp [hi1, hi2]
  · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
    · intro i j hij hjm
      have hij0 : i = 0 ∧ j = 0 := by omega
      simp [hij0]
    · intro i j hi hij hj
      rw [hdeg] at hj
      rw [coeff_sum_range_X_pow, coeff_sum_range_X_pow]
      have hi1 : i < n + 1 := by omega
      have hj1 : j < n + 1 := by omega
      simp [hi1, hj1]

/-- A palindromic polynomial is symmetric unimodal once its coefficients rise
through the first half of the degree.

This is the first-difference criterion used for partition polynomials
(Mao–Shi–Zhu, Proposition 2.1): if `N = natDegree` and `m = N / 2`, it is
enough to know `coeff i ≤ coeff j` for `i ≤ j ≤ m`. The odd-degree middle
pair is equal by palindromicity, so the mode can sit at `m`. -/
public lemma symmetricUnimodal_of_palindromic_increasing
    {p : Polynomial ℤ} (hpal : PalindromicPoly p)
    (hinc : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ p.natDegree / 2 → p.coeff i ≤ p.coeff j) :
    SymmetricUnimodalPoly p := by
  refine ⟨hpal, ⟨p.natDegree / 2, Nat.div_le_self _ _, hinc, ?_⟩⟩
  intro i j hi hij hj
  have hiN : i ≤ p.natDegree := le_trans hij hj
  have hswap : p.natDegree - j ≤ p.natDegree - i := Nat.sub_le_sub_left hij _
  rw [hpal j hj, hpal i hiN]
  by_cases hle : p.natDegree - i ≤ p.natDegree / 2
  · exact hinc hswap hle
  · have hlt : p.natDegree / 2 < p.natDegree - i := Nat.lt_of_not_le hle
    have hi_eq : i = p.natDegree / 2 := by omega
    by_cases hjm : p.natDegree - j ≤ p.natDegree / 2
    · rw [hi_eq]
      have hdeg : p.natDegree - p.natDegree / 2 = p.natDegree / 2 + 1 := by omega
      rw [hdeg]
      have hpal' : p.coeff (p.natDegree / 2 + 1) = p.coeff (p.natDegree / 2) := by
        have hle' : p.natDegree / 2 + 1 ≤ p.natDegree := by omega
        have hsub : p.natDegree - (p.natDegree / 2 + 1) = p.natDegree / 2 := by omega
        simpa [hsub] using hpal (p.natDegree / 2 + 1) hle'
      rw [hpal']
      exact hinc hjm (le_refl _)
    · have hj_eq : j = i := by omega
      simp [hj_eq]

/-- A polynomial is symmetric unimodal up to a monomial shift `X^s`, i.e.
`p = X^s * q` for some `SymmetricUnimodalPoly q`.

In ABR (2006) Section 5, a polynomial `∑_{i=a}^b c_i q^i` (`c_a, c_b ≠ 0`) is
called symmetric unimodal when its nonzero support `[a, b]` is palindromic and
unimodal; this is equivalent to `ShiftedSymmetricUnimodalPoly`. When
`p.coeff 0 ≠ 0`, this coincides with `SymmetricUnimodalPoly p`. -/
public def ShiftedSymmetricUnimodalPoly (p : Polynomial ℤ) : Prop :=
  ∃ s : ℕ, ∃ q : Polynomial ℤ, p = X ^ s * q ∧ SymmetricUnimodalPoly q

public lemma symmetricUnimodalPoly_zero : SymmetricUnimodalPoly (0 : Polynomial ℤ) :=
  ⟨fun _ _ => by simp, ⟨0, by simp, fun _ _ _ _ => by simp, fun _ _ _ _ _ => by simp⟩⟩

public lemma shiftedSymmetricUnimodalPoly_zero :
    ShiftedSymmetricUnimodalPoly (0 : Polynomial ℤ) :=
  ⟨0, 0, by simp, symmetricUnimodalPoly_zero⟩

public lemma shiftedSymmetricUnimodalPoly_X_pow_mul (s : ℕ) {q : Polynomial ℤ}
    (hq : SymmetricUnimodalPoly q) :
    ShiftedSymmetricUnimodalPoly (X ^ s * q) :=
  ⟨s, q, rfl, hq⟩

public lemma shiftedSymmetricUnimodalPoly_iff_of_coeff_zero_ne_zero {p : Polynomial ℤ}
    (h0 : p.coeff 0 ≠ 0) :
    ShiftedSymmetricUnimodalPoly p ↔ SymmetricUnimodalPoly p := by
  constructor
  · rintro ⟨s, q, rfl, hq⟩
    cases s with
    | zero => simpa using hq
    | succ s =>
      simp at h0
  · intro hp
    exact ⟨0, p, by simp, hp⟩

end FlagMajor
