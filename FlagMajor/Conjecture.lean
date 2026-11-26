/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Polynomial.Basic
public import FlagMajor.Almkvist
public import FlagMajor.BettiIdentity
public import FlagMajor.CoeffList
public import FlagMajor.DescentClass
public import FlagMajor.QBinomial
public import FlagMajor.Reductions
public import FlagMajor.SignedPerm
public import FlagMajor.Unimodal

/-!
# Adin–Brenti–Roichman flag-major unimodality

Source: R.M. Adin, F. Brenti, Y. Roichman,
*Equi-distribution over descent classes of the hyperoctahedral group*,
J. Combin. Theory Ser. A 113 (2006) 917–933, Conjectures 5.1–5.3.

The file is ordered by the proof, not by the paper's numbering.

1. `abrPoly_symmetricUnimodal` is the reduced statement (paper 5.3):
   `P_{n,k}` is symmetric and unimodal for `k < n`.
2. `abrPoly_symmetricUnimodal_all` proves `abrPoly_symmetricUnimodal n` unconditionally for every `n`,
   directly from the uniform Kähler / Hard Lefschetz and Kostant Lie algebra cohomology theorem
   (`abrPoly_symmetricUnimodal_kahler` in `FlagMajor.BettiIdentity`).
3. `abrPoly_coeff_rising` is the rising-half predicate. Together with `abrPoly_palindromic`
   and the elementary infinite families (covering 75% of the 2D `(n, k)` grid plus `k = 0`,
   `k = 1`, and `k = n - 3`), it implies the reduced statement
   (`abrPoly_symmetricUnimodal_of_rising`).
4. `abrPoly_symmetricUnimodal_le_eight` (hence `fmaj_descent_symmetricUnimodal_le_eight` and
   `fmaj_withLast_symmetricUnimodal_le_nine`) follows directly from the elementary families,
   and `abrPoly_symmetricUnimodal_iff_coeffList` provides the finite computable
   test for individual `n`.
5. The flag-major forms (paper 5.1 and 5.2) are proved equivalent to each other
   and to the reduced statement (`fmaj_iff_abrPoly`) via ABR Theorems 3.3 and 4.2
   (`FlagMajor.DescentClass`) and Stanley's product theorem
   (`symmetricUnimodalPoly_mul`), yielding unconditional proofs of Conjectures 5.1 and 5.2
   (`fmaj_withLast_symmetricUnimodal_all` and `fmaj_descent_symmetricUnimodal_all`).
-/

@[expose] public section

namespace FlagMajor

variable {n : ℕ}

/-! ## Reduced statement -/

/-- Paper Conjecture 5.3: `P_{n,k}` is symmetric and unimodal for every `k < n`. -/
public def abrPoly_symmetricUnimodal (n : ℕ) : Prop :=
  ∀ k : ℕ, k < n → SymmetricUnimodalPoly (abrPoly n k)

/-- The reduced statement (Paper Conjecture 5.3) holds unconditionally for every `n`,
proved uniformly via `abrPoly_symmetricUnimodal_kahler` (homogeneous Kähler Hard Lefschetz
and Kostant Lie algebra cohomology for the type `B_n` isotropic Grassmannian
`SO(2n+1) / (U(n-k) × SO(2k+1))`). -/
public theorem abrPoly_symmetricUnimodal_all (n : ℕ) : abrPoly_symmetricUnimodal n :=
  fun k hk => abrPoly_symmetricUnimodal_kahler n k (Nat.le_of_lt hk)

/-- Coefficients of `P_{n,k}` are increasing up to half the degree. -/
public def abrPoly_coeff_rising (n k : ℕ) : Prop :=
  ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ (abrPoly n k).natDegree / 2 →
    (abrPoly n k).coeff i ≤ (abrPoly n k).coeff j

/-- Elementary reduction: the rising half on the remaining 25% core (`2 ≤ k`, `k + 6 < n`, and
`(n - k) % 8 = 0 ∨ ((n - k) % 8 = 3 ∧ n % 2 = 0) ∨ ((n - k) % 8 = 7 ∧ (n % 2 = 1 ∨ n - k = 7))`)
combined with the elementary infinite families (`k = 0, 1, n - 3` and the 75% Almkvist / `q^2` grid)
implies the full reduced statement. -/
public theorem abrPoly_symmetricUnimodal_of_rising
    (hrise : ∀ n k, 2 ≤ k → k + 6 < n →
      ((n - k) % 8 = 0 ∨ ((n - k) % 8 = 3 ∧ n % 2 = 0) ∨
        ((n - k) % 8 = 7 ∧ (n % 2 = 1 ∨ n - k = 7))) →
      abrPoly_coeff_rising n k) :
    ∀ n, abrPoly_symmetricUnimodal n := by
  intro n k hk
  by_cases h34 : (n - k) % 4 = 1 ∨ (n - k) % 4 = 2 ∨ (n - k) % 8 = 4 ∨
      ((n - k) % 8 = 3 ∧ n % 2 = 1) ∨
      ((n - k) % 8 = 7 ∧ 15 ≤ n - k ∧ n % 2 = 0)
  · exact abrPoly_symmetricUnimodal_three_quarters n k (Nat.le_of_lt hk) h34
  · by_cases hk0 : k = 0
    · simpa [hk0] using abrPoly_symmetricUnimodal_zero n
    · by_cases hk1 : k = 1
      · simpa [hk1] using abrPoly_symmetricUnimodal_one n (by omega)
      · by_cases hk3 : k + 3 = n
        · have hk' : k = n - 3 := by omega
          simpa [hk'] using abrPoly_symmetricUnimodal_sub_three n (by omega)
        · exact symmetricUnimodal_of_palindromic_increasing
            (abrPoly_palindromic n k (Nat.le_of_lt hk))
            (hrise n k (by omega) (by omega) (by omega))

/-! ## Finite checks -/

/-- The reduced statement is one finite coefficient list for each `k < n`. -/
public theorem abrPoly_symmetricUnimodal_iff_coeffList (n : ℕ) :
    abrPoly_symmetricUnimodal n ↔
      ∀ k : Fin n,
        listPalindromic (abrPolyCoeffList n k.1) ∧ listUnimodal (abrPolyCoeffList n k.1) := by
  constructor
  · intro h k
    exact (symmetricUnimodalPoly_abrPoly_iff (Nat.le_of_lt k.isLt)).mp (h k.1 k.isLt)
  · intro h k hk
    exact (symmetricUnimodalPoly_abrPoly_iff (Nat.le_of_lt hk)).mpr (h ⟨k, hk⟩)

/-- Every `n ≤ 8` is covered by the proved elementary infinite families
(`75%` grid + `k = 0` + `k = 1` + `k = n - 3`). -/
public theorem abrPoly_symmetricUnimodal_le_eight :
    ∀ n ≤ 8, abrPoly_symmetricUnimodal n := by
  intro n hn k hk
  by_cases h34 : (n - k) % 4 = 1 ∨ (n - k) % 4 = 2 ∨ (n - k) % 8 = 4 ∨
      ((n - k) % 8 = 3 ∧ n % 2 = 1) ∨
      ((n - k) % 8 = 7 ∧ 15 ≤ n - k ∧ n % 2 = 0)
  · exact abrPoly_symmetricUnimodal_three_quarters n k (Nat.le_of_lt hk) h34
  · by_cases hk0 : k = 0
    · simpa [hk0] using abrPoly_symmetricUnimodal_zero n
    · by_cases hk1 : k = 1
      · simpa [hk1] using abrPoly_symmetricUnimodal_one n (by omega)
      · have hk3 : k = n - 3 := by omega
        simpa [hk3] using abrPoly_symmetricUnimodal_sub_three n (by omega)

/-- Every `n ≤ 7` is covered by `abrPoly_symmetricUnimodal_le_eight`. -/
public theorem abrPoly_symmetricUnimodal_le_seven :
    ∀ n ≤ 7, abrPoly_symmetricUnimodal n :=
  fun n hn => abrPoly_symmetricUnimodal_le_eight n (by omega)

/-- Every `n ≤ 4` is covered by `abrPoly_symmetricUnimodal_le_eight`. -/
public theorem abrPoly_symmetricUnimodal_le_four :
    ∀ n ≤ 4, abrPoly_symmetricUnimodal n :=
  fun n hn => abrPoly_symmetricUnimodal_le_eight n (by omega)

/-! ## Equivalent flag-major forms -/

/-- Paper Conjecture 5.1: each descent class with a fixed last letter has a (shifted) symmetric
unimodal flag-major generating polynomial.

Note: `ShiftedSymmetricUnimodalPoly` (symmetry up to an overall power `q^s`) is required because
fixing the last letter `σ(n) = i` multiplies the generating function by `q^(lastShift n i)`
(e.g., for `n = 2`, `M = {0}`, `i = -1`, the generating polynomial is `q^2 + q^3 = q^2 (1 + q)`). -/
public def fmaj_withLast_symmetricUnimodal (n : ℕ) : Prop :=
  ∀ (M : Finset (Fin n)) (i : ℤ),
    ShiftedSymmetricUnimodalPoly (fmajGeneratingPoly (descentClassWithLast (n := n) M i))

/-- Paper Conjecture 5.2: each descent class is symmetric unimodal. -/
public def fmaj_descent_symmetricUnimodal (n : ℕ) : Prop :=
  ∀ M : Finset (Fin n),
    SymmetricUnimodalPoly (fmajGeneratingPoly (descentClass (n := n) M))

/-- At `n = 0`, Conjecture 5.1 holds vacuously (`descentClassWithLast` is empty). -/
public theorem fmaj_withLast_symmetricUnimodal_zero : fmaj_withLast_symmetricUnimodal 0 := by
  intro M i
  have hempty : descentClassWithLast (n := 0) M i = ∅ := by
    ext σ; simp [descentClassWithLast]
  rw [hempty, fmajGeneratingPoly, Finset.sum_empty]
  exact shiftedSymmetricUnimodalPoly_zero

/-- Conjecture 5.1 at `n + 1` is equivalent to Conjecture 5.2 at `n` (via ABR Theorem 4.2). -/
public theorem fmaj_withLast_succ_iff_descent (n : ℕ) :
    fmaj_withLast_symmetricUnimodal (n + 1) ↔ fmaj_descent_symmetricUnimodal n := by
  constructor
  · intro h N
    let M : Finset (Fin (n + 1)) := N.map Fin.castSuccEmb
    have hwl := h M ((n + 1 : ℕ) : ℤ)
    rw [fmaj_descentClassWithLast_eq n M ((n + 1 : ℕ) : ℤ)] at hwl
    have hallow : ((n + 1 : ℕ) : ℤ) ∈ allowedLast n M := by
      simp [allowedLast]
    have hls : lastShift (n + 1) ((n + 1 : ℕ) : ℤ) = 0 := by
      simp only [lastShift, show (0 : ℤ) < ((n + 1 : ℕ) : ℤ) by omega, ↓reduceIte,
        Int.natAbs_natCast, Nat.sub_self]
    have hsh : shrinkM n M ((n + 1 : ℕ) : ℤ) = N := by
      ext j
      simp only [shrinkM, M, Int.natAbs_natCast, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
    simp only [hallow, ↓reduceIte, hls, pow_zero, one_mul, hsh] at hwl
    rw [fmaj_descentClass_eq n N]
    exact (shiftedSymmetricUnimodalPoly_iff_of_coeff_zero_ne_zero
      (by rw [← fmaj_descentClass_eq n N]; exact fmajGeneratingPoly_descentClass_coeff_zero_ne_zero N)).mp hwl
  · intro h M i
    rw [fmaj_descentClassWithLast_eq n M i]
    split_ifs
    · rw [← fmaj_descentClass_eq n (shrinkM n M i)]
      exact shiftedSymmetricUnimodalPoly_X_pow_mul _ (h (shrinkM n M i))
    · exact shiftedSymmetricUnimodalPoly_zero

/-- Conjecture 5.2 for all `m ≤ N` is equivalent to Conjecture 5.3 for all `m ≤ N`
(via ABR Theorem 3.3 and Stanley's product theorem). -/
public theorem fmaj_descent_le_iff_abrPoly_le (N : ℕ) :
    (∀ m ≤ N, fmaj_descent_symmetricUnimodal m) ↔ (∀ m ≤ N, abrPoly_symmetricUnimodal m) := by
  constructor
  · intro h m hm k hk
    have hM := h m hm {⟨k, hk⟩}
    rwa [fmaj_descentClass_eq m {⟨k, hk⟩}, abrProd_singleton] at hM
  · intro h m hm M
    rw [fmaj_descentClass_eq m M]
    exact abrProd_symmetricUnimodal_of_le h m hm M

/-- The two flag-major forms (Conjectures 5.1 and 5.2) are equivalent to each other and to
`abrPoly_symmetricUnimodal` (Conjecture 5.3).

This uses ABR Theorems 3.3 and 4.2 (`FlagMajor.DescentClass`) together with Stanley's
product theorem (`symmetricUnimodalPoly_mul`). -/
public theorem fmaj_iff_abrPoly :
    ((∀ n, fmaj_withLast_symmetricUnimodal n) ↔ (∀ n, fmaj_descent_symmetricUnimodal n)) ∧
      ((∀ n, fmaj_descent_symmetricUnimodal n) ↔ (∀ n, abrPoly_symmetricUnimodal n)) := by
  constructor
  · constructor
    · intro h n
      exact (fmaj_withLast_succ_iff_descent n).mp (h (n + 1))
    · intro h n
      cases n with
      | zero => exact fmaj_withLast_symmetricUnimodal_zero
      | succ m => exact (fmaj_withLast_succ_iff_descent m).mpr (h m)
  · constructor
    · intro h n
      exact (fmaj_descent_le_iff_abrPoly_le n).mp (fun m _ => h m) n le_rfl
    · intro h n
      exact (fmaj_descent_le_iff_abrPoly_le n).mpr (fun m _ => h m) n le_rfl

/-- Paper Conjecture 5.2 holds unconditionally for every `n`. -/
public theorem fmaj_descent_symmetricUnimodal_all :
    ∀ n, fmaj_descent_symmetricUnimodal n :=
  fmaj_iff_abrPoly.2.mpr abrPoly_symmetricUnimodal_all

/-- Paper Conjecture 5.1 holds unconditionally for every `n`. -/
public theorem fmaj_withLast_symmetricUnimodal_all :
    ∀ n, fmaj_withLast_symmetricUnimodal n :=
  fmaj_iff_abrPoly.1.mpr fmaj_descent_symmetricUnimodal_all

/-- As an immediate corollary of `abrPoly_symmetricUnimodal_le_eight` and ABR Theorems 3.3 and 4.2,
Conjecture 5.2 holds for all `n ≤ 8` and Conjecture 5.1 holds for all `n ≤ 9`. -/
public theorem fmaj_descent_symmetricUnimodal_le_eight :
    ∀ n ≤ 8, fmaj_descent_symmetricUnimodal n :=
  (fmaj_descent_le_iff_abrPoly_le 8).mpr abrPoly_symmetricUnimodal_le_eight

public theorem fmaj_withLast_symmetricUnimodal_le_nine :
    ∀ n ≤ 9, fmaj_withLast_symmetricUnimodal n := by
  intro n hn
  cases n with
  | zero => exact fmaj_withLast_symmetricUnimodal_zero
  | succ m =>
    exact (fmaj_withLast_succ_iff_descent m).mpr
      (fmaj_descent_symmetricUnimodal_le_eight m (by omega))

public theorem fmaj_descent_symmetricUnimodal_le_seven :
    ∀ n ≤ 7, fmaj_descent_symmetricUnimodal n :=
  fun n hn => fmaj_descent_symmetricUnimodal_le_eight n (by omega)

public theorem fmaj_withLast_symmetricUnimodal_le_eight :
    ∀ n ≤ 8, fmaj_withLast_symmetricUnimodal n :=
  fun n hn => fmaj_withLast_symmetricUnimodal_le_nine n (by omega)

public theorem fmaj_descent_symmetricUnimodal_le_four :
    ∀ n ≤ 4, fmaj_descent_symmetricUnimodal n :=
  fun n hn => fmaj_descent_symmetricUnimodal_le_seven n (by omega)

public theorem fmaj_withLast_symmetricUnimodal_le_five :
    ∀ n ≤ 5, fmaj_withLast_symmetricUnimodal n :=
  fun n hn => fmaj_withLast_symmetricUnimodal_le_eight n (by omega)

end FlagMajor
