/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FlagMajor.ExtAlgebra
public import FlagMajor.SoLieAlgebra
public import Mathlib.Analysis.Real.Sqrt

/-!
# Finite-Dimensional Homogeneous Kähler Hard Lefschetz

We construct the relative Chevalley–Eilenberg cochain complex `C = (⋀ m*)^l` for the
parabolic decomposition `so(2n + 1) = l ⊕ u_+ ⊕ u_-` (`m = u_+ ⊕ u_-`), prove the
finite-dimensional Kähler identities `[Λ, ∂] = -i ∂̄†`, `[Λ, ∂̄] = i ∂†`, and `[L, Δ_d] = 0`
on `C`, and deduce via `hodge_ker_laplacian` and `finrank_rising_of_graded_sl2` that
`p ↦ cochainBetti (invDeg n k) (dUnscaled n k) (2 * p)` is nondecreasing for `p ≤ D / 2`.
-/

@[expose] public section

namespace FlagMajor

open scoped Matrix BigOperators

section BasisAndOrders

/-- Index type for the tangent space `m = u_+ ⊕ u_-` of `SO(2n+1) / (U(n-k) × SO(2k+1))`.
Defined as a fresh inductive type whose unique `DecidableEq` comes from `instLinearOrderMIdx`,
avoiding any `DecidableEq` diamond with `Sum`. -/
inductive MIdx (n k : ℕ) : Type
  | pos (a : PhiU n k)
  | neg (a : PhiU n k)

/-- Injective encoding of `MIdx n k` into `ℕ`, reusing `PosRoot.toCode` from `SoLieAlgebra`. -/
def mIdxCode {n k : ℕ} : MIdx n k → ℕ
  | .pos a => 2 * PosRoot.toCode a.1
  | .neg a => 2 * PosRoot.toCode a.1 + 1

lemma mIdxCode_injective {n k : ℕ} : Function.Injective (@mIdxCode n k) := by
  intro x y h
  cases x with
  | pos a =>
    cases y with
    | pos b =>
      simp only [mIdxCode] at h
      have hc : PosRoot.toCode a.1 = PosRoot.toCode b.1 := by omega
      exact congrArg MIdx.pos (Subtype.ext (PosRoot.toCode_injective hc))
    | neg b => simp only [mIdxCode] at h; omega
  | neg a =>
    cases y with
    | pos b => simp only [mIdxCode] at h; omega
    | neg b =>
      simp only [mIdxCode] at h
      have hc : PosRoot.toCode a.1 = PosRoot.toCode b.1 := by omega
      exact congrArg MIdx.neg (Subtype.ext (PosRoot.toCode_injective hc))

noncomputable instance instLinearOrderMIdx (n k : ℕ) : LinearOrder (MIdx n k) :=
  LinearOrder.lift' mIdxCode mIdxCode_injective

/-- Equivalence `MIdx n k ≃ PhiU n k ⊕ PhiU n k`. -/
def mIdxEquivSum (n k : ℕ) : MIdx n k ≃ PhiU n k ⊕ PhiU n k where
  toFun
    | .pos a => Sum.inl a
    | .neg a => Sum.inr a
  invFun
    | Sum.inl a => .pos a
    | Sum.inr a => .neg a
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

noncomputable instance instFintypeMIdx (n k : ℕ) : Fintype (MIdx n k) :=
  Fintype.ofEquiv (PhiU n k ⊕ PhiU n k) (mIdxEquivSum n k).symm

/-- Swap `pos a ↔ neg a`. -/
def mIdxSwap {n k : ℕ} : MIdx n k ≃ MIdx n k where
  toFun
    | .pos a => .neg a
    | .neg a => .pos a
  invFun
    | .pos a => .neg a
    | .neg a => .pos a
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

lemma sum_mIdx {n k : ℕ} {M : Type*} [AddCommMonoid M] (f : MIdx n k → M) :
    ∑ x : MIdx n k, f x = (∑ a : PhiU n k, f (.pos a)) + (∑ a : PhiU n k, f (.neg a)) := by
  rw [Fintype.sum_equiv (mIdxEquivSum n k) f (fun s => f ((mIdxEquivSum n k).symm s))
    (fun x => by simp)]
  rw [Fintype.sum_sum_type]
  rfl

/-- Basis matrix `X_x ∈ m = u_+ ⊕ u_-` (`rootMat a` for `pos a`, `(rootMat a)ᵀ` for `neg a`). -/
noncomputable def basisMat {n k : ℕ} : MIdx n k → SoMat n
  | .pos a => rootMat a.1
  | .neg a => (rootMat a.1)ᵀ

/-- Dual basis matrix `X_xᵀ` satisfying `soForm (basisMat x) (dualMat y) = δ_{xy}`. -/
noncomputable def dualMat {n k : ℕ} (x : MIdx n k) : SoMat n := (basisMat x)ᵀ

lemma dualMat_pos {n k : ℕ} (a : PhiU n k) : dualMat (MIdx.pos a) = (rootMat a.1)ᵀ := rfl
lemma dualMat_neg {n k : ℕ} (a : PhiU n k) : dualMat (MIdx.neg a) = rootMat a.1 := by
  simp [dualMat, basisMat]

lemma isSoMat_basisMat {n k : ℕ} (x : MIdx n k) : IsSoMat (basisMat x) := by
  cases x with
  | pos a => exact isSoMat_rootMat a.1
  | neg a => exact isSoMat_transpose (isSoMat_rootMat a.1)

lemma isSoMat_dualMat {n k : ℕ} (x : MIdx n k) : IsSoMat (dualMat x) :=
  isSoMat_transpose (isSoMat_basisMat x)

/-- Signed `ad(z)`-weight on `MIdx n k`: `+zWeight a` on `pos a`, `-zWeight a` on `neg a`. -/
def signedW {n k : ℕ} : MIdx n k → ℝ
  | .pos a => (zWeight n k a.1 : ℝ)
  | .neg a => -(zWeight n k a.1 : ℝ)

lemma soBracket_zMat_basisMat {n k : ℕ} (x : MIdx n k) :
    soBracket (zMat n k) (basisMat x) = signedW x • basisMat x := by
  cases x with
  | pos a => exact soBracket_zMat_root n k a.1
  | neg a => exact soBracket_zMat_rootT n k a.1

lemma soBracket_zMat_dualMat {n k : ℕ} (x : MIdx n k) :
    soBracket (zMat n k) (dualMat x) = (-signedW x) • dualMat x := by
  cases x with
  | pos a => exact soBracket_zMat_rootT n k a.1
  | neg a =>
    rw [dualMat_neg, signedW, neg_neg]
    exact soBracket_zMat_root n k a.1

lemma signedW_ne_zero {n k : ℕ} (x : MIdx n k) : signedW x ≠ 0 := by
  cases x with
  | pos a =>
    have ha : (0 : ℝ) < (zWeight n k a.1 : ℝ) := by exact_mod_cast a.2
    linarith [show signedW (MIdx.pos a) = (zWeight n k a.1 : ℝ) from rfl]
  | neg a =>
    have ha : (0 : ℝ) < (zWeight n k a.1 : ℝ) := by exact_mod_cast a.2
    linarith [show signedW (MIdx.neg a) = -(zWeight n k a.1 : ℝ) from rfl]

/-- Parseval identity split into `l` (`cartan`, `PhiJ`, `PhiJᵀ`) and `m` (`MIdx n k`). -/
lemma soForm_parseval_M {n k : ℕ} {X Y : SoMat n} (hX : IsSoMat X) :
    soForm X Y =
      (∑ i : Fin n, soForm X (cartanMat i) * soForm (cartanMat i) Y) +
      (∑ β : PhiJ n k, soForm X (rootMat β.1)ᵀ * soForm (rootMat β.1) Y) +
      (∑ β : PhiJ n k, soForm X (rootMat β.1) * soForm (rootMat β.1)ᵀ Y) +
      (∑ x : MIdx n k, soForm X (dualMat x) * soForm (basisMat x) Y) := by
  rw [soForm_parseval hX,
    sum_posRoot_split n k (fun α => soForm X (rootMat α)ᵀ * soForm (rootMat α) Y),
    sum_posRoot_split n k (fun α => soForm X (rootMat α) * soForm (rootMat α)ᵀ Y),
    sum_mIdx]
  simp only [basisMat, dualMat, Matrix.transpose_transpose]
  ring

/-- For `X` with `[z, X] = w • X` (`w ≠ 0`), `X` has zero `l`-components, so `soForm_parseval`
collapses to a sum over `MIdx n k` alone. -/
lemma soForm_parseval_M_of_zWeight_ne_zero {n k : ℕ} {X Y : SoMat n}
    (hX : IsSoMat X) {w : ℝ} (hw : w ≠ 0) (hXz : soBracket (zMat n k) X = w • X) :
    soForm X Y = ∑ x : MIdx n k, soForm X (dualMat x) * soForm (basisMat x) Y := by
  rw [soForm_parseval_M hX]
  have h1 : ∀ i : Fin n, soForm X (cartanMat i) = 0 := by
    intro i; by_contra hne
    have hmul : w * soForm X (cartanMat i) = 0 := by
      calc w * soForm X (cartanMat i)
          = soForm (w • X) (cartanMat i) := (soForm_smul_left _ _ _).symm
        _ = soForm (soBracket (zMat n k) X) (cartanMat i) := by rw [hXz]
        _ = -soForm (soBracket X (zMat n k)) (cartanMat i) := by
              rw [soBracket_skew, soForm_neg_left]
        _ = -soForm X (soBracket (zMat n k) (cartanMat i)) := by rw [soForm_bracket]
        _ = 0 := by rw [soBracket_zMat_cartan, soForm_zero_right, neg_zero]
    exact hw ((mul_eq_zero.mp hmul).resolve_right hne)
  have h2 : ∀ β : PhiJ n k, soForm X (rootMat β.1)ᵀ = 0 := by
    intro β; by_contra hne
    have hmul : w * soForm X (rootMat β.1)ᵀ = 0 := by
      calc w * soForm X (rootMat β.1)ᵀ
          = soForm (w • X) (rootMat β.1)ᵀ := (soForm_smul_left _ _ _).symm
        _ = soForm (soBracket (zMat n k) X) (rootMat β.1)ᵀ := by rw [hXz]
        _ = -soForm (soBracket X (zMat n k)) (rootMat β.1)ᵀ := by
              rw [soBracket_skew, soForm_neg_left]
        _ = -soForm X (soBracket (zMat n k) (rootMat β.1)ᵀ) := by rw [soForm_bracket]
        _ = 0 := by rw [soBracket_zMat_rootT, β.2]; simp [soForm_zero_right]
    exact hw ((mul_eq_zero.mp hmul).resolve_right hne)
  have h3 : ∀ β : PhiJ n k, soForm X (rootMat β.1) = 0 := by
    intro β; by_contra hne
    have hmul : w * soForm X (rootMat β.1) = 0 := by
      calc w * soForm X (rootMat β.1)
          = soForm (w • X) (rootMat β.1) := (soForm_smul_left _ _ _).symm
        _ = soForm (soBracket (zMat n k) X) (rootMat β.1) := by rw [hXz]
        _ = -soForm (soBracket X (zMat n k)) (rootMat β.1) := by
              rw [soBracket_skew, soForm_neg_left]
        _ = -soForm X (soBracket (zMat n k) (rootMat β.1)) := by rw [soForm_bracket]
        _ = 0 := by rw [soBracket_zMat_root, β.2]; simp [soForm_zero_right]
    exact hw ((mul_eq_zero.mp hmul).resolve_right hne)
  have hs1 : ∑ i : Fin n, soForm X (cartanMat i) * soForm (cartanMat i) Y = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [h1 i, zero_mul]
  have hs2 : ∑ β : PhiJ n k, soForm X (rootMat β.1)ᵀ * soForm (rootMat β.1) Y = 0 :=
    Finset.sum_eq_zero fun β _ => by rw [h2 β, zero_mul]
  have hs3 : ∑ β : PhiJ n k, soForm X (rootMat β.1) * soForm (rootMat β.1)ᵀ Y = 0 :=
    Finset.sum_eq_zero fun β _ => by rw [h3 β, zero_mul]
  rw [hs1, hs2, hs3]; ring

/-- Swapped-basis version of `soForm_parseval_M_of_zWeight_ne_zero`. -/
lemma soForm_parseval_M_of_zWeight_ne_zero_swap {n k : ℕ} {X Y : SoMat n}
    (hX : IsSoMat X) {w : ℝ} (hw : w ≠ 0) (hXz : soBracket (zMat n k) X = w • X) :
    soForm X Y = ∑ x : MIdx n k, soForm X (basisMat x) * soForm (dualMat x) Y := by
  rw [soForm_parseval_M_of_zWeight_ne_zero hX hw hXz]
  refine Fintype.sum_equiv (mIdxSwap (n := n) (k := k)) _ _ fun x => ?_
  cases x <;> simp [mIdxSwap, basisMat, dualMat]

/-- If `[zMat, A] = 0` and `[zMat, X] = w • X`, then `[zMat, [A, X]] = w • [A, X]`. -/
lemma soBracket_zMat_of_comm {n k : ℕ} {A X : SoMat n} {w : ℝ}
    (hA : soBracket (zMat n k) A = 0) (hX : soBracket (zMat n k) X = w • X) :
    soBracket (zMat n k) (soBracket A X) = w • soBracket A X := by
  have hj := soBracket_jacobi (zMat n k) A X
  have h1 : soBracket (soBracket (zMat n k) A) X = 0 := by rw [hA]; simp [soBracket]
  have h2 : soBracket (soBracket A X) (zMat n k) = -soBracket (zMat n k) (soBracket A X) :=
    soBracket_skew _ _
  have h3 : soBracket (soBracket X (zMat n k)) A = w • soBracket A X := by
    rw [soBracket_skew X (zMat n k), hX, ← neg_one_smul ℝ (w • X), soBracket_smul_left,
      soBracket_smul_left, soBracket_skew X A, smul_neg, smul_neg, neg_one_smul, neg_neg]
  rw [h1, h2, h3, zero_add] at hj
  ext r s
  have hrs := congrFun (congrFun hj r) s
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at hrs
  linarith

/-- Unscaled structure constants on `m = u_+ ⊕ u_-`: `c(x, y, z) = soForm [X_x, X_y] X_zᵀ`. -/
noncomputable def cUnscaled {n k : ℕ} (x y z : MIdx n k) : ℝ :=
  soForm (soBracket (basisMat x) (basisMat y)) (dualMat z)

lemma cUnscaled_skew {n k : ℕ} (x y z : MIdx n k) :
    cUnscaled y x z = -cUnscaled x y z := by
  simp only [cUnscaled, soBracket_skew (basisMat y) (basisMat x), soForm_neg_left]

lemma cUnscaled_weight {n k : ℕ} {x y z : MIdx n k} (h : cUnscaled x y z ≠ 0) :
    signedW x + signedW y = signedW z := by
  have hc := weight_conservation (soBracket_zMat_basisMat x) (soBracket_zMat_basisMat y)
    (soBracket_zMat_dualMat z) h
  linarith

/-- Structure constants of `u_+`: `f(a, b, c) = soForm [X_a, X_b] X_cᵀ`. -/
noncomputable def fConst {n k : ℕ} (a b c : PhiU n k) : ℝ :=
  soForm (soBracket (rootMat a.1) (rootMat b.1)) (rootMat c.1)ᵀ

lemma fConst_skew {n k : ℕ} (a b c : PhiU n k) : fConst b a c = -fConst a b c := by
  simp only [fConst, soBracket_skew (rootMat b.1) (rootMat a.1), soForm_neg_left]

lemma fConst_self_left {n k : ℕ} (a c : PhiU n k) : fConst a a c = 0 := by
  have h := fConst_skew a a c; linarith

lemma fConst_weight {n k : ℕ} {a b c : PhiU n k} (h : fConst a b c ≠ 0) :
    zWeight n k a.1 + zWeight n k b.1 = zWeight n k c.1 :=
  zWeight_add_of_bracket_root_root h

lemma fConst_self_right {n k : ℕ} (a b : PhiU n k) : fConst a b a = 0 := by
  by_contra h
  have hw := fConst_weight h
  have hb := b.2; omega

lemma cUnscaled_pos_pos_pos {n k : ℕ} (a b c : PhiU n k) :
    cUnscaled (MIdx.pos a) (MIdx.pos b) (MIdx.pos c) = fConst a b c := rfl

lemma cUnscaled_pos_pos_neg {n k : ℕ} (a b c : PhiU n k) :
    cUnscaled (MIdx.pos a) (MIdx.pos b) (MIdx.neg c) = 0 := by
  by_contra h
  have hw := cUnscaled_weight h
  simp only [signedW] at hw
  have ha : (0 : ℝ) < zWeight n k a.1 := by exact_mod_cast a.2
  have hb : (0 : ℝ) < zWeight n k b.1 := by exact_mod_cast b.2
  have hc : (0 : ℝ) < zWeight n k c.1 := by exact_mod_cast c.2
  linarith

lemma cUnscaled_neg_neg_pos {n k : ℕ} (a b c : PhiU n k) :
    cUnscaled (MIdx.neg a) (MIdx.neg b) (MIdx.pos c) = 0 := by
  by_contra h
  have hw := cUnscaled_weight h
  simp only [signedW] at hw
  have ha : (0 : ℝ) < zWeight n k a.1 := by exact_mod_cast a.2
  have hb : (0 : ℝ) < zWeight n k b.1 := by exact_mod_cast b.2
  have hc : (0 : ℝ) < zWeight n k c.1 := by exact_mod_cast c.2
  linarith

lemma cUnscaled_neg_neg_neg {n k : ℕ} (a b c : PhiU n k) :
    cUnscaled (MIdx.neg a) (MIdx.neg b) (MIdx.neg c) = -fConst a b c := by
  simp only [cUnscaled, basisMat, dualMat, Matrix.transpose_transpose, fConst]
  rw [← soForm_transpose, soBracket_transpose, Matrix.transpose_transpose,
    Matrix.transpose_transpose, soForm_neg_left]

lemma cUnscaled_pos_neg_neg {n k : ℕ} (a b c : PhiU n k) :
    cUnscaled (MIdx.pos a) (MIdx.neg b) (MIdx.neg c) = -fConst a c b := by
  simp only [cUnscaled, basisMat, dualMat, Matrix.transpose_transpose, fConst]
  rw [soBracket_skew (rootMat a.1), soForm_neg_left, soForm_bracket, soForm_symm]

lemma cUnscaled_pos_neg_pos {n k : ℕ} (a b c : PhiU n k) :
    cUnscaled (MIdx.pos a) (MIdx.neg b) (MIdx.pos c) = -fConst b c a := by
  simp only [cUnscaled, basisMat, dualMat, fConst]
  rw [soForm_bracket, ← soForm_transpose, soBracket_transpose, Matrix.transpose_transpose,
    Matrix.transpose_transpose, soForm_neg_right, soForm_symm]

end BasisAndOrders

section EndHelpers

lemma finset_sum_smul {α M : Type*} [AddCommMonoid M] [Module ℂ M]
    (s : Finset α) (c : α → ℂ) (x : M) :
    (∑ a ∈ s, c a • x) = (∑ a ∈ s, c a) • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, add_smul]

lemma ofReal_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ a ∈ s, f a : ℝ) : ℂ) = ∑ a ∈ s, (f a : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.ofReal_add, ih]

/-! Explicit `Module.End ℂ V` ring/smul helpers so `rw`/`simp` never stumble over the
`LinearMap.instSub` vs `SubNegMonoid.toSub` syntactic mismatch. -/

lemma end_neg_mul {V : Type*} [AddCommGroup V] [Module ℂ V] (a b : Module.End ℂ V) :
    (-a) * b = -(a * b) := neg_mul a b

lemma end_mul_neg {V : Type*} [AddCommGroup V] [Module ℂ V] (a b : Module.End ℂ V) :
    a * (-b) = -(a * b) := mul_neg a b

lemma end_smul_sub {V : Type*} [AddCommGroup V] [Module ℂ V] (c : ℂ) (a b : Module.End ℂ V) :
    c • (a - b) = c • a - c • b := smul_sub c a b

lemma end_sub_smul {V : Type*} [AddCommGroup V] [Module ℂ V] (c₁ c₂ : ℂ) (a : Module.End ℂ V) :
    (c₁ - c₂) • a = c₁ • a - c₂ • a := sub_smul c₁ c₂ a

lemma end_neg_smul {V : Type*} [AddCommGroup V] [Module ℂ V] (c : ℂ) (a : Module.End ℂ V) :
    (-c) • a = -(c • a) := neg_smul c a

lemma end_mul_sub {V : Type*} [AddCommGroup V] [Module ℂ V] (a b c : Module.End ℂ V) :
    a * (b - c) = a * b - a * c := mul_sub a b c

lemma end_sub_mul {V : Type*} [AddCommGroup V] [Module ℂ V] (a b c : Module.End ℂ V) :
    (a - b) * c = a * c - b * c := sub_mul a b c

lemma end_comm_neg_left {V : Type*} [AddCommGroup V] [Module ℂ V] (a b : Module.End ℂ V) :
    (-a) * b - b * (-a) = -(a * b - b * a) := by
  rw [end_neg_mul, end_mul_neg, sub_neg_eq_add, neg_sub, add_comm, sub_eq_add_neg]

lemma end_comm_mul {V : Type*} [AddCommGroup V] [Module ℂ V] (a x y : Module.End ℂ V) :
    a * (x * y) - (x * y) * a = (a * x - x * a) * y + x * (a * y - y * a) := by
  rw [end_sub_mul, end_mul_sub, mul_assoc, mul_assoc, mul_assoc, sub_add_sub_cancel]

lemma end_comm_mul3 {V : Type*} [AddCommGroup V] [Module ℂ V] (a x y z : Module.End ℂ V) :
    a * (x * y * z) - (x * y * z) * a =
      (a * x - x * a) * y * z + x * (a * y - y * a) * z + x * y * (a * z - z * a) := by
  rw [end_comm_mul a (x * y) z, end_comm_mul a x y, add_mul]

lemma end_sum_sub {α V : Type*} [AddCommGroup V] [Module ℂ V] (s : Finset α)
    (f g : α → Module.End ℂ V) :
    (∑ a ∈ s, f a) - (∑ a ∈ s, g a) = ∑ a ∈ s, (f a - g a) :=
  (Finset.sum_sub_distrib f g).symm

end EndHelpers

section RelativeCEComplex

/-- Shorthand exterior creation/annihilation operators on `ExtSpace (MIdx n k)`. -/
noncomputable def eP {n k : ℕ} (a : PhiU n k) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  extE (MIdx.pos a)

noncomputable def eM {n k : ℕ} (a : PhiU n k) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  extE (MIdx.neg a)

noncomputable def iP {n k : ℕ} (a : PhiU n k) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  extI (MIdx.pos a)

noncomputable def iM {n k : ℕ} (a : PhiU n k) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  extI (MIdx.neg a)

def MIdx.isPos {n k : ℕ} : MIdx n k → Bool
  | .pos _ => true
  | .neg _ => false

def MIdx.isNeg {n k : ℕ} : MIdx n k → Bool
  | .pos _ => false
  | .neg _ => true

/-- Degree-`r` subspace of `ExtSpace ι`. -/
def degSubspace {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℕ) : Submodule ℂ (ExtSpace ι) where
  carrier := { v | ∀ s : Finset ι, s.card ≠ r → v s = 0 }
  add_mem' := fun ha hb s hs => by simp [ha s hs, hb s hs]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ ha s hs => by simp [ha s hs]

/-- Bidegree-`(p, q)` subspace of `ExtSpace (MIdx n k)`. -/
def bidegSubspace {n k : ℕ} (p q : ℕ) : Submodule ℂ (ExtSpace (MIdx n k)) where
  carrier := { v | ∀ s : Finset (MIdx n k),
    ((s.filter (fun x => x.isPos = true)).card ≠ p ∨
     (s.filter (fun x => x.isNeg = true)).card ≠ q) → v s = 0 }
  add_mem' := fun ha hb s hs => by simp [ha s hs, hb s hs]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ ha s hs => by simp [ha s hs]

lemma card_filter_pos_add_neg {n k : ℕ} (s : Finset (MIdx n k)) :
    (s.filter (fun x => x.isPos = true)).card + (s.filter (fun x => x.isNeg = true)).card =
      s.card := by
  have hd : Disjoint (s.filter (fun x => x.isPos = true)) (s.filter (fun x => x.isNeg = true)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2
    cases x <;> simp [MIdx.isPos, MIdx.isNeg] at h1 h2
  have hu : s.filter (fun x => x.isPos = true) ∪ s.filter (fun x => x.isNeg = true) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    cases x <;> simp [MIdx.isPos, MIdx.isNeg]
  rw [← Finset.card_union_of_disjoint hd, hu]

lemma extE_maps_deg {ι : Type*} [Fintype ι] [LinearOrder ι] (x : ι) (r : ℕ)
    {v : ExtSpace ι} (hv : v ∈ degSubspace r) :
    extE x v ∈ degSubspace (r + 1) := by
  intro s hs
  simp only [extE, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hxs
  · have hc : (s.erase x).card ≠ r := by
      have := Finset.card_erase_add_one hxs; omega
    rw [hv _ hc, mul_zero]
  · rfl

lemma extI_maps_deg {ι : Type*} [Fintype ι] [LinearOrder ι] (x : ι) (r : ℕ)
    {v : ExtSpace ι} (hv : v ∈ degSubspace (r + 1)) :
    extI x v ∈ degSubspace r := by
  intro s hs
  simp only [extI, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hxs
  · rfl
  · have hc : (insert x s).card ≠ r + 1 := by
      rw [Finset.card_insert_of_notMem hxs]; omega
    rw [hv _ hc, mul_zero]

lemma extI_deg_zero {ι : Type*} [Fintype ι] [LinearOrder ι] (x : ι)
    {v : ExtSpace ι} (hv : v ∈ degSubspace 0) :
    extI x v = 0 := by
  ext s
  simp only [extI, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  split_ifs with hxs
  · rfl
  · have hc : (insert x s).card ≠ 0 := by rw [Finset.card_insert_of_notMem hxs]; omega
    rw [hv _ hc, mul_zero]

/-- Action of a matrix `A : SoMat n` (for `A ∈ l`) on `ExtSpace (MIdx n k)`:
`ρ(A) = - ∑_{x, y} soForm [A, X_x] X_yᵀ · e_x i_y`. -/
noncomputable def lActionMat {n k : ℕ} (A : SoMat n) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  -∑ x : MIdx n k, ∑ y : MIdx n k,
    ((soForm (soBracket A (basisMat x)) (dualMat y) : ℝ) : ℂ) • (extE x * extI y)

lemma extAdjoint_lActionMat {n k : ℕ} (A : SoMat n) :
    extAdjoint (lActionMat (n := n) (k := k) A) = lActionMat (n := n) (k := k) Aᵀ := by
  unfold lActionMat
  rw [extAdjoint_neg, extAdjoint_sum]
  refine congrArg Neg.neg ?_
  simp_rw [extAdjoint_sum, extAdjoint_smul, extAdjoint_mul, extAdjoint_extE, extAdjoint_extI,
    Complex.star_def, Complex.conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  refine congrArg (fun r : ℝ => (r : ℂ) • (extE y * extI x)) ?_
  rw [soForm_bracket, ← soForm_transpose, soBracket_transpose, dualMat, Matrix.transpose_transpose,
    soForm_neg_right, soBracket_skew (basisMat x)ᵀ (basisMat y), soForm_neg_right, neg_neg,
    ← soForm_bracket]
  rfl

lemma lActionMat_maps_deg {n k : ℕ} (A : SoMat n) (r : ℕ)
    {v : ExtSpace (MIdx n k)} (hv : v ∈ degSubspace r) :
    lActionMat A v ∈ degSubspace r := by
  have hterm : ∀ x y : MIdx n k, (extE x * extI y) v ∈ degSubspace r := by
    intro x y
    cases r with
    | zero =>
      rw [Module.End.mul_apply, extI_deg_zero y hv, map_zero]
      exact Submodule.zero_mem _
    | succ r =>
      exact extE_maps_deg x r (extI_maps_deg y r hv)
  simp only [lActionMat, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ =>
    Submodule.smul_mem _ _ (hterm x y))

/-- Commutator `[e_x i_y, e_u] = δ_{yu} e_x`. -/
lemma comm_extE_extI_extE {ι : Type*} [Fintype ι] [LinearOrder ι] (x y u : ι) :
    (extE x * extI y) * extE u - extE u * (extE x * extI y) =
      if y = u then extE x else 0 := by
  have h1 : extI y * extE u = (if y = u then (1 : Module.End ℂ (ExtSpace ι)) else 0) - extE u * extI y := by
    have h := extE_extI_anticomm u y
    have hite : (if u = y then (1 : Module.End ℂ (ExtSpace ι)) else 0) = if y = u then 1 else 0 := by
      by_cases hyu : y = u
      · subst hyu; simp
      · have huy : u ≠ y := Ne.symm hyu; simp [hyu, huy]
    rw [hite] at h
    exact eq_sub_of_add_eq' h
  have h2 : extE x * extE u = -(extE u * extE x) :=
    eq_neg_of_add_eq_zero_left (extE_anticomm x u)
  calc (extE x * extI y) * extE u - extE u * (extE x * extI y)
      = extE x * (extI y * extE u) - (extE u * extE x) * extI y := by simp only [mul_assoc]
    _ = extE x * ((if y = u then 1 else 0) - extE u * extI y) - (extE u * extE x) * extI y := by
          rw [h1]
    _ = extE x * (if y = u then 1 else 0) - (extE x * extE u) * extI y - (extE u * extE x) * extI y := by
          rw [end_mul_sub, ← mul_assoc]
    _ = extE x * (if y = u then 1 else 0) := by
          rw [h2, end_neg_mul, sub_neg_eq_add, add_sub_cancel_right]
    _ = if y = u then extE x else 0 := by split_ifs <;> simp

/-- Commutator `[e_x i_y, i_v] = -δ_{xv} i_y`. -/
lemma comm_extE_extI_extI {ι : Type*} [Fintype ι] [LinearOrder ι] (x y v : ι) :
    (extE x * extI y) * extI v - extI v * (extE x * extI y) =
      if x = v then -extI y else 0 := by
  have h1 : extI y * extI v = -(extI v * extI y) :=
    eq_neg_of_add_eq_zero_left (extI_anticomm y v)
  have h2 : extE x * extI v + extI v * extE x = if x = v then 1 else 0 := extE_extI_anticomm x v
  calc (extE x * extI y) * extI v - extI v * (extE x * extI y)
      = extE x * (extI y * extI v) - (extI v * extE x) * extI y := by simp only [mul_assoc]
    _ = -((extE x * extI v) * extI y) - (extI v * extE x) * extI y := by
          rw [h1, end_mul_neg, ← mul_assoc]
    _ = -((extE x * extI v + extI v * extE x) * extI y) := by
          rw [add_mul, neg_add, sub_eq_add_neg]
    _ = -((if x = v then (1 : Module.End ℂ (ExtSpace ι)) else 0) * extI y) := by rw [h2]
    _ = if x = v then -extI y else 0 := by split_ifs <;> simp

lemma comm_lActionMat_extE {n k : ℕ} (A : SoMat n) (u : MIdx n k) :
    lActionMat A * extE u - extE u * lActionMat A =
      -∑ x : MIdx n k, ((soForm (soBracket A (basisMat x)) (dualMat u) : ℝ) : ℂ) • extE x := by
  unfold lActionMat
  rw [end_comm_neg_left]
  congr 1
  rw [Finset.sum_mul, Finset.mul_sum, end_sum_sub]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, end_sum_sub]
  have hterm : ∀ y : MIdx n k,
      (((soForm (soBracket A (basisMat x)) (dualMat y) : ℝ) : ℂ) • (extE x * extI y)) * extE u -
      extE u * (((soForm (soBracket A (basisMat x)) (dualMat y) : ℝ) : ℂ) • (extE x * extI y)) =
      if y = u then ((soForm (soBracket A (basisMat x)) (dualMat u) : ℝ) : ℂ) • extE x else 0 := by
    intro y
    rw [smul_mul_assoc, mul_smul_comm, ← end_smul_sub, comm_extE_extI_extE]
    split_ifs with h
    · subst h; rfl
    · simp
  simp_rw [hterm]
  simp

lemma comm_lActionMat_extI {n k : ℕ} (A : SoMat n) (v : MIdx n k) :
    lActionMat A * extI v - extI v * lActionMat A =
      ∑ y : MIdx n k, ((soForm (soBracket A (basisMat v)) (dualMat y) : ℝ) : ℂ) • extI y := by
  unfold lActionMat
  rw [end_comm_neg_left, Finset.sum_mul, Finset.mul_sum, end_sum_sub]
  have hterm : ∀ x : MIdx n k,
      (∑ y : MIdx n k, ((soForm (soBracket A (basisMat x)) (dualMat y) : ℝ) : ℂ) • (extE x * extI y)) * extI v -
      extI v * (∑ y : MIdx n k, ((soForm (soBracket A (basisMat x)) (dualMat y) : ℝ) : ℂ) • (extE x * extI y)) =
      if x = v then -∑ y : MIdx n k,
        ((soForm (soBracket A (basisMat v)) (dualMat y) : ℝ) : ℂ) • extI y else 0 := by
    intro x
    rw [Finset.sum_mul, Finset.mul_sum, end_sum_sub]
    split_ifs with hx
    · subst hx
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, ← end_smul_sub, comm_extE_extI_extI]
      simp
    · refine Finset.sum_eq_zero fun y _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, ← end_smul_sub, comm_extE_extI_extI]
      simp [hx]
  simp_rw [hterm]
  simp

/-- The `l`-invariant subspace `C = (⋀ m*)^l`. -/
noncomputable def invSubspace (n k : ℕ) : Submodule ℂ (ExtSpace (MIdx n k)) :=
  (⨅ i : Fin n, LinearMap.ker (lActionMat (n := n) (k := k) (cartanMat i))) ⊓
  (⨅ β : PhiJ n k, LinearMap.ker (lActionMat (n := n) (k := k) (rootMat β.1))) ⊓
  (⨅ β : PhiJ n k, LinearMap.ker (lActionMat (n := n) (k := k) (rootMat β.1)ᵀ))

/-- Degree-`r` component of `C = (⋀ m*)^l`. -/
noncomputable def invDeg (n k r : ℕ) : Submodule ℂ (ExtSpace (MIdx n k)) :=
  invSubspace n k ⊓ degSubspace r

lemma mem_invSubspace_iff {n k : ℕ} {v : ExtSpace (MIdx n k)} :
    v ∈ invSubspace n k ↔
      (∀ i : Fin n, lActionMat (cartanMat i) v = 0) ∧
      (∀ β : PhiJ n k, lActionMat (rootMat β.1) v = 0) ∧
      (∀ β : PhiJ n k, lActionMat (rootMat β.1)ᵀ v = 0) := by
  simp only [invSubspace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, and_assoc]

/-- Any operator commuting with all `l`-generators preserves `invSubspace n k`, and so does its
adjoint! -/
lemma preserves_invSubspace_of_comm {n k : ℕ} (T : Module.End ℂ (ExtSpace (MIdx n k)))
    (hH : ∀ i : Fin n, lActionMat (cartanMat i) * T = T * lActionMat (cartanMat i))
    (hP : ∀ β : PhiJ n k, lActionMat (rootMat β.1) * T = T * lActionMat (rootMat β.1))
    (hM : ∀ β : PhiJ n k, lActionMat (rootMat β.1)ᵀ * T = T * lActionMat (rootMat β.1)ᵀ) :
    (∀ v ∈ invSubspace n k, T v ∈ invSubspace n k) ∧
    (∀ v ∈ invSubspace n k, extAdjoint T v ∈ invSubspace n k) := by
  constructor
  · intro v hv
    rw [mem_invSubspace_iff] at hv ⊢
    refine ⟨fun i => ?_, fun β => ?_, fun β => ?_⟩
    · have h := congrArg (fun f : Module.End ℂ (ExtSpace (MIdx n k)) => f v) (hH i)
      simpa only [Module.End.mul_apply, hv.1 i, map_zero] using h
    · have h := congrArg (fun f : Module.End ℂ (ExtSpace (MIdx n k)) => f v) (hP β)
      simpa only [Module.End.mul_apply, hv.2.1 β, map_zero] using h
    · have h := congrArg (fun f : Module.End ℂ (ExtSpace (MIdx n k)) => f v) (hM β)
      simpa only [Module.End.mul_apply, hv.2.2 β, map_zero] using h
  · intro v hv
    rw [mem_invSubspace_iff] at hv ⊢
    refine ⟨fun i => ?_, fun β => ?_, fun β => ?_⟩
    · have hc := congrArg extAdjoint (hH i)
      rw [extAdjoint_mul, extAdjoint_mul, extAdjoint_lActionMat, cartanMat_transpose] at hc
      have h := congrArg (fun f : Module.End ℂ (ExtSpace (MIdx n k)) => f v) hc.symm
      simpa only [Module.End.mul_apply, hv.1 i, map_zero] using h
    · have hc := congrArg extAdjoint (hM β)
      rw [extAdjoint_mul, extAdjoint_mul, extAdjoint_lActionMat, Matrix.transpose_transpose] at hc
      have h := congrArg (fun f : Module.End ℂ (ExtSpace (MIdx n k)) => f v) hc.symm
      simpa only [Module.End.mul_apply, hv.2.1 β, map_zero] using h
    · have hc := congrArg extAdjoint (hP β)
      rw [extAdjoint_mul, extAdjoint_mul, extAdjoint_lActionMat] at hc
      have h := congrArg (fun f : Module.End ℂ (ExtSpace (MIdx n k)) => f v) hc.symm
      simpa only [Module.End.mul_apply, hv.2.2 β, map_zero] using h

/-- Unscaled relative Chevalley–Eilenberg differential on `ExtSpace (MIdx n k)`:
`d = -(1/2) ∑_{x, y, z} c(x, y, z) e_x e_y i_z`. -/
noncomputable def dUnscaled (n k : ℕ) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  (-(1 / 2 : ℂ)) • ∑ x : MIdx n k, ∑ y : MIdx n k, ∑ z : MIdx n k,
    ((cUnscaled x y z : ℝ) : ℂ) • (extE x * extE y * extI z)

lemma dUnscaled_maps_deg {n k : ℕ} (r : ℕ) {v : ExtSpace (MIdx n k)} (hv : v ∈ degSubspace r) :
    dUnscaled n k v ∈ degSubspace (r + 1) := by
  have hterm : ∀ x y z : MIdx n k, (extE x * extE y * extI z) v ∈ degSubspace (r + 1) := by
    intro x y z
    cases r with
    | zero =>
      rw [Module.End.mul_apply, extI_deg_zero z hv, map_zero]
      exact Submodule.zero_mem _
    | succ r =>
      rw [mul_assoc, Module.End.mul_apply, Module.End.mul_apply]
      exact extE_maps_deg x (r + 1) (extE_maps_deg y r (extI_maps_deg z r hv))
  simp only [dUnscaled, LinearMap.smul_apply, LinearMap.sum_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ =>
    Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (hterm x y z))

/-- Every `A ∈ l` (`IsSoMat A` and `[z, A] = 0`) commutes with `dUnscaled`. -/
lemma comm_lActionMat_dUnscaled {n k : ℕ} {A : SoMat n}
    (hA : IsSoMat A) (hAz : soBracket (zMat n k) A = 0) :
    lActionMat (n := n) (k := k) A * dUnscaled n k =
      dUnscaled n k * lActionMat (n := n) (k := k) A := by
  rw [← sub_eq_zero]
  unfold dUnscaled
  rw [mul_smul_comm, smul_mul_assoc, ← end_smul_sub]
  suffices hsum : ∑ x : MIdx n k, ∑ y : MIdx n k, ∑ z : MIdx n k,
      ((cUnscaled x y z : ℝ) : ℂ) •
        (lActionMat A * (extE x * extE y * extI z) - (extE x * extE y * extI z) * lActionMat A) = 0 by
    have h0 :
        lActionMat A * (∑ x : MIdx n k, ∑ y : MIdx n k, ∑ z : MIdx n k,
            ((cUnscaled x y z : ℝ) : ℂ) • (extE x * extE y * extI z)) -
        (∑ x : MIdx n k, ∑ y : MIdx n k, ∑ z : MIdx n k,
            ((cUnscaled x y z : ℝ) : ℂ) • (extE x * extE y * extI z)) * lActionMat A = 0 := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, end_sum_sub,
        mul_smul_comm, smul_mul_assoc, ← end_smul_sub]
      exact hsum
    rw [h0, smul_zero]
  have hexp : ∀ x y z : MIdx n k,
      lActionMat A * (extE x * extE y * extI z) - (extE x * extE y * extI z) * lActionMat A =
      (-∑ u : MIdx n k, ((soForm (soBracket A (basisMat u)) (dualMat x) : ℝ) : ℂ) •
          (extE u * extE y * extI z)) +
      (-∑ u : MIdx n k, ((soForm (soBracket A (basisMat u)) (dualMat y) : ℝ) : ℂ) •
          (extE x * extE u * extI z)) +
      (∑ u : MIdx n k, ((soForm (soBracket A (basisMat z)) (dualMat u) : ℝ) : ℂ) •
          (extE x * extE y * extI u)) := by
    intro x y z
    rw [end_comm_mul3, comm_lActionMat_extE, comm_lActionMat_extE, comm_lActionMat_extI]
    simp only [end_neg_mul, end_mul_neg, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, mul_assoc]
  simp_rw [hexp, smul_add, Finset.sum_add_distrib]
  have hS1 : (∑ x : MIdx n k, ∑ y : MIdx n k, ∑ z : MIdx n k,
      ((cUnscaled x y z : ℝ) : ℂ) •
        (-∑ u : MIdx n k, ((soForm (soBracket A (basisMat u)) (dualMat x) : ℝ) : ℂ) •
          (extE u * extE y * extI z))) =
      ∑ u : MIdx n k, ∑ v : MIdx n k, ∑ w : MIdx n k,
        ((-soForm (soBracket (soBracket A (basisMat u)) (basisMat v)) (dualMat w) : ℝ) : ℂ) •
          (extE u * extE v * extI w) := by
    simp_rw [smul_neg, Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib, ← neg_smul]
    calc ∑ x : MIdx n k, ∑ v : MIdx n k, ∑ w : MIdx n k, ∑ u : MIdx n k,
          (-(((cUnscaled x v w : ℝ) : ℂ) * ((soForm (soBracket A (basisMat u)) (dualMat x) : ℝ) : ℂ))) •
            (extE u * extE v * extI w)
        = ∑ v : MIdx n k, ∑ x : MIdx n k, ∑ w : MIdx n k, ∑ u : MIdx n k,
          (-(((cUnscaled x v w : ℝ) : ℂ) * ((soForm (soBracket A (basisMat u)) (dualMat x) : ℝ) : ℂ))) •
            (extE u * extE v * extI w) := Finset.sum_comm
      _ = ∑ v : MIdx n k, ∑ w : MIdx n k, ∑ x : MIdx n k, ∑ u : MIdx n k,
          (-(((cUnscaled x v w : ℝ) : ℂ) * ((soForm (soBracket A (basisMat u)) (dualMat x) : ℝ) : ℂ))) •
            (extE u * extE v * extI w) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ v : MIdx n k, ∑ w : MIdx n k, ∑ u : MIdx n k, ∑ x : MIdx n k,
          (-(((cUnscaled x v w : ℝ) : ℂ) * ((soForm (soBracket A (basisMat u)) (dualMat x) : ℝ) : ℂ))) •
            (extE u * extE v * extI w) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ v : MIdx n k, ∑ u : MIdx n k, ∑ w : MIdx n k, ∑ x : MIdx n k,
          (-(((cUnscaled x v w : ℝ) : ℂ) * ((soForm (soBracket A (basisMat u)) (dualMat x) : ℝ) : ℂ))) •
            (extE u * extE v * extI w) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ u : MIdx n k, ∑ v : MIdx n k, ∑ w : MIdx n k, ∑ x : MIdx n k,
          (-(((cUnscaled x v w : ℝ) : ℂ) * ((soForm (soBracket A (basisMat u)) (dualMat x) : ℝ) : ℂ))) •
            (extE u * extE v * extI w) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
            Finset.sum_congr rfl fun w _ => ?_
          rw [finset_sum_smul]
          congr 1
          have hparse := soForm_parseval_M_of_zWeight_ne_zero
            (X := soBracket A (basisMat u)) (Y := soBracket (basisMat v) (dualMat w))
            (isSoMat_bracket hA (isSoMat_basisMat u)) (signedW_ne_zero u)
            (soBracket_zMat_of_comm hAz (soBracket_zMat_basisMat u))
          have hR : ∑ x : MIdx n k, cUnscaled x v w * soForm (soBracket A (basisMat u)) (dualMat x) =
              soForm (soBracket (soBracket A (basisMat u)) (basisMat v)) (dualMat w) := by
            rw [soForm_bracket, hparse]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [cUnscaled, soForm_bracket, mul_comm]
          rw [← hR, Complex.ofReal_neg, ofReal_finset_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => by rw [Complex.ofReal_mul]
  have hS2 : (∑ x : MIdx n k, ∑ y : MIdx n k, ∑ z : MIdx n k,
      ((cUnscaled x y z : ℝ) : ℂ) •
        (-∑ u : MIdx n k, ((soForm (soBracket A (basisMat u)) (dualMat y) : ℝ) : ℂ) •
          (extE x * extE u * extI z))) =
      ∑ u : MIdx n k, ∑ v : MIdx n k, ∑ w : MIdx n k,
        ((-soForm (soBracket (basisMat u) (soBracket A (basisMat v))) (dualMat w) : ℝ) : ℂ) •
          (extE u * extE v * extI w) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [smul_neg, Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib, ← neg_smul]
    calc ∑ y : MIdx n k, ∑ w : MIdx n k, ∑ v : MIdx n k,
          (-(((cUnscaled u y w : ℝ) : ℂ) * ((soForm (soBracket A (basisMat v)) (dualMat y) : ℝ) : ℂ))) •
            (extE u * extE v * extI w)
        = ∑ w : MIdx n k, ∑ y : MIdx n k, ∑ v : MIdx n k,
          (-(((cUnscaled u y w : ℝ) : ℂ) * ((soForm (soBracket A (basisMat v)) (dualMat y) : ℝ) : ℂ))) •
            (extE u * extE v * extI w) := Finset.sum_comm
      _ = ∑ w : MIdx n k, ∑ v : MIdx n k, ∑ y : MIdx n k,
          (-(((cUnscaled u y w : ℝ) : ℂ) * ((soForm (soBracket A (basisMat v)) (dualMat y) : ℝ) : ℂ))) •
            (extE u * extE v * extI w) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ v : MIdx n k, ∑ w : MIdx n k, ∑ y : MIdx n k,
          (-(((cUnscaled u y w : ℝ) : ℂ) * ((soForm (soBracket A (basisMat v)) (dualMat y) : ℝ) : ℂ))) •
            (extE u * extE v * extI w) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
          rw [finset_sum_smul]
          congr 1
          have hparse := soForm_parseval_M_of_zWeight_ne_zero
            (X := soBracket A (basisMat v)) (Y := soBracket (dualMat w) (basisMat u))
            (isSoMat_bracket hA (isSoMat_basisMat v)) (signedW_ne_zero v)
            (soBracket_zMat_of_comm hAz (soBracket_zMat_basisMat v))
          have hR : ∑ y : MIdx n k, cUnscaled u y w * soForm (soBracket A (basisMat v)) (dualMat y) =
              soForm (soBracket (basisMat u) (soBracket A (basisMat v))) (dualMat w) := by
            have hstep : soForm (soBracket (basisMat u) (soBracket A (basisMat v))) (dualMat w) =
                soForm (soBracket A (basisMat v)) (soBracket (dualMat w) (basisMat u)) := by
              rw [soForm_bracket, soForm_symm, soForm_bracket, soForm_symm]
            rw [hstep, hparse]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hc : cUnscaled u y w = soForm (basisMat y) (soBracket (dualMat w) (basisMat u)) := by
              rw [cUnscaled, soForm_bracket, soForm_symm, soForm_bracket, soForm_symm]
            rw [hc, mul_comm]
          rw [← hR, Complex.ofReal_neg, ofReal_finset_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun y _ => by rw [Complex.ofReal_mul]
  have hS3 : (∑ x : MIdx n k, ∑ y : MIdx n k, ∑ z : MIdx n k,
      ((cUnscaled x y z : ℝ) : ℂ) •
        (∑ u : MIdx n k, ((soForm (soBracket A (basisMat z)) (dualMat u) : ℝ) : ℂ) •
          (extE x * extE y * extI u))) =
      ∑ u : MIdx n k, ∑ v : MIdx n k, ∑ w : MIdx n k,
        ((soForm (soBracket A (soBracket (basisMat u) (basisMat v))) (dualMat w) : ℝ) : ℂ) •
          (extE u * extE v * extI w) := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [finset_sum_smul]
    congr 1
    have hparse := soForm_parseval_M_of_zWeight_ne_zero_swap
      (X := soBracket A (dualMat w)) (Y := soBracket (basisMat u) (basisMat v))
      (isSoMat_bracket hA (isSoMat_dualMat w)) (neg_ne_zero.mpr (signedW_ne_zero w))
      (soBracket_zMat_of_comm hAz (soBracket_zMat_dualMat w))
    have hR : ∑ z : MIdx n k, cUnscaled u v z * soForm (soBracket A (basisMat z)) (dualMat w) =
        soForm (soBracket A (soBracket (basisMat u) (basisMat v))) (dualMat w) := by
      have hstep : soForm (soBracket A (soBracket (basisMat u) (basisMat v))) (dualMat w) =
          -soForm (soBracket A (dualMat w)) (soBracket (basisMat u) (basisMat v)) := by
        rw [soBracket_skew A, soForm_neg_left, soForm_bracket, soForm_symm]
      rw [hstep, hparse, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h1 : soForm (soBracket A (basisMat z)) (dualMat w) =
          -soForm (soBracket A (dualMat w)) (basisMat z) := by
        rw [soForm_bracket, soBracket_skew (basisMat z), soForm_neg_right, ← soForm_bracket]
      rw [h1, cUnscaled, soForm_symm (dualMat z)]; ring
    rw [← hR, ofReal_finset_sum]
    refine Finset.sum_congr rfl fun z _ => by rw [Complex.ofReal_mul]
  rw [hS1, hS2, hS3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [← add_smul, ← add_smul]
  have hjac : -soForm (soBracket (soBracket A (basisMat u)) (basisMat v)) (dualMat w) +
      -soForm (soBracket (basisMat u) (soBracket A (basisMat v))) (dualMat w) +
      soForm (soBracket A (soBracket (basisMat u) (basisMat v))) (dualMat w) = 0 := by
    have hj := soBracket_jacobi A (basisMat u) (basisMat v)
    have h0 : soForm (soBracket (soBracket A (basisMat u)) (basisMat v) +
        soBracket (soBracket (basisMat u) (basisMat v)) A +
        soBracket (soBracket (basisMat v) A) (basisMat u)) (dualMat w) = 0 := by
      rw [hj, soForm_zero_left]
    rw [soForm_add_left, soForm_add_left,
      soBracket_skew (soBracket (basisMat u) (basisMat v)) A, soForm_neg_left,
      soBracket_skew (basisMat v) A, soBracket_skew (-(soBracket A (basisMat v))) (basisMat u),
      ← neg_one_smul ℝ (soBracket A (basisMat v)), soBracket_smul_right,
      neg_one_smul, neg_neg] at h0
    linarith
  have hC : ((-soForm (soBracket (soBracket A (basisMat u)) (basisMat v)) (dualMat w) : ℝ) : ℂ) +
      ((-soForm (soBracket (basisMat u) (soBracket A (basisMat v))) (dualMat w) : ℝ) : ℂ) +
      ((soForm (soBracket A (soBracket (basisMat u) (basisMat v))) (dualMat w) : ℝ) : ℂ) = 0 := by
    exact_mod_cast hjac
  rw [hC, zero_smul]

lemma dUnscaled_preserves_inv {n k : ℕ} :
    (∀ v ∈ invSubspace n k, dUnscaled n k v ∈ invSubspace n k) ∧
    (∀ v ∈ invSubspace n k, extAdjoint (dUnscaled n k) v ∈ invSubspace n k) := by
  refine preserves_invSubspace_of_comm (dUnscaled n k) ?_ ?_ ?_
  · intro i
    exact comm_lActionMat_dUnscaled (isSoMat_cartanMat i) (soBracket_zMat_cartan n k i)
  · intro β
    refine comm_lActionMat_dUnscaled (isSoMat_rootMat β.1) ?_
    rw [soBracket_zMat_root, β.2, Nat.cast_zero, zero_smul]
  · intro β
    refine comm_lActionMat_dUnscaled (isSoMat_transpose (isSoMat_rootMat β.1)) ?_
    rw [soBracket_zMat_rootT, β.2, Nat.cast_zero, neg_zero, zero_smul]

lemma extE_mul_extE_neg {ι : Type*} [Fintype ι] [LinearOrder ι] (x y : ι) :
    extE x * extE y = -(extE y * extE x) :=
  eq_neg_of_add_eq_zero_left (extE_anticomm x y)

lemma extI_mul_extI_neg {ι : Type*} [Fintype ι] [LinearOrder ι] (x y : ι) :
    extI x * extI y = -(extI y * extI x) :=
  eq_neg_of_add_eq_zero_left (extI_anticomm x y)

lemma extE_cycle3 {ι : Type*} [Fintype ι] [LinearOrder ι] (x y z : ι) :
    extE y * extE z * extE x = extE x * extE y * extE z := by
  calc extE y * extE z * extE x
      = extE y * (extE z * extE x) := by rw [mul_assoc]
    _ = extE y * -(extE x * extE z) := by rw [extE_mul_extE_neg z x]
    _ = -((extE y * extE x) * extE z) := by rw [end_mul_neg, mul_assoc]
    _ = -(-(extE x * extE y) * extE z) := by rw [extE_mul_extE_neg y x]
    _ = extE x * extE y * extE z := by rw [end_neg_mul, neg_neg]

lemma extE_swap_pairs {ι : Type*} [Fintype ι] [LinearOrder ι] (x y u v : ι) :
    extE x * extE y * extE u * extE v = extE u * extE v * extE x * extE y := by
  have h1 : extE y * extE u * extE v = extE u * extE v * extE y := (extE_cycle3 y u v).symm
  have h2 : extE x * extE u * extE v = extE u * extE v * extE x := (extE_cycle3 x u v).symm
  calc extE x * extE y * extE u * extE v
      = extE x * (extE y * extE u * extE v) := by simp only [mul_assoc]
    _ = extE x * (extE u * extE v * extE y) := by rw [h1]
    _ = (extE x * extE u * extE v) * extE y := by simp only [mul_assoc]
    _ = (extE u * extE v * extE x) * extE y := by rw [h2]

lemma extI_mul_extE_extE {ι : Type*} [Fintype ι] [LinearOrder ι] (z u v : ι) :
    extI z * (extE u * extE v) =
      (if z = u then extE v else 0) - (if z = v then extE u else 0) +
      extE u * extE v * extI z := by
  have hzu : extI z * extE u = (if z = u then (1 : Module.End ℂ (ExtSpace ι)) else 0) - extE u * extI z := by
    have h := extE_extI_anticomm u z
    have hi : (if u = z then (1 : Module.End ℂ (ExtSpace ι)) else 0) = if z = u then 1 else 0 := by
      by_cases h' : z = u
      · subst h'; simp
      · have : u ≠ z := Ne.symm h'; simp [h', this]
    rw [hi] at h; exact eq_sub_of_add_eq' h
  have hzv : extI z * extE v = (if z = v then (1 : Module.End ℂ (ExtSpace ι)) else 0) - extE v * extI z := by
    have h := extE_extI_anticomm v z
    have hi : (if v = z then (1 : Module.End ℂ (ExtSpace ι)) else 0) = if z = v then 1 else 0 := by
      by_cases h' : z = v
      · subst h'; simp
      · have : v ≠ z := Ne.symm h'; simp [h', this]
    rw [hi] at h; exact eq_sub_of_add_eq' h
  have ht1 : (if z = u then (1 : Module.End ℂ (ExtSpace ι)) else 0) * extE v =
      if z = u then extE v else 0 := by split_ifs <;> simp
  have ht2 : extE u * (if z = v then (1 : Module.End ℂ (ExtSpace ι)) else 0) =
      if z = v then extE u else 0 := by split_ifs <;> simp
  calc extI z * (extE u * extE v)
      = (extI z * extE u) * extE v := by rw [mul_assoc]
    _ = ((if z = u then 1 else 0) - extE u * extI z) * extE v := by rw [hzu]
    _ = (if z = u then extE v else 0) - extE u * (extI z * extE v) := by
          rw [end_sub_mul, ht1, mul_assoc]
    _ = (if z = u then extE v else 0) - extE u * ((if z = v then 1 else 0) - extE v * extI z) := by
          rw [hzv]
    _ = (if z = u then extE v else 0) - ((if z = v then extE u else 0) - extE u * extE v * extI z) := by
          rw [end_mul_sub, ht2, ← mul_assoc]
    _ = (if z = u then extE v else 0) - (if z = v then extE u else 0) + extE u * extE v * extI z := by
          rw [sub_sub_eq_add_sub, add_sub_right_comm]

/-- `dUnscaled² = 0` on the `l`-invariant subspace `C = (⋀ m*)^l`. -/
lemma dUnscaled_sq_on_inv {n k : ℕ} {v : ExtSpace (MIdx n k)} (hv : v ∈ invSubspace n k) :
    dUnscaled n k (dUnscaled n k v) = 0 := by
  let S : Module.End ℂ (ExtSpace (MIdx n k)) :=
    ∑ x : MIdx n k, ∑ y : MIdx n k, ∑ z : MIdx n k,
      ((cUnscaled x y z : ℝ) : ℂ) • (extE x * extE y * extI z)
  suffices hS2 : (S * S) v = 0 by
    have hd : dUnscaled n k * dUnscaled n k = ((1 / 4 : ℂ)) • (S * S) := by
      unfold dUnscaled
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1; ring
    change (dUnscaled n k * dUnscaled n k) v = 0
    rw [hd, LinearMap.smul_apply, hS2, smul_zero]
  -- Expand `S * S` using `extI_mul_extE_extE`:
  have hexp : S * S =
      (∑ x : MIdx n k, ∑ y : MIdx n k, ∑ z : MIdx n k,
        ∑ u : MIdx n k, ∑ v' : MIdx n k, ∑ w : MIdx n k,
          (((cUnscaled x y z : ℝ) : ℂ) * ((cUnscaled u v' w : ℝ) : ℂ)) •
            (extE x * extE y * ((if z = u then extE v' else 0) - (if z = v' then extE u else 0)) * extI w)) +
      (∑ x : MIdx n k, ∑ y : MIdx n k, ∑ z : MIdx n k,
        ∑ u : MIdx n k, ∑ v' : MIdx n k, ∑ w : MIdx n k,
          (((cUnscaled x y z : ℝ) : ℂ) * ((cUnscaled u v' w : ℝ) : ℂ)) •
            (extE x * extE y * extE u * extE v' * extI z * extI w)) := by
    simp_rw [S, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← smul_add]
    congr 1
    have hm : (extE x * extE y * extI z) * (extE u * extE v' * extI w) =
        extE x * extE y * (extI z * (extE u * extE v')) * extI w := by simp only [mul_assoc]
    rw [hm, extI_mul_extE_extE, mul_add, add_mul]
    simp only [mul_assoc]
  -- The second (4-creation, 2-annihilation) sum `Q` satisfies `Q = -Q`, hence `Q = 0`!
  have hQ0 : ∑ x : MIdx n k, ∑ y : MIdx n k, ∑ z : MIdx n k,
      ∑ u : MIdx n k, ∑ v' : MIdx n k, ∑ w : MIdx n k,
        (((cUnscaled x y z : ℝ) : ℂ) * ((cUnscaled u v' w : ℝ) : ℂ)) •
          (extE x * extE y * extE u * extE v' * extI z * extI w) = 0 := by
    set Q : Module.End ℂ (ExtSpace (MIdx n k)) :=
      ∑ x : MIdx n k, ∑ y : MIdx n k, ∑ z : MIdx n k,
        ∑ u : MIdx n k, ∑ v' : MIdx n k, ∑ w : MIdx n k,
          (((cUnscaled x y z : ℝ) : ℂ) * ((cUnscaled u v' w : ℝ) : ℂ)) •
            (extE x * extE y * extE u * extE v' * extI z * extI w)
    have hneg : Q = -Q := by
      let F : (MIdx n k × MIdx n k × MIdx n k) → (MIdx n k × MIdx n k × MIdx n k) →
          Module.End ℂ (ExtSpace (MIdx n k)) :=
        fun p q => (((cUnscaled p.1 p.2.1 p.2.2 : ℝ) : ℂ) * ((cUnscaled q.1 q.2.1 q.2.2 : ℝ) : ℂ)) •
          (extE p.1 * extE p.2.1 * extE q.1 * extE q.2.1 * extI p.2.2 * extI q.2.2)
      have hQF : Q = ∑ p : MIdx n k × MIdx n k × MIdx n k,
          ∑ q : MIdx n k × MIdx n k × MIdx n k, F p q := by
        simp only [Q, F, Fintype.sum_prod_type]
      rw [hQF]
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [F]
      have hswap_op : extE q.1 * extE q.2.1 * extE p.1 * extE p.2.1 * extI q.2.2 * extI p.2.2 =
          -(extE p.1 * extE p.2.1 * extE q.1 * extE q.2.1 * extI p.2.2 * extI q.2.2) := by
        calc extE q.1 * extE q.2.1 * extE p.1 * extE p.2.1 * extI q.2.2 * extI p.2.2
            = (extE p.1 * extE p.2.1 * extE q.1 * extE q.2.1) * (extI q.2.2 * extI p.2.2) := by
                rw [extE_swap_pairs q.1 q.2.1 p.1 p.2.1, mul_assoc]
          _ = (extE p.1 * extE p.2.1 * extE q.1 * extE q.2.1) * -(extI p.2.2 * extI q.2.2) := by
                rw [extI_mul_extI_neg q.2.2 p.2.2]
          _ = -(extE p.1 * extE p.2.1 * extE q.1 * extE q.2.1 * extI p.2.2 * extI q.2.2) := by
                rw [end_mul_neg]; simp only [mul_assoc]
      rw [mul_comm ((cUnscaled q.1 q.2.1 q.2.2 : ℝ) : ℂ), hswap_op, smul_neg]
    have h2 : (2 : ℂ) • Q = 0 := by
      have : (2 : ℂ) • Q = Q + Q := two_smul ℂ Q
      rw [this]
      conv_lhs => arg 2; rw [hneg]
      exact add_neg_cancel Q
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    exact (smul_eq_zero.mp h2).resolve_left h2ne
  -- Collapse the first sum into `2 • ∑ x, y, v', w, (∑ z, c(x,y,z) * c(z,v',w)) • (e_x e_y e_{v'} i_w)`.
  have hFirst : (∑ x : MIdx n k, ∑ y : MIdx n k, ∑ z : MIdx n k,
      ∑ u : MIdx n k, ∑ v' : MIdx n k, ∑ w : MIdx n k,
        (((cUnscaled x y z : ℝ) : ℂ) * ((cUnscaled u v' w : ℝ) : ℂ)) •
          (extE x * extE y * ((if z = u then extE v' else 0) - (if z = v' then extE u else 0)) * extI w)) =
      (2 : ℂ) • ∑ x : MIdx n k, ∑ y : MIdx n k, ∑ v' : MIdx n k, ∑ w : MIdx n k,
        ((∑ z : MIdx n k, cUnscaled x y z * cUnscaled z v' w : ℝ) : ℂ) •
          (extE x * extE y * extE v' * extI w) := by
    rw [two_smul]
    simp_rw [end_mul_sub, end_sub_mul, end_smul_sub, ← end_sum_sub]
    have hA : (∑ x : MIdx n k, ∑ y : MIdx n k, ∑ z : MIdx n k,
        ∑ u : MIdx n k, ∑ v' : MIdx n k, ∑ w : MIdx n k,
          (((cUnscaled x y z : ℝ) : ℂ) * ((cUnscaled u v' w : ℝ) : ℂ)) •
            (extE x * extE y * (if z = u then extE v' else 0) * extI w)) =
        ∑ x : MIdx n k, ∑ y : MIdx n k, ∑ v' : MIdx n k, ∑ w : MIdx n k,
          ((∑ z : MIdx n k, cUnscaled x y z * cUnscaled z v' w : ℝ) : ℂ) •
            (extE x * extE y * extE v' * extI w) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hcollapse : ∀ z : MIdx n k,
          (∑ u : MIdx n k, ∑ v' : MIdx n k, ∑ w : MIdx n k,
            (((cUnscaled x y z : ℝ) : ℂ) * ((cUnscaled u v' w : ℝ) : ℂ)) •
              (extE x * extE y * (if z = u then extE v' else 0) * extI w)) =
          ∑ v' : MIdx n k, ∑ w : MIdx n k,
            (((cUnscaled x y z : ℝ) : ℂ) * ((cUnscaled z v' w : ℝ) : ℂ)) •
              (extE x * extE y * extE v' * extI w) := by
        intro z
        rw [Finset.sum_eq_single z]
        · simp
        · intro u _ huz
          have hzu : z ≠ u := Ne.symm huz
          simp [hzu]
        · intro h; exact (h (Finset.mem_univ z)).elim
      simp_rw [hcollapse]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [finset_sum_smul, ofReal_finset_sum]
      congr 1; refine Finset.sum_congr rfl fun z _ => by rw [Complex.ofReal_mul]
    have hB : (∑ x : MIdx n k, ∑ y : MIdx n k, ∑ z : MIdx n k,
        ∑ u : MIdx n k, ∑ v' : MIdx n k, ∑ w : MIdx n k,
          (((cUnscaled x y z : ℝ) : ℂ) * ((cUnscaled u v' w : ℝ) : ℂ)) •
            (extE x * extE y * (if z = v' then extE u else 0) * extI w)) =
        -(∑ x : MIdx n k, ∑ y : MIdx n k, ∑ v' : MIdx n k, ∑ w : MIdx n k,
          ((∑ z : MIdx n k, cUnscaled x y z * cUnscaled z v' w : ℝ) : ℂ) •
            (extE x * extE y * extE v' * extI w)) := by
      rw [← hA, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v' _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [cUnscaled_skew v' u w, Complex.ofReal_neg, mul_neg, end_neg_smul, neg_neg]
    rw [hA, hB, sub_neg_eq_add]
  rw [hexp, hQ0, add_zero, hFirst, LinearMap.smul_apply]
  suffices hMain : (∑ x : MIdx n k, ∑ y : MIdx n k, ∑ v' : MIdx n k, ∑ w : MIdx n k,
      ((∑ z : MIdx n k, cUnscaled x y z * cUnscaled z v' w : ℝ) : ℂ) •
        (extE x * extE y * extE v' * extI w)) v = 0 by
    rw [hMain, smul_zero]
  -- Apply `soForm_parseval_M` to `∑ z, c(x,y,z) * c(z,v',w)`.
  have hparse_c : ∀ x y v' w : MIdx n k,
      ∑ z : MIdx n k, cUnscaled x y z * cUnscaled z v' w =
        soForm (soBracket (soBracket (basisMat x) (basisMat y)) (basisMat v')) (dualMat w) -
        (∑ i : Fin n, soForm (soBracket (basisMat x) (basisMat y)) (cartanMat i) *
            soForm (soBracket (cartanMat i) (basisMat v')) (dualMat w)) -
        (∑ β : PhiJ n k, soForm (soBracket (basisMat x) (basisMat y)) (rootMat β.1)ᵀ *
            soForm (soBracket (rootMat β.1) (basisMat v')) (dualMat w)) -
        (∑ β : PhiJ n k, soForm (soBracket (basisMat x) (basisMat y)) (rootMat β.1) *
            soForm (soBracket (rootMat β.1)ᵀ (basisMat v')) (dualMat w)) := by
    intro x y v' w
    have hp := soForm_parseval_M (n := n) (k := k)
      (X := soBracket (basisMat x) (basisMat y)) (Y := soBracket (basisMat v') (dualMat w))
      (isSoMat_bracket (isSoMat_basisMat x) (isSoMat_basisMat y))
    have hL : soForm (soBracket (basisMat x) (basisMat y)) (soBracket (basisMat v') (dualMat w)) =
        soForm (soBracket (soBracket (basisMat x) (basisMat y)) (basisMat v')) (dualMat w) :=
      (soForm_bracket _ _ _).symm
    have hM : ∑ z : MIdx n k, soForm (soBracket (basisMat x) (basisMat y)) (dualMat z) *
        soForm (basisMat z) (soBracket (basisMat v') (dualMat w)) =
        ∑ z : MIdx n k, cUnscaled x y z * cUnscaled z v' w :=
      Finset.sum_congr rfl fun z _ => congrArg (cUnscaled x y z * ·) (soForm_bracket _ _ _).symm
    have hH : ∑ i : Fin n, soForm (soBracket (basisMat x) (basisMat y)) (cartanMat i) *
        soForm (cartanMat i) (soBracket (basisMat v') (dualMat w)) =
        ∑ i : Fin n, soForm (soBracket (basisMat x) (basisMat y)) (cartanMat i) *
          soForm (soBracket (cartanMat i) (basisMat v')) (dualMat w) :=
      Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (soForm_bracket _ _ _).symm
    have hP : ∑ β : PhiJ n k, soForm (soBracket (basisMat x) (basisMat y)) (rootMat β.1)ᵀ *
        soForm (rootMat β.1) (soBracket (basisMat v') (dualMat w)) =
        ∑ β : PhiJ n k, soForm (soBracket (basisMat x) (basisMat y)) (rootMat β.1)ᵀ *
          soForm (soBracket (rootMat β.1) (basisMat v')) (dualMat w) :=
      Finset.sum_congr rfl fun β _ => congrArg (_ * ·) (soForm_bracket _ _ _).symm
    have hN : ∑ β : PhiJ n k, soForm (soBracket (basisMat x) (basisMat y)) (rootMat β.1) *
        soForm (rootMat β.1)ᵀ (soBracket (basisMat v') (dualMat w)) =
        ∑ β : PhiJ n k, soForm (soBracket (basisMat x) (basisMat y)) (rootMat β.1) *
          soForm (soBracket (rootMat β.1)ᵀ (basisMat v')) (dualMat w) :=
      Finset.sum_congr rfl fun β _ => congrArg (_ * ·) (soForm_bracket _ _ _).symm
    rw [hL, hM, hH, hP, hN] at hp
    linarith
  -- Step A: The Jacobi term vanishes identically (even before applying to `v`)!
  have hJac0 : ∀ w : MIdx n k,
      ∑ x : MIdx n k, ∑ y : MIdx n k, ∑ v' : MIdx n k,
        ((soForm (soBracket (soBracket (basisMat x) (basisMat y)) (basisMat v')) (dualMat w) : ℝ) : ℂ) •
          (extE x * extE y * extE v') = 0 := by
    intro w
    set J : Module.End ℂ (ExtSpace (MIdx n k)) :=
      ∑ x : MIdx n k, ∑ y : MIdx n k, ∑ v' : MIdx n k,
        ((soForm (soBracket (soBracket (basisMat x) (basisMat y)) (basisMat v')) (dualMat w) : ℝ) : ℂ) •
          (extE x * extE y * extE v')
    have hshift : ∀ f : MIdx n k → MIdx n k → MIdx n k → Module.End ℂ (ExtSpace (MIdx n k)),
        (∑ a : MIdx n k, ∑ b : MIdx n k, ∑ c : MIdx n k, f a b c) =
        ∑ a : MIdx n k, ∑ b : MIdx n k, ∑ c : MIdx n k, f c a b := by
      intro f
      calc ∑ a, ∑ b, ∑ c, f a b c
          = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
        _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ c, f c a b := rfl
    have hC1 : J = ∑ x : MIdx n k, ∑ y : MIdx n k, ∑ v' : MIdx n k,
        ((soForm (soBracket (soBracket (basisMat v') (basisMat x)) (basisMat y)) (dualMat w) : ℝ) : ℂ) •
          (extE x * extE y * extE v') := by
      dsimp only [J]
      rw [hshift (fun a b c =>
        ((soForm (soBracket (soBracket (basisMat a) (basisMat b)) (basisMat c)) (dualMat w) : ℝ) : ℂ) •
          (extE a * extE b * extE c))]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun v' _ => ?_
      rw [← extE_cycle3 v' x y]
    have hC2 : J = ∑ x : MIdx n k, ∑ y : MIdx n k, ∑ v' : MIdx n k,
        ((soForm (soBracket (soBracket (basisMat y) (basisMat v')) (basisMat x)) (dualMat w) : ℝ) : ℂ) •
          (extE x * extE y * extE v') := by
      rw [hC1, hshift (fun a b c =>
        ((soForm (soBracket (soBracket (basisMat c) (basisMat a)) (basisMat b)) (dualMat w) : ℝ) : ℂ) •
          (extE a * extE b * extE c))]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun v' _ => ?_
      rw [← extE_cycle3 v' x y]
    have h3J : (3 : ℂ) • J = 0 := by
      have h3 : (3 : ℂ) • J = J + J + J := by
        have : (3 : ℂ) = 1 + 1 + 1 := by norm_num
        rw [this, add_smul, add_smul, one_smul]
      rw [h3]
      conv_lhs => arg 1; arg 2; rw [hC2]
      conv_lhs => arg 2; rw [hC1]
      simp only [J]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun v' _ => ?_
      rw [← add_smul, ← add_smul]
      have hj : soForm (soBracket (soBracket (basisMat x) (basisMat y)) (basisMat v')) (dualMat w) +
          soForm (soBracket (soBracket (basisMat y) (basisMat v')) (basisMat x)) (dualMat w) +
          soForm (soBracket (soBracket (basisMat v') (basisMat x)) (basisMat y)) (dualMat w) = 0 := by
        rw [← soForm_add_left, ← soForm_add_left, soBracket_jacobi, soForm_zero_left]
      have hjC : ((soForm (soBracket (soBracket (basisMat x) (basisMat y)) (basisMat v')) (dualMat w) : ℝ) : ℂ) +
          ((soForm (soBracket (soBracket (basisMat y) (basisMat v')) (basisMat x)) (dualMat w) : ℝ) : ℂ) +
          ((soForm (soBracket (soBracket (basisMat v') (basisMat x)) (basisMat y)) (dualMat w) : ℝ) : ℂ) = 0 := by
        exact_mod_cast hj
      rw [hjC, zero_smul]
    have h3ne : (3 : ℂ) ≠ 0 := by norm_num
    exact (smul_eq_zero.mp h3J).resolve_left h3ne
  -- Step B: Helper showing `∑ x,y,v',w, B([X_x,X_y], B_mat) * B([A_mat, X_{v'}], X_wᵀ) • (e_x e_y e_{v'} i_w) v = 0`
  -- whenever `lActionMat A_mat v = 0`!
  have hFactor : ∀ (Bmat Amat : SoMat n), lActionMat Amat v = 0 →
      (∑ x : MIdx n k, ∑ y : MIdx n k, ∑ v' : MIdx n k, ∑ w : MIdx n k,
        (((soForm (soBracket (basisMat x) (basisMat y)) Bmat *
           soForm (soBracket Amat (basisMat v')) (dualMat w)) : ℝ) : ℂ) •
          (extE x * extE y * extE v' * extI w)) v = 0 := by
    intro Bmat Amat hAv
    have hfac : (∑ x : MIdx n k, ∑ y : MIdx n k, ∑ v' : MIdx n k, ∑ w : MIdx n k,
        (((soForm (soBracket (basisMat x) (basisMat y)) Bmat *
           soForm (soBracket Amat (basisMat v')) (dualMat w)) : ℝ) : ℂ) •
          (extE x * extE y * extE v' * extI w)) =
        (∑ x : MIdx n k, ∑ y : MIdx n k,
          ((soForm (soBracket (basisMat x) (basisMat y)) Bmat : ℝ) : ℂ) • (extE x * extE y)) *
        (-lActionMat Amat) := by
      unfold lActionMat
      rw [neg_neg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.ofReal_mul, mul_assoc]
    rw [hfac, Module.End.mul_apply, LinearMap.neg_apply, hAv, neg_zero, map_zero]
  -- Combine `hparse_c`, `hJac0`, and `hFactor`!
  rw [mem_invSubspace_iff] at hv
  simp_rw [hparse_c, Complex.ofReal_sub, end_sub_smul, ← end_sum_sub]
  simp only [LinearMap.sub_apply]
  have hT1 : (∑ x : MIdx n k, ∑ y : MIdx n k, ∑ v' : MIdx n k, ∑ w : MIdx n k,
      ((soForm (soBracket (soBracket (basisMat x) (basisMat y)) (basisMat v')) (dualMat w) : ℝ) : ℂ) •
        (extE x * extE y * extE v' * extI w)) = 0 := by
    have hsw : (∑ x : MIdx n k, ∑ y : MIdx n k, ∑ v' : MIdx n k, ∑ w : MIdx n k,
        ((soForm (soBracket (soBracket (basisMat x) (basisMat y)) (basisMat v')) (dualMat w) : ℝ) : ℂ) •
          (extE x * extE y * extE v' * extI w)) =
        ∑ w : MIdx n k,
          (∑ x : MIdx n k, ∑ y : MIdx n k, ∑ v' : MIdx n k,
            ((soForm (soBracket (soBracket (basisMat x) (basisMat y)) (basisMat v')) (dualMat w) : ℝ) : ℂ) •
              (extE x * extE y * extE v')) * extI w := by
      calc _ = ∑ x, ∑ y, ∑ w, ∑ v', _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x, ∑ w, ∑ y, ∑ v', _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ w, ∑ x, ∑ y, ∑ v', _ := Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun w _ => ?_
              simp_rw [Finset.sum_mul, smul_mul_assoc]
    rw [hsw]
    refine Finset.sum_eq_zero fun w _ => by rw [hJac0 w, zero_mul]
  have hSumFactor : ∀ {ι : Type} [Fintype ι] (Bmat Amat : ι → SoMat n),
      (∀ i : ι, lActionMat (Amat i) v = 0) →
      (∑ x : MIdx n k, ∑ y : MIdx n k, ∑ v' : MIdx n k, ∑ w : MIdx n k,
        ((∑ i : ι, soForm (soBracket (basisMat x) (basisMat y)) (Bmat i) *
            soForm (soBracket (Amat i) (basisMat v')) (dualMat w) : ℝ) : ℂ) •
          (extE x * extE y * extE v' * extI w)) v = 0 := by
    intro ι _ Bmat Amat hAv
    have hsw : (∑ x : MIdx n k, ∑ y : MIdx n k, ∑ v' : MIdx n k, ∑ w : MIdx n k,
        ((∑ i : ι, soForm (soBracket (basisMat x) (basisMat y)) (Bmat i) *
            soForm (soBracket (Amat i) (basisMat v')) (dualMat w) : ℝ) : ℂ) •
          (extE x * extE y * extE v' * extI w)) =
        ∑ i : ι, ∑ x : MIdx n k, ∑ y : MIdx n k, ∑ v' : MIdx n k, ∑ w : MIdx n k,
          (((soForm (soBracket (basisMat x) (basisMat y)) (Bmat i) *
            soForm (soBracket (Amat i) (basisMat v')) (dualMat w)) : ℝ) : ℂ) •
            (extE x * extE y * extE v' * extI w) := by
      simp_rw [ofReal_finset_sum, ← finset_sum_smul]
      calc _ = ∑ x, ∑ y, ∑ v', ∑ i, ∑ w, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x, ∑ y, ∑ i, ∑ v', ∑ w, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x, ∑ i, ∑ y, ∑ v', ∑ w, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i, ∑ x, ∑ y, ∑ v', ∑ w, _ := Finset.sum_comm
    rw [hsw, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => hFactor (Bmat i) (Amat i) (hAv i)
  have hH0 := hSumFactor (ι := Fin n) (fun i => cartanMat i) (fun i => cartanMat i) hv.1
  have hP0 := hSumFactor (ι := PhiJ n k) (fun β => (rootMat β.1)ᵀ) (fun β => rootMat β.1) hv.2.1
  have hN0 := hSumFactor (ι := PhiJ n k) (fun β => rootMat β.1) (fun β => (rootMat β.1)ᵀ) hv.2.2
  rw [hT1, LinearMap.zero_apply, hH0, hP0, hN0]
  simp

end RelativeCEComplex

section KahlerRescaling

/-- Positive `ad(z)`-weight `w_a = α_a(z) ∈ {1, 2}` on `PhiU n k`. -/
def wPos {n k : ℕ} (a : PhiU n k) : ℝ := (zWeight n k a.1 : ℝ)

/-- Square root `s_a = √(α_a(z)) > 0`. -/
noncomputable def sPos {n k : ℕ} (a : PhiU n k) : ℝ := Real.sqrt (wPos a)

lemma wPos_pos {n k : ℕ} (a : PhiU n k) : 0 < wPos a := by
  unfold wPos
  exact Nat.cast_pos.mpr a.2

lemma sPos_pos {n k : ℕ} (a : PhiU n k) : 0 < sPos a :=
  Real.sqrt_pos.mpr (wPos_pos a)

lemma sPos_ne_zero {n k : ℕ} (a : PhiU n k) : sPos a ≠ 0 :=
  ne_of_gt (sPos_pos a)

lemma sPos_mul_self {n k : ℕ} (a : PhiU n k) : sPos a * sPos a = wPos a :=
  Real.mul_self_sqrt (le_of_lt (wPos_pos a))

/-- Positive weight on `MIdx n k`: `wM (.pos a) = wM (.neg a) = wPos a`. -/
def wM {n k : ℕ} : MIdx n k → ℝ
  | .pos a => wPos a
  | .neg a => wPos a

/-- Square root `sM x = √(wM x) > 0` on `MIdx n k`. -/
noncomputable def sM {n k : ℕ} (x : MIdx n k) : ℝ := Real.sqrt (wM x)

lemma sM_pos {n k : ℕ} (a : PhiU n k) : sM (MIdx.pos a) = sPos a := rfl
lemma sM_neg {n k : ℕ} (a : PhiU n k) : sM (MIdx.neg a) = sPos a := rfl

lemma sM_gt_zero {n k : ℕ} (x : MIdx n k) : 0 < sM x := by
  cases x with
  | pos a => exact sPos_pos a
  | neg a => exact sPos_pos a

lemma sM_ne_zero {n k : ℕ} (x : MIdx n k) : sM x ≠ 0 :=
  ne_of_gt (sM_gt_zero x)

lemma sM_complex_ne_zero {n k : ℕ} (x : MIdx n k) : ((sM x : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (sM_ne_zero x)

lemma wM_eq_of_signedW_eq {n k : ℕ} {x y : MIdx n k} (h : signedW x = signedW y) :
    wM x = wM y := by
  cases x with
  | pos a =>
    cases y with
    | pos b => exact h
    | neg b =>
      have ha := wPos_pos a; have hb := wPos_pos b
      simp only [signedW] at h; unfold wPos at ha hb; linarith
  | neg a =>
    cases y with
    | pos b =>
      have ha := wPos_pos a; have hb := wPos_pos b
      simp only [signedW] at h; unfold wPos at ha hb; linarith
    | neg b =>
      simp only [signedW] at h; simp only [wM, wPos]; linarith

/-- Diagonal Kähler rescaling isomorphism `Φ : ExtSpace (MIdx n k) ≃ₗ[ℂ] ExtSpace (MIdx n k)`,
`(Φ f) S = (∏ x ∈ S, sM(x)⁻¹) * f S`. -/
noncomputable def kahlerScale (n k : ℕ) :
    ExtSpace (MIdx n k) ≃ₗ[ℂ] ExtSpace (MIdx n k) where
  toFun f S := (∏ x ∈ S, ((sM x : ℝ) : ℂ)⁻¹) * f S
  map_add' f g := by ext S; simp [mul_add]
  map_smul' c f := by ext S; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  invFun f S := (∏ x ∈ S, ((sM x : ℝ) : ℂ)) * f S
  left_inv f := by
    ext S
    dsimp only
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : ∏ x ∈ S, ((sM x : ℝ) : ℂ) * ((sM x : ℝ) : ℂ)⁻¹ = 1 :=
      Finset.prod_eq_one fun x _ => mul_inv_cancel₀ (sM_complex_ne_zero x)
    rw [h1, one_mul]
  right_inv f := by
    ext S
    dsimp only
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : ∏ x ∈ S, ((sM x : ℝ) : ℂ)⁻¹ * ((sM x : ℝ) : ℂ) = 1 :=
      Finset.prod_eq_one fun x _ => inv_mul_cancel₀ (sM_complex_ne_zero x)
    rw [h1, one_mul]

lemma kahlerScale_extE {n k : ℕ} (x : MIdx n k) (f : ExtSpace (MIdx n k)) :
    kahlerScale n k (extE x f) = ((sM x : ℝ) : ℂ)⁻¹ • extE x (kahlerScale n k f) := by
  ext S
  simp only [kahlerScale, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, extE,
    Pi.smul_apply, smul_eq_mul]
  split_ifs with hxS
  · rw [← Finset.mul_prod_erase S (fun u => ((sM u : ℝ) : ℂ)⁻¹) hxS]
    ring
  · ring

lemma kahlerScale_extI {n k : ℕ} (x : MIdx n k) (f : ExtSpace (MIdx n k)) :
    kahlerScale n k (extI x f) = ((sM x : ℝ) : ℂ) • extI x (kahlerScale n k f) := by
  ext S
  simp only [kahlerScale, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, extI,
    Pi.smul_apply, smul_eq_mul]
  split_ifs with hxS
  · ring
  · rw [Finset.prod_insert hxS]
    have hinv : ((sM x : ℝ) : ℂ) * ((sM x : ℝ) : ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ (sM_complex_ne_zero x)
    calc (∏ u ∈ S, ((sM u : ℝ) : ℂ)⁻¹) * (extSign x S * f (insert x S))
        = (((sM x : ℝ) : ℂ) * ((sM x : ℝ) : ℂ)⁻¹) *
            ((∏ u ∈ S, ((sM u : ℝ) : ℂ)⁻¹) * (extSign x S * f (insert x S))) := by
              rw [hinv, one_mul]
      _ = ((sM x : ℝ) : ℂ) * (extSign x S * (((sM x : ℝ) : ℂ)⁻¹ *
            (∏ u ∈ S, ((sM u : ℝ) : ℂ)⁻¹) * f (insert x S))) := by ring

lemma kahlerScale_lActionMat {n k : ℕ} {A : SoMat n} (hAz : soBracket (zMat n k) A = 0)
    (f : ExtSpace (MIdx n k)) :
    kahlerScale n k (lActionMat A f) = lActionMat A (kahlerScale n k f) := by
  simp only [lActionMat, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_neg, map_sum, map_smul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h0 : soForm (soBracket A (basisMat x)) (dualMat y) = 0
  · simp [h0]
  · have hw : signedW x = signedW y := by
      have hc := weight_conservation (by rw [hAz]; exact (zero_smul ℝ _).symm)
        (soBracket_zMat_basisMat x) (soBracket_zMat_dualMat y) h0
      linarith
    have hs : sM x = sM y := congrArg Real.sqrt (wM_eq_of_signedW_eq hw)
    rw [Module.End.mul_apply, kahlerScale_extE, kahlerScale_extI, map_smul, smul_smul, smul_smul,
      hs, mul_assoc, inv_mul_cancel₀ (sM_complex_ne_zero y), mul_one, Module.End.mul_apply]

lemma kahlerScale_mem_invSubspace {n k : ℕ} {f : ExtSpace (MIdx n k)} :
    kahlerScale n k f ∈ invSubspace n k ↔ f ∈ invSubspace n k := by
  have hcomm : ∀ A : SoMat n, soBracket (zMat n k) A = 0 →
      (lActionMat (n := n) (k := k) A (kahlerScale n k f) = 0 ↔ lActionMat A f = 0) := by
    intro A hAz
    rw [← kahlerScale_lActionMat hAz]
    exact (kahlerScale n k).map_eq_zero_iff
  simp only [mem_invSubspace_iff]
  refine and_congr (forall_congr' fun i => hcomm _ (soBracket_zMat_cartan n k i))
    (and_congr (forall_congr' fun β => hcomm _ (by rw [soBracket_zMat_root, β.2]; simp))
      (forall_congr' fun β => hcomm _ (by rw [soBracket_zMat_rootT, β.2]; simp)))

lemma kahlerScale_mem_degSubspace {n k r : ℕ} {f : ExtSpace (MIdx n k)} :
    kahlerScale n k f ∈ degSubspace r ↔ f ∈ degSubspace r := by
  constructor
  · intro hf S hS
    have h0 := hf S hS
    simp only [kahlerScale, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at h0
    have hprod : ∏ x ∈ S, ((sM x : ℝ) : ℂ)⁻¹ ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x _ => inv_ne_zero (sM_complex_ne_zero x)
    exact (mul_eq_zero.mp h0).resolve_left hprod
  · intro hf S hS
    simp only [kahlerScale, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hf S hS, mul_zero]

lemma kahlerScale_mem_invDeg {n k r : ℕ} {f : ExtSpace (MIdx n k)} :
    kahlerScale n k f ∈ invDeg n k r ↔ f ∈ invDeg n k r := by
  simp only [invDeg, Submodule.mem_inf, kahlerScale_mem_invSubspace, kahlerScale_mem_degSubspace]

/-- Kähler-rescaled structure constants `c_K(x, y, z) = (sM z / (sM x * sM y)) * cUnscaled x y z`. -/
noncomputable def cKahler {n k : ℕ} (x y z : MIdx n k) : ℝ :=
  (sM z / (sM x * sM y)) * cUnscaled x y z

/-- Kähler-rescaled relative Chevalley–Eilenberg differential `d_K = Φ ∘ d_unscaled ∘ Φ⁻¹`. -/
noncomputable def dKahler (n k : ℕ) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  (-(1 / 2 : ℂ)) • ∑ x : MIdx n k, ∑ y : MIdx n k, ∑ z : MIdx n k,
    ((cKahler x y z : ℝ) : ℂ) • (extE x * extE y * extI z)

lemma kahlerScale_dUnscaled {n k : ℕ} (f : ExtSpace (MIdx n k)) :
    kahlerScale n k (dUnscaled n k f) = dKahler n k (kahlerScale n k f) := by
  simp only [dUnscaled, dKahler, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  refine congrArg (fun u => (-(1 / 2 : ℂ)) • u) ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  rw [mul_assoc, Module.End.mul_apply, Module.End.mul_apply, kahlerScale_extE, kahlerScale_extE,
    map_smul, kahlerScale_extI, map_smul, map_smul, smul_smul, smul_smul, smul_smul]
  refine congrArg (fun c : ℂ => c • (extE x (extE y (extI z (kahlerScale n k f))))) ?_
  simp only [cKahler, Complex.ofReal_mul, Complex.ofReal_div]
  ring

lemma dKahler_maps_deg {n k : ℕ} (r : ℕ) {v : ExtSpace (MIdx n k)} (hv : v ∈ degSubspace r) :
    dKahler n k v ∈ degSubspace (r + 1) := by
  have hterm : ∀ x y z : MIdx n k, (extE x * extE y * extI z) v ∈ degSubspace (r + 1) := by
    intro x y z
    cases r with
    | zero =>
      rw [Module.End.mul_apply, extI_deg_zero z hv, map_zero]
      exact Submodule.zero_mem _
    | succ r =>
      rw [mul_assoc, Module.End.mul_apply, Module.End.mul_apply]
      exact extE_maps_deg x (r + 1) (extE_maps_deg y r (extI_maps_deg z r hv))
  simp only [dKahler, LinearMap.smul_apply, LinearMap.sum_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ =>
    Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (hterm x y z))

lemma extAdjoint_dKahler_maps_deg {n k : ℕ} (r : ℕ) {v : ExtSpace (MIdx n k)}
    (hv : v ∈ degSubspace (r + 1)) :
    extAdjoint (dKahler n k) v ∈ degSubspace r := by
  have hadj : extAdjoint (dKahler n k) =
      (-(1 / 2 : ℂ)) • ∑ x : MIdx n k, ∑ y : MIdx n k, ∑ z : MIdx n k,
        ((cKahler x y z : ℝ) : ℂ) • (extE z * extI y * extI x) := by
    unfold dKahler
    rw [extAdjoint_smul, extAdjoint_sum]
    have hsc : star (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
      simp only [Complex.star_def, map_neg, map_div₀, map_one, map_ofNat]
    rw [hsc]
    refine congrArg ((-(1 / 2 : ℂ)) • ·) ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [extAdjoint_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [extAdjoint_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [extAdjoint_smul, Complex.star_def, Complex.conj_ofReal, extAdjoint_mul, extAdjoint_mul,
      extAdjoint_extI, extAdjoint_extE, extAdjoint_extE, mul_assoc]
  rw [hadj]
  have hterm : ∀ x y z : MIdx n k, (extE z * extI y * extI x) v ∈ degSubspace r := by
    intro x y z
    cases r with
    | zero =>
      rw [mul_assoc, Module.End.mul_apply, Module.End.mul_apply,
        extI_deg_zero y (extI_maps_deg x 0 hv), map_zero]
      exact Submodule.zero_mem _
    | succ r =>
      rw [mul_assoc, Module.End.mul_apply, Module.End.mul_apply]
      exact extE_maps_deg z r (extI_maps_deg y r (extI_maps_deg x (r + 1) hv))
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ =>
    Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (hterm x y z))

lemma extAdjoint_dKahler_deg_zero {n k : ℕ} {v : ExtSpace (MIdx n k)} (hv : v ∈ degSubspace 0) :
    extAdjoint (dKahler n k) v = 0 := by
  have hadj : extAdjoint (dKahler n k) =
      (-(1 / 2 : ℂ)) • ∑ x : MIdx n k, ∑ y : MIdx n k, ∑ z : MIdx n k,
        ((cKahler x y z : ℝ) : ℂ) • (extE z * extI y * extI x) := by
    unfold dKahler
    rw [extAdjoint_smul, extAdjoint_sum]
    have hsc : star (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
      simp only [Complex.star_def, map_neg, map_div₀, map_one, map_ofNat]
    rw [hsc]
    refine congrArg ((-(1 / 2 : ℂ)) • ·) ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [extAdjoint_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [extAdjoint_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [extAdjoint_smul, Complex.star_def, Complex.conj_ofReal, extAdjoint_mul, extAdjoint_mul,
      extAdjoint_extI, extAdjoint_extE, extAdjoint_extE, mul_assoc]
  rw [hadj]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  have h0 : ∀ x y z : MIdx n k, (extE z * extI y * extI x) v = 0 := by
    intro x y z
    rw [mul_assoc, Module.End.mul_apply, Module.End.mul_apply, extI_deg_zero x hv, map_zero,
      map_zero]
  simp [h0]

lemma comm_lActionMat_dKahler {n k : ℕ} {A : SoMat n}
    (hA : IsSoMat A) (hAz : soBracket (zMat n k) A = 0) :
    lActionMat (n := n) (k := k) A * dKahler n k =
      dKahler n k * lActionMat (n := n) (k := k) A := by
  apply LinearMap.ext
  intro v
  have hv := (kahlerScale n k).apply_symm_apply v
  set u := (kahlerScale n k).symm v
  have h1 : (lActionMat (n := n) (k := k) A * dKahler n k) v =
      kahlerScale n k ((lActionMat (n := n) (k := k) A * dUnscaled n k) u) := by
    rw [← hv, Module.End.mul_apply, Module.End.mul_apply, ← kahlerScale_dUnscaled,
      ← kahlerScale_lActionMat hAz]
  have h2 : (dKahler n k * lActionMat (n := n) (k := k) A) v =
      kahlerScale n k ((dUnscaled n k * lActionMat (n := n) (k := k) A) u) := by
    rw [← hv, Module.End.mul_apply, Module.End.mul_apply, ← kahlerScale_lActionMat hAz,
      ← kahlerScale_dUnscaled]
  rw [h1, h2, comm_lActionMat_dUnscaled hA hAz]

lemma dKahler_preserves_inv {n k : ℕ} :
    (∀ v ∈ invSubspace n k, dKahler n k v ∈ invSubspace n k) ∧
    (∀ v ∈ invSubspace n k, extAdjoint (dKahler n k) v ∈ invSubspace n k) := by
  refine preserves_invSubspace_of_comm (dKahler n k) ?_ ?_ ?_
  · intro i
    exact comm_lActionMat_dKahler (isSoMat_cartanMat i) (soBracket_zMat_cartan n k i)
  · intro β
    refine comm_lActionMat_dKahler (isSoMat_rootMat β.1) ?_
    rw [soBracket_zMat_root, β.2, Nat.cast_zero, zero_smul]
  · intro β
    refine comm_lActionMat_dKahler (isSoMat_transpose (isSoMat_rootMat β.1)) ?_
    rw [soBracket_zMat_rootT, β.2, Nat.cast_zero, neg_zero, zero_smul]

lemma dKahler_sq_on_inv {n k : ℕ} {v : ExtSpace (MIdx n k)} (hv : v ∈ invSubspace n k) :
    dKahler n k (dKahler n k v) = 0 := by
  set u := (kahlerScale n k).symm v
  have hv_eq : kahlerScale n k u = v := (kahlerScale n k).apply_symm_apply v
  have hu : u ∈ invSubspace n k := kahlerScale_mem_invSubspace.mp (hv_eq.symm ▸ hv)
  rw [← hv_eq, ← kahlerScale_dUnscaled, ← kahlerScale_dUnscaled, dUnscaled_sq_on_inv hu, map_zero]

/-- `dKahler` and `dUnscaled` have identical Betti numbers on `invDeg n k` (intertwined by the
invertible diagonal map `kahlerScale n k`). -/
lemma cochainBetti_dKahler_eq_dUnscaled (n k r : ℕ) :
    cochainBetti (invDeg n k) (dKahler n k) r = cochainBetti (invDeg n k) (dUnscaled n k) r := by
  have hZ : Module.finrank ℂ ↥(cochainZ (invDeg n k) (dKahler n k) r) =
      Module.finrank ℂ ↥(cochainZ (invDeg n k) (dUnscaled n k) r) := by
    refine LinearEquiv.finrank_eq
      { toFun := fun x => ⟨(kahlerScale n k).symm x.1, ?_⟩
        invFun := fun x => ⟨kahlerScale n k x.1, ?_⟩
        map_add' := fun a b => Subtype.ext (map_add _ _ _)
        map_smul' := fun c a => Subtype.ext (map_smul _ _ _)
        left_inv := fun a => Subtype.ext ((kahlerScale n k).apply_symm_apply a.1)
        right_inv := fun a => Subtype.ext ((kahlerScale n k).symm_apply_apply a.1) }
    · rcases x.2 with ⟨hdeg, hker⟩
      refine ⟨kahlerScale_mem_invDeg.mp (by simpa using hdeg), ?_⟩
      change dKahler n k x.1 = 0 at hker
      change dUnscaled n k ((kahlerScale n k).symm x.1) = 0
      have h := kahlerScale_dUnscaled ((kahlerScale n k).symm x.1)
      rw [(kahlerScale n k).apply_symm_apply, hker] at h
      exact (kahlerScale n k).map_eq_zero_iff.mp h
    · rcases x.2 with ⟨hdeg, hker⟩
      refine ⟨kahlerScale_mem_invDeg.mpr hdeg, ?_⟩
      change dUnscaled n k x.1 = 0 at hker
      change dKahler n k (kahlerScale n k x.1) = 0
      rw [← kahlerScale_dUnscaled, hker, map_zero]
  have hB : Module.finrank ℂ ↥(cochainB (invDeg n k) (dKahler n k) r) =
      Module.finrank ℂ ↥(cochainB (invDeg n k) (dUnscaled n k) r) := by
    cases r with
    | zero => rw [cochainB, cochainB]
    | succ r =>
      refine LinearEquiv.finrank_eq
        { toFun := fun x => ⟨(kahlerScale n k).symm x.1, ?_⟩
          invFun := fun x => ⟨kahlerScale n k x.1, ?_⟩
          map_add' := fun a b => Subtype.ext (map_add _ _ _)
          map_smul' := fun c a => Subtype.ext (map_smul _ _ _)
          left_inv := fun a => Subtype.ext ((kahlerScale n k).apply_symm_apply a.1)
          right_inv := fun a => Subtype.ext ((kahlerScale n k).symm_apply_apply a.1) }
      · rcases x.2 with ⟨y, hy, hyx⟩
        refine ⟨(kahlerScale n k).symm y,
          kahlerScale_mem_invDeg.mp (by rw [(kahlerScale n k).apply_symm_apply]; exact hy), ?_⟩
        apply (kahlerScale n k).injective
        rw [kahlerScale_dUnscaled, (kahlerScale n k).apply_symm_apply,
          (kahlerScale n k).apply_symm_apply, hyx]
      · rcases x.2 with ⟨y, hy, hyx⟩
        refine ⟨kahlerScale n k y, kahlerScale_mem_invDeg.mpr hy, ?_⟩
        rw [← kahlerScale_dUnscaled, hyx]
  unfold cochainBetti
  rw [hZ, hB]

/-- Holomorphic differential `∂ = ∂₁ + ∂₂` of bidegree `(+1, 0)`. -/
noncomputable def del1 (n k : ℕ) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  (-(1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
    (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eP a * eP b * iP c)

noncomputable def del2 (n k : ℕ) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
    (((sPos c / (sPos a * sPos b)) * fConst a c b : ℝ) : ℂ) • (eP a * eM b * iM c)

noncomputable def delOp (n k : ℕ) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  del1 n k + del2 n k

/-- Antiholomorphic differential `∂̄ = ∂̄₁ + ∂̄₂` of bidegree `(0, +1)`. -/
noncomputable def delBar1 (n k : ℕ) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  ((1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
    (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eM a * eM b * iM c)

noncomputable def delBar2 (n k : ℕ) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
    (((sPos c / (sPos a * sPos b)) * fConst b c a : ℝ) : ℂ) • (eP a * eM b * iP c)

noncomputable def delBarOp (n k : ℕ) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  delBar1 n k + delBar2 n k

/-- Exact splitting `dKahler = ∂ + ∂̄`. -/
lemma dKahler_eq_del_add_delBar (n k : ℕ) :
    dKahler n k = delOp n k + delBarOp n k := by
  unfold dKahler delOp delBarOp del1 del2 delBar1 delBar2
  -- Expand the three nested `∑ : MIdx n k` into 8 sums over `PhiU n k`.
  simp_rw [sum_mIdx, Finset.sum_add_distrib]
  -- Simplify each of the 8 blocks:
  have hPPP : (-(1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
      ((cKahler (MIdx.pos a) (MIdx.pos b) (MIdx.pos c) : ℝ) : ℂ) •
        (extE (MIdx.pos a) * extE (MIdx.pos b) * extI (MIdx.pos c)) =
      (-(1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eP a * eP b * iP c) := by
    rfl
  have hPPN : ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
      ((cKahler (MIdx.pos a) (MIdx.pos b) (MIdx.neg c) : ℝ) : ℂ) •
        (extE (MIdx.pos a) * extE (MIdx.pos b) * extI (MIdx.neg c)) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    simp [cKahler, cUnscaled_pos_pos_neg]
  have hNNP : ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
      ((cKahler (MIdx.neg a) (MIdx.neg b) (MIdx.pos c) : ℝ) : ℂ) •
        (extE (MIdx.neg a) * extE (MIdx.neg b) * extI (MIdx.pos c)) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    simp [cKahler, cUnscaled_neg_neg_pos]
  have hNNN : (-(1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
      ((cKahler (MIdx.neg a) (MIdx.neg b) (MIdx.neg c) : ℝ) : ℂ) •
        (extE (MIdx.neg a) * extE (MIdx.neg b) * extI (MIdx.neg c)) =
      ((1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eM a * eM b * iM c) := by
    simp_rw [cKahler, sM_neg, cUnscaled_neg_neg_neg, mul_neg, Complex.ofReal_neg, end_neg_smul,
      Finset.sum_neg_distrib, smul_neg, ← end_neg_smul, neg_neg]
    rfl
  have hPNN_eq_NPN :
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        ((cKahler (MIdx.neg a) (MIdx.pos b) (MIdx.neg c) : ℝ) : ℂ) •
          (extE (MIdx.neg a) * extE (MIdx.pos b) * extI (MIdx.neg c))) =
      ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        ((cKahler (MIdx.pos a) (MIdx.neg b) (MIdx.neg c) : ℝ) : ℂ) •
          (extE (MIdx.pos a) * extE (MIdx.neg b) * extI (MIdx.neg c)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    have hc : cKahler (MIdx.neg b) (MIdx.pos a) (MIdx.neg c) =
        -cKahler (MIdx.pos a) (MIdx.neg b) (MIdx.neg c) := by
      simp only [cKahler, sM_pos, sM_neg, cUnscaled_skew (MIdx.neg b) (MIdx.pos a)]
      ring
    rw [hc, Complex.ofReal_neg, extE_mul_extE_neg (MIdx.neg b) (MIdx.pos a), end_neg_mul,
      smul_neg, end_neg_smul, neg_neg]
  have hPNP_eq_NPP :
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        ((cKahler (MIdx.neg a) (MIdx.pos b) (MIdx.pos c) : ℝ) : ℂ) •
          (extE (MIdx.neg a) * extE (MIdx.pos b) * extI (MIdx.pos c))) =
      ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        ((cKahler (MIdx.pos a) (MIdx.neg b) (MIdx.pos c) : ℝ) : ℂ) •
          (extE (MIdx.pos a) * extE (MIdx.neg b) * extI (MIdx.pos c)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    have hc : cKahler (MIdx.neg b) (MIdx.pos a) (MIdx.pos c) =
        -cKahler (MIdx.pos a) (MIdx.neg b) (MIdx.pos c) := by
      simp only [cKahler, sM_pos, sM_neg, cUnscaled_skew (MIdx.neg b) (MIdx.pos a)]
      ring
    rw [hc, Complex.ofReal_neg, extE_mul_extE_neg (MIdx.neg b) (MIdx.pos a), end_neg_mul,
      smul_neg, end_neg_smul, neg_neg]
  have hPNN : (-(1 / 2 : ℂ)) •
      ((∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        ((cKahler (MIdx.pos a) (MIdx.neg b) (MIdx.neg c) : ℝ) : ℂ) •
          (extE (MIdx.pos a) * extE (MIdx.neg b) * extI (MIdx.neg c))) +
       (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        ((cKahler (MIdx.pos a) (MIdx.neg b) (MIdx.neg c) : ℝ) : ℂ) •
          (extE (MIdx.pos a) * extE (MIdx.neg b) * extI (MIdx.neg c)))) =
      ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        (((sPos c / (sPos a * sPos b)) * fConst a c b : ℝ) : ℂ) • (eP a * eM b * iM c) := by
    rw [← two_smul ℂ, smul_smul]
    have h1 : (-(1 / 2 : ℂ)) * 2 = -1 := by ring
    rw [h1, neg_one_smul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [cKahler, sM_pos, sM_neg, cUnscaled_pos_neg_neg, mul_neg, Complex.ofReal_neg,
      end_neg_smul, neg_neg, eP, eM, iM]
  have hPNP : (-(1 / 2 : ℂ)) •
      ((∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        ((cKahler (MIdx.pos a) (MIdx.neg b) (MIdx.pos c) : ℝ) : ℂ) •
          (extE (MIdx.pos a) * extE (MIdx.neg b) * extI (MIdx.pos c))) +
       (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        ((cKahler (MIdx.pos a) (MIdx.neg b) (MIdx.pos c) : ℝ) : ℂ) •
          (extE (MIdx.pos a) * extE (MIdx.neg b) * extI (MIdx.pos c)))) =
      ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        (((sPos c / (sPos a * sPos b)) * fConst b c a : ℝ) : ℂ) • (eP a * eM b * iP c) := by
    rw [← two_smul ℂ, smul_smul]
    have h1 : (-(1 / 2 : ℂ)) * 2 = -1 := by ring
    rw [h1, neg_one_smul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [cKahler, sM_pos, sM_neg, cUnscaled_pos_neg_pos, mul_neg, Complex.ofReal_neg,
      end_neg_smul, neg_neg, eP, eM, iP]
  rw [hPPN, hNNP, hPNN_eq_NPN, hPNP_eq_NPP]
  simp only [add_zero, zero_add, smul_add]
  rw [hPPP, hNNN]
  -- Group the matching pairs:
  have hre :
      (-(1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eP a * eP b * iP c) +
      ((-(1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          ((cKahler (MIdx.pos a) (MIdx.neg b) (MIdx.pos c) : ℝ) : ℂ) •
            (extE (MIdx.pos a) * extE (MIdx.neg b) * extI (MIdx.pos c)) +
       (-(1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          ((cKahler (MIdx.pos a) (MIdx.neg b) (MIdx.neg c) : ℝ) : ℂ) •
            (extE (MIdx.pos a) * extE (MIdx.neg b) * extI (MIdx.neg c))) +
      (((-(1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          ((cKahler (MIdx.pos a) (MIdx.neg b) (MIdx.pos c) : ℝ) : ℂ) •
            (extE (MIdx.pos a) * extE (MIdx.neg b) * extI (MIdx.pos c)) +
        (-(1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          ((cKahler (MIdx.pos a) (MIdx.neg b) (MIdx.neg c) : ℝ) : ℂ) •
            (extE (MIdx.pos a) * extE (MIdx.neg b) * extI (MIdx.neg c))) +
       ((1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eM a * eM b * iM c)) =
      ((-(1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eP a * eP b * iP c) +
       ((-(1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          ((cKahler (MIdx.pos a) (MIdx.neg b) (MIdx.neg c) : ℝ) : ℂ) •
            (extE (MIdx.pos a) * extE (MIdx.neg b) * extI (MIdx.neg c)) +
        (-(1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          ((cKahler (MIdx.pos a) (MIdx.neg b) (MIdx.neg c) : ℝ) : ℂ) •
            (extE (MIdx.pos a) * extE (MIdx.neg b) * extI (MIdx.neg c)))) +
      (((1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eM a * eM b * iM c) +
       ((-(1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          ((cKahler (MIdx.pos a) (MIdx.neg b) (MIdx.pos c) : ℝ) : ℂ) •
            (extE (MIdx.pos a) * extE (MIdx.neg b) * extI (MIdx.pos c)) +
        (-(1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          ((cKahler (MIdx.pos a) (MIdx.neg b) (MIdx.pos c) : ℝ) : ℂ) •
            (extE (MIdx.pos a) * extE (MIdx.neg b) * extI (MIdx.pos c)))) := by abel
  rw [smul_add] at hPNN hPNP
  rw [hre, hPNN, hPNP]

/-- Bidegree projection `(bidegProj p q f) S = f S` if `S` has `p` pos and `q` neg elements, else `0`. -/
def bidegProj {n k : ℕ} (p q : ℕ) : Module.End ℂ (ExtSpace (MIdx n k)) where
  toFun f S :=
    if (S.filter (fun x => x.isPos = true)).card = p ∧
       (S.filter (fun x => x.isNeg = true)).card = q
    then f S else 0
  map_add' f g := by ext S; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by ext S; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

lemma bidegProj_mem {n k : ℕ} (p q : ℕ) (f : ExtSpace (MIdx n k)) :
    bidegProj p q f ∈ bidegSubspace p q := by
  intro S hS
  simp only [bidegProj, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · rcases hS with h1 | h2
    · exact (h1 h.1).elim
    · exact (h2 h.2).elim
  · rfl

lemma sum_bidegProj {n k : ℕ} (f : ExtSpace (MIdx n k)) :
    ∑ p ∈ Finset.range (Fintype.card (MIdx n k) + 1),
      ∑ q ∈ Finset.range (Fintype.card (MIdx n k) + 1), bidegProj p q f = f := by
  ext S
  simp only [Finset.sum_apply, bidegProj, LinearMap.coe_mk, AddHom.coe_mk]
  set p0 := (S.filter (fun x => x.isPos = true)).card
  set q0 := (S.filter (fun x => x.isNeg = true)).card
  have hp0 : p0 ∈ Finset.range (Fintype.card (MIdx n k) + 1) := by
    rw [Finset.mem_range]
    have h1 : p0 ≤ S.card := Finset.card_filter_le _ _
    have h2 : S.card ≤ Fintype.card (MIdx n k) := Finset.card_le_univ S
    omega
  have hq0 : q0 ∈ Finset.range (Fintype.card (MIdx n k) + 1) := by
    rw [Finset.mem_range]
    have h1 : q0 ≤ S.card := Finset.card_filter_le _ _
    have h2 : S.card ≤ Fintype.card (MIdx n k) := Finset.card_le_univ S
    omega
  rw [Finset.sum_eq_single p0, Finset.sum_eq_single q0]
  · simp [p0, q0]
  · intro q _ hq; simp [p0, q0, Ne.symm hq]
  · intro h; exact (h hq0).elim
  · intro p _ hp
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [p0, Ne.symm hp]
  · intro h; exact (h hp0).elim

lemma eP_maps_bideg {n k : ℕ} (a : PhiU n k) (p q : ℕ)
    {v : ExtSpace (MIdx n k)} (hv : v ∈ bidegSubspace p q) :
    eP a v ∈ bidegSubspace (p + 1) q := by
  intro S hS
  simp only [eP, extE, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with haS
  · have hpos : ((S.erase (MIdx.pos a)).filter (fun x => x.isPos = true)).card + 1 =
        (S.filter (fun x => x.isPos = true)).card := by
      have heq : (S.erase (MIdx.pos a)).filter (fun x => x.isPos = true) =
          (S.filter (fun x => x.isPos = true)).erase (MIdx.pos a) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [heq]
      exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨haS, rfl⟩)
    have hneg : ((S.erase (MIdx.pos a)).filter (fun x => x.isNeg = true)).card =
        (S.filter (fun x => x.isNeg = true)).card := by
      congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · exact fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩
      · refine fun ⟨h1, h2⟩ => ⟨⟨?_, h1⟩, h2⟩
        rintro rfl; simp [MIdx.isNeg] at h2
    have h' : ((S.erase (MIdx.pos a)).filter (fun x => x.isPos = true)).card ≠ p ∨
        ((S.erase (MIdx.pos a)).filter (fun x => x.isNeg = true)).card ≠ q := by
      rcases hS with h1 | h2
      · left; omega
      · right; omega
    rw [hv _ h', mul_zero]
  · rfl

lemma eM_maps_bideg {n k : ℕ} (a : PhiU n k) (p q : ℕ)
    {v : ExtSpace (MIdx n k)} (hv : v ∈ bidegSubspace p q) :
    eM a v ∈ bidegSubspace p (q + 1) := by
  intro S hS
  simp only [eM, extE, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with haS
  · have hneg : ((S.erase (MIdx.neg a)).filter (fun x => x.isNeg = true)).card + 1 =
        (S.filter (fun x => x.isNeg = true)).card := by
      have heq : (S.erase (MIdx.neg a)).filter (fun x => x.isNeg = true) =
          (S.filter (fun x => x.isNeg = true)).erase (MIdx.neg a) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [heq]
      exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨haS, rfl⟩)
    have hpos : ((S.erase (MIdx.neg a)).filter (fun x => x.isPos = true)).card =
        (S.filter (fun x => x.isPos = true)).card := by
      congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · exact fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩
      · refine fun ⟨h1, h2⟩ => ⟨⟨?_, h1⟩, h2⟩
        rintro rfl; simp [MIdx.isPos] at h2
    have h' : ((S.erase (MIdx.neg a)).filter (fun x => x.isPos = true)).card ≠ p ∨
        ((S.erase (MIdx.neg a)).filter (fun x => x.isNeg = true)).card ≠ q := by
      rcases hS with h1 | h2
      · left; omega
      · right; omega
    rw [hv _ h', mul_zero]
  · rfl

lemma iP_maps_bideg {n k : ℕ} (a : PhiU n k) (p q : ℕ)
    {v : ExtSpace (MIdx n k)} (hv : v ∈ bidegSubspace (p + 1) q) :
    iP a v ∈ bidegSubspace p q := by
  intro S hS
  simp only [iP, extI, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with haS
  · rfl
  · have hpos : ((insert (MIdx.pos a) S).filter (fun x => x.isPos = true)).card =
        (S.filter (fun x => x.isPos = true)).card + 1 := by
      have heq : (insert (MIdx.pos a) S).filter (fun x => x.isPos = true) =
          insert (MIdx.pos a) (S.filter (fun x => x.isPos = true)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hp⟩
          · left; rfl
          · right; exact ⟨hx, hp⟩
        · rintro (rfl | ⟨hx, hp⟩)
          · exact ⟨Or.inl rfl, rfl⟩
          · exact ⟨Or.inr hx, hp⟩
      rw [heq, Finset.card_insert_of_notMem (by simp [haS])]
    have hneg : ((insert (MIdx.pos a) S).filter (fun x => x.isNeg = true)).card =
        (S.filter (fun x => x.isNeg = true)).card := by
      congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hn⟩
        · simp [MIdx.isNeg] at hn
        · exact ⟨hx, hn⟩
      · exact fun ⟨hx, hn⟩ => ⟨Or.inr hx, hn⟩
    have h' : ((insert (MIdx.pos a) S).filter (fun x => x.isPos = true)).card ≠ p + 1 ∨
        ((insert (MIdx.pos a) S).filter (fun x => x.isNeg = true)).card ≠ q := by
      rcases hS with h1 | h2
      · left; omega
      · right; omega
    rw [hv _ h', mul_zero]

lemma iP_bideg_zero {n k : ℕ} (a : PhiU n k) (q : ℕ)
    {v : ExtSpace (MIdx n k)} (hv : v ∈ bidegSubspace 0 q) :
    iP a v = 0 := by
  ext S
  simp only [iP, extI, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  split_ifs with haS
  · rfl
  · have hpos : ((insert (MIdx.pos a) S).filter (fun x => x.isPos = true)).card ≠ 0 := by
      have hmem : MIdx.pos a ∈ (insert (MIdx.pos a) S).filter (fun x => x.isPos = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, rfl⟩
      exact Finset.card_ne_zero.mpr ⟨MIdx.pos a, hmem⟩
    rw [hv _ (Or.inl hpos), mul_zero]

lemma iM_maps_bideg {n k : ℕ} (a : PhiU n k) (p q : ℕ)
    {v : ExtSpace (MIdx n k)} (hv : v ∈ bidegSubspace p (q + 1)) :
    iM a v ∈ bidegSubspace p q := by
  intro S hS
  simp only [iM, extI, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with haS
  · rfl
  · have hneg : ((insert (MIdx.neg a) S).filter (fun x => x.isNeg = true)).card =
        (S.filter (fun x => x.isNeg = true)).card + 1 := by
      have heq : (insert (MIdx.neg a) S).filter (fun x => x.isNeg = true) =
          insert (MIdx.neg a) (S.filter (fun x => x.isNeg = true)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hn⟩
          · left; rfl
          · right; exact ⟨hx, hn⟩
        · rintro (rfl | ⟨hx, hn⟩)
          · exact ⟨Or.inl rfl, rfl⟩
          · exact ⟨Or.inr hx, hn⟩
      rw [heq, Finset.card_insert_of_notMem (by simp [haS])]
    have hpos : ((insert (MIdx.neg a) S).filter (fun x => x.isPos = true)).card =
        (S.filter (fun x => x.isPos = true)).card := by
      congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hp⟩
        · simp [MIdx.isPos] at hp
        · exact ⟨hx, hp⟩
      · exact fun ⟨hx, hp⟩ => ⟨Or.inr hx, hp⟩
    have h' : ((insert (MIdx.neg a) S).filter (fun x => x.isPos = true)).card ≠ p ∨
        ((insert (MIdx.neg a) S).filter (fun x => x.isNeg = true)).card ≠ q + 1 := by
      rcases hS with h1 | h2
      · left; omega
      · right; omega
    rw [hv _ h', mul_zero]

lemma iM_bideg_zero {n k : ℕ} (a : PhiU n k) (p : ℕ)
    {v : ExtSpace (MIdx n k)} (hv : v ∈ bidegSubspace p 0) :
    iM a v = 0 := by
  ext S
  simp only [iM, extI, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  split_ifs with haS
  · rfl
  · have hneg : ((insert (MIdx.neg a) S).filter (fun x => x.isNeg = true)).card ≠ 0 := by
      have hmem : MIdx.neg a ∈ (insert (MIdx.neg a) S).filter (fun x => x.isNeg = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, rfl⟩
      exact Finset.card_ne_zero.mpr ⟨MIdx.neg a, hmem⟩
    rw [hv _ (Or.inr hneg), mul_zero]

lemma delOp_maps_bideg {n k : ℕ} (p q : ℕ) {v : ExtSpace (MIdx n k)}
    (hv : v ∈ bidegSubspace p q) : delOp n k v ∈ bidegSubspace (p + 1) q := by
  simp only [delOp, del1, del2, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ =>
    Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_))
    (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_)
  · cases p with
    | zero =>
      rw [mul_assoc, Module.End.mul_apply, Module.End.mul_apply, iP_bideg_zero c q hv,
        map_zero, map_zero]
      exact Submodule.zero_mem _
    | succ p =>
      rw [mul_assoc, Module.End.mul_apply, Module.End.mul_apply]
      exact eP_maps_bideg a (p + 1) q (eP_maps_bideg b p q (iP_maps_bideg c p q hv))
  · cases q with
    | zero =>
      rw [mul_assoc, Module.End.mul_apply, Module.End.mul_apply, iM_bideg_zero c p hv,
        map_zero, map_zero]
      exact Submodule.zero_mem _
    | succ q =>
      rw [mul_assoc, Module.End.mul_apply, Module.End.mul_apply]
      exact eP_maps_bideg a p (q + 1) (eM_maps_bideg b p q (iM_maps_bideg c p q hv))

lemma delBarOp_maps_bideg {n k : ℕ} (p q : ℕ) {v : ExtSpace (MIdx n k)}
    (hv : v ∈ bidegSubspace p q) : delBarOp n k v ∈ bidegSubspace p (q + 1) := by
  simp only [delBarOp, delBar1, delBar2, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ =>
    Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_))
    (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_)
  · cases q with
    | zero =>
      rw [mul_assoc, Module.End.mul_apply, Module.End.mul_apply, iM_bideg_zero c p hv,
        map_zero, map_zero]
      exact Submodule.zero_mem _
    | succ q =>
      rw [mul_assoc, Module.End.mul_apply, Module.End.mul_apply]
      exact eM_maps_bideg a p (q + 1) (eM_maps_bideg b p q (iM_maps_bideg c p q hv))
  · cases p with
    | zero =>
      rw [mul_assoc, Module.End.mul_apply, Module.End.mul_apply, iP_bideg_zero c q hv,
        map_zero, map_zero]
      exact Submodule.zero_mem _
    | succ p =>
      rw [mul_assoc, Module.End.mul_apply, Module.End.mul_apply]
      exact eP_maps_bideg a p (q + 1) (eM_maps_bideg b p q (iP_maps_bideg c p q hv))

lemma lActionMat_maps_bideg {n k : ℕ} {A : SoMat n} (hAz : soBracket (zMat n k) A = 0)
    (p q : ℕ) {v : ExtSpace (MIdx n k)} (hv : v ∈ bidegSubspace p q) :
    lActionMat A v ∈ bidegSubspace p q := by
  simp only [lActionMat, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ => ?_)
  by_cases h0 : soForm (soBracket A (basisMat x)) (dualMat y) = 0
  · simp [h0]
  · refine Submodule.smul_mem _ _ ?_
    have hw : signedW x = signedW y := by
      have hc := weight_conservation (by rw [hAz]; exact (zero_smul ℝ _).symm)
        (soBracket_zMat_basisMat x) (soBracket_zMat_dualMat y) h0
      linarith
    cases x with
    | pos a =>
      cases y with
      | pos b =>
        cases p with
        | zero =>
          change (eP a * iP b) v ∈ bidegSubspace 0 q
          rw [Module.End.mul_apply, iP_bideg_zero b q hv, map_zero]
          exact Submodule.zero_mem _
        | succ p =>
          exact eP_maps_bideg a p q (iP_maps_bideg b p q hv)
      | neg b =>
        have ha := wPos_pos a; have hb := wPos_pos b
        simp only [signedW] at hw; unfold wPos at ha hb; linarith
    | neg a =>
      cases y with
      | pos b =>
        have ha := wPos_pos a; have hb := wPos_pos b
        simp only [signedW] at hw; unfold wPos at ha hb; linarith
      | neg b =>
        cases q with
        | zero =>
          change (eM a * iM b) v ∈ bidegSubspace p 0
          rw [Module.End.mul_apply, iM_bideg_zero b p hv, map_zero]
          exact Submodule.zero_mem _
        | succ q =>
          exact eM_maps_bideg a p q (iM_maps_bideg b p q hv)

lemma bidegProj_comm_lActionMat {n k : ℕ} {A : SoMat n} (hAz : soBracket (zMat n k) A = 0)
    (p q : ℕ) (v : ExtSpace (MIdx n k)) :
    lActionMat A (bidegProj p q v) = bidegProj p q (lActionMat A v) := by
  have hv := (sum_bidegProj v).symm
  conv_rhs => rw [hv]
  ext S
  change lActionMat A (bidegProj p q v) S =
    if (S.filter (fun x => x.isPos = true)).card = p ∧
       (S.filter (fun x => x.isNeg = true)).card = q
    then (lActionMat A (∑ p' ∈ Finset.range (Fintype.card (MIdx n k) + 1),
      ∑ q' ∈ Finset.range (Fintype.card (MIdx n k) + 1), bidegProj p' q' v)) S else 0
  simp_rw [map_sum]
  simp only [Finset.sum_apply]
  by_cases hS : (S.filter (fun x => x.isPos = true)).card = p ∧
      (S.filter (fun x => x.isNeg = true)).card = q
  · simp only [hS, and_self, ite_true]
    have hp : p ∈ Finset.range (Fintype.card (MIdx n k) + 1) := by
      rw [Finset.mem_range, ← hS.1]
      have h1 := Finset.card_filter_le S (fun x => x.isPos = true)
      have h2 := Finset.card_le_univ S
      omega
    have hq : q ∈ Finset.range (Fintype.card (MIdx n k) + 1) := by
      rw [Finset.mem_range, ← hS.2]
      have h1 := Finset.card_filter_le S (fun x => x.isNeg = true)
      have h2 := Finset.card_le_univ S
      omega
    rw [Finset.sum_eq_single p, Finset.sum_eq_single q]
    · intro q' _ hq'
      have hmem := lActionMat_maps_bideg hAz p q' (bidegProj_mem p q' v)
      exact hmem S (Or.inr (by omega))
    · intro h; exact (h hq).elim
    · intro p' _ hp'
      refine Finset.sum_eq_zero fun q' _ => ?_
      have hmem := lActionMat_maps_bideg hAz p' q' (bidegProj_mem p' q' v)
      exact hmem S (Or.inl (by omega))
    · intro h; exact (h hp).elim
  · simp only [hS, ite_false]
    have hmem := lActionMat_maps_bideg hAz p q (bidegProj_mem p q v)
    have hne : (S.filter (fun x => x.isPos = true)).card ≠ p ∨
        (S.filter (fun x => x.isNeg = true)).card ≠ q := by
      by_cases h1 : (S.filter (fun x => x.isPos = true)).card = p
      · exact Or.inr fun h2 => hS ⟨h1, h2⟩
      · exact Or.inl h1
    exact hmem S hne

lemma bidegProj_mem_invSubspace {n k : ℕ} (p q : ℕ) {v : ExtSpace (MIdx n k)}
    (hv : v ∈ invSubspace n k) : bidegProj p q v ∈ invSubspace n k := by
  rw [mem_invSubspace_iff] at hv ⊢
  refine ⟨fun i => ?_, fun β => ?_, fun β => ?_⟩
  · rw [bidegProj_comm_lActionMat (soBracket_zMat_cartan n k i), hv.1 i, map_zero]
  · rw [bidegProj_comm_lActionMat (by rw [soBracket_zMat_root, β.2]; simp), hv.2.1 β, map_zero]
  · rw [bidegProj_comm_lActionMat (by rw [soBracket_zMat_rootT, β.2]; simp), hv.2.2 β, map_zero]

/-- On `invSubspace n k`, `∂² = 0` and `∂̄² = 0`. -/
lemma delOp_sq_and_delBarOp_sq_on_inv {n k : ℕ} {v : ExtSpace (MIdx n k)}
    (hv : v ∈ invSubspace n k) :
    delOp n k (delOp n k v) = 0 ∧ delBarOp n k (delBarOp n k v) = 0 := by
  have hcomp : ∀ p q : ℕ,
      delOp n k (delOp n k (bidegProj p q v)) = 0 ∧
      delBarOp n k (delBarOp n k (bidegProj p q v)) = 0 := by
    intro p q
    set u := bidegProj p q v
    have hu_inv : u ∈ invSubspace n k := bidegProj_mem_invSubspace p q hv
    have hu_bi : u ∈ bidegSubspace p q := bidegProj_mem p q v
    have hd2 : dKahler n k (dKahler n k u) = 0 := dKahler_sq_on_inv hu_inv
    rw [dKahler_eq_del_add_delBar] at hd2
    simp only [LinearMap.add_apply, map_add] at hd2
    have h1 : delOp n k (delOp n k u) ∈ bidegSubspace (p + 2) q :=
      delOp_maps_bideg (p + 1) q (delOp_maps_bideg p q hu_bi)
    have h2 : delOp n k (delBarOp n k u) ∈ bidegSubspace (p + 1) (q + 1) :=
      delOp_maps_bideg p (q + 1) (delBarOp_maps_bideg p q hu_bi)
    have h3 : delBarOp n k (delOp n k u) ∈ bidegSubspace (p + 1) (q + 1) :=
      delBarOp_maps_bideg (p + 1) q (delOp_maps_bideg p q hu_bi)
    have h4 : delBarOp n k (delBarOp n k u) ∈ bidegSubspace p (q + 2) :=
      delBarOp_maps_bideg p (q + 1) (delBarOp_maps_bideg p q hu_bi)
    constructor
    · ext S
      by_cases hS : (S.filter (fun x => x.isPos = true)).card = p + 2 ∧
          (S.filter (fun x => x.isNeg = true)).card = q
      · have h0 := congrFun hd2 S
        simp only [Pi.add_apply, Pi.zero_apply] at h0
        rw [h2 S (Or.inl (by omega)), h3 S (Or.inl (by omega)), h4 S (Or.inl (by omega))] at h0
        simpa using h0
      · exact h1 S (by
          by_cases h1' : (S.filter (fun x => x.isPos = true)).card = p + 2
          · exact Or.inr fun h2' => hS ⟨h1', h2'⟩
          · exact Or.inl h1')
    · ext S
      by_cases hS : (S.filter (fun x => x.isPos = true)).card = p ∧
          (S.filter (fun x => x.isNeg = true)).card = q + 2
      · have h0 := congrFun hd2 S
        simp only [Pi.add_apply, Pi.zero_apply] at h0
        rw [h1 S (Or.inl (by omega)), h2 S (Or.inl (by omega)), h3 S (Or.inl (by omega))] at h0
        simpa using h0
      · exact h4 S (by
          by_cases h1' : (S.filter (fun x => x.isPos = true)).card = p
          · exact Or.inr fun h2' => hS ⟨h1', h2'⟩
          · exact Or.inl h1')
  constructor
  · rw [← sum_bidegProj v, map_sum, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [map_sum, map_sum]
    exact Finset.sum_eq_zero fun q _ => (hcomp p q).1
  · rw [← sum_bidegProj v, map_sum, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [map_sum, map_sum]
    exact Finset.sum_eq_zero fun q _ => (hcomp p q).2

end KahlerRescaling

section LefschetzAndHardLefschetz

/-- Unscaled Lefschetz operator `L₀ = ∑ a, eP a * eM a`. -/
noncomputable def lefL0 (n k : ℕ) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  ∑ a : PhiU n k, eP a * eM a

/-- Kähler Lefschetz operator `L = i • ∑ a, eP a * eM a`. -/
noncomputable def lefL (n k : ℕ) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  Complex.I • lefL0 n k

/-- Unscaled dual Lefschetz operator `Λ₀ = ∑ a, iP a * iM a`. -/
noncomputable def lefLambda0 (n k : ℕ) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  ∑ a : PhiU n k, iP a * iM a

/-- Kähler dual Lefschetz operator `Λ = i • ∑ a, iP a * iM a = L†`. -/
noncomputable def lefLambda (n k : ℕ) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  Complex.I • lefLambda0 n k

/-- Cartan degree operator `H = ∑ a, (eP a * iP a + eM a * iM a - 1)`. -/
noncomputable def lefH (n k : ℕ) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  ∑ a : PhiU n k, (eP a * iP a + eM a * iM a - (1 : Module.End ℂ (ExtSpace (MIdx n k))))

lemma extAdjoint_lefL0 (n k : ℕ) : extAdjoint (lefL0 n k) = -(lefLambda0 n k) := by
  simp only [lefL0, lefLambda0, extAdjoint_sum, extAdjoint_mul, eP, eM, iP, iM,
    extAdjoint_extE]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [extI_mul_extI_neg]

lemma extAdjoint_lefL (n k : ℕ) : extAdjoint (lefL n k) = lefLambda n k := by
  rw [lefL, lefLambda, extAdjoint_smul, extAdjoint_lefL0, Complex.star_def, Complex.conj_I,
    smul_neg, end_neg_smul, neg_neg]

lemma extAdjoint_lefLambda (n k : ℕ) : extAdjoint (lefLambda n k) = lefL n k := by
  rw [← extAdjoint_lefL, extAdjoint_adjoint]

lemma extAdjoint_lefH (n k : ℕ) : extAdjoint (lefH n k) = lefH n k := by
  simp only [lefH, extAdjoint_sum, extAdjoint_sub, extAdjoint_add, extAdjoint_mul,
    extAdjoint_id, eP, eM, iP, iM, extAdjoint_extE, extAdjoint_extI]

/-- `[eP d * eM d, extE x] = 0`. -/
lemma comm_eP_eM_extE {n k : ℕ} (d : PhiU n k) (x : MIdx n k) :
    (eP d * eM d) * extE x = extE x * (eP d * eM d) := by
  calc (eP d * eM d) * extE x = eP d * (eM d * extE x) := mul_assoc _ _ _
    _ = eP d * (-(extE x * eM d)) := by rw [eM, extE_mul_extE_neg]
    _ = -(eP d * (extE x * eM d)) := end_mul_neg _ _
    _ = -((eP d * extE x) * eM d) := by rw [mul_assoc]
    _ = -((-(extE x * eP d)) * eM d) := by rw [eP, extE_mul_extE_neg]
    _ = -(-(extE x * eP d * eM d)) := by rw [end_neg_mul]
    _ = extE x * (eP d * eM d) := by rw [neg_neg, mul_assoc]

lemma comm_lefL0_extE {n k : ℕ} (x : MIdx n k) :
    lefL0 n k * extE x = extE x * lefL0 n k := by
  simp only [lefL0, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => comm_eP_eM_extE d x

lemma comm_lefL0_eP {n k : ℕ} (a : PhiU n k) :
    lefL0 n k * eP a = eP a * lefL0 n k := comm_lefL0_extE (MIdx.pos a)

lemma comm_lefL0_eM {n k : ℕ} (a : PhiU n k) :
    lefL0 n k * eM a = eM a * lefL0 n k := comm_lefL0_extE (MIdx.neg a)

/-- `[iP d * iM d, extI x] = 0`. -/
lemma comm_iP_iM_extI {n k : ℕ} (d : PhiU n k) (x : MIdx n k) :
    (iP d * iM d) * extI x = extI x * (iP d * iM d) := by
  calc (iP d * iM d) * extI x = iP d * (iM d * extI x) := mul_assoc _ _ _
    _ = iP d * (-(extI x * iM d)) := by rw [iM, extI_mul_extI_neg]
    _ = -(iP d * (extI x * iM d)) := end_mul_neg _ _
    _ = -((iP d * extI x) * iM d) := by rw [mul_assoc]
    _ = -((-(extI x * iP d)) * iM d) := by rw [iP, extI_mul_extI_neg]
    _ = -(-(extI x * iP d * iM d)) := by rw [end_neg_mul]
    _ = extI x * (iP d * iM d) := by rw [neg_neg, mul_assoc]

lemma comm_lefLambda0_extI {n k : ℕ} (x : MIdx n k) :
    lefLambda0 n k * extI x = extI x * lefLambda0 n k := by
  simp only [lefLambda0, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => comm_iP_iM_extI d x

lemma comm_lefLambda0_iP {n k : ℕ} (a : PhiU n k) :
    lefLambda0 n k * iP a = iP a * lefLambda0 n k := comm_lefLambda0_extI (MIdx.pos a)

lemma comm_lefLambda0_iM {n k : ℕ} (a : PhiU n k) :
    lefLambda0 n k * iM a = iM a * lefLambda0 n k := comm_lefLambda0_extI (MIdx.neg a)

/-- `[L₀, iP c] = - eM c`. -/
lemma comm_lefL0_iP {n k : ℕ} (c : PhiU n k) :
    lefL0 n k * iP c - iP c * lefL0 n k = -(eM c) := by
  simp only [lefL0, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single c]
  · have h1 : eM c * iP c = -(iP c * eM c) := by
      have h := extE_extI_anticomm (MIdx.neg c) (MIdx.pos c)
      simp only [reduceCtorEq, ↓reduceIte] at h
      exact eq_neg_of_add_eq_zero_left h
    have h2 : eP c * iP c = 1 - iP c * eP c := by
      have h := extE_extI_anticomm (MIdx.pos c) (MIdx.pos c)
      simp only [↓reduceIte] at h
      exact eq_sub_of_add_eq h
    calc (eP c * eM c) * iP c - iP c * (eP c * eM c)
        = eP c * (eM c * iP c) - iP c * (eP c * eM c) := by rw [mul_assoc]
      _ = eP c * (-(iP c * eM c)) - iP c * (eP c * eM c) := by rw [h1]
      _ = -(eP c * (iP c * eM c)) - iP c * (eP c * eM c) := by rw [end_mul_neg]
      _ = -((eP c * iP c) * eM c) - iP c * (eP c * eM c) := by rw [mul_assoc]
      _ = -((1 - iP c * eP c) * eM c) - iP c * (eP c * eM c) := by rw [h2]
      _ = -(eM c - (iP c * eP c) * eM c) - iP c * (eP c * eM c) := by rw [end_sub_mul, one_mul]
      _ = -(eM c) := by rw [mul_assoc]; abel
  · intro d _ hdc
    have h1 : eM d * iP c = -(iP c * eM d) := by
      have h := extE_extI_anticomm (MIdx.neg d) (MIdx.pos c)
      simp only [reduceCtorEq, ↓reduceIte] at h
      exact eq_neg_of_add_eq_zero_left h
    have h2 : eP d * iP c = -(iP c * eP d) := by
      have h := extE_extI_anticomm (MIdx.pos d) (MIdx.pos c)
      have hne : MIdx.pos d ≠ MIdx.pos c := fun he => hdc (MIdx.pos.inj he)
      simp only [hne, ↓reduceIte] at h
      exact eq_neg_of_add_eq_zero_left h
    have heq : (eP d * eM d) * iP c = iP c * (eP d * eM d) := by
      calc (eP d * eM d) * iP c = eP d * (eM d * iP c) := mul_assoc _ _ _
        _ = eP d * (-(iP c * eM d)) := by rw [h1]
        _ = -(eP d * (iP c * eM d)) := end_mul_neg _ _
        _ = -((eP d * iP c) * eM d) := by rw [mul_assoc]
        _ = -((-(iP c * eP d)) * eM d) := by rw [h2]
        _ = -(-(iP c * eP d * eM d)) := by rw [end_neg_mul]
        _ = iP c * (eP d * eM d) := by rw [neg_neg, mul_assoc]
    rw [heq, sub_self]
  · intro hc; exact (hc (Finset.mem_univ c)).elim

/-- `[L₀, iM c] = eP c`. -/
lemma comm_lefL0_iM {n k : ℕ} (c : PhiU n k) :
    lefL0 n k * iM c - iM c * lefL0 n k = eP c := by
  simp only [lefL0, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single c]
  · have h1 : eM c * iM c = 1 - iM c * eM c := by
      have h := extE_extI_anticomm (MIdx.neg c) (MIdx.neg c)
      simp only [↓reduceIte] at h
      exact eq_sub_of_add_eq h
    have h2 : eP c * iM c = -(iM c * eP c) := by
      have h := extE_extI_anticomm (MIdx.pos c) (MIdx.neg c)
      simp only [reduceCtorEq, ↓reduceIte] at h
      exact eq_neg_of_add_eq_zero_left h
    calc (eP c * eM c) * iM c - iM c * (eP c * eM c)
        = eP c * (eM c * iM c) - iM c * (eP c * eM c) := by rw [mul_assoc]
      _ = eP c * (1 - iM c * eM c) - iM c * (eP c * eM c) := by rw [h1]
      _ = (eP c - eP c * (iM c * eM c)) - iM c * (eP c * eM c) := by rw [end_mul_sub, mul_one]
      _ = (eP c - (eP c * iM c) * eM c) - iM c * (eP c * eM c) := by rw [mul_assoc]
      _ = (eP c - (-(iM c * eP c)) * eM c) - iM c * (eP c * eM c) := by rw [h2]
      _ = (eP c - (-(iM c * eP c * eM c))) - iM c * (eP c * eM c) := by rw [end_neg_mul]
      _ = eP c := by rw [mul_assoc]; abel
  · intro d _ hdc
    have h1 : eM d * iM c = -(iM c * eM d) := by
      have h := extE_extI_anticomm (MIdx.neg d) (MIdx.neg c)
      have hne : MIdx.neg d ≠ MIdx.neg c := fun he => hdc (MIdx.neg.inj he)
      simp only [hne, ↓reduceIte] at h
      exact eq_neg_of_add_eq_zero_left h
    have h2 : eP d * iM c = -(iM c * eP d) := by
      have h := extE_extI_anticomm (MIdx.pos d) (MIdx.neg c)
      simp only [reduceCtorEq, ↓reduceIte] at h
      exact eq_neg_of_add_eq_zero_left h
    have heq : (eP d * eM d) * iM c = iM c * (eP d * eM d) := by
      calc (eP d * eM d) * iM c = eP d * (eM d * iM c) := mul_assoc _ _ _
        _ = eP d * (-(iM c * eM d)) := by rw [h1]
        _ = -(eP d * (iM c * eM d)) := end_mul_neg _ _
        _ = -((eP d * iM c) * eM d) := by rw [mul_assoc]
        _ = -((-(iM c * eP d)) * eM d) := by rw [h2]
        _ = -(-(iM c * eP d * eM d)) := by rw [end_neg_mul]
        _ = iM c * (eP d * eM d) := by rw [neg_neg, mul_assoc]
    rw [heq, sub_self]
  · intro hc; exact (hc (Finset.mem_univ c)).elim

/-- `[Λ₀, eP a] = - iM a` (adjoint of `[L₀, iP a] = - eM a`). -/
lemma comm_lefLambda0_eP {n k : ℕ} (a : PhiU n k) :
    lefLambda0 n k * eP a - eP a * lefLambda0 n k = -(iM a) := by
  have h := congrArg extAdjoint (comm_lefL0_iP a)
  simp only [extAdjoint_sub, extAdjoint_mul, extAdjoint_neg, extAdjoint_lefL0,
    eM, iP, extAdjoint_extE, extAdjoint_extI] at h
  rw [end_mul_neg, end_neg_mul] at h
  calc lefLambda0 n k * eP a - eP a * lefLambda0 n k
      = -(eP a * lefLambda0 n k) - -(lefLambda0 n k * eP a) := by abel
    _ = -(iM a) := h

/-- `[Λ₀, eM a] = iP a` (adjoint of `[L₀, iM a] = eP a`). -/
lemma comm_lefLambda0_eM {n k : ℕ} (a : PhiU n k) :
    lefLambda0 n k * eM a - eM a * lefLambda0 n k = iP a := by
  have h := congrArg extAdjoint (comm_lefL0_iM a)
  simp only [extAdjoint_sub, extAdjoint_mul, extAdjoint_lefL0,
    eP, iM, extAdjoint_extE, extAdjoint_extI] at h
  rw [end_mul_neg, end_neg_mul] at h
  calc lefLambda0 n k * eM a - eM a * lefLambda0 n k
      = -(eM a * lefLambda0 n k) - -(lefLambda0 n k * eM a) := by abel
    _ = iP a := h

/-- For every `A ∈ l`, `lActionMat A` commutes with `lefL`. -/
lemma comm_lActionMat_lefL {n k : ℕ} {A : SoMat n}
    (_hA : IsSoMat A) (hAz : soBracket (zMat n k) A = 0) :
    lActionMat (n := n) (k := k) A * lefL n k =
      lefL n k * lActionMat (n := n) (k := k) A := by
  suffices h0 : lefL0 n k * lActionMat (n := n) (k := k) A -
      lActionMat (n := n) (k := k) A * lefL0 n k = 0 by
    have heq : lefL0 n k * lActionMat (n := n) (k := k) A =
        lActionMat (n := n) (k := k) A * lefL0 n k := sub_eq_zero.mp h0
    rw [lefL, mul_smul_comm, smul_mul_assoc, heq]
  have hPN : ∀ a b : PhiU n k,
      soForm (soBracket A (basisMat (MIdx.pos a))) (dualMat (MIdx.neg b)) = 0 := by
    intro a b
    by_contra hne
    have hc := weight_conservation (by rw [hAz]; exact (zero_smul ℝ _).symm)
      (soBracket_zMat_basisMat (MIdx.pos a)) (soBracket_zMat_dualMat (MIdx.neg b)) hne
    simp only [signedW] at hc
    have ha : (0 : ℝ) < (zWeight n k a.1 : ℝ) := by exact_mod_cast a.2
    have hb : (0 : ℝ) < (zWeight n k b.1 : ℝ) := by exact_mod_cast b.2
    linarith
  have hNP : ∀ a b : PhiU n k,
      soForm (soBracket A (basisMat (MIdx.neg a))) (dualMat (MIdx.pos b)) = 0 := by
    intro a b
    by_contra hne
    have hc := weight_conservation (by rw [hAz]; exact (zero_smul ℝ _).symm)
      (soBracket_zMat_basisMat (MIdx.neg a)) (soBracket_zMat_dualMat (MIdx.pos b)) hne
    simp only [signedW] at hc
    have ha : (0 : ℝ) < (zWeight n k a.1 : ℝ) := by exact_mod_cast a.2
    have hb : (0 : ℝ) < (zWeight n k b.1 : ℝ) := by exact_mod_cast b.2
    linarith
  let M : PhiU n k → PhiU n k → ℝ := fun a b =>
    soForm (soBracket A (rootMat a.1)) (rootMat b.1)ᵀ
  have hNN : ∀ a b : PhiU n k,
      soForm (soBracket A (basisMat (MIdx.neg a))) (dualMat (MIdx.neg b)) = -M b a := by
    intro a b
    simp only [M, basisMat, dualMat, Matrix.transpose_transpose]
    rw [soForm_bracket, soForm_bracket, soBracket_skew (rootMat a.1)ᵀ (rootMat b.1),
      soForm_neg_right]
  have hlA : lActionMat (n := n) (k := k) A =
      -∑ a : PhiU n k, ∑ b : PhiU n k,
        ((M a b : ℝ) : ℂ) • (eP a * iP b - eM b * iM a) := by
    simp only [lActionMat]
    refine congrArg Neg.neg ?_
    simp_rw [sum_mIdx]
    simp_rw [hPN, hNP, hNN, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero,
      add_zero, zero_add]
    have hsw :
        (∑ a : PhiU n k, ∑ b : PhiU n k,
          ((-M b a : ℝ) : ℂ) • (extE (MIdx.neg a) * extI (MIdx.neg b))) =
        ∑ a : PhiU n k, ∑ b : PhiU n k,
          -(((M a b : ℝ) : ℂ) • (eM b * iM a)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.ofReal_neg, end_neg_smul]; rfl
    rw [hsw, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [end_smul_sub, sub_eq_add_neg]; rfl
  rw [hlA, end_mul_neg, end_neg_mul]
  have hcomm_term : ∀ a b : PhiU n k,
      lefL0 n k * (eP a * iP b - eM b * iM a) - (eP a * iP b - eM b * iM a) * lefL0 n k = 0 := by
    intro a b
    have h1 : lefL0 n k * (eP a * iP b) - (eP a * iP b) * lefL0 n k = -(eP a * eM b) := by
      rw [end_comm_mul, comm_lefL0_eP a, sub_self, zero_mul, zero_add,
        comm_lefL0_iP b, end_mul_neg]
    have h2 : lefL0 n k * (eM b * iM a) - (eM b * iM a) * lefL0 n k = -(eP a * eM b) := by
      rw [end_comm_mul, comm_lefL0_eM b, sub_self, zero_mul, zero_add,
        comm_lefL0_iM a, eM, eP, extE_mul_extE_neg (MIdx.neg b) (MIdx.pos a)]
    rw [end_mul_sub, end_sub_mul]
    calc lefL0 n k * (eP a * iP b) - lefL0 n k * (eM b * iM a) -
            ((eP a * iP b) * lefL0 n k - (eM b * iM a) * lefL0 n k)
        = (lefL0 n k * (eP a * iP b) - (eP a * iP b) * lefL0 n k) -
          (lefL0 n k * (eM b * iM a) - (eM b * iM a) * lefL0 n k) := by abel
      _ = -(eP a * eM b) - -(eP a * eM b) := by rw [h1, h2]
      _ = 0 := sub_self _
  have hsum :
      lefL0 n k * (∑ a : PhiU n k, ∑ b : PhiU n k, ((M a b : ℝ) : ℂ) • (eP a * iP b - eM b * iM a)) -
      (∑ a : PhiU n k, ∑ b : PhiU n k, ((M a b : ℝ) : ℂ) • (eP a * iP b - eM b * iM a)) * lefL0 n k = 0 := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_smul_comm,
      smul_mul_assoc, ← end_smul_sub, hcomm_term, smul_zero, Finset.sum_const_zero]
  calc -(lefL0 n k * ∑ a, ∑ b, ((M a b : ℝ) : ℂ) • (eP a * iP b - eM b * iM a)) -
          -((∑ a, ∑ b, ((M a b : ℝ) : ℂ) • (eP a * iP b - eM b * iM a)) * lefL0 n k)
      = -(lefL0 n k * ∑ a, ∑ b, ((M a b : ℝ) : ℂ) • (eP a * iP b - eM b * iM a) -
          (∑ a, ∑ b, ((M a b : ℝ) : ℂ) • (eP a * iP b - eM b * iM a)) * lefL0 n k) := by abel
    _ = 0 := by rw [hsum, neg_zero]

lemma lefL_preserves_inv {n k : ℕ} :
    (∀ v ∈ invSubspace n k, lefL n k v ∈ invSubspace n k) ∧
    (∀ v ∈ invSubspace n k, lefLambda n k v ∈ invSubspace n k) := by
  have h := preserves_invSubspace_of_comm (lefL n k)
    (fun i => comm_lActionMat_lefL (isSoMat_cartanMat i) (soBracket_zMat_cartan n k i))
    (fun β => comm_lActionMat_lefL (isSoMat_rootMat β.1)
      (by rw [soBracket_zMat_root, β.2, Nat.cast_zero, zero_smul]))
    (fun β => comm_lActionMat_lefL (isSoMat_transpose (isSoMat_rootMat β.1))
      (by rw [soBracket_zMat_rootT, β.2, Nat.cast_zero, neg_zero, zero_smul]))
  rwa [extAdjoint_lefL] at h

/-! ### Kähler weight identities for `sPos` -/

lemma sPos_weight_eq {n k : ℕ} {a b c : PhiU n k} (h : fConst a b c ≠ 0) :
    sPos a * sPos a + sPos b * sPos b = sPos c * sPos c := by
  rw [sPos_mul_self, sPos_mul_self, sPos_mul_self]
  simp only [wPos]
  exact_mod_cast fConst_weight h

lemma sPos_ratio_add {n k : ℕ} {a b c : PhiU n k} (h : fConst a b c ≠ 0) :
    sPos b / (sPos a * sPos c) + sPos a / (sPos b * sPos c) = sPos c / (sPos a * sPos b) := by
  have ha := sPos_ne_zero a; have hb := sPos_ne_zero b; have hc := sPos_ne_zero c
  have hw := sPos_weight_eq h
  field_simp
  linarith

lemma sPos_ratio_sub_acb {n k : ℕ} {a b c : PhiU n k} (h : fConst a c b ≠ 0) :
    sPos c / (sPos a * sPos b) - sPos b / (sPos a * sPos c) = -(sPos a / (sPos b * sPos c)) := by
  have ha := sPos_ne_zero a; have hb := sPos_ne_zero b; have hc := sPos_ne_zero c
  have hw := sPos_weight_eq h
  field_simp
  linarith

lemma sPos_ratio_sub_abc {n k : ℕ} {a b c : PhiU n k} (h : fConst a b c ≠ 0) :
    sPos c / (sPos a * sPos b) - sPos b / (sPos a * sPos c) = sPos a / (sPos b * sPos c) := by
  have ha := sPos_ne_zero a; have hb := sPos_ne_zero b; have hc := sPos_ne_zero c
  have hw := sPos_weight_eq h
  field_simp
  linarith

/-! ### Kähler identities `[L, ∂] = 0`, `[L, ∂̄] = 0`, `[Λ, ∂] = -i ∂̄†`, `[Λ, ∂̄] = i ∂†` -/

/-- First Kähler identity: `[L, ∂] = 0` on all of `ExtSpace (MIdx n k)`. -/
lemma comm_lefL_delOp (n k : ℕ) :
    lefL n k * delOp n k - delOp n k * lefL n k = 0 := by
  suffices h0 : lefL0 n k * delOp n k - delOp n k * lefL0 n k = 0 by
    rw [lefL, smul_mul_assoc, mul_smul_comm, ← end_smul_sub, h0, smul_zero]
  have h1 : lefL0 n k * del1 n k - del1 n k * lefL0 n k =
      ((1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eP a * eP b * eM c) := by
    simp only [del1, mul_smul_comm, smul_mul_assoc, ← end_smul_sub,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hterm : ∀ a b c : PhiU n k,
        lefL0 n k * (eP a * eP b * iP c) - (eP a * eP b * iP c) * lefL0 n k =
          -(eP a * eP b * eM c) := by
      intro a b c
      rw [end_comm_mul3, comm_lefL0_eP a, comm_lefL0_eP b,
        sub_self, sub_self, zero_mul, zero_mul, mul_zero, zero_mul, zero_add, zero_add,
        comm_lefL0_iP c, end_mul_neg]
    simp_rw [hterm, smul_neg, Finset.sum_neg_distrib, smul_neg, ← end_neg_smul, neg_neg]
  have h2 : lefL0 n k * del2 n k - del2 n k * lefL0 n k =
      (-(1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eP a * eP b * eM c) := by
    have hstep1 : lefL0 n k * del2 n k - del2 n k * lefL0 n k =
        -∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eP a * eP b * eM c) := by
      simp only [del2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
        mul_smul_comm, smul_mul_assoc, ← end_smul_sub]
      have hterm : ∀ a b c : PhiU n k,
          lefL0 n k * (eP a * eM b * iM c) - (eP a * eM b * iM c) * lefL0 n k =
            -(eP a * eP c * eM b) := by
        intro a b c
        have he : eM b * eP c = -(eP c * eM b) := extE_mul_extE_neg (MIdx.neg b) (MIdx.pos c)
        rw [end_comm_mul3, comm_lefL0_eP a, comm_lefL0_eM b,
          sub_self, sub_self, zero_mul, zero_mul, mul_zero, zero_mul, zero_add, zero_add,
          comm_lefL0_iM c, mul_assoc, he, end_mul_neg, mul_assoc]
      simp_rw [hterm, smul_neg, Finset.sum_neg_distrib]
      refine congrArg Neg.neg ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
    have hswap :
        (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eP a * eP b * eM c)) =
        ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos a / (sPos b * sPos c)) * fConst a b c : ℝ) : ℂ) • (eP a * eP b * eM c) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      have he : eP b * eP a = -(eP a * eP b) := extE_mul_extE_neg (MIdx.pos b) (MIdx.pos a)
      rw [fConst_skew a b c, mul_neg, Complex.ofReal_neg, he, end_neg_mul, smul_neg,
        end_neg_smul, neg_neg]
    have hsum2 :
        (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eP a * eP b * eM c)) +
        (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos a / (sPos b * sPos c)) * fConst a b c : ℝ) : ℂ) • (eP a * eP b * eM c)) =
        ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eP a * eP b * eM c) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← add_smul, ← Complex.ofReal_add]
      by_cases hf : fConst a b c = 0
      · simp [hf]
      · refine congrArg (fun r : ℝ => (r : ℂ) • (eP a * eP b * eM c)) ?_
        rw [← add_mul, sPos_ratio_add hf]
    rw [hstep1]
    have hhalf :
        (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eP a * eP b * eM c)) =
        ((1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eP a * eP b * eM c) := by
      rw [← hsum2, ← hswap, ← two_smul ℂ, smul_smul]
      have h12 : (1 / 2 : ℂ) * 2 = 1 := by ring
      rw [h12, one_smul]
    rw [hhalf, ← end_neg_smul]
  rw [delOp, mul_add, add_mul]
  calc lefL0 n k * del1 n k + lefL0 n k * del2 n k -
          (del1 n k * lefL0 n k + del2 n k * lefL0 n k)
      = (lefL0 n k * del1 n k - del1 n k * lefL0 n k) +
        (lefL0 n k * del2 n k - del2 n k * lefL0 n k) := by abel
    _ = 0 := by rw [h1, h2, ← add_smul]; simp

/-- First Kähler identity (conjugate): `[L, ∂̄] = 0` on all of `ExtSpace (MIdx n k)`. -/
lemma comm_lefL_delBarOp (n k : ℕ) :
    lefL n k * delBarOp n k - delBarOp n k * lefL n k = 0 := by
  suffices h0 : lefL0 n k * delBarOp n k - delBarOp n k * lefL0 n k = 0 by
    rw [lefL, smul_mul_assoc, mul_smul_comm, ← end_smul_sub, h0, smul_zero]
  have h1 : lefL0 n k * delBar1 n k - delBar1 n k * lefL0 n k =
      ((1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eP c * eM a * eM b) := by
    simp only [delBar1, mul_smul_comm, smul_mul_assoc, ← end_smul_sub,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hterm : ∀ a b c : PhiU n k,
        lefL0 n k * (eM a * eM b * iM c) - (eM a * eM b * iM c) * lefL0 n k =
          eP c * eM a * eM b := by
      intro a b c
      rw [end_comm_mul3, comm_lefL0_eM a, comm_lefL0_eM b,
        sub_self, sub_self, zero_mul, zero_mul, mul_zero, zero_mul, zero_add, zero_add,
        comm_lefL0_iM c]
      have he1 : eM b * eP c = -(eP c * eM b) := extE_mul_extE_neg (MIdx.neg b) (MIdx.pos c)
      have he2 : eM a * eP c = -(eP c * eM a) := extE_mul_extE_neg (MIdx.neg a) (MIdx.pos c)
      calc eM a * eM b * eP c = eM a * (eM b * eP c) := mul_assoc _ _ _
        _ = eM a * (-(eP c * eM b)) := by rw [he1]
        _ = -(eM a * (eP c * eM b)) := end_mul_neg _ _
        _ = -((eM a * eP c) * eM b) := by rw [mul_assoc]
        _ = -((-(eP c * eM a)) * eM b) := by rw [he2]
        _ = -(-(eP c * eM a * eM b)) := by rw [end_neg_mul]
        _ = eP c * eM a * eM b := neg_neg _
    simp_rw [hterm]
  have h2 : lefL0 n k * delBar2 n k - delBar2 n k * lefL0 n k =
      (-(1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eP c * eM a * eM b) := by
    have hstep1 : lefL0 n k * delBar2 n k - delBar2 n k * lefL0 n k =
        -∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eP c * eM a * eM b) := by
      simp only [delBar2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
        mul_smul_comm, smul_mul_assoc, ← end_smul_sub]
      have hterm : ∀ a b c : PhiU n k,
          lefL0 n k * (eP a * eM b * iP c) - (eP a * eM b * iP c) * lefL0 n k =
            -(eP a * eM b * eM c) := by
        intro a b c
        rw [end_comm_mul3, comm_lefL0_eP a, comm_lefL0_eM b,
          sub_self, sub_self, zero_mul, zero_mul, mul_zero, zero_mul, zero_add, zero_add,
          comm_lefL0_iP c, end_mul_neg]
      simp_rw [hterm, smul_neg, Finset.sum_neg_distrib]
      refine congrArg Neg.neg ?_
      -- Reindex `(a, b, c) ↦ (c, a, b)`:
      calc ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
              (((sPos c / (sPos a * sPos b)) * fConst b c a : ℝ) : ℂ) • (eP a * eM b * eM c)
          = ∑ b : PhiU n k, ∑ a : PhiU n k, ∑ c : PhiU n k,
              (((sPos c / (sPos a * sPos b)) * fConst b c a : ℝ) : ℂ) • (eP a * eM b * eM c) :=
                Finset.sum_comm
        _ = ∑ b : PhiU n k, ∑ c : PhiU n k, ∑ a : PhiU n k,
              (((sPos c / (sPos a * sPos b)) * fConst b c a : ℝ) : ℂ) • (eP a * eM b * eM c) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
              (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eP c * eM a * eM b) := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                  Finset.sum_congr rfl fun c _ => ?_
                refine congrArg (fun r : ℝ => (r : ℂ) • (eP c * eM a * eM b)) ?_
                ring
    have hswap :
        (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eP c * eM a * eM b)) =
        ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos a / (sPos b * sPos c)) * fConst a b c : ℝ) : ℂ) • (eP c * eM a * eM b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      have he : eM b * eM a = -(eM a * eM b) := extE_mul_extE_neg (MIdx.neg b) (MIdx.neg a)
      rw [fConst_skew a b c, mul_neg, Complex.ofReal_neg, mul_assoc, he, end_mul_neg, smul_neg,
        end_neg_smul, neg_neg, mul_assoc]
    have hsum2 :
        (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eP c * eM a * eM b)) +
        (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos a / (sPos b * sPos c)) * fConst a b c : ℝ) : ℂ) • (eP c * eM a * eM b)) =
        ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eP c * eM a * eM b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← add_smul, ← Complex.ofReal_add]
      by_cases hf : fConst a b c = 0
      · simp [hf]
      · refine congrArg (fun r : ℝ => (r : ℂ) • (eP c * eM a * eM b)) ?_
        rw [← add_mul, sPos_ratio_add hf]
    rw [hstep1]
    have hhalf :
        (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eP c * eM a * eM b)) =
        ((1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eP c * eM a * eM b) := by
      rw [← hsum2, ← hswap, ← two_smul ℂ, smul_smul]
      have h12 : (1 / 2 : ℂ) * 2 = 1 := by ring
      rw [h12, one_smul]
    rw [hhalf, ← end_neg_smul]
  rw [delBarOp, mul_add, add_mul]
  calc lefL0 n k * delBar1 n k + lefL0 n k * delBar2 n k -
          (delBar1 n k * lefL0 n k + delBar2 n k * lefL0 n k)
      = (lefL0 n k * delBar1 n k - delBar1 n k * lefL0 n k) +
        (lefL0 n k * delBar2 n k - delBar2 n k * lefL0 n k) := by abel
    _ = 0 := by rw [h1, h2, ← add_smul]; simp

lemma extAdjoint_delBar1 (n k : ℕ) :
    extAdjoint (delBar1 n k) =
      (-(1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eM c * iM a * iM b) := by
  simp only [delBar1, extAdjoint_smul, extAdjoint_sum, extAdjoint_mul,
    eM, iM, extAdjoint_extE, extAdjoint_extI, Complex.star_def, Complex.conj_ofReal]
  have h12 : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    simp only [map_div₀, map_one, map_ofNat]
  rw [h12]
  have hterm : ∀ a b c : PhiU n k,
      extE (MIdx.neg c) * (extI (MIdx.neg b) * extI (MIdx.neg a)) =
        -(extE (MIdx.neg c) * extI (MIdx.neg a) * extI (MIdx.neg b)) := by
    intro a b c
    rw [extI_mul_extI_neg (MIdx.neg b) (MIdx.neg a), end_mul_neg, mul_assoc]
  simp_rw [hterm, smul_neg, Finset.sum_neg_distrib, smul_neg, ← end_neg_smul]

lemma extAdjoint_delBar2 (n k : ℕ) :
    extAdjoint (delBar2 n k) =
      -∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        (((sPos c / (sPos a * sPos b)) * fConst b c a : ℝ) : ℂ) • (eP c * iP a * iM b) := by
  simp only [delBar2, extAdjoint_sum, extAdjoint_smul, extAdjoint_mul,
    eP, eM, iP, iM, extAdjoint_extE, extAdjoint_extI, Complex.star_def, Complex.conj_ofReal]
  have hterm : ∀ a b c : PhiU n k,
      extE (MIdx.pos c) * (extI (MIdx.neg b) * extI (MIdx.pos a)) =
        -(extE (MIdx.pos c) * extI (MIdx.pos a) * extI (MIdx.neg b)) := by
    intro a b c
    rw [extI_mul_extI_neg (MIdx.neg b) (MIdx.pos a), end_mul_neg, mul_assoc]
  simp_rw [hterm, smul_neg, Finset.sum_neg_distrib]

lemma extAdjoint_del1 (n k : ℕ) :
    extAdjoint (del1 n k) =
      ((1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eP c * iP a * iP b) := by
  simp only [del1, extAdjoint_smul, extAdjoint_sum, extAdjoint_mul,
    eP, iP, extAdjoint_extE, extAdjoint_extI, Complex.star_def, Complex.conj_ofReal]
  have h12 : starRingEnd ℂ (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
    simp only [map_neg, map_div₀, map_one, map_ofNat]
  rw [h12]
  have hterm : ∀ a b c : PhiU n k,
      extE (MIdx.pos c) * (extI (MIdx.pos b) * extI (MIdx.pos a)) =
        -(extE (MIdx.pos c) * extI (MIdx.pos a) * extI (MIdx.pos b)) := by
    intro a b c
    rw [extI_mul_extI_neg (MIdx.pos b) (MIdx.pos a), end_mul_neg, mul_assoc]
  simp_rw [hterm, smul_neg, Finset.sum_neg_distrib, smul_neg, ← end_neg_smul, neg_neg]

lemma extAdjoint_del2 (n k : ℕ) :
    extAdjoint (del2 n k) =
      ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        (((sPos a / (sPos b * sPos c)) * fConst a b c : ℝ) : ℂ) • (eM a * iP b * iM c) := by
  simp only [del2, extAdjoint_sum, extAdjoint_smul, extAdjoint_mul,
    eP, eM, iP, iM, extAdjoint_extE, extAdjoint_extI, Complex.star_def, Complex.conj_ofReal]
  have hterm : ∀ a b c : PhiU n k,
      extE (MIdx.neg c) * (extI (MIdx.neg b) * extI (MIdx.pos a)) =
        -(extE (MIdx.neg c) * extI (MIdx.pos a) * extI (MIdx.neg b)) := by
    intro a b c
    rw [extI_mul_extI_neg (MIdx.neg b) (MIdx.pos a), end_mul_neg, mul_assoc]
  simp_rw [hterm, smul_neg]
  -- Reindex `(a, b, c) ↦ (b, c, a)` and use `fConst b a c = -fConst a b c`:
  calc ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          -((((sPos c / (sPos a * sPos b)) * fConst a c b : ℝ) : ℂ) •
            (extE (MIdx.neg c) * extI (MIdx.pos a) * extI (MIdx.neg b)))
      = ∑ a : PhiU n k, ∑ c : PhiU n k, ∑ b : PhiU n k,
          -((((sPos c / (sPos a * sPos b)) * fConst a c b : ℝ) : ℂ) •
            (extE (MIdx.neg c) * extI (MIdx.pos a) * extI (MIdx.neg b))) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c : PhiU n k, ∑ a : PhiU n k, ∑ b : PhiU n k,
          -((((sPos c / (sPos a * sPos b)) * fConst a c b : ℝ) : ℂ) •
            (extE (MIdx.neg c) * extI (MIdx.pos a) * extI (MIdx.neg b))) :=
              Finset.sum_comm
    _ = ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos a / (sPos b * sPos c)) * fConst a b c : ℝ) : ℂ) •
            (extE (MIdx.neg a) * extI (MIdx.pos b) * extI (MIdx.neg c)) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun c _ => ?_
              rw [fConst_skew a b c, mul_neg, Complex.ofReal_neg, end_neg_smul, neg_neg]

/-- Second Kähler identity: `[Λ, ∂] = (-I) • ∂̄†` on all of `ExtSpace (MIdx n k)`. -/
lemma comm_lefLambda_delOp (n k : ℕ) :
    lefLambda n k * delOp n k - delOp n k * lefLambda n k =
      (-Complex.I) • extAdjoint (delBarOp n k) := by
  suffices h0 : lefLambda0 n k * delOp n k - delOp n k * lefLambda0 n k =
      -(extAdjoint (delBarOp n k)) by
    rw [lefLambda, smul_mul_assoc, mul_smul_comm, ← end_smul_sub, h0, smul_neg, ← end_neg_smul]
  -- Step 1: `[Λ₀, del1] = - ∑ a b c, (s_b / (s_a s_c) * f(a, c, b)) • (eP a * iP b * iM c)`
  have h1 : lefLambda0 n k * del1 n k - del1 n k * lefLambda0 n k =
      -∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        (((sPos b / (sPos a * sPos c)) * fConst a c b : ℝ) : ℂ) • (eP a * iP b * iM c) := by
    simp only [del1, mul_smul_comm, smul_mul_assoc, ← end_smul_sub,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hterm : ∀ a b c : PhiU n k,
        lefLambda0 n k * (eP a * eP b * iP c) - (eP a * eP b * iP c) * lefLambda0 n k =
          -(eP b * iP c * iM a) + eP a * iP c * iM b := by
      intro a b c
      rw [end_comm_mul3, comm_lefLambda0_iP c, sub_self, mul_zero, add_zero,
        comm_lefLambda0_eP a, comm_lefLambda0_eP b]
      have hA : (-(iM a)) * eP b * iP c = -(eP b * iP c * iM a) := by
        have hi : iM a * eP b = -(eP b * iM a) := by
          have h := extE_extI_anticomm (MIdx.pos b) (MIdx.neg a)
          simp only [reduceCtorEq, ↓reduceIte] at h
          exact eq_neg_of_add_eq_zero_right h
        calc (-(iM a)) * eP b * iP c = -(iM a * eP b) * iP c := by rw [end_neg_mul]
          _ = -(-(eP b * iM a)) * iP c := by rw [hi]
          _ = (eP b * iM a) * iP c := by rw [neg_neg]
          _ = eP b * (iM a * iP c) := mul_assoc _ _ _
          _ = eP b * (-(iP c * iM a)) := by rw [iM, iP, extI_mul_extI_neg (MIdx.neg a) (MIdx.pos c)]
          _ = -(eP b * iP c * iM a) := by rw [end_mul_neg, mul_assoc]
      have hB : eP a * (-(iM b)) * iP c = eP a * iP c * iM b := by
        calc eP a * (-(iM b)) * iP c = -(eP a * iM b) * iP c := by rw [end_mul_neg]
          _ = -(eP a * iM b * iP c) := end_neg_mul _ _
          _ = -(eP a * (iM b * iP c)) := by rw [mul_assoc]
          _ = -(eP a * (-(iP c * iM b))) := by rw [iM, iP, extI_mul_extI_neg (MIdx.neg b) (MIdx.pos c)]
          _ = -(-(eP a * iP c * iM b)) := by rw [end_mul_neg, mul_assoc]
          _ = eP a * iP c * iM b := neg_neg _
      rw [hA, hB]
    simp_rw [hterm, smul_add, smul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hsw :
        -(∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eP b * iP c * iM a)) =
        ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eP a * iP c * iM b) := by
      conv_lhs => rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [fConst_skew a b c, mul_neg, Complex.ofReal_neg, end_neg_smul, neg_neg]
      refine congrArg (fun r : ℝ => (r : ℂ) • (eP a * iP c * iM b)) ?_
      ring
    rw [hsw, ← two_smul ℂ, smul_smul]
    have h12 : (-(1 / 2 : ℂ)) * 2 = -1 := by ring
    rw [h12, neg_one_smul]
    refine congrArg Neg.neg ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  -- Step 2: Split `[Λ₀, del2] = T2A + T2B` where `T2A = -delBar1†`
  have h2_split : lefLambda0 n k * del2 n k - del2 n k * lefLambda0 n k =
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eM c * iM a * iM b)) +
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        (((sPos c / (sPos a * sPos b)) * fConst a c b : ℝ) : ℂ) • (eP a * iP b * iM c)) := by
    simp only [del2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      mul_smul_comm, smul_mul_assoc, ← end_smul_sub]
    have hterm : ∀ a b c : PhiU n k,
        (((sPos c / (sPos a * sPos b)) * fConst a c b : ℝ) : ℂ) •
          (lefLambda0 n k * (eP a * eM b * iM c) - (eP a * eM b * iM c) * lefLambda0 n k) =
        (((sPos c / (sPos a * sPos b)) * fConst a c b : ℝ) : ℂ) • (eM b * iM a * iM c) +
        (((sPos c / (sPos a * sPos b)) * fConst a c b : ℝ) : ℂ) • (eP a * iP b * iM c) := by
      intro a b c
      by_cases hf : fConst a c b = 0
      · simp [hf]
      · have hab : a ≠ b := by
          intro h; subst h; exact hf (fConst_self_right a c)
        rw [end_comm_mul3, comm_lefLambda0_iM c, sub_self, mul_zero, add_zero,
          comm_lefLambda0_eP a, comm_lefLambda0_eM b]
        have hi : iM a * eM b = -(eM b * iM a) := by
          have h := extE_extI_anticomm (MIdx.neg b) (MIdx.neg a)
          have hne : MIdx.neg b ≠ MIdx.neg a := fun he => hab (MIdx.neg.inj he).symm
          simp only [hne, ↓reduceIte] at h
          exact eq_neg_of_add_eq_zero_right h
        have hA : (-(iM a)) * eM b * iM c = eM b * iM a * iM c := by
          rw [end_neg_mul, hi, neg_neg]
        rw [hA, smul_add]
    simp_rw [hterm, Finset.sum_add_distrib]
    refine congrArg (· + _) ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have hT2A :
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eM c * iM a * iM b)) =
      -(extAdjoint (delBar1 n k)) := by
    rw [extAdjoint_delBar1, ← end_neg_smul, neg_neg]
    have hswap :
        (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eM c * iM a * iM b)) =
        ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos a / (sPos b * sPos c)) * fConst a b c : ℝ) : ℂ) • (eM c * iM a * iM b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      have hi : iM b * iM a = -(iM a * iM b) := extI_mul_extI_neg (MIdx.neg b) (MIdx.neg a)
      rw [fConst_skew a b c, mul_neg, Complex.ofReal_neg, mul_assoc, hi, end_mul_neg, smul_neg,
        end_neg_smul, neg_neg, mul_assoc]
    have hsum2 :
        (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eM c * iM a * iM b)) +
        (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos a / (sPos b * sPos c)) * fConst a b c : ℝ) : ℂ) • (eM c * iM a * iM b)) =
        ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eM c * iM a * iM b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← add_smul, ← Complex.ofReal_add]
      by_cases hf : fConst a b c = 0
      · simp [hf]
      · refine congrArg (fun r : ℝ => (r : ℂ) • (eM c * iM a * iM b)) ?_
        rw [← add_mul, sPos_ratio_add hf]
    rw [← hsum2, ← hswap, ← two_smul ℂ, smul_smul]
    have h12 : (1 / 2 : ℂ) * 2 = 1 := by ring
    rw [h12, one_smul]
  -- Step 3: `h1 + T2B = -delBar2†`
  have hT2B :
      (-∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos b / (sPos a * sPos c)) * fConst a c b : ℝ) : ℂ) • (eP a * iP b * iM c)) +
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos c / (sPos a * sPos b)) * fConst a c b : ℝ) : ℂ) • (eP a * iP b * iM c)) =
      -(extAdjoint (delBar2 n k)) := by
    rw [extAdjoint_delBar2, neg_neg, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    have hcombine :
        (∑ a : PhiU n k, ((∑ b : PhiU n k, ∑ c : PhiU n k,
            (((sPos c / (sPos a * sPos b)) * fConst a c b : ℝ) : ℂ) • (eP a * iP b * iM c)) -
          (∑ b : PhiU n k, ∑ c : PhiU n k,
            (((sPos b / (sPos a * sPos c)) * fConst a c b : ℝ) : ℂ) • (eP a * iP b * iM c)))) =
        ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos a / (sPos b * sPos c)) * fConst c a b : ℝ) : ℂ) • (eP a * iP b * iM c) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← end_sub_smul, ← Complex.ofReal_sub]
      by_cases hf : fConst a c b = 0
      · have hf' : fConst c a b = 0 := by rw [fConst_skew a c b, hf, neg_zero]
        simp [hf, hf']
      · refine congrArg (fun r : ℝ => (r : ℂ) • (eP a * iP b * iM c)) ?_
        rw [← sub_mul, sPos_ratio_sub_acb hf, fConst_skew a c b]
        ring
    rw [hcombine]
    -- Reindex `(a, b, c) ↦ (c, a, b)` to match `extAdjoint_delBar2`:
    calc ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
            (((sPos a / (sPos b * sPos c)) * fConst c a b : ℝ) : ℂ) • (eP a * iP b * iM c)
        = ∑ b : PhiU n k, ∑ a : PhiU n k, ∑ c : PhiU n k,
            (((sPos a / (sPos b * sPos c)) * fConst c a b : ℝ) : ℂ) • (eP a * iP b * iM c) :=
              Finset.sum_comm
      _ = ∑ b : PhiU n k, ∑ c : PhiU n k, ∑ a : PhiU n k,
            (((sPos a / (sPos b * sPos c)) * fConst c a b : ℝ) : ℂ) • (eP a * iP b * iM c) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
            (((sPos c / (sPos a * sPos b)) * fConst b c a : ℝ) : ℂ) • (eP c * iP a * iM b) := rfl
  rw [delOp, delBarOp, extAdjoint_add, mul_add, add_mul]
  calc lefLambda0 n k * del1 n k + lefLambda0 n k * del2 n k -
          (del1 n k * lefLambda0 n k + del2 n k * lefLambda0 n k)
      = (lefLambda0 n k * del1 n k - del1 n k * lefLambda0 n k) +
        (lefLambda0 n k * del2 n k - del2 n k * lefLambda0 n k) := by abel
    _ = -(extAdjoint (delBar1 n k) + extAdjoint (delBar2 n k)) := by
        rw [h1, h2_split, hT2A]
        calc -∑ a, ∑ b, ∑ c, (((sPos b / (sPos a * sPos c)) * fConst a c b : ℝ) : ℂ) • (eP a * iP b * iM c) +
                (-(extAdjoint (delBar1 n k)) +
                 ∑ a, ∑ b, ∑ c, (((sPos c / (sPos a * sPos b)) * fConst a c b : ℝ) : ℂ) • (eP a * iP b * iM c))
            = -(extAdjoint (delBar1 n k)) +
              ((-∑ a, ∑ b, ∑ c, (((sPos b / (sPos a * sPos c)) * fConst a c b : ℝ) : ℂ) • (eP a * iP b * iM c)) +
                ∑ a, ∑ b, ∑ c, (((sPos c / (sPos a * sPos b)) * fConst a c b : ℝ) : ℂ) • (eP a * iP b * iM c)) := by abel
          _ = -(extAdjoint (delBar1 n k)) + -(extAdjoint (delBar2 n k)) := by rw [hT2B]
          _ = -(extAdjoint (delBar1 n k) + extAdjoint (delBar2 n k)) := by abel

/-- Second Kähler identity (conjugate): `[Λ, ∂̄] = I • ∂†` on all of `ExtSpace (MIdx n k)`. -/
lemma comm_lefLambda_delBarOp (n k : ℕ) :
    lefLambda n k * delBarOp n k - delBarOp n k * lefLambda n k =
      Complex.I • extAdjoint (delOp n k) := by
  suffices h0 : lefLambda0 n k * delBarOp n k - delBarOp n k * lefLambda0 n k =
      extAdjoint (delOp n k) by
    rw [lefLambda, smul_mul_assoc, mul_smul_comm, ← end_smul_sub, h0]
  -- Step 1: `[Λ₀, delBar1] = ∑ a b c, (s_c / (s_a s_b) * f(a, b, c)) • (eM a * iP b * iM c)`
  have h1 : lefLambda0 n k * delBar1 n k - delBar1 n k * lefLambda0 n k =
      ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eM a * iP b * iM c) := by
    simp only [delBar1, mul_smul_comm, smul_mul_assoc, ← end_smul_sub,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hterm : ∀ a b c : PhiU n k,
        lefLambda0 n k * (eM a * eM b * iM c) - (eM a * eM b * iM c) * lefLambda0 n k =
          -(eM b * iP a * iM c) + eM a * iP b * iM c := by
      intro a b c
      rw [end_comm_mul3, comm_lefLambda0_iM c, sub_self, mul_zero, add_zero,
        comm_lefLambda0_eM a, comm_lefLambda0_eM b]
      have hi : iP a * eM b = -(eM b * iP a) := by
        have h := extE_extI_anticomm (MIdx.neg b) (MIdx.pos a)
        simp only [reduceCtorEq, ↓reduceIte] at h
        exact eq_neg_of_add_eq_zero_right h
      rw [hi, end_neg_mul]
    simp_rw [hterm, smul_add, smul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hsw :
        -(∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eM b * iP a * iM c)) =
        ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eM a * iP b * iM c) := by
      conv_lhs => rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [fConst_skew a b c, mul_neg, Complex.ofReal_neg, end_neg_smul, neg_neg]
      refine congrArg (fun r : ℝ => (r : ℂ) • (eM a * iP b * iM c)) ?_
      ring
    rw [hsw, ← two_smul ℂ, smul_smul]
    have h12 : (1 / 2 : ℂ) * 2 = 1 := by ring
    rw [h12, one_smul]
  -- Step 2: Split `[Λ₀, delBar2] = T2B + T2A`
  have h2_split : lefLambda0 n k * delBar2 n k - delBar2 n k * lefLambda0 n k =
      (-∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eM a * iP b * iM c)) +
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eP c * iP a * iP b)) := by
    simp only [delBar2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      mul_smul_comm, smul_mul_assoc, ← end_smul_sub]
    have hterm : ∀ a b c : PhiU n k,
        (((sPos c / (sPos a * sPos b)) * fConst b c a : ℝ) : ℂ) •
          (lefLambda0 n k * (eP a * eM b * iP c) - (eP a * eM b * iP c) * lefLambda0 n k) =
        -((((sPos c / (sPos a * sPos b)) * fConst b c a : ℝ) : ℂ) • (eM b * iP c * iM a)) +
        (((sPos c / (sPos a * sPos b)) * fConst b c a : ℝ) : ℂ) • (eP a * iP b * iP c) := by
      intro a b c
      by_cases hf : fConst b c a = 0
      · simp [hf]
      · have hab : a ≠ b := by
          intro h; subst h; exact hf (fConst_self_right a c)
        rw [end_comm_mul3, comm_lefLambda0_iP c, sub_self, mul_zero, add_zero,
          comm_lefLambda0_eP a, comm_lefLambda0_eM b]
        have hi : iM a * eM b = -(eM b * iM a) := by
          have h := extE_extI_anticomm (MIdx.neg b) (MIdx.neg a)
          have hne : MIdx.neg b ≠ MIdx.neg a := fun he => hab (MIdx.neg.inj he).symm
          simp only [hne, ↓reduceIte] at h
          exact eq_neg_of_add_eq_zero_right h
        have hA : (-(iM a)) * eM b * iP c = -(eM b * iP c * iM a) := by
          calc (-(iM a)) * eM b * iP c = -(iM a * eM b) * iP c := by rw [end_neg_mul]
            _ = -(-(eM b * iM a)) * iP c := by rw [hi]
            _ = eM b * (iM a * iP c) := by rw [neg_neg, mul_assoc]
            _ = eM b * (-(iP c * iM a)) := by rw [iM, iP, extI_mul_extI_neg (MIdx.neg a) (MIdx.pos c)]
            _ = -(eM b * iP c * iM a) := by rw [end_mul_neg, mul_assoc]
        rw [hA, smul_add, smul_neg]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hLpart :
        (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos c / (sPos a * sPos b)) * fConst b c a : ℝ) : ℂ) • (eM b * iP c * iM a)) =
        ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eM a * iP b * iM c) := by
      calc ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
              (((sPos c / (sPos a * sPos b)) * fConst b c a : ℝ) : ℂ) • (eM b * iP c * iM a)
          = ∑ b : PhiU n k, ∑ a : PhiU n k, ∑ c : PhiU n k,
              (((sPos c / (sPos a * sPos b)) * fConst b c a : ℝ) : ℂ) • (eM b * iP c * iM a) :=
                Finset.sum_comm
        _ = ∑ b : PhiU n k, ∑ c : PhiU n k, ∑ a : PhiU n k,
              (((sPos c / (sPos a * sPos b)) * fConst b c a : ℝ) : ℂ) • (eM b * iP c * iM a) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
              (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eM a * iP b * iM c) := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                  Finset.sum_congr rfl fun c _ => ?_
                refine congrArg (fun r : ℝ => (r : ℂ) • (eM a * iP b * iM c)) ?_
                ring
    have hRpart :
        (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos c / (sPos a * sPos b)) * fConst b c a : ℝ) : ℂ) • (eP a * iP b * iP c)) =
        ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eP c * iP a * iP b) := by
      calc ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
              (((sPos c / (sPos a * sPos b)) * fConst b c a : ℝ) : ℂ) • (eP a * iP b * iP c)
          = ∑ b : PhiU n k, ∑ a : PhiU n k, ∑ c : PhiU n k,
              (((sPos c / (sPos a * sPos b)) * fConst b c a : ℝ) : ℂ) • (eP a * iP b * iP c) :=
                Finset.sum_comm
        _ = ∑ b : PhiU n k, ∑ c : PhiU n k, ∑ a : PhiU n k,
              (((sPos c / (sPos a * sPos b)) * fConst b c a : ℝ) : ℂ) • (eP a * iP b * iP c) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
              (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eP c * iP a * iP b) := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                  Finset.sum_congr rfl fun c _ => ?_
                refine congrArg (fun r : ℝ => (r : ℂ) • (eP c * iP a * iP b)) ?_
                ring
    rw [hLpart, hRpart]
  have hT2A :
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eP c * iP a * iP b)) =
      extAdjoint (del1 n k) := by
    rw [extAdjoint_del1]
    have hswap :
        (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eP c * iP a * iP b)) =
        ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos a / (sPos b * sPos c)) * fConst a b c : ℝ) : ℂ) • (eP c * iP a * iP b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      have hi : iP b * iP a = -(iP a * iP b) := extI_mul_extI_neg (MIdx.pos b) (MIdx.pos a)
      rw [fConst_skew a b c, mul_neg, Complex.ofReal_neg, mul_assoc, hi, end_mul_neg, smul_neg,
        end_neg_smul, neg_neg, mul_assoc]
    have hsum2 :
        (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eP c * iP a * iP b)) +
        (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos a / (sPos b * sPos c)) * fConst a b c : ℝ) : ℂ) • (eP c * iP a * iP b)) =
        ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eP c * iP a * iP b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← add_smul, ← Complex.ofReal_add]
      by_cases hf : fConst a b c = 0
      · simp [hf]
      · refine congrArg (fun r : ℝ => (r : ℂ) • (eP c * iP a * iP b)) ?_
        rw [← add_mul, sPos_ratio_add hf]
    rw [← hsum2, ← hswap, ← two_smul ℂ, smul_smul]
    have h12 : (1 / 2 : ℂ) * 2 = 1 := by ring
    rw [h12, one_smul]
  have hT2B :
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eM a * iP b * iM c)) +
      (-∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eM a * iP b * iM c)) =
      extAdjoint (del2 n k) := by
    rw [extAdjoint_del2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← end_sub_smul, ← Complex.ofReal_sub]
    by_cases hf : fConst a b c = 0
    · simp [hf]
    · refine congrArg (fun r : ℝ => (r : ℂ) • (eM a * iP b * iM c)) ?_
      rw [← sub_mul, sPos_ratio_sub_abc hf]
  rw [delOp, delBarOp, extAdjoint_add, mul_add, add_mul]
  calc lefLambda0 n k * delBar1 n k + lefLambda0 n k * delBar2 n k -
          (delBar1 n k * lefLambda0 n k + delBar2 n k * lefLambda0 n k)
      = (lefLambda0 n k * delBar1 n k - delBar1 n k * lefLambda0 n k) +
        (lefLambda0 n k * delBar2 n k - delBar2 n k * lefLambda0 n k) := by abel
    _ = extAdjoint (del1 n k) + extAdjoint (del2 n k) := by
        rw [h1, h2_split, hT2A]
        calc ∑ a, ∑ b, ∑ c, (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eM a * iP b * iM c) +
                ((-∑ a, ∑ b, ∑ c, (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eM a * iP b * iM c)) +
                 extAdjoint (del1 n k))
            = extAdjoint (del1 n k) +
              ((∑ a, ∑ b, ∑ c, (((sPos c / (sPos a * sPos b)) * fConst a b c : ℝ) : ℂ) • (eM a * iP b * iM c)) +
               (-∑ a, ∑ b, ∑ c, (((sPos b / (sPos a * sPos c)) * fConst a b c : ℝ) : ℂ) • (eM a * iP b * iM c))) := by abel
          _ = extAdjoint (del1 n k) + extAdjoint (del2 n k) := by rw [hT2B]

/-! ### Commutativity of `L` and `Λ` with the Kähler Laplacian `Δ_d` on `invSubspace n k` -/

lemma comm_lefL_dKahler (n k : ℕ) :
    lefL n k * dKahler n k = dKahler n k * lefL n k := by
  rw [dKahler_eq_del_add_delBar, mul_add, add_mul,
    sub_eq_zero.mp (comm_lefL_delOp n k), sub_eq_zero.mp (comm_lefL_delBarOp n k)]

lemma comm_lefL_extAdjoint_dKahler (n k : ℕ) :
    lefL n k * extAdjoint (dKahler n k) - extAdjoint (dKahler n k) * lefL n k =
      Complex.I • (delOp n k - delBarOp n k) := by
  have h1 : lefL n k * extAdjoint (delOp n k) - extAdjoint (delOp n k) * lefL n k =
      (-Complex.I) • delBarOp n k := by
    have h := congrArg extAdjoint (comm_lefLambda_delOp n k)
    simp only [extAdjoint_sub, extAdjoint_mul, extAdjoint_smul, extAdjoint_lefLambda,
      extAdjoint_adjoint, Complex.star_def, map_neg, Complex.conj_I, neg_neg] at h
    calc lefL n k * extAdjoint (delOp n k) - extAdjoint (delOp n k) * lefL n k
        = -(extAdjoint (delOp n k) * lefL n k - lefL n k * extAdjoint (delOp n k)) := by abel
      _ = -(Complex.I • delBarOp n k) := by rw [h]
      _ = (-Complex.I) • delBarOp n k := (end_neg_smul _ _).symm
  have h2 : lefL n k * extAdjoint (delBarOp n k) - extAdjoint (delBarOp n k) * lefL n k =
      Complex.I • delOp n k := by
    have h := congrArg extAdjoint (comm_lefLambda_delBarOp n k)
    simp only [extAdjoint_sub, extAdjoint_mul, extAdjoint_smul, extAdjoint_lefLambda,
      extAdjoint_adjoint, Complex.star_def, Complex.conj_I] at h
    calc lefL n k * extAdjoint (delBarOp n k) - extAdjoint (delBarOp n k) * lefL n k
        = -(extAdjoint (delBarOp n k) * lefL n k - lefL n k * extAdjoint (delBarOp n k)) := by abel
      _ = -((-Complex.I) • delOp n k) := by rw [h]
      _ = Complex.I • delOp n k := by rw [end_neg_smul, neg_neg]
  rw [dKahler_eq_del_add_delBar, extAdjoint_add, mul_add, add_mul]
  calc lefL n k * extAdjoint (delOp n k) + lefL n k * extAdjoint (delBarOp n k) -
          (extAdjoint (delOp n k) * lefL n k + extAdjoint (delBarOp n k) * lefL n k)
      = (lefL n k * extAdjoint (delOp n k) - extAdjoint (delOp n k) * lefL n k) +
        (lefL n k * extAdjoint (delBarOp n k) - extAdjoint (delBarOp n k) * lefL n k) := by abel
    _ = (-Complex.I) • delBarOp n k + Complex.I • delOp n k := by rw [h1, h2]
    _ = Complex.I • (delOp n k - delBarOp n k) := by
        rw [end_smul_sub, end_neg_smul]; abel

/-- Kähler Laplacian `Δ_K = d_K d_K† + d_K† d_K`. -/
noncomputable def kahlerLaplacian (n k : ℕ) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  dKahler n k * extAdjoint (dKahler n k) + extAdjoint (dKahler n k) * dKahler n k

lemma extAdjoint_kahlerLaplacian (n k : ℕ) :
    extAdjoint (kahlerLaplacian n k) = kahlerLaplacian n k := by
  simp only [kahlerLaplacian, extAdjoint_add, extAdjoint_mul, extAdjoint_adjoint]

lemma kahlerLaplacian_preserves_inv {n k : ℕ} {v : ExtSpace (MIdx n k)}
    (hv : v ∈ invSubspace n k) : kahlerLaplacian n k v ∈ invSubspace n k := by
  rw [kahlerLaplacian, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply]
  exact Submodule.add_mem _
    (dKahler_preserves_inv.1 _ (dKahler_preserves_inv.2 _ hv))
    (dKahler_preserves_inv.2 _ (dKahler_preserves_inv.1 _ hv))

lemma comm_lefL_kahlerLaplacian (n k : ℕ) :
    lefL n k * kahlerLaplacian n k - kahlerLaplacian n k * lefL n k =
      (2 * Complex.I) • (delOp n k * delOp n k - delBarOp n k * delBarOp n k) := by
  have hLd := comm_lefL_dKahler n k
  have hLd_adj := comm_lefL_extAdjoint_dKahler n k
  have hA : lefL n k * (dKahler n k * extAdjoint (dKahler n k)) -
      (dKahler n k * extAdjoint (dKahler n k)) * lefL n k =
      dKahler n k * (Complex.I • (delOp n k - delBarOp n k)) := by
    rw [end_comm_mul, hLd, sub_self, zero_mul, zero_add, hLd_adj]
  have hB : lefL n k * (extAdjoint (dKahler n k) * dKahler n k) -
      (extAdjoint (dKahler n k) * dKahler n k) * lefL n k =
      (Complex.I • (delOp n k - delBarOp n k)) * dKahler n k := by
    rw [end_comm_mul, hLd, sub_self, mul_zero, add_zero, hLd_adj]
  rw [kahlerLaplacian, mul_add, add_mul]
  calc lefL n k * (dKahler n k * extAdjoint (dKahler n k)) +
          lefL n k * (extAdjoint (dKahler n k) * dKahler n k) -
        ((dKahler n k * extAdjoint (dKahler n k)) * lefL n k +
          (extAdjoint (dKahler n k) * dKahler n k) * lefL n k)
      = (lefL n k * (dKahler n k * extAdjoint (dKahler n k)) -
          (dKahler n k * extAdjoint (dKahler n k)) * lefL n k) +
        (lefL n k * (extAdjoint (dKahler n k) * dKahler n k) -
          (extAdjoint (dKahler n k) * dKahler n k) * lefL n k) := by abel
    _ = Complex.I • (dKahler n k * (delOp n k - delBarOp n k) +
          (delOp n k - delBarOp n k) * dKahler n k) := by
        rw [hA, hB, mul_smul_comm, smul_mul_assoc, smul_add]
    _ = Complex.I • ((2 : ℂ) • (delOp n k * delOp n k - delBarOp n k * delBarOp n k)) := by
        refine congrArg (fun u => Complex.I • u) ?_
        rw [dKahler_eq_del_add_delBar, add_mul, mul_add, end_mul_sub, end_mul_sub,
          end_sub_mul, end_sub_mul, two_smul]
        abel
    _ = (2 * Complex.I) • (delOp n k * delOp n k - delBarOp n k * delBarOp n k) := by
        rw [smul_smul, mul_comm]

lemma lefL_comm_laplacian_on_inv {n k : ℕ} {v : ExtSpace (MIdx n k)}
    (hv : v ∈ invSubspace n k) :
    kahlerLaplacian n k (lefL n k v) = lefL n k (kahlerLaplacian n k v) := by
  have h := congrFun (congrArg DFunLike.coe (comm_lefL_kahlerLaplacian n k)) v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at h
  have h2 := delOp_sq_and_delBarOp_sq_on_inv hv
  rw [h2.1, h2.2, sub_self, smul_zero] at h
  exact (sub_eq_zero.mp h).symm

/-- Adjoint trick: since `L`, `Λ`, and `Δ_K` preserve `invSubspace n k`, `Δ_K† = Δ_K`, `L† = Λ`,
and `[L, Δ_K] = 0` on `invSubspace n k`, we immediately get `[Λ, Δ_K] = 0` on `invSubspace n k`. -/
lemma lefLambda_comm_laplacian_on_inv {n k : ℕ} {v : ExtSpace (MIdx n k)}
    (hv : v ∈ invSubspace n k) :
    kahlerLaplacian n k (lefLambda n k v) = lefLambda n k (kahlerLaplacian n k v) := by
  set w : ExtSpace (MIdx n k) :=
    kahlerLaplacian n k (lefLambda n k v) - lefLambda n k (kahlerLaplacian n k v)
  have hw_inv : w ∈ invSubspace n k :=
    Submodule.sub_mem _
      (kahlerLaplacian_preserves_inv (lefL_preserves_inv.2 v hv))
      (lefL_preserves_inv.2 _ (kahlerLaplacian_preserves_inv hv))
  have hinner : extInner w w = 0 := by
    have h1 : extInner (kahlerLaplacian n k (lefLambda n k v)) w =
        extInner v (lefL n k (kahlerLaplacian n k w)) := by
      rw [extInner_adjoint, extAdjoint_kahlerLaplacian, extInner_adjoint, extAdjoint_lefLambda]
    have h2 : extInner (lefLambda n k (kahlerLaplacian n k v)) w =
        extInner v (kahlerLaplacian n k (lefL n k w)) := by
      rw [extInner_adjoint, extAdjoint_lefLambda, extInner_adjoint, extAdjoint_kahlerLaplacian]
    have hsub : ∀ u₁ u₂ z : ExtSpace (MIdx n k),
        extInner (u₁ - u₂) z = extInner u₁ z - extInner u₂ z := by
      intro u₁ u₂ z
      have h := extInner_add_left (u₁ - u₂) u₂ z
      rw [sub_add_cancel] at h
      exact eq_sub_of_add_eq h.symm
    change extInner (kahlerLaplacian n k (lefLambda n k v) -
      lefLambda n k (kahlerLaplacian n k v)) w = 0
    rw [hsub, h1, h2, lefL_comm_laplacian_on_inv hw_inv, sub_self]
  exact sub_eq_zero.mp ((extInner_self_eq_zero_iff w).mp hinner)

/-! ### The `sl₂` relations for `(lefH, lefL, lefLambda)` and degree action -/

lemma lefL_maps_deg {n k : ℕ} (r : ℕ) {v : ExtSpace (MIdx n k)} (hv : v ∈ degSubspace r) :
    lefL n k v ∈ degSubspace (r + 2) := by
  rw [lefL, lefL0, LinearMap.smul_apply, LinearMap.sum_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => ?_)
  rw [Module.End.mul_apply]
  exact extE_maps_deg (MIdx.pos a) (r + 1) (extE_maps_deg (MIdx.neg a) r hv)

lemma lefL_mul_lefLambda_sub (n k : ℕ) :
    lefL n k * lefLambda n k - lefLambda n k * lefL n k = lefH n k := by
  have hpair : ∀ a b : PhiU n k,
      (eP a * eM a) * (iP b * iM b) - (iP b * iM b) * (eP a * eM a) =
        if a = b then (1 : Module.End ℂ (ExtSpace (MIdx n k))) - eP a * iP a - eM a * iM a else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      have h1 : eM a * iP a = -(iP a * eM a) := by
        have h := extE_extI_anticomm (MIdx.neg a) (MIdx.pos a)
        simp only [reduceCtorEq, ↓reduceIte] at h
        exact eq_neg_of_add_eq_zero_left h
      have h2 : iM a * eP a = -(eP a * iM a) := by
        have h := extE_extI_anticomm (MIdx.pos a) (MIdx.neg a)
        simp only [reduceCtorEq, ↓reduceIte] at h
        exact eq_neg_of_add_eq_zero_right h
      have hP : iP a * eP a = 1 - eP a * iP a := by
        have h := extE_extI_anticomm (MIdx.pos a) (MIdx.pos a)
        simp only [↓reduceIte] at h
        exact eq_sub_of_add_eq' h
      have hM : iM a * eM a = 1 - eM a * iM a := by
        have h := extE_extI_anticomm (MIdx.neg a) (MIdx.neg a)
        simp only [↓reduceIte] at h
        exact eq_sub_of_add_eq' h
      have hLHS : (eP a * eM a) * (iP a * iM a) = -((eP a * iP a) * (eM a * iM a)) := by
        calc (eP a * eM a) * (iP a * iM a) = eP a * ((eM a * iP a) * iM a) := by simp only [mul_assoc]
          _ = eP a * ((-(iP a * eM a)) * iM a) := by rw [h1]
          _ = -(eP a * ((iP a * eM a) * iM a)) := by rw [end_neg_mul, end_mul_neg]
          _ = -((eP a * iP a) * (eM a * iM a)) := by simp only [mul_assoc]
      have hRHS : (iP a * iM a) * (eP a * eM a) = -((1 - eP a * iP a) * (1 - eM a * iM a)) := by
        calc (iP a * iM a) * (eP a * eM a) = iP a * ((iM a * eP a) * eM a) := by simp only [mul_assoc]
          _ = iP a * ((-(eP a * iM a)) * eM a) := by rw [h2]
          _ = -(iP a * ((eP a * iM a) * eM a)) := by rw [end_neg_mul, end_mul_neg]
          _ = -((iP a * eP a) * (iM a * eM a)) := by simp only [mul_assoc]
          _ = -((1 - eP a * iP a) * (1 - eM a * iM a)) := by rw [hP, hM]
      rw [hLHS, hRHS, end_sub_mul, end_mul_sub, end_mul_sub, one_mul, one_mul, mul_one]
      abel
    · simp only [hab, ↓reduceIte]
      have h_eM_iP : eM a * iP b = -(iP b * eM a) := by
        have h := extE_extI_anticomm (MIdx.neg a) (MIdx.pos b)
        simp only [reduceCtorEq, ↓reduceIte] at h
        exact eq_neg_of_add_eq_zero_left h
      have h_eP_iP : eP a * iP b = -(iP b * eP a) := by
        have h := extE_extI_anticomm (MIdx.pos a) (MIdx.pos b)
        have hne : MIdx.pos a ≠ MIdx.pos b := fun he => hab (MIdx.pos.inj he)
        simp only [hne, ↓reduceIte] at h
        exact eq_neg_of_add_eq_zero_left h
      have h_eM_iM : eM a * iM b = -(iM b * eM a) := by
        have h := extE_extI_anticomm (MIdx.neg a) (MIdx.neg b)
        have hne : MIdx.neg a ≠ MIdx.neg b := fun he => hab (MIdx.neg.inj he)
        simp only [hne, ↓reduceIte] at h
        exact eq_neg_of_add_eq_zero_left h
      have h_eP_iM : eP a * iM b = -(iM b * eP a) := by
        have h := extE_extI_anticomm (MIdx.pos a) (MIdx.neg b)
        simp only [reduceCtorEq, ↓reduceIte] at h
        exact eq_neg_of_add_eq_zero_left h
      have heq : (eP a * eM a) * (iP b * iM b) = (iP b * iM b) * (eP a * eM a) := by
        have hcomm_iP : (eP a * eM a) * iP b = iP b * (eP a * eM a) := by
          calc (eP a * eM a) * iP b = eP a * (eM a * iP b) := mul_assoc _ _ _
            _ = -(eP a * (iP b * eM a)) := by rw [h_eM_iP, end_mul_neg]
            _ = -((eP a * iP b) * eM a) := by rw [mul_assoc]
            _ = -(-(iP b * eP a * eM a)) := by rw [h_eP_iP, end_neg_mul]
            _ = iP b * (eP a * eM a) := by rw [neg_neg, mul_assoc]
        have hcomm_iM : (eP a * eM a) * iM b = iM b * (eP a * eM a) := by
          calc (eP a * eM a) * iM b = eP a * (eM a * iM b) := mul_assoc _ _ _
            _ = -(eP a * (iM b * eM a)) := by rw [h_eM_iM, end_mul_neg]
            _ = -((eP a * iM b) * eM a) := by rw [mul_assoc]
            _ = -(-(iM b * eP a * eM a)) := by rw [h_eP_iM, end_neg_mul]
            _ = iM b * (eP a * eM a) := by rw [neg_neg, mul_assoc]
        calc (eP a * eM a) * (iP b * iM b) = ((eP a * eM a) * iP b) * iM b := (mul_assoc _ _ _).symm
          _ = (iP b * (eP a * eM a)) * iM b := by rw [hcomm_iP]
          _ = iP b * ((eP a * eM a) * iM b) := mul_assoc _ _ _
          _ = (iP b * iM b) * (eP a * eM a) := by rw [hcomm_iM, mul_assoc]
      rw [heq, sub_self]
  have h0 : lefL0 n k * lefLambda0 n k - lefLambda0 n k * lefL0 n k = -(lefH n k) := by
    have hL : lefL0 n k * lefLambda0 n k =
        ∑ a : PhiU n k, ∑ b : PhiU n k, (eP a * eM a) * (iP b * iM b) := by
      simp only [lefL0, lefLambda0, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    have hR : lefLambda0 n k * lefL0 n k =
        ∑ a : PhiU n k, ∑ b : PhiU n k, (iP b * iM b) * (eP a * eM a) := by
      simp only [lefL0, lefLambda0, Finset.sum_mul, Finset.mul_sum]
    rw [hL, hR, ← Finset.sum_sub_distrib, lefH, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    simp_rw [hpair]
    rw [Finset.sum_ite_eq Finset.univ a]
    simp only [Finset.mem_univ, ↓reduceIte]
    abel
  rw [lefL, lefLambda, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_smul, Complex.I_mul_I, ← end_smul_sub, h0, neg_one_smul, neg_neg]

lemma lefH_apply {n k : ℕ} (f : ExtSpace (MIdx n k)) (S : Finset (MIdx n k)) :
    lefH n k f S = (((S.card : ℤ) - Fintype.card (PhiU n k)) : ℂ) * f S := by
  simp only [lefH, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.add_apply,
    Module.End.one_apply, Finset.sum_apply, Pi.sub_apply, Pi.add_apply,
    eP, eM, iP, iM, extE_mul_extI_apply]
  have hsum :
      (∑ a : PhiU n k, ((if MIdx.pos a ∈ S then f S else 0) +
        (if MIdx.neg a ∈ S then f S else 0) - f S)) =
      (∑ a : PhiU n k, ((if MIdx.pos a ∈ S then (1 : ℂ) else 0) +
        (if MIdx.neg a ∈ S then (1 : ℂ) else 0) - 1)) * f S := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  rw [hsum]
  refine congrArg (· * f S) ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  have hcard :
      (∑ a : PhiU n k, (if MIdx.pos a ∈ S then (1 : ℂ) else 0)) +
      (∑ a : PhiU n k, (if MIdx.neg a ∈ S then (1 : ℂ) else 0)) = (S.card : ℂ) := by
    rw [← sum_mIdx (fun x : MIdx n k => if x ∈ S then (1 : ℂ) else 0)]
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hcard]
  push_cast
  ring

lemma lefH_on_degSubspace {n k : ℕ} (r : ℕ) {v : ExtSpace (MIdx n k)} (hv : v ∈ degSubspace r) :
    lefH n k v = (((r : ℤ) - Fintype.card (PhiU n k)) : ℂ) • v := by
  ext S
  rw [lefH_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hS : S.card = r
  · rw [hS]
  · rw [hv S hS, mul_zero, mul_zero]

lemma comm_num_extE {n k : ℕ} (x y : MIdx n k) :
    (extE x * extI x) * extE y - extE y * (extE x * extI x) =
      if x = y then extE y else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have h1 : extI x * extE x = 1 - extE x * extI x := by
      have h := extE_extI_anticomm x x
      simp only [↓reduceIte] at h
      exact eq_sub_of_add_eq' h
    have h2 : extE x * extE x = 0 := extE_mul_extE_self x
    calc (extE x * extI x) * extE x - extE x * (extE x * extI x)
        = extE x * (extI x * extE x) - (extE x * extE x) * extI x := by simp only [mul_assoc]
      _ = extE x * (1 - extE x * extI x) - 0 * extI x := by rw [h1, h2]
      _ = extE x - (extE x * extE x) * extI x - 0 := by
          rw [end_mul_sub, mul_one, zero_mul, mul_assoc]
      _ = extE x := by rw [h2, zero_mul, sub_zero, sub_zero]
  · simp only [hxy, ↓reduceIte]
    have h1 : extI x * extE y = -(extE y * extI x) := by
      have h := extE_extI_anticomm y x
      have hyx : y ≠ x := Ne.symm hxy
      simp only [hyx, ↓reduceIte] at h
      exact eq_neg_of_add_eq_zero_right h
    have heq : (extE x * extI x) * extE y = extE y * (extE x * extI x) := by
      calc (extE x * extI x) * extE y = extE x * (extI x * extE y) := mul_assoc _ _ _
        _ = -(extE x * (extE y * extI x)) := by rw [h1, end_mul_neg]
        _ = -((extE x * extE y) * extI x) := by rw [mul_assoc]
        _ = -(-(extE y * extE x * extI x)) := by rw [extE_mul_extE_neg x y, end_neg_mul]
        _ = extE y * (extE x * extI x) := by rw [neg_neg, mul_assoc]
    rw [heq, sub_self]

lemma comm_lefH_lefL (n k : ℕ) :
    lefH n k * lefL n k - lefL n k * lefH n k = (2 : ℂ) • lefL n k := by
  suffices h0 : lefH n k * lefL0 n k - lefL0 n k * lefH n k = (2 : ℂ) • lefL0 n k by
    rw [lefL, mul_smul_comm, smul_mul_assoc, ← end_smul_sub, h0, smul_comm]
  have hterm : ∀ b : PhiU n k,
      lefH n k * (eP b * eM b) - (eP b * eM b) * lefH n k = (2 : ℂ) • (eP b * eM b) := by
    intro b
    have hP : lefH n k * eP b - eP b * lefH n k = eP b := by
      simp only [lefH, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have h1 : ∀ a : PhiU n k,
          (eP a * iP a + eM a * iM a - 1) * eP b - eP b * (eP a * iP a + eM a * iM a - 1) =
            if a = b then eP b else 0 := by
        intro a
        have ha1 := comm_num_extE (MIdx.pos a) (MIdx.pos b)
        have ha2 := comm_num_extE (MIdx.neg a) (MIdx.pos b)
        simp only [reduceCtorEq, ↓reduceIte] at ha2
        have heq_sub :
            (eP a * iP a + eM a * iM a - 1) * eP b - eP b * (eP a * iP a + eM a * iM a - 1) =
              ((eP a * iP a) * eP b - eP b * (eP a * iP a)) +
              ((eM a * iM a) * eP b - eP b * (eM a * iM a)) := by
          rw [end_sub_mul, end_mul_sub, add_mul, mul_add, one_mul, mul_one]; abel
        rw [heq_sub]
        simp only [eP, eM, iP, iM]
        rw [ha1, ha2, add_zero]
        by_cases hab : a = b
        · subst hab; simp
        · have hne : MIdx.pos a ≠ MIdx.pos b := fun h => hab (MIdx.pos.inj h)
          simp [hab, hne]
      simp_rw [h1]
      rw [Finset.sum_ite_eq' Finset.univ b]
      simp
    have hM : lefH n k * eM b - eM b * lefH n k = eM b := by
      simp only [lefH, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have h1 : ∀ a : PhiU n k,
          (eP a * iP a + eM a * iM a - 1) * eM b - eM b * (eP a * iP a + eM a * iM a - 1) =
            if a = b then eM b else 0 := by
        intro a
        have ha1 := comm_num_extE (MIdx.pos a) (MIdx.neg b)
        have ha2 := comm_num_extE (MIdx.neg a) (MIdx.neg b)
        simp only [reduceCtorEq, ↓reduceIte] at ha1
        have heq_sub :
            (eP a * iP a + eM a * iM a - 1) * eM b - eM b * (eP a * iP a + eM a * iM a - 1) =
              ((eP a * iP a) * eM b - eM b * (eP a * iP a)) +
              ((eM a * iM a) * eM b - eM b * (eM a * iM a)) := by
          rw [end_sub_mul, end_mul_sub, add_mul, mul_add, one_mul, mul_one]; abel
        rw [heq_sub]
        simp only [eP, eM, iP, iM]
        rw [ha1, ha2, zero_add]
        by_cases hab : a = b
        · subst hab; simp
        · have hne : MIdx.neg a ≠ MIdx.neg b := fun h => hab (MIdx.neg.inj h)
          simp [hab, hne]
      simp_rw [h1]
      rw [Finset.sum_ite_eq' Finset.univ b]
      simp
    rw [end_comm_mul, hP, hM, two_smul]
  simp only [lefL0, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, hterm,
    Finset.smul_sum]

lemma comm_lefH_lefLambda (n k : ℕ) :
    lefH n k * lefLambda n k - lefLambda n k * lefH n k = -((2 : ℂ) • lefLambda n k) := by
  have h := congrArg extAdjoint (comm_lefH_lefL n k)
  simp only [extAdjoint_sub, extAdjoint_mul, extAdjoint_smul, extAdjoint_lefH,
    extAdjoint_lefL, Complex.star_def] at h
  have h2 : starRingEnd ℂ (2 : ℂ) = 2 := by simp only [map_ofNat]
  rw [h2] at h
  calc lefH n k * lefLambda n k - lefLambda n k * lefH n k
      = -(lefLambda n k * lefH n k - lefH n k * lefLambda n k) := by abel
    _ = -((2 : ℂ) • lefLambda n k) := by rw [h]

/-! ### Hard Lefschetz Theorem for the relative Chevalley–Eilenberg complex -/

/-- Polymorphic finrank identification avoiding kernel unfolding of concrete submodules. -/
private lemma finrank_comap_inf_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B C : Submodule ℂ V) :
    Module.finrank ℂ (Submodule.comap (A ⊓ C).subtype B) =
      Module.finrank ℂ ↥((A ⊓ B) ⊓ C) := by
  refine LinearEquiv.finrank_eq
    { toFun := fun v => ⟨v.1.1, ⟨⟨v.1.2.1, v.2⟩, v.1.2.2⟩⟩
      invFun := fun v => ⟨⟨v.1, ⟨v.2.1.1, v.2.2⟩⟩, v.2.1.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Polymorphic restriction of an `sl₂` triple to a submodule `H ≤ V`, avoiding kernel unfolding
of concrete operators. -/
private lemma finrank_rising_of_submodule_sl2
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Submodule ℂ V) (deg : ℕ → Submodule ℂ V) (D : ℕ) (Hop E F : Module.End ℂ V)
    (hE_H : ∀ v ∈ H, E v ∈ H) (hF_H : ∀ v ∈ H, F v ∈ H) (hH_H : ∀ v ∈ H, Hop v ∈ H)
    (hHop : ∀ p, ∀ v ∈ deg p, Hop v = (((2 * p : ℤ) - D) : ℂ) • v)
    (hEmap : ∀ p, ∀ v ∈ deg p, E v ∈ deg (p + 1))
    (hEF : E * F - F * E = Hop)
    (hHE : Hop * E - E * Hop = (2 : ℂ) • E)
    (hHF : Hop * F - F * Hop = -((2 : ℂ) • F)) :
    ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ D / 2 →
      Module.finrank ℂ (Submodule.comap H.subtype (deg i)) ≤
      Module.finrank ℂ (Submodule.comap H.subtype (deg j)) := by
  let Eop : Module.End ℂ ↥H :=
    { toFun := fun v => ⟨E v.1, hE_H v.1 v.2⟩
      map_add' := fun u v => Subtype.ext (map_add E u.1 v.1)
      map_smul' := fun c v => Subtype.ext (map_smul E c v.1) }
  let Fop : Module.End ℂ ↥H :=
    { toFun := fun v => ⟨F v.1, hF_H v.1 v.2⟩
      map_add' := fun u v => Subtype.ext (map_add F u.1 v.1)
      map_smul' := fun c v => Subtype.ext (map_smul F c v.1) }
  let Hop' : Module.End ℂ ↥H :=
    { toFun := fun v => ⟨Hop v.1, hH_H v.1 v.2⟩
      map_add' := fun u v => Subtype.ext (map_add Hop u.1 v.1)
      map_smul' := fun c v => Subtype.ext (map_smul Hop c v.1) }
  exact finrank_rising_of_graded_sl2 (fun p => Submodule.comap H.subtype (deg p)) D Hop' Eop Fop
    (fun p v hv => Subtype.ext (hHop p v.1 hv))
    (fun p v hv => hEmap p v.1 hv)
    (LinearMap.ext fun v => Subtype.ext (congrFun (congrArg DFunLike.coe hEF) v.1))
    (LinearMap.ext fun v => Subtype.ext (congrFun (congrArg DFunLike.coe hHE) v.1))
    (LinearMap.ext fun v => Subtype.ext (congrFun (congrArg DFunLike.coe hHF) v.1))

/-- **Finite-Dimensional Homogeneous Kähler Hard Lefschetz Theorem**:
for all `n, k : ℕ`, the even Betti numbers `p ↦ cochainBetti (invDeg n k) (dUnscaled n k) (2 * p)`
of the relative Chevalley–Eilenberg complex `(⋀ m*)^l` are nondecreasing for `p ≤ D / 2`, where
`D = Fintype.card (PhiU n k)`. -/
public theorem cochainBetti_dUnscaled_rising (n k : ℕ) :
    ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Fintype.card (PhiU n k) / 2 →
      cochainBetti (invDeg n k) (dUnscaled n k) (2 * i) ≤
      cochainBetti (invDeg n k) (dUnscaled n k) (2 * j) := by
  have hL_H : ∀ v ∈ invSubspace n k ⊓ LinearMap.ker (kahlerLaplacian n k),
      lefL n k v ∈ invSubspace n k ⊓ LinearMap.ker (kahlerLaplacian n k) := by
    intro v hv
    refine ⟨lefL_preserves_inv.1 v hv.1, ?_⟩
    change kahlerLaplacian n k (lefL n k v) = 0
    have hv0 : kahlerLaplacian n k v = 0 := hv.2
    rw [lefL_comm_laplacian_on_inv hv.1, hv0, map_zero]
  have hLam_H : ∀ v ∈ invSubspace n k ⊓ LinearMap.ker (kahlerLaplacian n k),
      lefLambda n k v ∈ invSubspace n k ⊓ LinearMap.ker (kahlerLaplacian n k) := by
    intro v hv
    refine ⟨lefL_preserves_inv.2 v hv.1, ?_⟩
    change kahlerLaplacian n k (lefLambda n k v) = 0
    have hv0 : kahlerLaplacian n k v = 0 := hv.2
    rw [lefLambda_comm_laplacian_on_inv hv.1, hv0, map_zero]
  have hH_H : ∀ v ∈ invSubspace n k ⊓ LinearMap.ker (kahlerLaplacian n k),
      lefH n k v ∈ invSubspace n k ⊓ LinearMap.ker (kahlerLaplacian n k) := by
    intro v hv
    rw [← lefL_mul_lefLambda_sub]
    exact Submodule.sub_mem _ (hL_H _ (hLam_H v hv)) (hLam_H _ (hL_H v hv))
  have h_sl2 := finrank_rising_of_submodule_sl2
    (invSubspace n k ⊓ LinearMap.ker (kahlerLaplacian n k))
    (fun p => degSubspace (2 * p))
    (Fintype.card (PhiU n k))
    (lefH n k) (lefL n k) (lefLambda n k)
    hL_H hLam_H hH_H
    (fun p v hv => by
      have h := lefH_on_degSubspace (2 * p) hv
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using h)
    (fun p v hv => by
      have h2 : 2 * (p + 1) = 2 * p + 2 := by omega
      rw [h2]
      exact lefL_maps_deg (2 * p) hv)
    (lefL_mul_lefLambda_sub n k)
    (comm_lefH_lefL n k)
    (comm_lefH_lefLambda n k)
  have hHodge := hodge_ker_laplacian (invDeg n k) (dKahler n k)
    (fun r v hv => ⟨dKahler_preserves_inv.1 v hv.1, dKahler_maps_deg r hv.2⟩)
    (fun r v hv => ⟨dKahler_preserves_inv.2 v hv.1, extAdjoint_dKahler_maps_deg r hv.2⟩)
    (fun v hv => extAdjoint_dKahler_deg_zero hv.2)
    (fun _ v hv => dKahler_sq_on_inv hv.1)
  have hfin_eq : ∀ p,
      Module.finrank ℂ (Submodule.comap
        (invSubspace n k ⊓ LinearMap.ker (kahlerLaplacian n k)).subtype (degSubspace (2 * p))) =
      cochainBetti (invDeg n k) (dUnscaled n k) (2 * p) := by
    intro p
    rw [← cochainBetti_dKahler_eq_dUnscaled, ← hHodge.2 (2 * p)]
    exact finrank_comap_inf_eq (invSubspace n k) (degSubspace (2 * p))
      (LinearMap.ker (kahlerLaplacian n k))
  intro i j hij hj
  rw [← hfin_eq i, ← hfin_eq j]
  exact h_sl2 hij hj

end LefschetzAndHardLefschetz

end FlagMajor
