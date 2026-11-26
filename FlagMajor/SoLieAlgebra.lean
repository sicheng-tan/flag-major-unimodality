/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring

/-!
# Concrete Lie algebra `so(2n+1, ℝ)` and its maximal parabolic `l = gl(n-k) ⊕ so(2k+1)`

We realize `so(2n+1, ℝ)` as `(2n+1) × (2n+1)` matrices skew-symmetric with respect to the
antidiagonal form `soRev i = 2n - i`, with invariant bilinear form `soForm A B = (1/2) tr(A B)`.

Key facts proved in this file:
1. Explicit root basis `{cartanMat i} ∪ {rootMat α} ∪ {(rootMat α)ᵀ}` for `α : PosRoot n`,
   orthonormal under `soForm (·) (·)ᵀ` and complete on `IsSoMat` (`soMat_eq_sum_basis`,
   `soForm_parseval`).
2. Parabolic `ad(z)`-grading for `k < n` (`m = n - k`) with eigenvalues in `{0, 1, 2}`:
   `PhiJ n k` (`zWeight = 0`) and `PhiU n k` (`zWeight ∈ {1, 2}`), with
   `2 * card (PhiU n k) = (n - k) * (n + 3 * k + 1)`.
3. Half-sum of roots `rhoVec`, `rhoJVec`, `rhoUVec = ((n + k) / 2) • zVec`, orthogonality
   `⟨rhoJVec, rhoUVec⟩ = 0`, and the exact quadratic Casimir identity needed for Kostant's
   Laplacian formula.
-/

@[expose] public section

namespace FlagMajor

open scoped Matrix

section SoMatrix

/-- Antidiagonal reversal `i ↦ 2n - i` on `Fin (2n + 1)`. -/
def soRev {n : ℕ} (i : Fin (2 * n + 1)) : Fin (2 * n + 1) :=
  ⟨2 * n - i.1, by omega⟩

@[simp] lemma soRev_val {n : ℕ} (i : Fin (2 * n + 1)) : (soRev i).1 = 2 * n - i.1 := rfl

@[simp] lemma soRev_soRev {n : ℕ} (i : Fin (2 * n + 1)) : soRev (soRev i) = i := by
  ext; simp only [soRev_val]; omega

lemma soRev_injective {n : ℕ} : Function.Injective (soRev (n := n)) :=
  Function.LeftInverse.injective soRev_soRev

@[simp] lemma soRev_inj {n : ℕ} {i j : Fin (2 * n + 1)} : soRev i = soRev j ↔ i = j :=
  soRev_injective.eq_iff

/-- Embedding `Fin n` into the top `n` indices `{0, ..., n - 1}` of `Fin (2n + 1)`. -/
def soTop {n : ℕ} (i : Fin n) : Fin (2 * n + 1) := ⟨i.1, by omega⟩

/-- Embedding `Fin n` into the bottom `n` indices `{2n, ..., n + 1}` of `Fin (2n + 1)`
via `soRev (soTop i)`. -/
def soBot {n : ℕ} (i : Fin n) : Fin (2 * n + 1) := ⟨2 * n - i.1, by omega⟩

/-- The middle index `n` of `Fin (2n + 1)`. -/
def soMid (n : ℕ) : Fin (2 * n + 1) := ⟨n, by omega⟩

@[simp] lemma soRev_soTop {n : ℕ} (i : Fin n) : soRev (soTop i) = soBot i := rfl

@[simp] lemma soRev_soBot {n : ℕ} (i : Fin n) : soRev (soBot i) = soTop i := by
  ext; simp only [soRev_val, soBot, soTop]; omega

@[simp] lemma soRev_soMid (n : ℕ) : soRev (soMid n) = soMid n := by
  ext; simp only [soRev_val, soMid]; omega

lemma soTop_inj {n : ℕ} {i j : Fin n} : soTop i = soTop j ↔ i = j := by
  constructor
  · intro h; exact Fin.ext (congrArg (Fin.val : Fin (2 * n + 1) → ℕ) h)
  · rintro rfl; rfl

lemma soBot_inj {n : ℕ} {i j : Fin n} : soBot i = soBot j ↔ i = j := by
  rw [← soRev_soTop, ← soRev_soTop, soRev_inj, soTop_inj]

lemma soTop_ne_soBot {n : ℕ} (i j : Fin n) : soTop i ≠ soBot j := by
  intro h; have := congrArg Fin.val h; simp only [soTop, soBot] at this; omega

lemma soTop_ne_soMid {n : ℕ} (i : Fin n) : soTop i ≠ soMid n := by
  intro h; have := congrArg Fin.val h; simp only [soTop, soMid] at this; omega

lemma soBot_ne_soMid {n : ℕ} (i : Fin n) : soBot i ≠ soMid n := by
  intro h; have := congrArg Fin.val h; simp only [soBot, soMid] at this; omega

/-- `(2n + 1) × (2n + 1)` real matrices. -/
abbrev SoMat (n : ℕ) := Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ

/-- Predicate for membership in `so(2n + 1, ℝ)` (antidiagonal skew-symmetry). -/
def IsSoMat {n : ℕ} (A : SoMat n) : Prop :=
  ∀ i j, A i j = -A (soRev j) (soRev i)

/-- Matrix commutator `[A, B] = A B - B A`. -/
def soBracket {n : ℕ} (A B : SoMat n) : SoMat n := A * B - B * A

/-- Invariant trace bilinear form `B(A, B) = (1/2) tr(A B)`. -/
noncomputable def soForm {n : ℕ} (A B : SoMat n) : ℝ := (1 / 2 : ℝ) * Matrix.trace (A * B)

lemma soForm_symm {n : ℕ} (A B : SoMat n) : soForm A B = soForm B A := by
  rw [soForm, soForm, Matrix.trace_mul_comm]

lemma soForm_transpose {n : ℕ} (A B : SoMat n) : soForm Aᵀ Bᵀ = soForm A B := by
  rw [soForm, soForm, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]

lemma soForm_add_left {n : ℕ} (A₁ A₂ B : SoMat n) :
    soForm (A₁ + A₂) B = soForm A₁ B + soForm A₂ B := by
  simp only [soForm, add_mul, Matrix.trace_add, mul_add]

lemma soForm_add_right {n : ℕ} (A B₁ B₂ : SoMat n) :
    soForm A (B₁ + B₂) = soForm A B₁ + soForm A B₂ := by
  simp only [soForm, mul_add, Matrix.trace_add, mul_add]

lemma soForm_smul_left {n : ℕ} (c : ℝ) (A B : SoMat n) :
    soForm (c • A) B = c * soForm A B := by
  simp only [soForm, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring

lemma soForm_smul_right {n : ℕ} (c : ℝ) (A B : SoMat n) :
    soForm A (c • B) = c * soForm A B := by
  simp only [soForm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring

lemma soForm_zero_left {n : ℕ} (B : SoMat n) : soForm (0 : SoMat n) B = 0 := by
  simp [soForm]

lemma soForm_zero_right {n : ℕ} (A : SoMat n) : soForm A (0 : SoMat n) = 0 := by
  simp [soForm]

lemma soForm_neg_left {n : ℕ} (A B : SoMat n) : soForm (-A) B = -soForm A B := by
  simp [soForm]

lemma soForm_neg_right {n : ℕ} (A B : SoMat n) : soForm A (-B) = -soForm A B := by
  simp [soForm]

lemma soForm_sum_left {n : ℕ} {α : Type*} (s : Finset α) (f : α → SoMat n) (B : SoMat n) :
    soForm (∑ a ∈ s, f a) B = ∑ a ∈ s, soForm (f a) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [soForm]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, soForm_add_left, ih]

lemma soForm_sum_right {n : ℕ} {α : Type*} (s : Finset α) (A : SoMat n) (f : α → SoMat n) :
    soForm A (∑ a ∈ s, f a) = ∑ a ∈ s, soForm A (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [soForm]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, soForm_add_right, ih]

lemma soForm_bracket {n : ℕ} (A B C : SoMat n) :
    soForm (soBracket A B) C = soForm A (soBracket B C) := by
  simp only [soForm, soBracket, sub_mul, mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  have h1 : Matrix.trace (B * (A * C)) = Matrix.trace (A * (C * B)) := by
    rw [Matrix.trace_mul_comm B (A * C), Matrix.mul_assoc]
  rw [h1]

lemma soBracket_self {n : ℕ} (A : SoMat n) : soBracket A A = 0 := by
  simp [soBracket]

lemma soBracket_skew {n : ℕ} (A B : SoMat n) : soBracket A B = -soBracket B A := by
  simp [soBracket]

lemma soBracket_jacobi {n : ℕ} (A B C : SoMat n) :
    soBracket (soBracket A B) C + soBracket (soBracket B C) A + soBracket (soBracket C A) B = 0 := by
  simp only [soBracket]; noncomm_ring

lemma soBracket_transpose {n : ℕ} (A B : SoMat n) :
    (soBracket A B)ᵀ = -soBracket Aᵀ Bᵀ := by
  simp only [soBracket, Matrix.transpose_sub, Matrix.transpose_mul, neg_sub]

lemma soBracket_add_left {n : ℕ} (A₁ A₂ B : SoMat n) :
    soBracket (A₁ + A₂) B = soBracket A₁ B + soBracket A₂ B := by
  simp only [soBracket, add_mul, mul_add]; abel

lemma soBracket_add_right {n : ℕ} (A B₁ B₂ : SoMat n) :
    soBracket A (B₁ + B₂) = soBracket A B₁ + soBracket A B₂ := by
  simp only [soBracket, add_mul, mul_add]; abel

lemma soBracket_smul_left {n : ℕ} (c : ℝ) (A B : SoMat n) :
    soBracket (c • A) B = c • soBracket A B := by
  simp only [soBracket, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

lemma soBracket_smul_right {n : ℕ} (c : ℝ) (A B : SoMat n) :
    soBracket A (c • B) = c • soBracket A B := by
  simp only [soBracket, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

lemma isSoMat_zero {n : ℕ} : IsSoMat (0 : SoMat n) := fun _ _ => by simp

lemma isSoMat_add {n : ℕ} {A B : SoMat n} (hA : IsSoMat A) (hB : IsSoMat B) :
    IsSoMat (A + B) := fun i j => by simp [hA i j, hB i j]; ring

lemma isSoMat_smul {n : ℕ} (c : ℝ) {A : SoMat n} (hA : IsSoMat A) :
    IsSoMat (c • A) := fun i j => by simp [hA i j]

lemma isSoMat_transpose {n : ℕ} {A : SoMat n} (hA : IsSoMat A) : IsSoMat Aᵀ :=
  fun i j => by simp only [Matrix.transpose_apply]; exact hA j i

lemma isSoMat_bracket {n : ℕ} {A B : SoMat n} (hA : IsSoMat A) (hB : IsSoMat B) :
    IsSoMat (soBracket A B) := by
  intro i j
  simp only [soBracket, Matrix.sub_apply, Matrix.mul_apply]
  let revEquiv : Fin (2 * n + 1) ≃ Fin (2 * n + 1) :=
    ⟨soRev, soRev, soRev_soRev, soRev_soRev⟩
  have h1 : ∑ k : Fin (2 * n + 1), A i k * B k j =
      ∑ k : Fin (2 * n + 1), B (soRev j) k * A k (soRev i) := by
    refine Fintype.sum_equiv revEquiv _ _ fun k => ?_
    change A i k * B k j = B (soRev j) (soRev k) * A (soRev k) (soRev i)
    rw [hA i k, hB k j]; ring
  have h2 : ∑ k : Fin (2 * n + 1), B i k * A k j =
      ∑ k : Fin (2 * n + 1), A (soRev j) k * B k (soRev i) := by
    refine Fintype.sum_equiv revEquiv _ _ fun k => ?_
    change B i k * A k j = A (soRev j) (soRev k) * B (soRev k) (soRev i)
    rw [hB i k, hA k j]; ring
  rw [h1, h2]; ring

/-- Elementary matrix `E_{a, b}` with `1` at `(a, b)` and `0` elsewhere. -/
def matE {n : ℕ} (a b : Fin (2 * n + 1)) : SoMat n :=
  Matrix.single a b (1 : ℝ)

/-- Elementary `so(2n+1)` generator `E_{a, b} - E_{soRev b, soRev a}`. -/
def soElem {n : ℕ} (a b : Fin (2 * n + 1)) : SoMat n :=
  matE a b - matE (soRev b) (soRev a)

lemma matE_apply {n : ℕ} (a b i j : Fin (2 * n + 1)) :
    matE a b i j = if a = i ∧ b = j then 1 else 0 := by
  simp [matE, Matrix.single]

lemma matE_transpose {n : ℕ} (a b : Fin (2 * n + 1)) :
    (matE a b)ᵀ = matE b a := by
  ext i j; simp [matE_apply, and_comm]

lemma matE_mul_matE {n : ℕ} (a b c d : Fin (2 * n + 1)) :
    matE a b * matE c d = if b = c then matE a d else 0 := by
  ext i j
  simp only [Matrix.mul_apply, matE_apply]
  split_ifs with hbc
  · subst hbc
    rw [Finset.sum_eq_single b]
    · by_cases hi : a = i <;> by_cases hj : d = j <;> simp [hi, hj, matE_apply]
    · intro k _ hkb
      have : ¬(a = i ∧ b = k) := fun h => hkb h.2.symm
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : b = k
    · have : c ≠ k := fun h => hbc (h1.trans h.symm)
      simp [this]
    · simp [h1]

lemma trace_matE {n : ℕ} (a b : Fin (2 * n + 1)) :
    Matrix.trace (matE a b) = if a = b then 1 else 0 := by
  simp only [Matrix.trace, Matrix.diag, matE_apply]
  split_ifs with hab
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka; simp [hka.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h : a = k
    · have : b ≠ k := fun hb => hab (h.trans hb.symm)
      simp [this]
    · simp [h]

lemma soForm_matE {n : ℕ} (X : SoMat n) (a b : Fin (2 * n + 1)) :
    soForm X (matE a b) = (1 / 2 : ℝ) * X b a := by
  simp only [soForm, Matrix.trace, Matrix.diag, Matrix.mul_apply, matE_apply]
  congr 1
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka; simp [hka.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro j _ hjb
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hjb.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma soForm_soElem_of_isSoMat {n : ℕ} {X : SoMat n} (hX : IsSoMat X)
    (a b : Fin (2 * n + 1)) :
    soForm X (soElem a b) = X b a := by
  simp only [soElem, sub_eq_add_neg, soForm_add_right, soForm_neg_right, soForm_matE]
  have h := hX b a
  linarith

lemma isSoMat_soElem {n : ℕ} (a b : Fin (2 * n + 1)) : IsSoMat (soElem a b) := by
  intro i j
  simp only [soElem, Matrix.sub_apply, matE_apply]
  have h1 : (if a = i ∧ b = j then (1 : ℝ) else 0) =
      (if soRev b = soRev j ∧ soRev a = soRev i then 1 else 0) := by
    refine if_congr ?_ rfl rfl
    simp [and_comm]
  have h2 : (if soRev b = i ∧ soRev a = j then (1 : ℝ) else 0) =
      (if a = soRev j ∧ b = soRev i then 1 else 0) := by
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rw [← h2, soRev_soRev], by rw [← h1, soRev_soRev]⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h2, soRev_soRev], by rw [h1, soRev_soRev]⟩
  rw [h1, h2]; ring

lemma soElem_transpose {n : ℕ} (a b : Fin (2 * n + 1)) :
    (soElem a b)ᵀ = soElem b a := by
  simp only [soElem, Matrix.transpose_sub, matE_transpose]

lemma soElem_rev {n : ℕ} (a b : Fin (2 * n + 1)) :
    soElem (soRev b) (soRev a) = -soElem a b := by
  simp [soElem]

end SoMatrix

section Roots

/-- Positive roots of `B_n` (`so(2n + 1)`):
* `diff i j h`: `e_i - e_j` (`0 ≤ i < j < n`),
* `sum i j h`: `e_i + e_j` (`0 ≤ i < j < n`),
* `short i`: `e_i` (`0 ≤ i < n`). -/
inductive PosRoot (n : ℕ) where
  | diff (i j : Fin n) (h : i < j)
  | sum (i j : Fin n) (h : i < j)
  | short (i : Fin n)
  deriving DecidableEq

/-- Canonical encoding of `PosRoot n` into `ℕ` for `LinearOrder`. -/
def PosRoot.toCode {n : ℕ} : PosRoot n → ℕ
  | .diff i j _ => i.1 * n + j.1
  | .sum i j _ => n * n + i.1 * n + j.1
  | .short i => 2 * (n * n) + i.1

lemma PosRoot.toCode_injective {n : ℕ} : Function.Injective (PosRoot.toCode (n := n)) := by
  intro a b h
  cases a with
  | diff i₁ j₁ h₁ =>
    have hlt₁ : i₁.1 * n + j₁.1 < n * n := by nlinarith [i₁.2, j₁.2]
    cases b with
    | diff i₂ j₂ h₂ =>
      simp only [PosRoot.toCode] at h
      have hi : i₁.1 = i₂.1 := by nlinarith [i₁.2, j₁.2, i₂.2, j₂.2]
      have hj : j₁.1 = j₂.1 := by nlinarith [i₁.2, j₁.2, i₂.2, j₂.2]
      have hi' : i₁ = i₂ := Fin.ext hi
      have hj' : j₁ = j₂ := Fin.ext hj
      subst hi'; subst hj'; rfl
    | sum i₂ j₂ _ => simp only [PosRoot.toCode] at h; omega
    | short i₂ => simp only [PosRoot.toCode] at h; omega
  | sum i₁ j₁ h₁ =>
    have hlt₁ : i₁.1 * n + j₁.1 < n * n := by nlinarith [i₁.2, j₁.2]
    cases b with
    | diff i₂ j₂ _ =>
      have hlt₂ : i₂.1 * n + j₂.1 < n * n := by nlinarith [i₂.2, j₂.2]
      simp only [PosRoot.toCode] at h; omega
    | sum i₂ j₂ h₂ =>
      simp only [PosRoot.toCode] at h
      have hi : i₁.1 = i₂.1 := by nlinarith [i₁.2, j₁.2, i₂.2, j₂.2]
      have hj : j₁.1 = j₂.1 := by nlinarith [i₁.2, j₁.2, i₂.2, j₂.2]
      have hi' : i₁ = i₂ := Fin.ext hi
      have hj' : j₁ = j₂ := Fin.ext hj
      subst hi'; subst hj'; rfl
    | short i₂ => simp only [PosRoot.toCode] at h; omega
  | short i₁ =>
    cases b with
    | diff i₂ j₂ _ =>
      have hlt₂ : i₂.1 * n + j₂.1 < n * n := by nlinarith [i₂.2, j₂.2]
      simp only [PosRoot.toCode] at h; omega
    | sum i₂ j₂ _ =>
      have hlt₂ : i₂.1 * n + j₂.1 < n * n := by nlinarith [i₂.2, j₂.2]
      simp only [PosRoot.toCode] at h; omega
    | short i₂ =>
      simp only [PosRoot.toCode] at h
      have hi' : i₁ = i₂ := Fin.ext (by omega)
      subst hi'; rfl

noncomputable instance {n : ℕ} : LinearOrder (PosRoot n) :=
  LinearOrder.lift' PosRoot.toCode PosRoot.toCode_injective

/-- Finite enumeration of all `n²` positive roots of `B_n`. -/
def posRootFinset (n : ℕ) : Finset (PosRoot n) :=
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  let s1 := pairs.attach.image fun ⟨p, hp⟩ => PosRoot.diff p.1 p.2 (Finset.mem_filter.mp hp).2
  let s2 := pairs.attach.image fun ⟨p, hp⟩ => PosRoot.sum p.1 p.2 (Finset.mem_filter.mp hp).2
  let s3 := (Finset.univ : Finset (Fin n)).image PosRoot.short
  s1 ∪ (s2 ∪ s3)

instance {n : ℕ} : Fintype (PosRoot n) where
  elems := posRootFinset n
  complete α := by
    unfold posRootFinset
    cases α with
    | diff i j h =>
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
      refine ⟨⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩, Finset.mem_attach _ _, rfl⟩
    | sum i j h =>
      refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ?_))
      refine ⟨⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩, Finset.mem_attach _ _, rfl⟩
    | short i =>
      refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ?_))
      exact ⟨i, Finset.mem_univ _, rfl⟩

/-- Cartan basis matrix `H_i = E_{i, i} - E_{2n-i, 2n-i}`. -/
def cartanMat {n : ℕ} (i : Fin n) : SoMat n :=
  soElem (soTop i) (soTop i)

/-- Positive root matrix `X_α` in `so(2n + 1, ℝ)`. -/
def rootMat {n : ℕ} : PosRoot n → SoMat n
  | .diff i j _ => soElem (soTop i) (soTop j)
  | .sum i j _ => soElem (soTop i) (soBot j)
  | .short i => soElem (soTop i) (soMid n)

/-- Root weight vector `α ∈ ℝ^n`. -/
def rootVec {n : ℕ} : PosRoot n → (Fin n → ℝ)
  | .diff i j _ => fun r => (if r = i then 1 else 0) - (if r = j then 1 else 0)
  | .sum i j _ => fun r => (if r = i then 1 else 0) + (if r = j then 1 else 0)
  | .short i => fun r => if r = i then 1 else 0

lemma isSoMat_cartanMat {n : ℕ} (i : Fin n) : IsSoMat (cartanMat i) :=
  isSoMat_soElem _ _

lemma isSoMat_rootMat {n : ℕ} (α : PosRoot n) : IsSoMat (rootMat α) := by
  cases α <;> exact isSoMat_soElem _ _

lemma cartanMat_transpose {n : ℕ} (i : Fin n) : (cartanMat i)ᵀ = cartanMat i :=
  soElem_transpose _ _

lemma soForm_cartan_cartan {n : ℕ} (i j : Fin n) :
    soForm (cartanMat i) (cartanMat j) = if i = j then 1 else 0 := by
  change soForm (cartanMat i) (soElem (soTop j) (soTop j)) = _
  rw [soForm_soElem_of_isSoMat (isSoMat_cartanMat i)]
  simp only [cartanMat, soElem, Matrix.sub_apply, matE_apply, soRev_soTop, soTop_inj]
  have hne : soBot i ≠ soTop j := (soTop_ne_soBot j i).symm
  by_cases h : i = j
  · subst h; simp [hne]
  · simp [h, hne]

lemma soForm_cartan_root {n : ℕ} (i : Fin n) (α : PosRoot n) :
    soForm (cartanMat i) (rootMat α) = 0 := by
  cases α with
  | diff a b hab =>
    rw [rootMat, soForm_soElem_of_isSoMat (isSoMat_cartanMat i)]
    simp only [cartanMat, soElem, Matrix.sub_apply, matE_apply, soRev_soTop, soTop_inj]
    have hne : a ≠ b := ne_of_lt hab
    have h1 : ¬(i = b ∧ i = a) := fun ⟨h1, h2⟩ => hne (h2.symm.trans h1)
    have h2 : soBot i ≠ soTop b := (soTop_ne_soBot b i).symm
    simp [h1, h2]
  | sum a b hab =>
    rw [rootMat, soForm_soElem_of_isSoMat (isSoMat_cartanMat i)]
    simp only [cartanMat, soElem, Matrix.sub_apply, matE_apply, soRev_soTop]
    have h1 : soTop i ≠ soBot b := soTop_ne_soBot i b
    have h2 : soBot i ≠ soTop a := (soTop_ne_soBot a i).symm
    simp [h1, h2]
  | short a =>
    rw [rootMat, soForm_soElem_of_isSoMat (isSoMat_cartanMat i)]
    simp only [cartanMat, soElem, Matrix.sub_apply, matE_apply, soRev_soTop]
    have h1 : soTop i ≠ soMid n := soTop_ne_soMid i
    have h2 : soBot i ≠ soMid n := soBot_ne_soMid i
    simp [h1, h2]

lemma soForm_cartan_rootT {n : ℕ} (i : Fin n) (α : PosRoot n) :
    soForm (cartanMat i) (rootMat α)ᵀ = 0 := by
  rw [← soForm_transpose, cartanMat_transpose, Matrix.transpose_transpose, soForm_cartan_root]

lemma soForm_root_root {n : ℕ} (α β : PosRoot n) :
    soForm (rootMat α) (rootMat β) = 0 := by
  cases β with
  | diff c d hcd =>
    rw [rootMat, soForm_soElem_of_isSoMat (isSoMat_rootMat α)]
    cases α with
    | diff a b hab =>
      simp only [rootMat, soElem, Matrix.sub_apply, matE_apply, soRev_soTop, soTop_inj]
      have h1 : ¬(a = d ∧ b = c) := by
        rintro ⟨rfl, rfl⟩; exact lt_asymm hab hcd
      have h2 : soBot b ≠ soTop d := (soTop_ne_soBot d b).symm
      simp [h1, h2]
    | sum a b hab =>
      simp only [rootMat, soElem, Matrix.sub_apply, matE_apply, soRev_soTop, soRev_soBot]
      have h1 : soBot b ≠ soTop c := (soTop_ne_soBot c b).symm
      have h2 : soBot a ≠ soTop c := (soTop_ne_soBot c a).symm
      simp [h1, h2]
    | short a =>
      simp only [rootMat, soElem, Matrix.sub_apply, matE_apply, soRev_soTop, soRev_soMid]
      have h1 : soMid n ≠ soTop c := (soTop_ne_soMid c).symm
      have h2 : soMid n ≠ soTop d := (soTop_ne_soMid d).symm
      simp [h1, h2]
  | sum c d hcd =>
    rw [rootMat, soForm_soElem_of_isSoMat (isSoMat_rootMat α)]
    cases α with
    | diff a b hab =>
      simp only [rootMat, soElem, Matrix.sub_apply, matE_apply, soRev_soTop]
      have h1 : soTop a ≠ soBot d := soTop_ne_soBot a d
      have h2 : soTop b ≠ soTop c → True := fun _ => trivial
      have h3 : soBot a ≠ soTop c := (soTop_ne_soBot c a).symm
      simp [h1, h3]
    | sum a b hab =>
      simp only [rootMat, soElem, Matrix.sub_apply, matE_apply, soRev_soTop, soRev_soBot]
      have h1 : soTop a ≠ soBot d := soTop_ne_soBot a d
      have h2 : soTop b ≠ soBot d := soTop_ne_soBot b d
      simp [h1, h2]
    | short a =>
      simp only [rootMat, soElem, Matrix.sub_apply, matE_apply, soRev_soTop, soRev_soMid]
      have h1 : soTop a ≠ soBot d := soTop_ne_soBot a d
      have h2 : soMid n ≠ soBot d := (soBot_ne_soMid d).symm
      simp [h1, h2]
  | short c =>
    rw [rootMat, soForm_soElem_of_isSoMat (isSoMat_rootMat α)]
    cases α with
    | diff a b hab =>
      simp only [rootMat, soElem, Matrix.sub_apply, matE_apply, soRev_soTop]
      have h1 : soTop a ≠ soMid n := soTop_ne_soMid a
      have h2 : soBot b ≠ soMid n := soBot_ne_soMid b
      simp [h1, h2]
    | sum a b hab =>
      simp only [rootMat, soElem, Matrix.sub_apply, matE_apply, soRev_soTop, soRev_soBot]
      have h1 : soTop a ≠ soMid n := soTop_ne_soMid a
      have h2 : soTop b ≠ soMid n := soTop_ne_soMid b
      simp [h1, h2]
    | short a =>
      simp only [rootMat, soElem, Matrix.sub_apply, matE_apply, soRev_soTop, soRev_soMid]
      have h1 : soTop a ≠ soMid n := soTop_ne_soMid a
      have h2 : soBot a ≠ soTop c := (soTop_ne_soBot c a).symm
      simp [h1, h2]

lemma soForm_root_rootT {n : ℕ} (α β : PosRoot n) :
    soForm (rootMat α) (rootMat β)ᵀ = if α = β then 1 else 0 := by
  cases β with
  | diff c d hcd =>
    rw [rootMat, soElem_transpose, soForm_soElem_of_isSoMat (isSoMat_rootMat α)]
    cases α with
    | diff a b hab =>
      simp only [rootMat, soElem, Matrix.sub_apply, matE_apply, soRev_soTop, soTop_inj,
        PosRoot.diff.injEq]
      have h2 : soBot b ≠ soTop c := (soTop_ne_soBot c b).symm
      have h3 : soBot d ≠ soTop c := (soTop_ne_soBot c d).symm
      by_cases h : a = c ∧ b = d
      · rcases h with ⟨rfl, rfl⟩; simp [h3]
      · simp [h, h2]
    | sum a b hab =>
      simp only [rootMat, soElem, Matrix.sub_apply, matE_apply, soRev_soTop, soRev_soBot,
        reduceCtorEq, ite_false]
      have h1 : soBot b ≠ soTop d := (soTop_ne_soBot d b).symm
      have h2 : soBot a ≠ soTop d := (soTop_ne_soBot d a).symm
      simp [h1, h2]
    | short a =>
      simp only [rootMat, soElem, Matrix.sub_apply, matE_apply, soRev_soTop, soRev_soMid,
        reduceCtorEq, ite_false]
      have h1 : soMid n ≠ soTop d := (soTop_ne_soMid d).symm
      have h2 : soMid n ≠ soTop c := (soTop_ne_soMid c).symm
      simp [h1, h2]
  | sum c d hcd =>
    rw [rootMat, soElem_transpose, soForm_soElem_of_isSoMat (isSoMat_rootMat α)]
    cases α with
    | diff a b hab =>
      simp only [rootMat, soElem, Matrix.sub_apply, matE_apply, soRev_soTop,
        reduceCtorEq, ite_false]
      have h1 : soTop b ≠ soBot d := soTop_ne_soBot b d
      have h2 : soBot b ≠ soTop c := (soTop_ne_soBot c b).symm
      simp [h1, h2]
    | sum a b hab =>
      simp only [rootMat, soElem, Matrix.sub_apply, matE_apply, soRev_soTop, soRev_soBot,
        soTop_inj, soBot_inj, PosRoot.sum.injEq]
      have hswap : ¬(b = c ∧ a = d) := by
        rintro ⟨rfl, rfl⟩; exact lt_asymm hab hcd
      by_cases h : a = c ∧ b = d
      · rcases h with ⟨rfl, rfl⟩; simp [ne_of_gt hab]
      · simp [h, hswap]
    | short a =>
      simp only [rootMat, soElem, Matrix.sub_apply, matE_apply, soRev_soTop, soRev_soMid,
        reduceCtorEq, ite_false]
      have h1 : soMid n ≠ soBot d := (soBot_ne_soMid d).symm
      have h2 : soMid n ≠ soTop c := (soTop_ne_soMid c).symm
      simp [h1, h2]
  | short c =>
    rw [rootMat, soElem_transpose, soForm_soElem_of_isSoMat (isSoMat_rootMat α)]
    cases α with
    | diff a b hab =>
      simp only [rootMat, soElem, Matrix.sub_apply, matE_apply, soRev_soTop,
        reduceCtorEq, ite_false]
      have h1 : soTop b ≠ soMid n := soTop_ne_soMid b
      have h2 : soBot a ≠ soMid n := soBot_ne_soMid a
      simp [h1, h2]
    | sum a b hab =>
      simp only [rootMat, soElem, Matrix.sub_apply, matE_apply, soRev_soTop, soRev_soBot,
        reduceCtorEq, ite_false]
      have h1 : soBot b ≠ soMid n := soBot_ne_soMid b
      have h2 : soBot a ≠ soMid n := soBot_ne_soMid a
      simp [h1, h2]
    | short a =>
      simp only [rootMat, soElem, Matrix.sub_apply, matE_apply, soRev_soTop, soRev_soMid,
        soTop_inj, PosRoot.short.injEq]
      have h2 : soBot a ≠ soMid n := soBot_ne_soMid a
      have h3 : soMid n ≠ soTop c := (soTop_ne_soMid c).symm
      by_cases h : a = c
      · subst h; simp [h3]
      · simp [h, h2]

lemma soBracket_cartan_cartan {n : ℕ} (i j : Fin n) :
    soBracket (cartanMat i) (cartanMat j) = 0 := by
  ext a b
  simp only [soBracket, Matrix.sub_apply, Matrix.mul_apply, cartanMat, soElem, matE_apply,
    soRev_soTop, Matrix.zero_apply]
  have hdiag : ∀ (x : Fin n) (p q : Fin (2 * n + 1)),
      (if soTop x = p ∧ soTop x = q then (1 : ℝ) else 0) -
        (if soBot x = p ∧ soBot x = q then 1 else 0) =
      if p = q then (if soTop x = p then 1 else 0) - (if soBot x = p then 1 else 0) else 0 := by
    intro x p q
    by_cases hpq : p = q
    · subst hpq; simp
    · have h1 : ¬(soTop x = p ∧ soTop x = q) := fun ⟨h1, h2⟩ => hpq (h1.symm.trans h2)
      have h2 : ¬(soBot x = p ∧ soBot x = q) := fun ⟨h1, h2⟩ => hpq (h1.symm.trans h2)
      simp [hpq, h1, h2]
  simp_rw [hdiag]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
    · simp; ring
    · intro k _ hka; simp [hka.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hka; simp [hka.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hsum0 : ∀ (x y : Fin n),
        ∑ k : Fin (2 * n + 1),
          (if a = k then (if soTop x = a then (1 : ℝ) else 0) - (if soBot x = a then 1 else 0) else 0) *
          (if k = b then (if soTop y = k then 1 else 0) - (if soBot y = k then 1 else 0) else 0) = 0 := by
      intro x y
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hak : a = k
      · subst hak; simp [hab]
      · simp [hak]
    rw [hsum0 i j, hsum0 j i, sub_self]

lemma soBracket_cartan_soElem {n : ℕ} (i : Fin n) (a b : Fin (2 * n + 1)) :
    soBracket (cartanMat i) (soElem a b) =
      (((if a = soTop i then (1 : ℝ) else 0) - (if a = soBot i then 1 else 0)) -
       ((if b = soTop i then 1 else 0) - (if b = soBot i then 1 else 0))) • soElem a b := by
  have hmul : ∀ p q : Fin (2 * n + 1),
      soBracket (cartanMat i) (matE p q) =
        (((if p = soTop i then (1 : ℝ) else 0) - (if p = soBot i then 1 else 0)) -
         ((if q = soTop i then 1 else 0) - (if q = soBot i then 1 else 0))) • matE p q := by
    intro p q
    have hdiag_l : ∀ (x : Fin (2 * n + 1)),
        matE x x * matE p q = (if p = x then (1 : ℝ) else 0) • matE p q := by
      intro x
      rw [matE_mul_matE]
      by_cases h : x = p
      · subst h; simp
      · have h' : p ≠ x := Ne.symm h
        simp [h, h']
    have hdiag_r : ∀ (x : Fin (2 * n + 1)),
        matE p q * matE x x = (if q = x then (1 : ℝ) else 0) • matE p q := by
      intro x
      rw [matE_mul_matE]
      by_cases h : q = x
      · subst h; simp
      · simp [h]
    simp only [soBracket, cartanMat, soElem, soRev_soTop, sub_mul, mul_sub, hdiag_l, hdiag_r]
    rw [← sub_smul, ← sub_smul, ← sub_smul]
  have hrev : ∀ p : Fin (2 * n + 1),
      ((if soRev p = soTop i then (1 : ℝ) else 0) - (if soRev p = soBot i then 1 else 0)) =
      -((if p = soTop i then 1 else 0) - (if p = soBot i then 1 else 0)) := by
    intro p
    have h1 : (if soRev p = soTop i then (1 : ℝ) else 0) = if p = soBot i then 1 else 0 :=
      if_congr (by rw [← soRev_inj, soRev_soRev, soRev_soTop]) rfl rfl
    have h2 : (if soRev p = soBot i then (1 : ℝ) else 0) = if p = soTop i then 1 else 0 :=
      if_congr (by rw [← soRev_inj, soRev_soRev, soRev_soBot]) rfl rfl
    rw [h1, h2]; ring
  rw [soElem, sub_eq_add_neg, soBracket_add_right, ← neg_one_smul ℝ (matE _ _),
    soBracket_smul_right, hmul a b, hmul (soRev b) (soRev a), hrev b, hrev a]
  ext r s
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma soBracket_cartan_root {n : ℕ} (i : Fin n) (α : PosRoot n) :
    soBracket (cartanMat i) (rootMat α) = rootVec α i • rootMat α := by
  cases α with
  | diff a b hab =>
    rw [rootMat, soBracket_cartan_soElem]
    congr 1
    simp only [rootVec, soTop_inj, soTop_ne_soBot a i, soTop_ne_soBot b i, ite_false, sub_zero,
      eq_comm]
  | sum a b hab =>
    rw [rootMat, soBracket_cartan_soElem]
    congr 1
    simp only [rootVec, soTop_inj, soBot_inj, soTop_ne_soBot a i, (soTop_ne_soBot i b).symm,
      ite_false, sub_zero, zero_sub, sub_neg_eq_add, eq_comm]
  | short a =>
    rw [rootMat, soBracket_cartan_soElem]
    congr 1
    simp only [rootVec, soTop_inj, soTop_ne_soBot a i, (soTop_ne_soMid i).symm,
      (soBot_ne_soMid i).symm, ite_false, sub_zero, eq_comm]

lemma soBracket_cartan_rootT {n : ℕ} (i : Fin n) (α : PosRoot n) :
    soBracket (cartanMat i) (rootMat α)ᵀ = (-rootVec α i) • (rootMat α)ᵀ := by
  have h := congrArg Matrix.transpose (soBracket_cartan_root i α)
  rw [soBracket_transpose, cartanMat_transpose, Matrix.transpose_smul] at h
  have hneg := congrArg Neg.neg h
  simpa only [neg_neg, neg_smul] using hneg

lemma soBracket_root_rootT_self {n : ℕ} (α : PosRoot n) :
    soBracket (rootMat α) (rootMat α)ᵀ = ∑ i : Fin n, rootVec α i • cartanMat i := by
  cases α with
  | diff a b hab =>
    have hsum : ∑ i : Fin n, rootVec (PosRoot.diff a b hab) i • cartanMat i =
        cartanMat a - cartanMat b := by
      simp only [rootVec, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum, rootMat, soElem_transpose, soBracket, soElem, soElem, soRev_soTop, soRev_soTop,
      cartanMat, cartanMat, soElem, soElem, soRev_soTop, soRev_soTop]
    simp only [sub_mul, mul_sub, matE_mul_matE]
    have h1 : soTop b ≠ soBot a := soTop_ne_soBot b a
    have h2 : soBot a ≠ soTop b := h1.symm
    have h3 : soTop a ≠ soBot b := soTop_ne_soBot a b
    have h4 : soBot b ≠ soTop a := h3.symm
    simp only [ite_true, h1, h2, h3, h4, ite_false]
    ext r s; simp; ring
  | sum a b hab =>
    have hsum : ∑ i : Fin n, rootVec (PosRoot.sum a b hab) i • cartanMat i =
        cartanMat a + cartanMat b := by
      simp only [rootVec, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum, rootMat, soElem_transpose, soBracket, soElem, soElem, soRev_soTop, soRev_soBot,
      cartanMat, cartanMat, soElem, soElem, soRev_soTop, soRev_soTop]
    simp only [sub_mul, mul_sub, matE_mul_matE]
    have h1 : soBot a ≠ soBot b := fun h => ne_of_lt hab (soBot_inj.mp h)
    have h2 : soBot b ≠ soBot a := h1.symm
    have h3 : soTop a ≠ soTop b := fun h => ne_of_lt hab (soTop_inj.mp h)
    have h4 : soTop b ≠ soTop a := h3.symm
    simp only [ite_true, h1, h2, h3, h4, ite_false]
    ext r s; simp; ring
  | short a =>
    have hsum : ∑ i : Fin n, rootVec (PosRoot.short a) i • cartanMat i = cartanMat a := by
      simp only [rootVec, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
    rw [hsum, rootMat, soElem_transpose, soBracket, soElem, soElem, soRev_soTop, soRev_soMid,
      cartanMat, soElem, soRev_soTop]
    simp only [sub_mul, mul_sub, matE_mul_matE]
    have h1 : soMid n ≠ soBot a := (soBot_ne_soMid a).symm
    have h2 : soBot a ≠ soMid n := soBot_ne_soMid a
    have h3 : soTop a ≠ soMid n := soTop_ne_soMid a
    have h4 : soMid n ≠ soTop a := h3.symm
    simp only [ite_true, h1, h2, h3, h4, ite_false]
    ext r s; simp; ring

/-- Completeness of the root basis on `so(2n + 1, ℝ)`: every `X` with `IsSoMat X` equals its
orthogonal expansion in `{cartanMat i} ∪ {rootMat α} ∪ {(rootMat α)ᵀ}`. -/
lemma soMat_eq_sum_basis {n : ℕ} {X : SoMat n} (hX : IsSoMat X) :
    X = (∑ i : Fin n, soForm X (cartanMat i) • cartanMat i) +
        (∑ α : PosRoot n, soForm X (rootMat α)ᵀ • rootMat α) +
        (∑ α : PosRoot n, soForm X (rootMat α) • (rootMat α)ᵀ) := by
  set R : SoMat n :=
    (∑ i : Fin n, soForm X (cartanMat i) • cartanMat i) +
    (∑ α : PosRoot n, soForm X (rootMat α)ᵀ • rootMat α) +
    (∑ α : PosRoot n, soForm X (rootMat α) • (rootMat α)ᵀ)
  have hR : IsSoMat R := by
    refine isSoMat_add (isSoMat_add ?_ ?_) ?_
    · clear R
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simpa using isSoMat_zero
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]; exact isSoMat_add (isSoMat_smul _ (isSoMat_cartanMat a)) ih
    · clear R
      induction (Finset.univ : Finset (PosRoot n)) using Finset.induction_on with
      | empty => simpa using isSoMat_zero
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]; exact isSoMat_add (isSoMat_smul _ (isSoMat_rootMat a)) ih
    · clear R
      induction (Finset.univ : Finset (PosRoot n)) using Finset.induction_on with
      | empty => simpa using isSoMat_zero
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact isSoMat_add (isSoMat_smul _ (isSoMat_transpose (isSoMat_rootMat a))) ih
  -- Compute `soForm R` against every basis element and compare with `soForm X`!
  have hH : ∀ i : Fin n, soForm R (cartanMat i) = soForm X (cartanMat i) := by
    intro i
    simp only [R, soForm_add_left, soForm_sum_left, soForm_smul_left, soForm_cartan_cartan]
    have h1 : ∀ α : PosRoot n, soForm (rootMat α) (cartanMat i) = 0 := fun α => by
      rw [soForm_symm, soForm_cartan_root]
    have h2 : ∀ α : PosRoot n, soForm (rootMat α)ᵀ (cartanMat i) = 0 := fun α => by
      rw [soForm_symm, soForm_cartan_rootT]
    simp [h1, h2]
  have hP : ∀ β : PosRoot n, soForm R (rootMat β)ᵀ = soForm X (rootMat β)ᵀ := by
    intro β
    simp only [R, soForm_add_left, soForm_sum_left, soForm_smul_left, soForm_cartan_rootT,
      soForm_root_rootT]
    have h2 : ∀ α : PosRoot n, soForm (rootMat α)ᵀ (rootMat β)ᵀ = 0 := fun α => by
      rw [soForm_transpose, soForm_root_root]
    simp [h2]
  have hM : ∀ β : PosRoot n, soForm R (rootMat β) = soForm X (rootMat β) := by
    intro β
    simp only [R, soForm_add_left, soForm_sum_left, soForm_smul_left, soForm_cartan_root,
      soForm_root_root]
    have h2 : ∀ α : PosRoot n, soForm (rootMat α)ᵀ (rootMat β) = if α = β then 1 else 0 := fun α => by
      rw [soForm_symm, soForm_root_rootT]
      exact if_congr eq_comm rfl rfl
    simp [h2]
  -- Deduce `D := X - R = 0` entrywise using `soForm_soElem_of_isSoMat`!
  set D : SoMat n := X - R
  have hD : IsSoMat D := by
    rw [show D = X + (-1 : ℝ) • R by ext i j; simp [D]; ring]
    exact isSoMat_add hX (isSoMat_smul _ hR)
  have hDH : ∀ i : Fin n, D (soTop i) (soTop i) = 0 := by
    intro i
    have h := soForm_soElem_of_isSoMat hD (soTop i) (soTop i)
    change soForm (X - R) (cartanMat i) = D (soTop i) (soTop i) at h
    rw [sub_eq_add_neg, soForm_add_left, soForm_neg_left, hH i, add_neg_cancel] at h
    exact h.symm
  have hDP : ∀ β : PosRoot n, soForm D (rootMat β)ᵀ = 0 := by
    intro β
    change soForm (X - R) (rootMat β)ᵀ = 0
    rw [sub_eq_add_neg, soForm_add_left, soForm_neg_left, hP β, add_neg_cancel]
  have hDM : ∀ β : PosRoot n, soForm D (rootMat β) = 0 := by
    intro β
    change soForm (X - R) (rootMat β) = 0
    rw [sub_eq_add_neg, soForm_add_left, soForm_neg_left, hM β, add_neg_cancel]
  -- Every entry `D r s = 0` by classifying `r, s ∈ Fin (2n + 1)` into `top / mid / bot`!
  have hD0 : ∀ r s : Fin (2 * n + 1), D r s = 0 := by
    have hD_top_top : ∀ i j : Fin n, D (soTop i) (soTop j) = 0 := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · have h := hDP (PosRoot.diff i j hij)
        rw [rootMat, soElem_transpose, soForm_soElem_of_isSoMat hD] at h; exact h
      · exact hDH i
      · have h := hDM (PosRoot.diff j i hji)
        rw [rootMat, soForm_soElem_of_isSoMat hD] at h; exact h
    have hD_top_bot : ∀ i j : Fin n, D (soTop i) (soBot j) = 0 := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · have h := hDP (PosRoot.sum i j hij)
        rw [rootMat, soElem_transpose, soForm_soElem_of_isSoMat hD] at h; exact h
      · have h := hD (soTop i) (soBot i)
        simp only [soRev_soBot, soRev_soTop] at h
        linarith
      · have h := hDP (PosRoot.sum j i hji)
        rw [rootMat, soElem_transpose, soForm_soElem_of_isSoMat hD] at h
        have hskew := hD (soTop i) (soBot j)
        simp only [soRev_soBot, soRev_soTop] at hskew
        linarith
    have hD_bot_top : ∀ i j : Fin n, D (soBot i) (soTop j) = 0 := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · have h := hDM (PosRoot.sum i j hij)
        rw [rootMat, soForm_soElem_of_isSoMat hD] at h
        have hskew := hD (soBot i) (soTop j)
        simp only [soRev_soBot, soRev_soTop] at hskew
        linarith
      · have h := hD (soBot i) (soTop i)
        simp only [soRev_soBot, soRev_soTop] at h
        linarith
      · have h := hDM (PosRoot.sum j i hji)
        rw [rootMat, soForm_soElem_of_isSoMat hD] at h; exact h
    have hD_top_mid : ∀ i : Fin n, D (soTop i) (soMid n) = 0 := by
      intro i
      have h := hDP (PosRoot.short i)
      rw [rootMat, soElem_transpose, soForm_soElem_of_isSoMat hD] at h; exact h
    have hD_mid_top : ∀ i : Fin n, D (soMid n) (soTop i) = 0 := by
      intro i
      have h := hDM (PosRoot.short i)
      rw [rootMat, soForm_soElem_of_isSoMat hD] at h; exact h
    have hD_mid_mid : D (soMid n) (soMid n) = 0 := by
      have h := hD (soMid n) (soMid n)
      simp only [soRev_soMid] at h; linarith
    have hclass : ∀ x : Fin (2 * n + 1),
        (∃ i : Fin n, x = soTop i) ∨ x = soMid n ∨ (∃ i : Fin n, x = soBot i) := by
      intro x
      by_cases h1 : x.1 < n
      · exact Or.inl ⟨⟨x.1, h1⟩, Fin.ext rfl⟩
      · by_cases h2 : x.1 = n
        · exact Or.inr (Or.inl (Fin.ext h2))
        · refine Or.inr (Or.inr ⟨⟨2 * n - x.1, by omega⟩, ?_⟩)
          ext; simp only [soBot]; omega
    intro r s
    rcases hclass r with ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩ <;>
      rcases hclass s with ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩
    · exact hD_top_top i j
    · exact hD_top_mid i
    · exact hD_top_bot i j
    · exact hD_mid_top j
    · exact hD_mid_mid
    · rw [hD, soRev_soBot, soRev_soMid, hD_top_mid j, neg_zero]
    · exact hD_bot_top i j
    · rw [hD, soRev_soMid, soRev_soBot, hD_mid_top i, neg_zero]
    · rw [hD, soRev_soBot, soRev_soBot, hD_top_top j i, neg_zero]
  ext r s
  have h := hD0 r s
  simp only [D, Matrix.sub_apply] at h
  linarith

/-- Parseval identity for `soForm` on `IsSoMat`. -/
lemma soForm_parseval {n : ℕ} {X Y : SoMat n} (hX : IsSoMat X) :
    soForm X Y =
      (∑ i : Fin n, soForm X (cartanMat i) * soForm (cartanMat i) Y) +
      (∑ α : PosRoot n, soForm X (rootMat α)ᵀ * soForm (rootMat α) Y) +
      (∑ α : PosRoot n, soForm X (rootMat α) * soForm (rootMat α)ᵀ Y) := by
  conv_lhs => rw [soMat_eq_sum_basis hX]
  simp only [soForm_add_left, soForm_sum_left, soForm_smul_left]

end Roots

section Parabolic

/-- Euclidean dot product on `Fin n → ℝ`. -/
def vecDot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i : Fin n, u i * v i

lemma vecDot_comm {n : ℕ} (u v : Fin n → ℝ) : vecDot u v = vecDot v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma vecDot_add_left {n : ℕ} (u₁ u₂ v : Fin n → ℝ) :
    vecDot (u₁ + u₂) v = vecDot u₁ v + vecDot u₂ v := by
  simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma vecDot_add_right {n : ℕ} (u v₁ v₂ : Fin n → ℝ) :
    vecDot u (v₁ + v₂) = vecDot u v₁ + vecDot u v₂ := by
  simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma vecDot_sub_left {n : ℕ} (u₁ u₂ v : Fin n → ℝ) :
    vecDot (u₁ - u₂) v = vecDot u₁ v - vecDot u₂ v := by
  simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma vecDot_sub_right {n : ℕ} (u v₁ v₂ : Fin n → ℝ) :
    vecDot u (v₁ - v₂) = vecDot u v₁ - vecDot u v₂ := by
  simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma vecDot_smul_left {n : ℕ} (c : ℝ) (u v : Fin n → ℝ) :
    vecDot (c • u) v = c * vecDot u v := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma vecDot_smul_right {n : ℕ} (c : ℝ) (u v : Fin n → ℝ) :
    vecDot u (c • v) = c * vecDot u v := by
  rw [vecDot_comm, vecDot_smul_left, vecDot_comm]

lemma vecDot_sum_left {n : ℕ} {α : Type*} (s : Finset α) (f : α → Fin n → ℝ) (v : Fin n → ℝ) :
    vecDot (∑ a ∈ s, f a) v = ∑ a ∈ s, vecDot (f a) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vecDot]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, vecDot_add_left, ih]

lemma vecDot_self_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ vecDot u u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma vecDot_self_eq_zero_iff {n : ℕ} (u : Fin n → ℝ) : vecDot u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (u i)).mp h
    ext i; exact mul_self_eq_zero.mp (h0 i (Finset.mem_univ i))
  · rintro rfl; simp [vecDot]

/-- Characteristic vector `z` of the first `n - k` coordinates, defining the maximal parabolic
`l = gl(n - k) ⊕ so(2k + 1)` inside `so(2n + 1)`. -/
def zVec (n k : ℕ) (i : Fin n) : ℝ := if i.1 < n - k then 1 else 0

/-- Central Cartan element `z = ∑_{i < n - k} H_i` of `l`. -/
def zMat (n k : ℕ) : SoMat n := ∑ i : Fin n, zVec n k i • cartanMat i

/-- Nonnegative integer `ad(z)`-weight of a positive root `α ∈ PosRoot n` (`∈ {0, 1, 2}`). -/
def zWeight (n k : ℕ) : PosRoot n → ℕ
  | .diff i j _ => if i.1 < n - k ∧ n - k ≤ j.1 then 1 else 0
  | .sum i j _ => (if i.1 < n - k then 1 else 0) + (if j.1 < n - k then 1 else 0)
  | .short i => if i.1 < n - k then 1 else 0

lemma zWeight_le_two (n k : ℕ) (α : PosRoot n) : zWeight n k α ≤ 2 := by
  cases α <;> dsimp only [zWeight] <;> split_ifs <;> omega

lemma zWeight_eq_vecDot (n k : ℕ) (α : PosRoot n) :
    (zWeight n k α : ℝ) = vecDot (zVec n k) (rootVec α) := by
  cases α with
  | diff i j hij =>
    have hlt : i.1 < j.1 := hij
    simp only [zWeight, vecDot, rootVec, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zVec]
    by_cases hi : i.1 < n - k <;> by_cases hj : j.1 < n - k
    · have hnot : ¬(n - k ≤ j.1) := by omega
      simp [hi, hj, hnot]
    · have hge : n - k ≤ j.1 := by omega
      simp [hi, hj, hge]
    · omega
    · simp [hi, hj]
  | sum i j hij =>
    simp only [zWeight, vecDot, rootVec, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zVec]
    by_cases hi : i.1 < n - k <;> by_cases hj : j.1 < n - k
    · simp [hi, hj]; norm_num
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  | short i =>
    simp only [zWeight, vecDot, rootVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, zVec]
    by_cases hi : i.1 < n - k <;> simp [hi]

lemma sum_smul_soMat {n : ℕ} {α : Type*} (s : Finset α) (c : α → ℝ) (A : SoMat n) :
    (∑ a ∈ s, c a • A) = (∑ a ∈ s, c a) • A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, add_smul]

lemma soBracket_sum_left {n : ℕ} {α : Type*} (s : Finset α) (f : α → SoMat n) (B : SoMat n) :
    soBracket (∑ a ∈ s, f a) B = ∑ a ∈ s, soBracket (f a) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [soBracket]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, soBracket_add_left, ih]

lemma soBracket_zMat_cartan (n k : ℕ) (i : Fin n) :
    soBracket (zMat n k) (cartanMat i) = 0 := by
  rw [zMat, soBracket_sum_left]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [soBracket_smul_left, soBracket_cartan_cartan, smul_zero]

lemma soBracket_zMat_root (n k : ℕ) (α : PosRoot n) :
    soBracket (zMat n k) (rootMat α) = (zWeight n k α : ℝ) • rootMat α := by
  rw [zMat, soBracket_sum_left]
  simp_rw [soBracket_smul_left, soBracket_cartan_root, smul_smul]
  rw [sum_smul_soMat, zWeight_eq_vecDot, vecDot]

lemma soBracket_zMat_rootT (n k : ℕ) (α : PosRoot n) :
    soBracket (zMat n k) (rootMat α)ᵀ = (-(zWeight n k α : ℝ)) • (rootMat α)ᵀ := by
  rw [zMat, soBracket_sum_left]
  simp_rw [soBracket_smul_left, soBracket_cartan_rootT, smul_smul]
  rw [sum_smul_soMat, zWeight_eq_vecDot, vecDot]
  congr 1
  simp [Finset.sum_neg_distrib]

/-- Weight conservation for `ad(A)`-eigenvectors: if `[A, X] = λX`, `[A, Y] = μY`, `[A, Z] = νZ`
and `soForm [X, Y] Z ≠ 0`, then `λ + μ + ν = 0`. -/
lemma weight_conservation {n : ℕ} {A X Y Z : SoMat n} {a b c : ℝ}
    (hX : soBracket A X = a • X) (hY : soBracket A Y = b • Y) (hZ : soBracket A Z = c • Z)
    (hne : soForm (soBracket X Y) Z ≠ 0) :
    a + b + c = 0 := by
  have hjac : soBracket A (soBracket X Y) = (a + b) • soBracket X Y := by
    have hj := soBracket_jacobi A X Y
    have h1 : soBracket (soBracket X Y) A = -soBracket A (soBracket X Y) := soBracket_skew _ _
    have h2 : soBracket (soBracket Y A) X = -(b • soBracket Y X) := by
      rw [soBracket_skew Y A, ← neg_one_smul ℝ (soBracket A Y), soBracket_smul_left, hY,
        soBracket_smul_left, smul_smul, neg_one_mul, neg_smul]
    have h3 : soBracket (soBracket A X) Y = a • soBracket X Y := by
      rw [hX, soBracket_smul_left]
    have h4 : soBracket Y X = -soBracket X Y := soBracket_skew Y X
    rw [h4, smul_neg, neg_neg] at h2
    -- hj : soBracket (soBracket A X) Y + soBracket (soBracket X Y) A + soBracket (soBracket Y A) X = 0
    rw [h3, h1, h2] at hj
    have h5 : a • soBracket X Y + b • soBracket X Y - soBracket A (soBracket X Y) = 0 := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hj
    rw [← add_smul] at h5
    exact (sub_eq_zero.mp h5).symm
  have hform : (a + b) * soForm (soBracket X Y) Z = -c * soForm (soBracket X Y) Z := by
    calc (a + b) * soForm (soBracket X Y) Z
        = soForm ((a + b) • soBracket X Y) Z := (soForm_smul_left _ _ _).symm
      _ = soForm (soBracket A (soBracket X Y)) Z := by rw [hjac]
      _ = -soForm (soBracket (soBracket X Y) A) Z := by
            rw [soBracket_skew A, soForm_neg_left]
      _ = -soForm (soBracket X Y) (soBracket A Z) := by rw [soForm_bracket]
      _ = -soForm (soBracket X Y) (c • Z) := by rw [hZ]
      _ = -c * soForm (soBracket X Y) Z := by rw [soForm_smul_right]; ring
  have hmul : (a + b + c) * soForm (soBracket X Y) Z = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_right hne

/-- Positive roots in the Levi subalgebra `l` (`zWeight = 0`). -/
abbrev PhiJ (n k : ℕ) := { α : PosRoot n // zWeight n k α = 0 }

/-- Positive roots in the nilradical `u_+` (`zWeight ∈ {1, 2}`). -/
abbrev PhiU (n k : ℕ) := { α : PosRoot n // 0 < zWeight n k α }

/-- Sum over `PosRoot n` splits into `PhiJ n k` and `PhiU n k`. -/
lemma sum_posRoot_split {M : Type*} [AddCommMonoid M] (n k : ℕ) (f : PosRoot n → M) :
    ∑ α : PosRoot n, f α = (∑ α : PhiJ n k, f α.1) + (∑ α : PhiU n k, f α.1) := by
  classical
  have h1 : ∑ α : PhiJ n k, f α.1 =
      ∑ α ∈ (Finset.univ : Finset (PosRoot n)).filter (fun α => zWeight n k α = 0), f α :=
    (Finset.sum_subtype _ (fun _ => by simp) f).symm
  have h2 : ∑ α : PhiU n k, f α.1 =
      ∑ α ∈ (Finset.univ : Finset (PosRoot n)).filter (fun α => 0 < zWeight n k α), f α :=
    (Finset.sum_subtype _ (fun _ => by simp) f).symm
  rw [h1, h2, ← Finset.sum_union]
  · congr 1; ext α; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      true_iff]; omega
  · rw [Finset.disjoint_left]; intro α ha hb
    simp only [Finset.mem_filter] at ha hb; omega

/-- `zWeight` additivity for `[X_α, X_β]` against `X_γᵀ`. -/
lemma zWeight_add_of_bracket_root_root {n k : ℕ} {α β γ : PosRoot n}
    (h : soForm (soBracket (rootMat α) (rootMat β)) (rootMat γ)ᵀ ≠ 0) :
    zWeight n k α + zWeight n k β = zWeight n k γ := by
  have hc := weight_conservation (soBracket_zMat_root n k α) (soBracket_zMat_root n k β)
    (soBracket_zMat_rootT n k γ) h
  have hR : (zWeight n k α : ℝ) + (zWeight n k β : ℝ) = (zWeight n k γ : ℝ) := by linarith
  exact_mod_cast hR

/-- `zWeight` conservation for `[X_α, X_βᵀ]` against `X_γᵀ`. -/
lemma zWeight_sub_of_bracket_root_rootT {n k : ℕ} {α β γ : PosRoot n}
    (h : soForm (soBracket (rootMat α) (rootMat β)ᵀ) (rootMat γ)ᵀ ≠ 0) :
    zWeight n k α = zWeight n k β + zWeight n k γ := by
  have hc := weight_conservation (soBracket_zMat_root n k α) (soBracket_zMat_rootT n k β)
    (soBracket_zMat_rootT n k γ) h
  have hR : (zWeight n k α : ℝ) = (zWeight n k β : ℝ) + (zWeight n k γ : ℝ) := by linarith
  exact_mod_cast hR

/-- `zWeight` conservation for `[X_α, X_βᵀ]` against `X_γ`. -/
lemma zWeight_sub_of_bracket_root_rootT_pos {n k : ℕ} {α β γ : PosRoot n}
    (h : soForm (soBracket (rootMat α) (rootMat β)ᵀ) (rootMat γ) ≠ 0) :
    zWeight n k α + zWeight n k γ = zWeight n k β := by
  have hc := weight_conservation (soBracket_zMat_root n k α) (soBracket_zMat_rootT n k β)
    (soBracket_zMat_root n k γ) h
  have hR : (zWeight n k α : ℝ) + (zWeight n k γ : ℝ) = (zWeight n k β : ℝ) := by linarith
  exact_mod_cast hR

/-- Bracket of `l` with `u_+` stays in `u_+` (orthogonal to `l` and `u_-`). -/
lemma soForm_bracket_phiJ_phiU_zero {n k : ℕ} (β : PhiJ n k) (a : PhiU n k) :
    (∀ i : Fin n, soForm (soBracket (rootMat β.1) (rootMat a.1)) (cartanMat i) = 0) ∧
    (∀ i : Fin n, soForm (soBracket (rootMat β.1)ᵀ (rootMat a.1)) (cartanMat i) = 0) ∧
    (∀ γ : PhiJ n k, soForm (soBracket (rootMat β.1) (rootMat a.1)) (rootMat γ.1)ᵀ = 0) ∧
    (∀ γ : PhiJ n k, soForm (soBracket (rootMat β.1)ᵀ (rootMat a.1)) (rootMat γ.1)ᵀ = 0) ∧
    (∀ γ : PosRoot n, soForm (soBracket (rootMat β.1) (rootMat a.1)) (rootMat γ) = 0) ∧
    (∀ γ : PosRoot n, soForm (soBracket (rootMat β.1)ᵀ (rootMat a.1)) (rootMat γ) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; by_contra h
    have hc := weight_conservation (soBracket_zMat_root n k β.1) (soBracket_zMat_root n k a.1)
      (by rw [soBracket_zMat_cartan]; exact (zero_smul ℝ _).symm) h
    rw [β.2] at hc; simp only [Nat.cast_zero, zero_add, add_zero, Nat.cast_eq_zero] at hc
    have ha := a.2; omega
  · intro i; by_contra h
    have hc := weight_conservation (soBracket_zMat_rootT n k β.1) (soBracket_zMat_root n k a.1)
      (by rw [soBracket_zMat_cartan]; exact (zero_smul ℝ _).symm) h
    rw [β.2] at hc; simp only [Nat.cast_zero, neg_zero, zero_add, add_zero, Nat.cast_eq_zero] at hc
    have ha := a.2; omega
  · intro γ; by_contra h
    have hc := zWeight_add_of_bracket_root_root (n := n) (k := k) h
    have hβ := β.2; have hγ := γ.2; have ha := a.2; omega
  · intro γ; by_contra h
    have hc := weight_conservation (soBracket_zMat_rootT n k β.1) (soBracket_zMat_root n k a.1)
      (soBracket_zMat_rootT n k γ.1) h
    rw [β.2, γ.2] at hc
    simp only [Nat.cast_zero, neg_zero, zero_add, add_zero, Nat.cast_eq_zero] at hc
    have ha := a.2; omega
  · intro γ; by_contra h
    have hc := weight_conservation (soBracket_zMat_root n k β.1) (soBracket_zMat_root n k a.1)
      (soBracket_zMat_root n k γ) h
    have h0 : (zWeight n k a.1 : ℝ) + (zWeight n k γ : ℝ) = 0 := by
      rw [β.2] at hc; simp at hc; linarith
    have hnat : zWeight n k a.1 + zWeight n k γ = 0 := by exact_mod_cast h0
    have ha := a.2; omega
  · intro γ; by_contra h
    have hc := weight_conservation (soBracket_zMat_rootT n k β.1) (soBracket_zMat_root n k a.1)
      (soBracket_zMat_root n k γ) h
    have h0 : (zWeight n k a.1 : ℝ) + (zWeight n k γ : ℝ) = 0 := by
      rw [β.2] at hc; simp at hc; linarith
    have hnat : zWeight n k a.1 + zWeight n k γ = 0 := by exact_mod_cast h0
    have ha := a.2; omega

/-- Bracket `[X_a, X_b]` of two `u_+` roots stays in `u_+` (orthogonal to `l` and `u_-`). -/
lemma soForm_bracket_phiU_phiU_zero {n k : ℕ} (a b : PhiU n k) :
    (∀ i : Fin n, soForm (soBracket (rootMat a.1) (rootMat b.1)) (cartanMat i) = 0) ∧
    (∀ γ : PhiJ n k, soForm (soBracket (rootMat a.1) (rootMat b.1)) (rootMat γ.1)ᵀ = 0) ∧
    (∀ γ : PosRoot n, soForm (soBracket (rootMat a.1) (rootMat b.1)) (rootMat γ) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; by_contra h
    have hc := weight_conservation (soBracket_zMat_root n k a.1) (soBracket_zMat_root n k b.1)
      (by rw [soBracket_zMat_cartan]; exact (zero_smul ℝ _).symm) h
    have hR : (zWeight n k a.1 : ℝ) + (zWeight n k b.1 : ℝ) = 0 := by linarith
    have hnat : zWeight n k a.1 + zWeight n k b.1 = 0 := by exact_mod_cast hR
    have ha := a.2; omega
  · intro γ; by_contra h
    have hc := zWeight_add_of_bracket_root_root (n := n) (k := k) h
    have ha := a.2; have hγ := γ.2; omega
  · intro γ; by_contra h
    have hc := weight_conservation (soBracket_zMat_root n k a.1) (soBracket_zMat_root n k b.1)
      (soBracket_zMat_root n k γ) h
    have hR : (zWeight n k a.1 : ℝ) + (zWeight n k b.1 : ℝ) + (zWeight n k γ : ℝ) = 0 := hc
    have hnat : zWeight n k a.1 + zWeight n k b.1 + zWeight n k γ = 0 := by exact_mod_cast hR
    have ha := a.2; omega

/-- `2 * |PhiU n k| = (n - k) * (n + 3 * k + 1)` for `k ≤ n`. -/
lemma two_mul_card_phiU {n k : ℕ} (hkn : k ≤ n) :
    2 * Fintype.card (PhiU n k) = (n - k) * (n + 3 * k + 1) := by
  set m := n - k
  have hcard_eq : Fintype.card (PhiU n k) =
      ((Finset.univ : Finset (PosRoot n)).filter (fun α => 0 < zWeight n k α)).card :=
    Fintype.card_subtype _
  rw [hcard_eq]
  -- Partition `PhiU` into the three constructors: `diff`, `sum`, `short`.
  let sDiff := ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2 ∧ p.1.1 < m ∧ m ≤ p.2.1)).attach.image
      fun ⟨p, hp⟩ => PosRoot.diff p.1 p.2 (Finset.mem_filter.mp hp).2.1
  let sSum := ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2 ∧ p.1.1 < m)).attach.image
      fun ⟨p, hp⟩ => PosRoot.sum p.1 p.2 (Finset.mem_filter.mp hp).2.1
  let sShort := ((Finset.univ : Finset (Fin n)).filter (fun i => i.1 < m)).image PosRoot.short
  have hpart : (Finset.univ : Finset (PosRoot n)).filter (fun α => 0 < zWeight n k α) =
      sDiff ∪ (sSum ∪ sShort) := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, sDiff, sSum, sShort,
      Finset.mem_image, Finset.mem_attach, Subtype.exists]
    cases α with
    | diff i j hij =>
      simp only [zWeight, reduceCtorEq, and_false, exists_false, or_false]
      constructor
      · intro h
        split_ifs at h with hcond
        · exact ⟨(i, j), ⟨hij, hcond.1, hcond.2⟩, rfl⟩
        · omega
      · rintro ⟨⟨a, b⟩, ⟨hab, ha, hb⟩, h⟩
        injection h with h1 h2
        subst h1; subst h2
        have ha' : a.1 < n - k := ha
        have hb' : n - k ≤ b.1 := hb
        simp [ha', hb']
    | sum i j hij =>
      simp only [zWeight, reduceCtorEq, and_false, exists_false, false_or, or_false]
      constructor
      · intro h
        have hi : i.1 < m := by
          have : i.1 < j.1 := hij
          by_contra hni
          have hni' : ¬(i.1 < n - k) := hni
          have hnj' : ¬(j.1 < n - k) := by omega
          simp [hni', hnj'] at h
        exact ⟨(i, j), ⟨hij, hi⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨hab, ha⟩, h⟩
        injection h with h1 h2
        subst h1; subst h2
        have ha' : a.1 < n - k := ha
        simp [ha']
    | short i =>
      simp only [zWeight, reduceCtorEq, exists_false, false_or]
      constructor
      · intro h
        have hi : i.1 < m := by
          by_contra hni
          have hni' : ¬(i.1 < n - k) := hni
          simp [hni'] at h
        exact ⟨i, hi, rfl⟩
      · rintro ⟨a, ha, h⟩
        injection h with h1; subst h1
        have ha' : a.1 < n - k := ha
        simp [ha']
  have hd1 : Disjoint sDiff (sSum ∪ sShort) := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [sDiff, sSum, sShort, Finset.mem_union, Finset.mem_image] at hx hy
    rcases hx with ⟨⟨p, _⟩, _, rfl⟩
    rcases hy with ⟨⟨q, _⟩, _, h⟩ | ⟨a, _, h⟩ <;> exact nomatch h
  have hd2 : Disjoint sSum sShort := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [sSum, sShort, Finset.mem_image] at hx hy
    rcases hx with ⟨⟨p, _⟩, _, rfl⟩
    rcases hy with ⟨a, _, h⟩
    exact nomatch h
  rw [hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
  have hcShort : sShort.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b h => by injection h)]
    have hbij : ((Finset.univ : Finset (Fin n)).filter (fun i => i.1 < m)).card =
        (Finset.range m).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter] at hi; exact Finset.mem_range.mpr hi.2
      · intro i _ j _ h; exact Fin.ext h
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨⟨r, by omega⟩, by simp [hr], rfl⟩
    rw [hbij, Finset.card_range]
  have hcDiff : sDiff.card = m * k := by
    rw [Finset.card_image_of_injective _ (by
      rintro ⟨⟨a₁, b₁⟩, _⟩ ⟨⟨a₂, b₂⟩, _⟩ h
      injection h with h1 h2; subst h1; subst h2; rfl)]
    rw [Finset.card_attach]
    have hbij : ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => p.1 < p.2 ∧ p.1.1 < m ∧ m ≤ p.2.1)).card =
        (Finset.range m ×ˢ Finset.range k).card := by
      refine Finset.card_bij (fun p _ => (p.1.1, p.2.1 - m)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨hp.2.1, by omega⟩
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.ext h.1) (Fin.ext (by omega))
      · rintro ⟨a, b⟩ hab
        simp only [Finset.mem_product, Finset.mem_range] at hab
        refine ⟨(⟨a, by omega⟩, ⟨m + b, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨show a < m + b by omega, hab.1, by omega⟩
        · simp
    rw [hbij, Finset.card_product, Finset.card_range, Finset.card_range]
  have hcSum : 2 * sSum.card = m * (m - 1) + 2 * (m * k) := by
    rw [Finset.card_image_of_injective _ (by
      rintro ⟨⟨a₁, b₁⟩, _⟩ ⟨⟨a₂, b₂⟩, _⟩ h
      injection h with h1 h2; subst h1; subst h2; rfl)]
    rw [Finset.card_attach]
    set S := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ p.1.1 < m)
    set S1 := S.filter (fun p => p.2.1 < m)
    set S2 := S.filter (fun p => m ≤ p.2.1)
    have hS : S = S1 ∪ S2 := by
      ext p; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp; by_cases h : p.2.1 < m
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, by omega⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdS : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
    have hS2 : S2.card = m * k := by
      have hS2eq : S2 = (Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => p.1 < p.2 ∧ p.1.1 < m ∧ m ≤ p.2.1) := by
        ext p; simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hS2eq]
      have hbij : ((Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => p.1 < p.2 ∧ p.1.1 < m ∧ m ≤ p.2.1)).card =
          (Finset.range m ×ˢ Finset.range k).card := by
        refine Finset.card_bij (fun p _ => (p.1.1, p.2.1 - m)) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_product, Finset.mem_range]
          exact ⟨hp.2.1, by omega⟩
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Fin.ext h.1) (Fin.ext (by omega))
        · rintro ⟨a, b⟩ hab
          simp only [Finset.mem_product, Finset.mem_range] at hab
          refine ⟨(⟨a, by omega⟩, ⟨m + b, by omega⟩), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨show a < m + b by omega, hab.1, by omega⟩
          · simp
      rw [hbij, Finset.card_product, Finset.card_range, Finset.card_range]
    have hS1 : 2 * S1.card = m * (m - 1) := by
      let S1' := (Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 < p.2)
      let S1_gt := (Finset.range m ×ˢ Finset.range m).filter (fun p => p.2 < p.1)
      let S1_eq := (Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 = p.2)
      have hbij1 : S1.card = S1'.card := by
        refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
        · intro p hp
          simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [S1', Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨hp.1.2, hp.2⟩, hp.1.1⟩
        · intro p₁ _ p₂ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
        · rintro ⟨a, b⟩ hab
          simp only [S1', Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
          refine ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), ?_, rfl⟩
          simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨hab.2, hab.1.1⟩, hab.1.2⟩
      have hswap : S1'.card = S1_gt.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [S1', S1_gt, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro p₁ _ p₂ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
        · intro p hp; simp only [S1', S1_gt, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
      have heq_card : S1_eq.card = m := by
        have : S1_eq.card = (Finset.range m).card := by
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro p hp; simp only [S1_eq, Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
          · intro p₁ hp₁ p₂ hp₂ h
            simp only [S1_eq, Finset.mem_filter] at hp₁ hp₂
            exact Prod.ext h (hp₁.2.symm.trans (h.trans hp₂.2))
          · intro a ha; exact ⟨(a, a), by simp [S1_eq, ha], rfl⟩
        rw [this, Finset.card_range]
      have htot : Finset.range m ×ˢ Finset.range m = S1' ∪ (S1_gt ∪ S1_eq) := by
        ext ⟨a, b⟩; simp only [S1', S1_gt, S1_eq, Finset.mem_union, Finset.mem_filter,
          Finset.mem_product]
        constructor
        · intro h; rcases lt_trichotomy a b with h1 | h2 | h3
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr (Or.inr ⟨h, h2⟩)
          · exact Or.inr (Or.inl ⟨h, h3⟩)
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdt1 : Disjoint S1' (S1_gt ∪ S1_eq) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [S1', S1_gt, S1_eq, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
      have hdt2 : Disjoint S1_gt S1_eq := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [S1_gt, S1_eq, Finset.mem_filter] at h1 h2; omega
      have hcard_tot := congrArg Finset.card htot
      rw [Finset.card_product, Finset.card_range, Finset.card_union_of_disjoint hdt1,
        Finset.card_union_of_disjoint hdt2, ← hswap, heq_card] at hcard_tot
      rw [hbij1]
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · rw [hm0] at hcard_tot ⊢; omega
      · have hmul : m * (m - 1) + m = m * m := by zify [hmpos]; ring
        omega
    rw [hS, Finset.card_union_of_disjoint hdS, mul_add, hS1, hS2]
  rw [mul_add, mul_add, hcDiff, hcShort, hcSum]
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · simp [hm0]
  · zify [hmpos, hkn]
    have hnkZ : (n : ℤ) = (m : ℤ) + (k : ℤ) := by omega
    rw [hnkZ]; ring

/-- Half-sum of positive roots of `B_n`: `ρ = (n - 1/2, n - 3/2, ..., 1/2)`. -/
noncomputable def rhoVec (n : ℕ) (i : Fin n) : ℝ := (n - i.1 : ℝ) - 1 / 2

/-- Half-sum of positive roots in `u_+`: `ρ_u = (1/2) ∑_{α ∈ PhiU} α`. -/
noncomputable def rhoUVec (n k : ℕ) (i : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ α : PhiU n k, rootVec α.1 i

/-- Half-sum of positive roots in `l`: `ρ_J = (1/2) ∑_{α ∈ PhiJ} α`. -/
noncomputable def rhoJVec (n k : ℕ) (i : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ α : PhiJ n k, rootVec α.1 i

lemma rhoVec_eq_half_sum (n : ℕ) (i : Fin n) :
    rhoVec n i = (1 / 2 : ℝ) * ∑ α : PosRoot n, rootVec α i := by
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  let s1 := pairs.attach.image fun ⟨p, hp⟩ => PosRoot.diff p.1 p.2 (Finset.mem_filter.mp hp).2
  let s2 := pairs.attach.image fun ⟨p, hp⟩ => PosRoot.sum p.1 p.2 (Finset.mem_filter.mp hp).2
  let s3 := (Finset.univ : Finset (Fin n)).image PosRoot.short
  have huniv : (Finset.univ : Finset (PosRoot n)) = s1 ∪ (s2 ∪ s3) := rfl
  have hd1 : Disjoint s1 (s2 ∪ s3) := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [s1, s2, s3, Finset.mem_union, Finset.mem_image] at hx hy
    rcases hx with ⟨⟨p, _⟩, _, rfl⟩
    rcases hy with ⟨⟨q, _⟩, _, h⟩ | ⟨a, _, h⟩ <;> exact nomatch h
  have hd2 : Disjoint s2 s3 := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [s2, s3, Finset.mem_image] at hx hy
    rcases hx with ⟨⟨p, _⟩, _, rfl⟩
    rcases hy with ⟨a, _, h⟩; exact nomatch h
  rw [huniv, Finset.sum_union hd1, Finset.sum_union hd2]
  have hs3 : ∑ α ∈ s3, rootVec α i = 1 := by
    rw [Finset.sum_image (fun a _ b _ h => by injection h)]
    simp [rootVec]
  have hs1 : ∑ α ∈ s1, rootVec α i =
      ∑ p ∈ pairs, ((if i = p.1 then (1 : ℝ) else 0) - (if i = p.2 then 1 else 0)) := by
    rw [Finset.sum_image (by rintro ⟨⟨a₁, b₁⟩, _⟩ _ ⟨⟨a₂, b₂⟩, _⟩ _ h; injection h with h1 h2; subst h1; subst h2; rfl)]
    exact Finset.sum_attach pairs (fun p => (if i = p.1 then (1 : ℝ) else 0) - (if i = p.2 then 1 else 0))
  have hs2 : ∑ α ∈ s2, rootVec α i =
      ∑ p ∈ pairs, ((if i = p.1 then (1 : ℝ) else 0) + (if i = p.2 then 1 else 0)) := by
    rw [Finset.sum_image (by rintro ⟨⟨a₁, b₁⟩, _⟩ _ ⟨⟨a₂, b₂⟩, _⟩ _ h; injection h with h1 h2; subst h1; subst h2; rfl)]
    exact Finset.sum_attach pairs (fun p => (if i = p.1 then (1 : ℝ) else 0) + (if i = p.2 then 1 else 0))
  rw [hs1, hs2, hs3, ← add_assoc, ← Finset.sum_add_distrib]
  have hcomb : ∑ p ∈ pairs,
      (((if i = p.1 then (1 : ℝ) else 0) - (if i = p.2 then 1 else 0)) +
       ((if i = p.1 then (1 : ℝ) else 0) + (if i = p.2 then 1 else 0))) =
      2 * ((Finset.univ : Finset (Fin n)).filter (fun j => i < j)).card := by
    have h2 : ∀ p : Fin n × Fin n,
        (((if i = p.1 then (1 : ℝ) else 0) - (if i = p.2 then 1 else 0)) +
         ((if i = p.1 then (1 : ℝ) else 0) + (if i = p.2 then 1 else 0))) =
        if i = p.1 then 2 else 0 := fun p => by split_ifs <;> ring
    simp_rw [h2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm]
    congr 1; norm_cast
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp; simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [hp.2]; exact hp.1
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.symm.trans hp₂.2) h
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨(i, j), by simp [pairs, hj], rfl⟩
  have hgt_card : ((Finset.univ : Finset (Fin n)).filter (fun j => i < j)).card = n - 1 - i.1 := by
    have hbij : ((Finset.univ : Finset (Fin n)).filter (fun j => i < j)).card =
        (Finset.range (n - 1 - i.1)).card := by
      refine Finset.card_bij (fun j _ => j.1 - (i.1 + 1)) ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [Finset.mem_range]; have : i.1 < j.1 := hj; have := j.2; omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        have : i.1 < j₁.1 := hj₁; have : i.1 < j₂.1 := hj₂
        exact Fin.ext (by omega)
      · intro r hr; rw [Finset.mem_range] at hr
        refine ⟨⟨i.1 + 1 + r, by omega⟩, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact show i.1 < i.1 + 1 + r by omega
    rw [hbij, Finset.card_range]
  rw [hcomb, hgt_card, rhoVec]
  have hcast : ((n - 1 - i.1 : ℕ) : ℝ) = (n : ℝ) - 1 - (i.1 : ℝ) := by
    have hi : i.1 + 1 ≤ n := i.2
    have h1 : n - 1 - i.1 + (i.1 + 1) = n := by omega
    have h1R : ((n - 1 - i.1 : ℕ) : ℝ) + ((i.1 : ℝ) + 1) = (n : ℝ) := by exact_mod_cast h1
    linarith
  rw [hcast]; ring

lemma rhoJVec_add_rhoUVec (n k : ℕ) (i : Fin n) :
    rhoJVec n k i + rhoUVec n k i = rhoVec n i := by
  rw [rhoJVec, rhoUVec, ← mul_add, ← sum_posRoot_split n k (fun α => rootVec α i),
    rhoVec_eq_half_sum]

/-- Double-bracket symmetry for `soForm`. -/
lemma soForm_bracket_double {n : ℕ} (X Y Z : SoMat n) :
    soForm (soBracket X (soBracket Xᵀ Y)) Zᵀ =
    soForm (soBracket Xᵀ Y) (soBracket Xᵀ Z)ᵀ := by
  rw [soBracket_skew X, soForm_neg_left, soForm_bracket,
    soBracket_transpose Xᵀ Z, Matrix.transpose_transpose, soForm_neg_right]

lemma soForm_bracket_doubleT {n : ℕ} (X Y Z : SoMat n) :
    soForm (soBracket Xᵀ (soBracket X Y)) Zᵀ =
    soForm (soBracket X Y) (soBracket X Z)ᵀ := by
  simpa only [Matrix.transpose_transpose] using soForm_bracket_double Xᵀ Y Z

/-- **Exact quadratic Casimir identity for Kostant's Laplacian** (universal 20-line proof via
Jacobi + `soForm_parseval`, valid for ALL `a b : PhiU n k`):
`1/2 ∑_{p, q ∈ PhiU} c(p, q, a) c(p, q, b) = -1/2 * casimirL(a, b) + ⟨a, ρ_u⟩ δ_{ab}`. -/
noncomputable def casimirLEntry {n k : ℕ} (a b : PhiU n k) : ℝ :=
  (∑ i : Fin n, soForm (soBracket (cartanMat i) (soBracket (cartanMat i) (rootMat a.1))) (rootMat b.1)ᵀ) +
  (∑ β : PhiJ n k,
    (soForm (soBracket (rootMat β.1) (soBracket (rootMat β.1)ᵀ (rootMat a.1))) (rootMat b.1)ᵀ +
     soForm (soBracket (rootMat β.1)ᵀ (soBracket (rootMat β.1) (rootMat a.1))) (rootMat b.1)ᵀ))

lemma kostant_quadratic_eq {n k : ℕ} (a b : PhiU n k) :
    (1 / 2 : ℝ) * ∑ p : PhiU n k, ∑ q : PhiU n k,
        soForm (soBracket (rootMat p.1) (rootMat q.1)) (rootMat a.1)ᵀ *
        soForm (soBracket (rootMat p.1) (rootMat q.1)) (rootMat b.1)ᵀ =
      -(1 / 2 : ℝ) * casimirLEntry a b +
      (if a = b then vecDot (rootVec a.1) (rhoUVec n k) else 0) := by
  -- Step 1: By Jacobi, `[X_p, [X_pᵀ, X_a]] - [X_pᵀ, [X_p, X_a]] = [[X_p, X_pᵀ], X_a] = ⟨p, a⟩ X_a`.
  have hstep1 : ∀ p : PhiU n k,
      soForm (soBracket (rootMat p.1) (soBracket (rootMat p.1)ᵀ (rootMat a.1))) (rootMat b.1)ᵀ -
      soForm (soBracket (rootMat p.1)ᵀ (soBracket (rootMat p.1) (rootMat a.1))) (rootMat b.1)ᵀ =
      if a = b then vecDot (rootVec p.1) (rootVec a.1) else 0 := by
    intro p
    have hjac : soBracket (rootMat p.1) (soBracket (rootMat p.1)ᵀ (rootMat a.1)) -
        soBracket (rootMat p.1)ᵀ (soBracket (rootMat p.1) (rootMat a.1)) =
        soBracket (soBracket (rootMat p.1) (rootMat p.1)ᵀ) (rootMat a.1) := by
      have hj := soBracket_jacobi (rootMat p.1) (rootMat p.1)ᵀ (rootMat a.1)
      have h1 : soBracket (soBracket (rootMat a.1) (rootMat p.1)) (rootMat p.1)ᵀ =
          soBracket (rootMat p.1)ᵀ (soBracket (rootMat p.1) (rootMat a.1)) := by
        rw [soBracket_skew (rootMat a.1), soBracket_skew (-(soBracket (rootMat p.1) (rootMat a.1))),
          ← neg_one_smul ℝ (soBracket (rootMat p.1) (rootMat a.1)), soBracket_smul_right,
          neg_one_smul, neg_neg]
      have h2 : soBracket (soBracket (rootMat p.1)ᵀ (rootMat a.1)) (rootMat p.1) =
          -soBracket (rootMat p.1) (soBracket (rootMat p.1)ᵀ (rootMat a.1)) := soBracket_skew _ _
      rw [h1, h2] at hj
      ext r s
      have hrs := congrFun (congrFun hj r) s
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.sub_apply] at hrs ⊢
      linarith
    have hbr : soBracket (soBracket (rootMat p.1) (rootMat p.1)ᵀ) (rootMat a.1) =
        vecDot (rootVec p.1) (rootVec a.1) • rootMat a.1 := by
      rw [soBracket_root_rootT_self, soBracket_sum_left]
      simp_rw [soBracket_smul_left, soBracket_cartan_root, smul_smul]
      rw [sum_smul_soMat]; rfl
    rw [sub_eq_add_neg, ← soForm_neg_left, ← soForm_add_left, ← sub_eq_add_neg, hjac, hbr,
      soForm_smul_left, soForm_root_rootT]
    by_cases hab : a = b
    · subst hab; simp
    · have hab1 : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      simp [hab, hab1]
  -- Step 2: Sum `hstep1` over `p : PhiU n k`!
  have hsum1 :
      (∑ p : PhiU n k,
        soForm (soBracket (rootMat p.1) (soBracket (rootMat p.1)ᵀ (rootMat a.1))) (rootMat b.1)ᵀ) -
      (∑ p : PhiU n k,
        soForm (soBracket (rootMat p.1)ᵀ (soBracket (rootMat p.1) (rootMat a.1))) (rootMat b.1)ᵀ) =
      if a = b then 2 * vecDot (rootVec a.1) (rhoUVec n k) else 0 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hstep1]
    by_cases hab : a = b
    · simp only [hab, ite_true, vecDot, rhoUVec]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    · simp [hab]
  -- Step 3: Expand `∑_p soForm [X_pᵀ, X_a] [X_pᵀ, X_b]ᵀ` via `soForm_parseval`!
  have hparse : ∀ p : PhiU n k,
      soForm (soBracket (rootMat p.1)ᵀ (rootMat a.1)) (soBracket (rootMat p.1)ᵀ (rootMat b.1))ᵀ =
      (∑ i : Fin n, soForm (soBracket (rootMat p.1)ᵀ (rootMat a.1)) (cartanMat i) *
          soForm (cartanMat i) (soBracket (rootMat p.1)ᵀ (rootMat b.1))ᵀ) +
      (∑ γ : PhiJ n k, soForm (soBracket (rootMat p.1)ᵀ (rootMat a.1)) (rootMat γ.1)ᵀ *
          soForm (rootMat γ.1) (soBracket (rootMat p.1)ᵀ (rootMat b.1))ᵀ) +
      (∑ γ : PhiJ n k, soForm (soBracket (rootMat p.1)ᵀ (rootMat a.1)) (rootMat γ.1) *
          soForm (rootMat γ.1)ᵀ (soBracket (rootMat p.1)ᵀ (rootMat b.1))ᵀ) +
      (∑ q : PhiU n k, soForm (soBracket (rootMat p.1)ᵀ (rootMat a.1)) (rootMat q.1)ᵀ *
          soForm (rootMat q.1) (soBracket (rootMat p.1)ᵀ (rootMat b.1))ᵀ) +
      (∑ q : PhiU n k, soForm (soBracket (rootMat p.1)ᵀ (rootMat a.1)) (rootMat q.1) *
          soForm (rootMat q.1)ᵀ (soBracket (rootMat p.1)ᵀ (rootMat b.1))ᵀ) := by
    intro p
    rw [soForm_parseval (isSoMat_bracket (isSoMat_transpose (isSoMat_rootMat p.1)) (isSoMat_rootMat a.1))]
    rw [sum_posRoot_split n k (fun α => soForm (soBracket (rootMat p.1)ᵀ (rootMat a.1)) (rootMat α)ᵀ *
        soForm (rootMat α) (soBracket (rootMat p.1)ᵀ (rootMat b.1))ᵀ)]
    rw [sum_posRoot_split n k (fun α => soForm (soBracket (rootMat p.1)ᵀ (rootMat a.1)) (rootMat α) *
        soForm (rootMat α)ᵀ (soBracket (rootMat p.1)ᵀ (rootMat b.1))ᵀ)]
    ring
  -- Piece (B): `u_+`-piece!
  have hpieceB_aux : ∀ (p q c : PhiU n k),
      soForm (soBracket (rootMat p.1)ᵀ (rootMat c.1)) (rootMat q.1)ᵀ =
      soForm (soBracket (rootMat p.1) (rootMat q.1)) (rootMat c.1)ᵀ := by
    intro p q c
    rw [soForm_bracket, ← soForm_transpose, Matrix.transpose_transpose, soBracket_transpose,
      Matrix.transpose_transpose, soForm_neg_right, soBracket_skew (rootMat c.1)ᵀ (rootMat q.1),
      soForm_neg_right, neg_neg, ← soForm_bracket]
  have hpieceB : ∀ p q : PhiU n k,
      soForm (soBracket (rootMat p.1)ᵀ (rootMat a.1)) (rootMat q.1)ᵀ *
      soForm (rootMat q.1) (soBracket (rootMat p.1)ᵀ (rootMat b.1))ᵀ =
      soForm (soBracket (rootMat p.1) (rootMat q.1)) (rootMat a.1)ᵀ *
      soForm (soBracket (rootMat p.1) (rootMat q.1)) (rootMat b.1)ᵀ := by
    intro p q
    have h2 : soForm (rootMat q.1) (soBracket (rootMat p.1)ᵀ (rootMat b.1))ᵀ =
        soForm (soBracket (rootMat p.1) (rootMat q.1)) (rootMat b.1)ᵀ := by
      rw [← soForm_transpose, Matrix.transpose_transpose, soForm_symm, hpieceB_aux]
    rw [hpieceB_aux p q a, h2]
  have hA_cartan : ∑ p : PhiU n k, ∑ i : Fin n,
      soForm (soBracket (rootMat p.1)ᵀ (rootMat a.1)) (cartanMat i) *
      soForm (cartanMat i) (soBracket (rootMat p.1)ᵀ (rootMat b.1))ᵀ =
      ∑ i : Fin n, soForm (soBracket (cartanMat i) (soBracket (cartanMat i) (rootMat a.1))) (rootMat b.1)ᵀ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hterm : ∀ p : PhiU n k,
        soForm (soBracket (rootMat p.1)ᵀ (rootMat a.1)) (cartanMat i) *
        soForm (cartanMat i) (soBracket (rootMat p.1)ᵀ (rootMat b.1))ᵀ =
        (if p = a then rootVec a.1 i else 0) * (if p = b then rootVec b.1 i else 0) := by
      intro p
      have h1 : soForm (soBracket (rootMat p.1)ᵀ (rootMat a.1)) (cartanMat i) =
          if p = a then -rootVec a.1 i else 0 := by
        rw [soForm_bracket, soBracket_skew (rootMat a.1), soForm_neg_right,
          soBracket_cartan_root, soForm_smul_right, soForm_symm, soForm_root_rootT]
        by_cases hpa : p = a
        · subst hpa; simp
        · have hne : a.1 ≠ p.1 := fun h => hpa (Subtype.ext h.symm)
          simp [hpa, hne]
      have h2 : soForm (cartanMat i) (soBracket (rootMat p.1)ᵀ (rootMat b.1))ᵀ =
          if p = b then -rootVec b.1 i else 0 := by
        rw [← soForm_transpose, cartanMat_transpose, Matrix.transpose_transpose, soForm_symm,
          soForm_bracket, soBracket_skew (rootMat b.1), soForm_neg_right,
          soBracket_cartan_root, soForm_smul_right, soForm_symm, soForm_root_rootT]
        by_cases hpb : p = b
        · subst hpb; simp
        · have hne : b.1 ≠ p.1 := fun h => hpb (Subtype.ext h.symm)
          simp [hpb, hne]
      rw [h1, h2]; split_ifs <;> ring
    simp_rw [hterm]
    rw [Finset.sum_eq_single a]
    · rw [soBracket_cartan_root, soBracket_smul_right, soBracket_cartan_root, smul_smul,
        soForm_smul_left, soForm_root_rootT]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
        simp [hab, hne]
    · intro p _ hpa; simp [hpa]
    · intro h; exact (h (Finset.mem_univ a)).elim
  have hswap_gen : ∀ (X Y Z : SoMat n),
      soForm (soBracket X Y) Z = -soForm (soBracket Z Y) X := by
    intro X Y Z
    rw [soForm_bracket, soForm_symm, soBracket_skew Y Z, soForm_neg_left]
  have hA_phiJ1 : ∑ p : PhiU n k, ∑ γ : PhiJ n k,
      soForm (soBracket (rootMat p.1)ᵀ (rootMat a.1)) (rootMat γ.1)ᵀ *
      soForm (rootMat γ.1) (soBracket (rootMat p.1)ᵀ (rootMat b.1))ᵀ =
      ∑ γ : PhiJ n k, soForm (soBracket (rootMat γ.1) (soBracket (rootMat γ.1)ᵀ (rootMat a.1))) (rootMat b.1)ᵀ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hparse_γ := soForm_parseval (Y := (soBracket (rootMat γ.1)ᵀ (rootMat b.1))ᵀ)
      (isSoMat_bracket (isSoMat_transpose (isSoMat_rootMat γ.1)) (isSoMat_rootMat a.1))
    have hzero := soForm_bracket_phiJ_phiU_zero γ a
    rw [sum_posRoot_split n k (fun α => soForm (soBracket (rootMat γ.1)ᵀ (rootMat a.1)) (rootMat α)ᵀ *
        soForm (rootMat α) (soBracket (rootMat γ.1)ᵀ (rootMat b.1))ᵀ)] at hparse_γ
    have hsum_h : ∑ i : Fin n, soForm (soBracket (rootMat γ.1)ᵀ (rootMat a.1)) (cartanMat i) *
        soForm (cartanMat i) (soBracket (rootMat γ.1)ᵀ (rootMat b.1))ᵀ = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hzero.2.1 i, zero_mul]
    have hsum_J : ∑ δ : PhiJ n k, soForm (soBracket (rootMat γ.1)ᵀ (rootMat a.1)) (rootMat δ.1)ᵀ *
        soForm (rootMat δ.1) (soBracket (rootMat γ.1)ᵀ (rootMat b.1))ᵀ = 0 :=
      Finset.sum_eq_zero fun δ _ => by rw [hzero.2.2.2.1 δ, zero_mul]
    have hsum_neg : ∑ α : PosRoot n, soForm (soBracket (rootMat γ.1)ᵀ (rootMat a.1)) (rootMat α) *
        soForm (rootMat α)ᵀ (soBracket (rootMat γ.1)ᵀ (rootMat b.1))ᵀ = 0 :=
      Finset.sum_eq_zero fun α _ => by rw [hzero.2.2.2.2.2 α, zero_mul]
    rw [hsum_h, hsum_J, hsum_neg, zero_add, zero_add, add_zero] at hparse_γ
    rw [soForm_bracket_double, hparse_γ]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 := hswap_gen (rootMat p.1)ᵀ (rootMat a.1) (rootMat γ.1)ᵀ
    have h2 : soForm (rootMat γ.1) (soBracket (rootMat p.1)ᵀ (rootMat b.1))ᵀ =
        -soForm (rootMat p.1) (soBracket (rootMat γ.1)ᵀ (rootMat b.1))ᵀ := by
      rw [← soForm_transpose (rootMat γ.1), Matrix.transpose_transpose, soForm_symm,
        ← soForm_transpose (rootMat p.1), Matrix.transpose_transpose,
        soForm_symm (rootMat p.1)ᵀ]
      exact hswap_gen (rootMat p.1)ᵀ (rootMat b.1) (rootMat γ.1)ᵀ
    rw [h1, h2]; ring
  have hA_phiJ2 : ∑ p : PhiU n k, ∑ γ : PhiJ n k,
      soForm (soBracket (rootMat p.1)ᵀ (rootMat a.1)) (rootMat γ.1) *
      soForm (rootMat γ.1)ᵀ (soBracket (rootMat p.1)ᵀ (rootMat b.1))ᵀ =
      ∑ γ : PhiJ n k, soForm (soBracket (rootMat γ.1)ᵀ (soBracket (rootMat γ.1) (rootMat a.1))) (rootMat b.1)ᵀ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hparse_γ := soForm_parseval (Y := (soBracket (rootMat γ.1) (rootMat b.1))ᵀ)
      (isSoMat_bracket (isSoMat_rootMat γ.1) (isSoMat_rootMat a.1))
    have hzero := soForm_bracket_phiJ_phiU_zero γ a
    rw [sum_posRoot_split n k (fun α => soForm (soBracket (rootMat γ.1) (rootMat a.1)) (rootMat α)ᵀ *
        soForm (rootMat α) (soBracket (rootMat γ.1) (rootMat b.1))ᵀ)] at hparse_γ
    have hsum_h : ∑ i : Fin n, soForm (soBracket (rootMat γ.1) (rootMat a.1)) (cartanMat i) *
        soForm (cartanMat i) (soBracket (rootMat γ.1) (rootMat b.1))ᵀ = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hzero.1 i, zero_mul]
    have hsum_J : ∑ δ : PhiJ n k, soForm (soBracket (rootMat γ.1) (rootMat a.1)) (rootMat δ.1)ᵀ *
        soForm (rootMat δ.1) (soBracket (rootMat γ.1) (rootMat b.1))ᵀ = 0 :=
      Finset.sum_eq_zero fun δ _ => by rw [hzero.2.2.1 δ, zero_mul]
    have hsum_neg : ∑ α : PosRoot n, soForm (soBracket (rootMat γ.1) (rootMat a.1)) (rootMat α) *
        soForm (rootMat α)ᵀ (soBracket (rootMat γ.1) (rootMat b.1))ᵀ = 0 :=
      Finset.sum_eq_zero fun α _ => by rw [hzero.2.2.2.2.1 α, zero_mul]
    rw [hsum_h, hsum_J, hsum_neg, zero_add, zero_add, add_zero] at hparse_γ
    rw [soForm_bracket_doubleT, hparse_γ]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 := hswap_gen (rootMat p.1)ᵀ (rootMat a.1) (rootMat γ.1)
    have h2 : soForm (rootMat γ.1)ᵀ (soBracket (rootMat p.1)ᵀ (rootMat b.1))ᵀ =
        -soForm (rootMat p.1) (soBracket (rootMat γ.1) (rootMat b.1))ᵀ := by
      rw [← soForm_transpose (rootMat γ.1)ᵀ, Matrix.transpose_transpose, Matrix.transpose_transpose,
        soForm_symm, ← soForm_transpose (rootMat p.1), Matrix.transpose_transpose,
        soForm_symm (rootMat p.1)ᵀ]
      exact hswap_gen (rootMat p.1)ᵀ (rootMat b.1) (rootMat γ.1)
    rw [h1, h2]; ring
  -- Piece (C): `u_-`-piece equals `∑_q soForm [X_q, X_a] [X_q, X_b]ᵀ`!
  have hpieceC : ∑ p : PhiU n k, ∑ q : PhiU n k,
      soForm (soBracket (rootMat p.1)ᵀ (rootMat a.1)) (rootMat q.1) *
      soForm (rootMat q.1)ᵀ (soBracket (rootMat p.1)ᵀ (rootMat b.1))ᵀ =
      ∑ q : PhiU n k, soForm (soBracket (rootMat q.1) (rootMat a.1)) (soBracket (rootMat q.1) (rootMat b.1))ᵀ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hparse_q := soForm_parseval (Y := (soBracket (rootMat q.1) (rootMat b.1))ᵀ)
      (isSoMat_bracket (isSoMat_rootMat q.1) (isSoMat_rootMat a.1))
    have hzero := soForm_bracket_phiU_phiU_zero q a
    rw [sum_posRoot_split n k (fun α => soForm (soBracket (rootMat q.1) (rootMat a.1)) (rootMat α)ᵀ *
        soForm (rootMat α) (soBracket (rootMat q.1) (rootMat b.1))ᵀ)] at hparse_q
    have hsum_h : ∑ i : Fin n, soForm (soBracket (rootMat q.1) (rootMat a.1)) (cartanMat i) *
        soForm (cartanMat i) (soBracket (rootMat q.1) (rootMat b.1))ᵀ = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hzero.1 i, zero_mul]
    have hsum_J : ∑ δ : PhiJ n k, soForm (soBracket (rootMat q.1) (rootMat a.1)) (rootMat δ.1)ᵀ *
        soForm (rootMat δ.1) (soBracket (rootMat q.1) (rootMat b.1))ᵀ = 0 :=
      Finset.sum_eq_zero fun δ _ => by rw [hzero.2.1 δ, zero_mul]
    have hsum_neg : ∑ α : PosRoot n, soForm (soBracket (rootMat q.1) (rootMat a.1)) (rootMat α) *
        soForm (rootMat α)ᵀ (soBracket (rootMat q.1) (rootMat b.1))ᵀ = 0 :=
      Finset.sum_eq_zero fun α _ => by rw [hzero.2.2 α, zero_mul]
    rw [hsum_h, hsum_J, hsum_neg, zero_add, zero_add, add_zero] at hparse_q
    rw [hparse_q]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 := hswap_gen (rootMat p.1)ᵀ (rootMat a.1) (rootMat q.1)
    have h2 : soForm (rootMat q.1)ᵀ (soBracket (rootMat p.1)ᵀ (rootMat b.1))ᵀ =
        -soForm (rootMat p.1) (soBracket (rootMat q.1) (rootMat b.1))ᵀ := by
      rw [← soForm_transpose (rootMat q.1)ᵀ, Matrix.transpose_transpose, Matrix.transpose_transpose,
        soForm_symm, ← soForm_transpose (rootMat p.1), Matrix.transpose_transpose,
        soForm_symm (rootMat p.1)ᵀ]
      exact hswap_gen (rootMat p.1)ᵀ (rootMat b.1) (rootMat q.1)
    rw [h1, h2]; ring
  -- Combine everything!
  simp_rw [soForm_bracket_double, soForm_bracket_doubleT] at hsum1
  simp_rw [hparse, Finset.sum_add_distrib] at hsum1
  rw [hA_cartan, hA_phiJ1, hA_phiJ2, hpieceC] at hsum1
  have hB_sum : ∑ p : PhiU n k, ∑ q : PhiU n k,
      soForm (soBracket (rootMat p.1)ᵀ (rootMat a.1)) (rootMat q.1)ᵀ *
      soForm (rootMat q.1) (soBracket (rootMat p.1)ᵀ (rootMat b.1))ᵀ =
      ∑ p : PhiU n k, ∑ q : PhiU n k,
      soForm (soBracket (rootMat p.1) (rootMat q.1)) (rootMat a.1)ᵀ *
      soForm (soBracket (rootMat p.1) (rootMat q.1)) (rootMat b.1)ᵀ := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hpieceB p q
  rw [hB_sum] at hsum1
  have hcas : casimirLEntry a b =
      (∑ i : Fin n, soForm (soBracket (cartanMat i) (soBracket (cartanMat i) (rootMat a.1))) (rootMat b.1)ᵀ) +
      (∑ γ : PhiJ n k, soForm (soBracket (rootMat γ.1) (soBracket (rootMat γ.1)ᵀ (rootMat a.1))) (rootMat b.1)ᵀ) +
      (∑ γ : PhiJ n k, soForm (soBracket (rootMat γ.1)ᵀ (soBracket (rootMat γ.1) (rootMat a.1))) (rootMat b.1)ᵀ) := by
    rw [casimirLEntry, Finset.sum_add_distrib, add_assoc]
  rw [hcas]
  split_ifs at hsum1 ⊢ <;> linarith

end Parabolic

end FlagMajor
