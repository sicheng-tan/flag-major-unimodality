/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Tactic.Linarith

/-!
# The hyperoctahedral group `B_n` as signed permutations

We encode `σ ∈ B_n` by a permutation of absolute values together with a sign pattern:
the one-line notation is `[ε₀·(π0+1), …, ε_{n-1}·(π(n-1)+1)]` with `εᵢ = ±1`.

Reference: Adin–Brenti–Roichman, JCTA 113 (2006).
-/

@[expose] public section

namespace FlagMajor

/-- An element of the hyperoctahedral group `B_n`. -/
structure SignedPerm (n : ℕ) where
  /-- Absolute values: position `i` carries absolute value `absPerm i + 1`. -/
  absPerm : Equiv.Perm (Fin n)
  /-- Sign bit: `true` means negative. -/
  isNeg : Fin n → Bool
deriving DecidableEq

namespace SignedPerm

variable {n : ℕ}

/-- The one-line entry `aᵢ` as an integer in `{±1,…,±n}`. -/
def entry (σ : SignedPerm n) (i : Fin n) : ℤ :=
  let a : ℕ := (σ.absPerm i).val + 1
  if σ.isNeg i then -(a : ℤ) else (a : ℤ)

@[simp] lemma entry_ne_zero (σ : SignedPerm n) (i : Fin n) : σ.entry i ≠ 0 := by
  unfold entry
  dsimp only
  split_ifs <;> omega

lemma entry_natAbs (σ : SignedPerm n) (i : Fin n) :
    (σ.entry i).natAbs = (σ.absPerm i).val + 1 := by
  unfold entry
  dsimp only
  split_ifs
  · exact Int.natAbs_neg _
  · exact Int.natAbs_natCast _

/-- Extended letter `a₀ := 0` used in `DesB`. -/
def entryExt (σ : SignedPerm n) : ℕ → ℤ
  | 0 => 0
  | k + 1 => if h : k < n then σ.entry ⟨k, h⟩ else 0

/-- Number of negative entries `neg(σ)`. -/
def neg (σ : SignedPerm n) : ℕ :=
  Fintype.card { i : Fin n // σ.isNeg i = true }

/-- Descent set `DesB(σ) ⊆ Fin n`, identifying `i : Fin n` with `{0,…,n-1}`.
Uses `a₀ := 0` and the comparison `aᵢ > aᵢ₊₁`. -/
def desB (σ : SignedPerm n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => σ.entryExt (i.val + 1) < σ.entryExt i.val

/-- Major index for consecutive comparisons on `a₁…aₙ` under `-n < ⋯ < -1 < 1 < ⋯ < n`. -/
def majA (σ : SignedPerm n) : ℕ :=
  ∑ i ∈ (Finset.univ : Finset (Fin (n - 1))).filter
    (fun i => σ.entry ⟨i.val + 1, by omega⟩ < σ.entry ⟨i.val, by omega⟩), (i.val + 1)

/-- Flag-major index `fmaj(σ) = 2·majA(σ) + neg(σ)`. -/
def fmaj (σ : SignedPerm n) : ℕ :=
  2 * σ.majA + σ.neg

/-- Type-B Coxeter length `ℓ_B(σ)`. -/
def lengthB (σ : SignedPerm n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ σ.entry p.2 < σ.entry p.1).card +
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ σ.entry p.2 < -σ.entry p.1).card +
  σ.neg

/-- Group inverse in the hyperoctahedral group `B_n`. -/
def inv (σ : SignedPerm n) : SignedPerm n :=
  ⟨σ.absPerm⁻¹, fun i => σ.isNeg (σ.absPerm⁻¹ i)⟩

/-- Group multiplication in `B_n`: `(σ * τ)(i) = σ(τ(i))`. -/
def mul (σ τ : SignedPerm n) : SignedPerm n :=
  ⟨σ.absPerm * τ.absPerm, fun i => xor (σ.isNeg (τ.absPerm i)) (τ.isNeg i)⟩

instance : One (SignedPerm n) where
  one := ⟨1, fun _ => false⟩

instance : Inv (SignedPerm n) where
  inv := SignedPerm.inv

instance : Mul (SignedPerm n) where
  mul := SignedPerm.mul

@[ext] lemma ext {σ τ : SignedPerm n} (habs : σ.absPerm = τ.absPerm)
    (hneg : σ.isNeg = τ.isNeg) : σ = τ := by
  cases σ; cases τ; simp_all

@[simp] lemma inv_inv (σ : SignedPerm n) : σ.inv.inv = σ := by
  ext i
  · simp [inv]
  · simp [inv]

lemma entry_bounds (σ : SignedPerm n) (i : Fin n) :
    -(n : ℤ) ≤ σ.entry i ∧ σ.entry i ≤ (n : ℤ) := by
  unfold entry
  dsimp only
  have hi : (σ.absPerm i).val < n := (σ.absPerm i).isLt
  split_ifs <;> omega

lemma entry_abs_bounds (σ : SignedPerm n) (i : Fin n) :
    1 ≤ (σ.entry i).natAbs ∧ (σ.entry i).natAbs ≤ n := by
  rw [entry_natAbs]
  have hi : (σ.absPerm i).val < n := (σ.absPerm i).isLt
  omega

lemma entry_inv_absPerm (σ : SignedPerm n) (i : Fin n) :
    σ.inv.entry (σ.absPerm i) =
      if σ.isNeg i then -((i.val + 1 : ℕ) : ℤ) else ((i.val + 1 : ℕ) : ℤ) := by
  simp [inv, entry]

lemma entry_one (i : Fin n) : (1 : SignedPerm n).entry i = ((i.val + 1 : ℕ) : ℤ) := by
  change (⟨1, fun _ => false⟩ : SignedPerm n).entry i = _
  simp [entry]

lemma inv_one : (1 : SignedPerm n).inv = 1 := by
  refine SignedPerm.ext ?_ rfl
  change (1 : Equiv.Perm (Fin n))⁻¹ = 1
  simp

lemma desB_one : (1 : SignedPerm n).desB = ∅ := by
  ext i
  simp only [desB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
    not_lt]
  have hi_lt : i.val < n := i.isLt
  cases hi : i.val with
  | zero =>
    have h0 : 0 < n := by omega
    simp only [entryExt, h0, ↓reduceDIte, entry_one]
    omega
  | succ k =>
    have hk : k < n := by omega
    have hk1 : k + 1 < n := by omega
    simp only [entryExt, hk, hk1, ↓reduceDIte, entry_one]
    omega

lemma fmaj_one : (1 : SignedPerm n).fmaj = 0 := by
  have hneg : (1 : SignedPerm n).neg = 0 := by
    unfold neg
    have : IsEmpty { i : Fin n // (1 : SignedPerm n).isNeg i = true } := by
      refine ⟨fun x => ?_⟩
      have := x.2
      change false = true at this
      exact Bool.false_ne_true this
    exact Fintype.card_eq_zero
  have hmaj : (1 : SignedPerm n).majA = 0 := by
    unfold majA
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, entry_one] at hi
    omega
  simp [fmaj, hneg, hmaj]

/-- Fintype instance via the product encoding `(S_n) × ({±1})^n`. -/
noncomputable instance : Fintype (SignedPerm n) :=
  Fintype.ofEquiv (Equiv.Perm (Fin n) × (Fin n → Bool))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun σ => (σ.absPerm, σ.isNeg)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance : Inhabited (SignedPerm n) := ⟨1⟩

end SignedPerm

/-- `|B_n| = 2^n n!`. -/
lemma card_signedPerm (n : ℕ) :
    Fintype.card (SignedPerm n) = 2 ^ n * Nat.factorial n := by
  let e : SignedPerm n ≃ Equiv.Perm (Fin n) × (Fin n → Bool) :=
    { toFun := fun σ => (σ.absPerm, σ.isNeg)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_perm, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool, mul_comm]

end FlagMajor
