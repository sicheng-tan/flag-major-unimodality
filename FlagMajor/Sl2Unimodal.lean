/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Tactic.Ring
public import FlagMajor.Unimodal

/-!
# Unimodality from `sl₂` triples (Proctor 1982)

Given a finite graded set `(ι, deg)` with maximum degree `N`, if the diagonal
operator `H(e_s) = (2 * deg s - N) • e_s` sits in an `sl₂` triple `(H, E, F)`
on `ι → ℚ`, then `E` restricts to an injection from degree `i` to degree
`i + 1` whenever `2 * i < N`: any nonzero kernel vector would be a primitive
vector of negative weight, contradicting `IsSl2Triple.HasPrimitiveVectorWith.exists_nat`.

This proves both:
* Hughes's theorem: `∏_{j=1}^n (1 + X^j)` (`abrPoly n 0`) is symmetric unimodal.
* Sylvester's theorem: `gaussianBinomial n k` is symmetric unimodal.
-/

@[expose] public section

namespace FlagMajor

open _root_.Polynomial

section GeneralSl2

/-- Diagonal grading operator `H` with eigenvalue `2 * deg s - N` on `e_s`. -/
noncomputable def sl2H {ι : Type*} (deg : ι → ℕ) (N : ℕ) : Module.End ℚ (ι → ℚ) where
  toFun v s := (((2 * deg s : ℤ) - N) : ℚ) * v s
  map_add' v w := by ext s; simp [mul_add]
  map_smul' c v := by ext s; simp; ring

lemma sl2H_apply {ι : Type*} (deg : ι → ℕ) (N : ℕ) (v : ι → ℚ) (s : ι) :
    sl2H deg N v s = (((2 * deg s : ℤ) - N) : ℚ) * v s := rfl

/-- If `(sl2H deg N, E, F)` satisfies the `sl₂` commutation relations on `ι → ℚ`,
then the rank counts `#{s | deg s = i}` are nondecreasing up to `N / 2`. -/
public theorem card_filter_rising_of_sl2
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (N : ℕ) (E F : Module.End ℚ (ι → ℚ))
    (hHne : sl2H deg N ≠ 0)
    (hEF : E * F - F * E = sl2H deg N)
    (hHE : sl2H deg N * E - E * sl2H deg N = (2 : ℚ) • E)
    (hHF : sl2H deg N * F - F * sl2H deg N = -((2 : ℚ) • F)) :
    ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N / 2 →
      (Finset.univ.filter fun s : ι => deg s = i).card ≤
        (Finset.univ.filter fun s : ι => deg s = j).card := by
  let _ : LieRing (Module.End ℚ (ι → ℚ)) := LieRing.ofAssociativeRing
  have t : IsSl2Triple (sl2H deg N) E F :=
    { h_ne_zero := hHne
      lie_e_f := hEF
      lie_h_e_nsmul := by
        change sl2H deg N * E - E * sl2H deg N = 2 • E
        rw [hHE, two_smul, two_smul]
      lie_h_f_nsmul := by
        change sl2H deg N * F - F * sl2H deg N = -(2 • F)
        rw [hHF, two_smul, two_smul] }
  have hstep : ∀ i, 2 * i < N →
      (Finset.univ.filter fun s : ι => deg s = i).card ≤
        (Finset.univ.filter fun s : ι => deg s = i + 1).card := by
    intro i hi
    let embed : ({ s : ι // deg s = i } → ℚ) →ₗ[ℚ] (ι → ℚ) :=
      { toFun := fun w s => if h : deg s = i then w ⟨s, h⟩ else 0
        map_add' := fun w₁ w₂ => by
          ext s
          by_cases hs : deg s = i <;> simp [hs]
        map_smul' := fun c w => by
          ext s
          by_cases hs : deg s = i <;> simp [hs] }
    let proj : (ι → ℚ) →ₗ[ℚ] ({ s : ι // deg s = i + 1 } → ℚ) :=
      { toFun := fun v s => v s.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let stepMap : ({ s : ι // deg s = i } → ℚ) →ₗ[ℚ] ({ s : ι // deg s = i + 1 } → ℚ) :=
      proj.comp (E.comp embed)
    have hinj : Function.Injective stepMap := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      have hHw : sl2H deg N (embed w) = (((2 * i : ℤ) - N) : ℚ) • embed w := by
        ext s
        simp only [sl2H_apply, Pi.smul_apply, smul_eq_mul, embed, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with hs
        · rw [hs]
        · simp
      have hHEw : sl2H deg N (E (embed w)) = (((2 * (i + 1) : ℤ) - N) : ℚ) • E (embed w) := by
        have hbr : (sl2H deg N * E - E * sl2H deg N) (embed w) = ((2 : ℚ) • E) (embed w) :=
          congrFun (congrArg DFunLike.coe hHE) (embed w)
        simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at hbr
        rw [hHw, map_smul] at hbr
        have hadd : sl2H deg N (E (embed w)) =
            (((2 * i : ℤ) - N) : ℚ) • E (embed w) + (2 : ℚ) • E (embed w) := by
          have := eq_add_of_sub_eq hbr
          rw [add_comm] at this
          exact this
        rw [hadd, ← add_smul]
        congr 1
        push_cast
        ring
      have hEw : E (embed w) = 0 := by
        ext s
        by_cases hs : deg s = i + 1
        · exact congrFun hw ⟨s, hs⟩
        · have h1 := congrFun hHEw s
          simp only [sl2H_apply, Pi.smul_apply, smul_eq_mul] at h1
          have hne : (((2 * deg s : ℤ) - N) : ℚ) - (((2 * (i + 1) : ℤ) - N) : ℚ) ≠ 0 := by
            intro hsub
            have hq : ((2 * deg s : ℤ) - N : ℚ) = ((2 * (i + 1) : ℤ) - N : ℚ) :=
              sub_eq_zero.mp hsub
            have hz : (2 * deg s : ℤ) - N = (2 * (i + 1) : ℤ) - N := by exact_mod_cast hq
            omega
          have hmul : ((((2 * deg s : ℤ) - N) : ℚ) - (((2 * (i + 1) : ℤ) - N) : ℚ)) *
              E (embed w) s = 0 := by
            rw [sub_mul, h1, sub_self]
          exact (mul_eq_zero.mp hmul).resolve_left hne
      have hembed0 : embed w = 0 := by
        by_contra hne
        have hprim : t.HasPrimitiveVectorWith (embed w) (((2 * i : ℤ) - N) : ℚ) :=
          { ne_zero := hne
            lie_h := hHw
            lie_e := hEw }
        obtain ⟨m, hm⟩ := hprim.exists_nat (R := ℚ)
        have hz : (2 * i : ℤ) - N = (m : ℤ) := by exact_mod_cast hm
        omega
      ext ⟨s, hs⟩
      have := congrFun hembed0 s
      simpa [embed, hs] using this
    have hrank := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hrank
    simpa [Fintype.card_subtype] using hrank
  intro i j hij hj
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hij
    exact le_rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact le_rfl
    · exact le_trans (ih (by omega) (by omega)) (hstep j (by omega))

end GeneralSl2

section SubsetOperators

/-- Weight of a subset `S ⊆ Fin n`, counting `x : Fin n` as `x.1 + 1 ∈ {1, ..., n}`. -/
def subsetWeight {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ x ∈ S, (x.1 + 1)

/-- Insert `0` on basis vectors: `(T0p v) S = if 0 ∈ S then v (S.erase 0) else 0`. -/
noncomputable def opT0p {n : ℕ} (hn : 0 < n) : Module.End ℚ (Finset (Fin n) → ℚ) where
  toFun v S := if (⟨0, hn⟩ : Fin n) ∈ S then v (S.erase ⟨0, hn⟩) else 0
  map_add' v w := by ext S; by_cases h : (⟨0, hn⟩ : Fin n) ∈ S <;> simp [h]
  map_smul' c v := by ext S; by_cases h : (⟨0, hn⟩ : Fin n) ∈ S <;> simp [h]

/-- Erase `0` on basis vectors: `(T0m v) S = if 0 ∉ S then v (insert 0 S) else 0`. -/
noncomputable def opT0m {n : ℕ} (hn : 0 < n) : Module.End ℚ (Finset (Fin n) → ℚ) where
  toFun v S := if (⟨0, hn⟩ : Fin n) ∉ S then v (insert ⟨0, hn⟩ S) else 0
  map_add' v w := by ext S; by_cases h : (⟨0, hn⟩ : Fin n) ∈ S <;> simp [h]
  map_smul' c v := by ext S; by_cases h : (⟨0, hn⟩ : Fin n) ∈ S <;> simp [h]

/-- Shift `j ↦ j + 1` on basis vectors. -/
noncomputable def opTjp {n : ℕ} (j : Fin (n - 1)) : Module.End ℚ (Finset (Fin n) → ℚ) where
  toFun v S :=
    let a : Fin n := ⟨j.1, by omega⟩
    let b : Fin n := ⟨j.1 + 1, by omega⟩
    if b ∈ S ∧ a ∉ S then v (insert a (S.erase b)) else 0
  map_add' v w := by
    ext S; dsimp only
    by_cases h : (⟨j.1 + 1, by omega⟩ : Fin n) ∈ S ∧ (⟨j.1, by omega⟩ : Fin n) ∉ S <;> simp [h]
  map_smul' c v := by
    ext S; dsimp only
    by_cases h : (⟨j.1 + 1, by omega⟩ : Fin n) ∈ S ∧ (⟨j.1, by omega⟩ : Fin n) ∉ S <;> simp [h]

/-- Shift `j + 1 ↦ j` on basis vectors. -/
noncomputable def opTjm {n : ℕ} (j : Fin (n - 1)) : Module.End ℚ (Finset (Fin n) → ℚ) where
  toFun v S :=
    let a : Fin n := ⟨j.1, by omega⟩
    let b : Fin n := ⟨j.1 + 1, by omega⟩
    if a ∈ S ∧ b ∉ S then v (insert b (S.erase a)) else 0
  map_add' v w := by
    ext S; dsimp only
    by_cases h : (⟨j.1, by omega⟩ : Fin n) ∈ S ∧ (⟨j.1 + 1, by omega⟩ : Fin n) ∉ S <;> simp [h]
  map_smul' c v := by
    ext S; dsimp only
    by_cases h : (⟨j.1, by omega⟩ : Fin n) ∈ S ∧ (⟨j.1 + 1, by omega⟩ : Fin n) ∉ S <;> simp [h]

lemma subsetWeight_erase_zero {n : ℕ} (hn : 0 < n) {S : Finset (Fin n)}
    (h0 : (⟨0, hn⟩ : Fin n) ∈ S) :
    subsetWeight (S.erase ⟨0, hn⟩) + 1 = subsetWeight S := by
  unfold subsetWeight
  have := Finset.add_sum_erase S (fun x : Fin n => x.1 + 1) h0
  dsimp at this
  omega

lemma subsetWeight_insert_zero {n : ℕ} (hn : 0 < n) {S : Finset (Fin n)}
    (h0 : (⟨0, hn⟩ : Fin n) ∉ S) :
    subsetWeight (insert ⟨0, hn⟩ S) = subsetWeight S + 1 := by
  unfold subsetWeight
  rw [Finset.sum_insert h0]
  dsimp
  omega

lemma subsetWeight_swap_down {n : ℕ} (j : Fin (n - 1)) {S : Finset (Fin n)}
    (hb : (⟨j.1 + 1, by omega⟩ : Fin n) ∈ S) (ha : (⟨j.1, by omega⟩ : Fin n) ∉ S) :
    subsetWeight (insert ⟨j.1, by omega⟩ (S.erase ⟨j.1 + 1, by omega⟩)) + 1 = subsetWeight S := by
  unfold subsetWeight
  have ha' : (⟨j.1, by omega⟩ : Fin n) ∉ S.erase ⟨j.1 + 1, by omega⟩ := by
    simp [ha]
  rw [Finset.sum_insert ha']
  have := Finset.add_sum_erase S (fun x : Fin n => x.1 + 1) hb
  dsimp at this ⊢
  omega

lemma subsetWeight_swap_up {n : ℕ} (j : Fin (n - 1)) {S : Finset (Fin n)}
    (ha : (⟨j.1, by omega⟩ : Fin n) ∈ S) (hb : (⟨j.1 + 1, by omega⟩ : Fin n) ∉ S) :
    subsetWeight (insert ⟨j.1 + 1, by omega⟩ (S.erase ⟨j.1, by omega⟩)) = subsetWeight S + 1 := by
  unfold subsetWeight
  have hb' : (⟨j.1 + 1, by omega⟩ : Fin n) ∉ S.erase ⟨j.1, by omega⟩ := by
    simp [hb]
  rw [Finset.sum_insert hb']
  have := Finset.add_sum_erase S (fun x : Fin n => x.1 + 1) ha
  dsimp at this ⊢
  omega

lemma sl2H_comm_opT0p {n : ℕ} (hn : 0 < n) (N : ℕ) :
    sl2H (subsetWeight (n := n)) N * opT0p hn - opT0p hn * sl2H (subsetWeight (n := n)) N =
      (2 : ℚ) • opT0p hn := by
  refine LinearMap.ext fun v => funext fun S => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, sl2H_apply, opT0p, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h0 : (⟨0, hn⟩ : Fin n) ∈ S
  · simp only [h0, ite_true]
    have hw := subsetWeight_erase_zero hn h0
    rw [← hw]
    push_cast
    ring
  · simp [h0]

lemma sl2H_comm_opT0m {n : ℕ} (hn : 0 < n) (N : ℕ) :
    sl2H (subsetWeight (n := n)) N * opT0m hn - opT0m hn * sl2H (subsetWeight (n := n)) N =
      -((2 : ℚ) • opT0m hn) := by
  refine LinearMap.ext fun v => funext fun S => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, sl2H_apply, opT0m,
    LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h0 : (⟨0, hn⟩ : Fin n) ∈ S
  · simp [h0]
  · simp only [h0, not_false_eq_true, ite_true]
    have hw := subsetWeight_insert_zero hn h0
    rw [hw]
    push_cast
    ring

lemma sl2H_comm_opTjp {n : ℕ} (N : ℕ) (j : Fin (n - 1)) :
    sl2H (subsetWeight (n := n)) N * opTjp j - opTjp j * sl2H (subsetWeight (n := n)) N =
      (2 : ℚ) • opTjp j := by
  refine LinearMap.ext fun v => funext fun S => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, sl2H_apply, opTjp, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : (⟨j.1 + 1, by omega⟩ : Fin n) ∈ S ∧ (⟨j.1, by omega⟩ : Fin n) ∉ S
  · simp only [h.1, h.2, not_false_eq_true, and_self, ite_true]
    have hw := subsetWeight_swap_down j h.1 h.2
    rw [← hw]
    push_cast
    ring
  · simp only [h, ite_false, mul_zero, sub_self]

lemma sl2H_comm_opTjm {n : ℕ} (N : ℕ) (j : Fin (n - 1)) :
    sl2H (subsetWeight (n := n)) N * opTjm j - opTjm j * sl2H (subsetWeight (n := n)) N =
      -((2 : ℚ) • opTjm j) := by
  refine LinearMap.ext fun v => funext fun S => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, sl2H_apply, opTjm,
    LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : (⟨j.1, by omega⟩ : Fin n) ∈ S ∧ (⟨j.1 + 1, by omega⟩ : Fin n) ∉ S
  · simp only [h.1, h.2, not_false_eq_true, and_self, ite_true]
    have hw := subsetWeight_swap_up j h.1 h.2
    rw [hw]
    push_cast
    ring
  · simp only [h, ite_false, mul_zero, sub_self, neg_zero]

lemma comm_opT0p_opT0m {n : ℕ} (hn : 0 < n) (v : Finset (Fin n) → ℚ) (S : Finset (Fin n)) :
    (opT0p hn * opT0m hn - opT0m hn * opT0p hn) v S =
      (if (⟨0, hn⟩ : Fin n) ∈ S then (1 : ℚ) else -1) * v S := by
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply, opT0p, opT0m,
    LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h0 : (⟨0, hn⟩ : Fin n) ∈ S
  · simp [h0, Finset.insert_erase h0]
  · simp [h0, Finset.erase_insert h0]

lemma comm_opT0p_opTjm {n : ℕ} (hn : 0 < n) (j : Fin (n - 1)) :
    opT0p hn * opTjm j - opTjm j * opT0p hn = 0 := by
  refine LinearMap.ext fun v => funext fun S => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply, Pi.sub_apply,
    Pi.zero_apply, opT0p, opTjm, LinearMap.coe_mk, AddHom.coe_mk]
  let z : Fin n := ⟨0, hn⟩
  let a : Fin n := ⟨j.1, by omega⟩
  let b : Fin n := ⟨j.1 + 1, by omega⟩
  change (if z ∈ S then (if a ∈ S.erase z ∧ b ∉ S.erase z then
      v (insert b ((S.erase z).erase a)) else 0) else 0) -
    (if a ∈ S ∧ b ∉ S then (if z ∈ insert b (S.erase a) then
      v ((insert b (S.erase a)).erase z) else 0) else 0) = 0
  by_cases hj : j.1 = 0
  · have haz : a = z := Fin.ext hj
    have hbz : b ≠ z := by intro h; have := congrArg Fin.val h; dsimp [b, z] at this; omega
    rw [haz]
    by_cases h1 : z ∈ S <;> by_cases h2 : b ∈ S <;> simp [h1, h2, hbz.symm]
  · have haz : a ≠ z := by intro h; have := congrArg Fin.val h; dsimp [a, z] at this; omega
    have hbz : b ≠ z := by intro h; have := congrArg Fin.val h; dsimp [b, z] at this; omega
    by_cases h0 : z ∈ S <;> by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    all_goals simp [h0, ha, hb, haz, hbz, haz.symm, hbz.symm]
    refine sub_eq_zero.mpr (congrArg v ?_)
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    by_cases hx1 : x = z <;> by_cases hx2 : x = a <;> by_cases hx3 : x = b <;> simp_all

lemma comm_opTjp_opT0m {n : ℕ} (hn : 0 < n) (j : Fin (n - 1)) :
    opTjp j * opT0m hn - opT0m hn * opTjp j = 0 := by
  refine LinearMap.ext fun v => funext fun S => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply, Pi.sub_apply,
    Pi.zero_apply, opTjp, opT0m, LinearMap.coe_mk, AddHom.coe_mk]
  let z : Fin n := ⟨0, hn⟩
  let a : Fin n := ⟨j.1, by omega⟩
  let b : Fin n := ⟨j.1 + 1, by omega⟩
  change (if b ∈ S ∧ a ∉ S then (if z ∉ insert a (S.erase b) then
      v (insert z (insert a (S.erase b))) else 0) else 0) -
    (if z ∉ S then (if b ∈ insert z S ∧ a ∉ insert z S then
      v (insert a ((insert z S).erase b)) else 0) else 0) = 0
  by_cases hj : j.1 = 0
  · have haz : a = z := Fin.ext hj
    rw [haz]
    by_cases h1 : z ∈ S <;> by_cases h2 : b ∈ S <;> simp [h1, h2]
  · have haz : a ≠ z := by intro h; have := congrArg Fin.val h; dsimp [a, z] at this; omega
    have hbz : b ≠ z := by intro h; have := congrArg Fin.val h; dsimp [b, z] at this; omega
    by_cases h0 : z ∈ S <;> by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    all_goals simp [h0, ha, hb, haz, hbz, haz.symm, hbz.symm]
    refine sub_eq_zero.mpr (congrArg v ?_)
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    by_cases hx1 : x = z <;> by_cases hx2 : x = a <;> by_cases hx3 : x = b <;> simp_all

lemma comm_opTjp_opTjm_same {n : ℕ} (j : Fin (n - 1))
    (v : Finset (Fin n) → ℚ) (S : Finset (Fin n)) :
    (opTjp j * opTjm j - opTjm j * opTjp j) v S =
      ((if (⟨j.1 + 1, by omega⟩ : Fin n) ∈ S then (1 : ℚ) else 0) -
        (if (⟨j.1, by omega⟩ : Fin n) ∈ S then (1 : ℚ) else 0)) * v S := by
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply, opTjp, opTjm,
    LinearMap.coe_mk, AddHom.coe_mk]
  let a : Fin n := ⟨j.1, by omega⟩
  let b : Fin n := ⟨j.1 + 1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  change (if b ∈ S ∧ a ∉ S then
      (if a ∈ insert a (S.erase b) ∧ b ∉ insert a (S.erase b) then
        v (insert b ((insert a (S.erase b)).erase a)) else 0) else 0) -
    (if a ∈ S ∧ b ∉ S then
      (if b ∈ insert b (S.erase a) ∧ a ∉ insert b (S.erase a) then
        v (insert a ((insert b (S.erase a)).erase b)) else 0) else 0) =
    ((if b ∈ S then (1 : ℚ) else 0) - (if a ∈ S then (1 : ℚ) else 0)) * v S
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · simp [ha, hb]
  · simp [ha, hb, hab, hab.symm]
  · simp [ha, hb, hab, hab.symm]
  · simp [ha, hb]

lemma comm_opTjp_opTjm_ne {n : ℕ} {i j : Fin (n - 1)} (hij : i ≠ j) :
    opTjp i * opTjm j - opTjm j * opTjp i = 0 := by
  refine LinearMap.ext fun v => funext fun S => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply, Pi.sub_apply,
    Pi.zero_apply, opTjp, opTjm, LinearMap.coe_mk, AddHom.coe_mk]
  let ai : Fin n := ⟨i.1, by omega⟩
  let bi : Fin n := ⟨i.1 + 1, by omega⟩
  let aj : Fin n := ⟨j.1, by omega⟩
  let bj : Fin n := ⟨j.1 + 1, by omega⟩
  change (if bi ∈ S ∧ ai ∉ S then
      (if aj ∈ insert ai (S.erase bi) ∧ bj ∉ insert ai (S.erase bi) then
        v (insert bj ((insert ai (S.erase bi)).erase aj)) else 0) else 0) -
    (if aj ∈ S ∧ bj ∉ S then
      (if bi ∈ insert bj (S.erase aj) ∧ ai ∉ insert bj (S.erase aj) then
        v (insert ai ((insert bj (S.erase aj)).erase bi)) else 0) else 0) = 0
  by_cases h1 : i.1 + 1 = j.1
  · have hbiaj : bi = aj := Fin.ext h1
    have haibi : ai ≠ bi := by intro h; have := congrArg Fin.val h; dsimp [ai, bi] at this; omega
    have hbibj : bi ≠ bj := by intro h; have := congrArg Fin.val h; dsimp [bi, bj] at this; omega
    rw [← hbiaj]
    by_cases hbi : bi ∈ S <;> by_cases hai : ai ∈ S <;> by_cases hbj : bj ∈ S
    all_goals simp [hbi, hai, hbj, haibi, hbibj, haibi.symm, hbibj.symm]
  · by_cases h2 : j.1 + 1 = i.1
    · have haibj : ai = bj := Fin.ext h2.symm
      have haiaj : ai ≠ aj := by intro h; have := congrArg Fin.val h; dsimp [ai, aj] at this; omega
      have haibi : ai ≠ bi := by intro h; have := congrArg Fin.val h; dsimp [ai, bi] at this; omega
      rw [← haibj]
      by_cases hbi : bi ∈ S <;> by_cases hai : ai ∈ S <;> by_cases haj : aj ∈ S
      all_goals simp [hbi, hai, haj, haiaj, haibi, haiaj.symm, haibi.symm]
    · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      have haiaj : ai ≠ aj := by intro h; have := congrArg Fin.val h; dsimp [ai, aj] at this; omega
      have haibj : ai ≠ bj := by intro h; have := congrArg Fin.val h; dsimp [ai, bj] at this; omega
      have hbiaj : bi ≠ aj := by intro h; have := congrArg Fin.val h; dsimp [bi, aj] at this; omega
      have hbibj : bi ≠ bj := by intro h; have := congrArg Fin.val h; dsimp [bi, bj] at this; omega
      by_cases hbi : bi ∈ S <;> by_cases hai : ai ∈ S <;> by_cases haj : aj ∈ S <;> by_cases hbj : bj ∈ S
      all_goals simp [hbi, hai, haj, hbj, haiaj, haibj, hbiaj, hbibj,
        haiaj.symm, haibj.symm, hbiaj.symm, hbibj.symm]
      refine sub_eq_zero.mpr (congrArg v ?_)
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase]
      by_cases hx1 : x = bj <;> by_cases hx2 : x = ai <;> by_cases hx3 : x = aj <;> by_cases hx4 : x = bi
      all_goals simp_all

end SubsetOperators

section HughesTheorem

lemma telescope_fin_sum : ∀ (m : ℕ) (w : ℕ → ℚ) (g : Fin (m + 1) → ℚ),
    w 0 * g 0 + ∑ j : Fin m, w (j.1 + 1) * (g j.succ - g j.castSucc) =
      ∑ x : Fin (m + 1), (if x.1 = m then w m else w x.1 - w (x.1 + 1)) * g x
  | 0, w, g => by simp
  | m + 1, w, g => by
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    have ih := telescope_fin_sum m w (fun x => g x.castSucc)
    have h0 : g (0 : Fin (m + 1)).castSucc = g 0 := rfl
    have hstep : ∀ j : Fin m, g j.succ.castSucc = g j.castSucc.succ := fun _ => rfl
    simp_rw [h0, hstep] at ih
    simp only [Fin.val_castSucc]
    rw [ih]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have hsplit :
        ∑ x : Fin (m + 1), (if x.1 = m then w m else w x.1 - w (x.1 + 1)) * g x.castSucc +
          w (m + 1) * (g (Fin.last (m + 1)) - g (Fin.last m).castSucc) =
        ∑ x : Fin (m + 1),
          (if x.1 = m + 1 then w (m + 1) else w x.1 - w (x.1 + 1)) * g x.castSucc +
          w (m + 1) * g (Fin.last (m + 1)) := by
      have hterm :
          ∑ x : Fin (m + 1), (if x.1 = m then w m else w x.1 - w (x.1 + 1)) * g x.castSucc -
          ∑ x : Fin (m + 1), (if x.1 = m + 1 then w (m + 1) else w x.1 - w (x.1 + 1)) * g x.castSucc =
          w (m + 1) * g (Fin.last m).castSucc := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (Fin.last m)]
        · simp only [Fin.val_last, ite_true, show m ≠ m + 1 by omega, ite_false]
          ring
        · intro x _ hx
          have hxm : x.1 ≠ m := fun h => hx (Fin.ext h)
          have hxm1 : x.1 ≠ m + 1 := by omega
          simp [hxm, hxm1]
        · intro h; exact (h (Finset.mem_univ _)).elim
      linarith
    simpa [Fin.val_last] using hsplit

lemma sum_subsetWeight_eq_prod_one_add (n : ℕ) :
    ∑ S : Finset (Fin n), (X : Polynomial ℤ) ^ (subsetWeight S) =
      ∏ j ∈ Finset.Icc 1 n, (1 + (X : Polynomial ℤ) ^ j) := by
  induction n with
  | zero =>
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty S
    rw [huniv]
    simp [subsetWeight]
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ← ih, mul_add, mul_one,
      Finset.sum_mul]
    have hpart :
        (Finset.univ : Finset (Finset (Fin (n + 1)))) =
          (Finset.univ.filter fun S : Finset (Fin (n + 1)) => Fin.last n ∉ S) ∪
          (Finset.univ.filter fun S : Finset (Fin (n + 1)) => Fin.last n ∈ S) := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact (em _).symm
    have hdisj :
        Disjoint
          (Finset.univ.filter fun S : Finset (Fin (n + 1)) => Fin.last n ∉ S)
          (Finset.univ.filter fun S : Finset (Fin (n + 1)) => Fin.last n ∈ S) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact h1.2 h2.2
    rw [hpart, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_bij (fun S _ => S.map Fin.castSuccEmb) ?_ ?_ ?_ ?_ |>.symm
      · intro T _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        rintro ⟨x, _, hx⟩
        have := congrArg Fin.val hx
        simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_last] at this
        omega
      · intro T₁ _ T₂ _ h
        exact Finset.map_injective Fin.castSuccEmb h
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        refine ⟨S.preimage Fin.castSucc (fun a _ b _ h => Fin.castSucc_injective _ h),
          Finset.mem_univ _, ?_⟩
        ext x
        simp only [Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact Finset.mem_preimage.mp hy
        · intro hx
          have hne : x ≠ Fin.last n := fun h => hS (h ▸ hx)
          have hlt : x.1 < n := by have := x.isLt; have : x.1 ≠ n := fun h => hne (Fin.ext h); omega
          refine ⟨⟨x.1, hlt⟩, Finset.mem_preimage.mpr ?_, Fin.ext rfl⟩
          convert hx using 1
          exact Fin.ext rfl
      · intro T _
        simp [subsetWeight]
    · refine Finset.sum_bij (fun T _ => insert (Fin.last n) (T.map Fin.castSuccEmb)) ?_ ?_ ?_ ?_ |>.symm
      · intro T _
        simp
      · intro T₁ _ T₂ _ h
        have h1 : Fin.last n ∉ T₁.map Fin.castSuccEmb := by
          simp only [Finset.mem_map]
          rintro ⟨x, _, hx⟩
          have := congrArg Fin.val hx
          simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_last] at this
          omega
        have h2 : Fin.last n ∉ T₂.map Fin.castSuccEmb := by
          simp only [Finset.mem_map]
          rintro ⟨x, _, hx⟩
          have := congrArg Fin.val hx
          simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_last] at this
          omega
        have herase := congrArg (fun S => S.erase (Fin.last n)) h
        rw [Finset.erase_insert h1, Finset.erase_insert h2] at herase
        exact Finset.map_injective Fin.castSuccEmb herase
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        refine ⟨(S.erase (Fin.last n)).preimage Fin.castSucc
            (fun a _ b _ h => Fin.castSucc_injective _ h), Finset.mem_univ _, ?_⟩
        ext x
        simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · rintro (rfl | ⟨y, hy, rfl⟩)
          · exact hS
          · exact (Finset.mem_erase.mp (Finset.mem_preimage.mp hy)).2
        · intro hx
          by_cases hlast : x = Fin.last n
          · exact Or.inl hlast
          · right
            have hlt : x.1 < n := by
              have := x.isLt; have : x.1 ≠ n := fun h => hlast (Fin.ext h); omega
            refine ⟨⟨x.1, hlt⟩, Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨?_, ?_⟩), Fin.ext rfl⟩
            · intro h; apply hlast; exact Fin.ext (by simpa using congrArg Fin.val h)
            · convert hx using 1
              exact Fin.ext rfl
      · intro T _
        have hnot : Fin.last n ∉ T.map Fin.castSuccEmb := by
          simp only [Finset.mem_map]
          rintro ⟨x, _, hx⟩
          have := congrArg Fin.val hx
          simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_last] at this
          omega
        rw [subsetWeight, subsetWeight, Finset.sum_insert hnot, Finset.sum_map]
        simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_last]
        rw [← pow_add, add_comm]

lemma natDegree_prod_one_add_Icc (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 n, (1 + (X : Polynomial ℤ) ^ j)).natDegree = n * (n + 1) / 2 := by
  have h1 : ∀ m, (∏ j ∈ Finset.Icc 1 m, (1 + (X : Polynomial ℤ) ^ j)).natDegree =
      ∑ j ∈ Finset.Icc 1 m, j ∧
      (∏ j ∈ Finset.Icc 1 m, (1 + (X : Polynomial ℤ) ^ j)) ≠ 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨hd, hne⟩ := ih
      have hfac_deg : (1 + (X : Polynomial ℤ) ^ (m + 1)).natDegree = m + 1 := by
        have hlt : (1 : Polynomial ℤ).natDegree < ((X : Polynomial ℤ) ^ (m + 1)).natDegree := by
          simp
        rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_X_pow]
      have hfac_ne : (1 + (X : Polynomial ℤ) ^ (m + 1)) ≠ 0 := by
        intro h
        have hc : (1 + (X : Polynomial ℤ) ^ (m + 1)).coeff 0 = 1 := by
          simp [coeff_add, coeff_one, coeff_X_pow]
        rw [h, coeff_zero] at hc
        exact one_ne_zero hc.symm
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      refine ⟨?_, mul_ne_zero hne hfac_ne⟩
      rw [natDegree_mul hne hfac_ne, hd, hfac_deg]
  have hsum : 2 * ∑ j ∈ Finset.Icc 1 n, j = n * (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]
      ring
  rw [(h1 n).1, ← hsum, Nat.mul_div_right _ (by decide : 0 < 2)]

/-- Hughes's theorem (via Proctor's `sl₂` triple): `∏_{j=1}^n (1 + X^j)` is
symmetric and unimodal for every `n`. -/
public theorem prod_one_add_symmetricUnimodal (n : ℕ) :
    SymmetricUnimodalPoly (∏ j ∈ Finset.Icc 1 n, (1 + (X : Polynomial ℤ) ^ j)) := by
  have hpal : PalindromicPoly (∏ j ∈ Finset.Icc 1 n, (1 + (X : Polynomial ℤ) ^ j)) :=
    palindromicPoly_prod _ _ fun j _ => palindromicPoly_one_add_X_pow j
  cases n with
  | zero =>
    simpa using symmetricUnimodal_X_pow_sum 0
  | succ m =>
    have hn : 0 < m + 1 := Nat.succ_pos m
    let N : ℕ := (m + 1) * (m + 2) / 2
    have h2N : 2 * N = (m + 1) * (m + 2) := by
      have heven : 2 ∣ (m + 1) * (m + 2) := Nat.even_mul_succ_self (m + 1) |>.two_dvd
      exact Nat.mul_div_cancel' heven
    let c : Fin m → ℚ := fun j =>
      (((m + 1) * (m + 2) - (j.1 + 1) * (j.1 + 2) : ℤ) : ℚ)
    let E : Module.End ℚ (Finset (Fin (m + 1)) → ℚ) :=
      opT0p hn + ∑ j : Fin m, opTjp (n := m + 1) j
    let F : Module.End ℚ (Finset (Fin (m + 1)) → ℚ) :=
      (N : ℚ) • opT0m hn + ∑ j : Fin m, c j • opTjm (n := m + 1) j
    have hHne : sl2H (subsetWeight (n := m + 1)) N ≠ 0 := by
      intro h
      have hv := congrFun (congrArg (fun f : Module.End ℚ _ => f (fun _ => 1)) h) ∅
      simp [sl2H_apply, subsetWeight] at hv
      have hprod : 2 ≤ (m + 1) * (m + 2) :=
        Nat.mul_le_mul (Nat.succ_pos m) (Nat.succ_le_succ (Nat.succ_pos m))
      have hNpos : 0 < N := Nat.div_pos hprod (by decide)
      omega
    have hHE : sl2H (subsetWeight (n := m + 1)) N * E - E * sl2H (subsetWeight (n := m + 1)) N =
        (2 : ℚ) • E := by
      dsimp only [E]
      rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, add_sub_add_comm,
        ← Finset.sum_sub_distrib, sl2H_comm_opT0p hn N, smul_add, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => sl2H_comm_opTjp (n := m + 1) N j
    have hHF : sl2H (subsetWeight (n := m + 1)) N * F - F * sl2H (subsetWeight (n := m + 1)) N =
        -((2 : ℚ) • F) := by
      dsimp only [F]
      rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, add_sub_add_comm,
        ← Finset.sum_sub_distrib, smul_add, neg_add, Finset.smul_sum, ← Finset.sum_neg_distrib]
      congr 1
      · rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, sl2H_comm_opT0m hn N,
          smul_neg, smul_comm]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, sl2H_comm_opTjm (n := m + 1) N j,
          smul_neg, smul_comm]
    have hEF : E * F - F * E = sl2H (subsetWeight (n := m + 1)) N := by
      have hcomm : E * F - F * E =
          (N : ℚ) • (opT0p hn * opT0m hn - opT0m hn * opT0p hn) +
            ∑ j : Fin m, c j •
              (opTjp (n := m + 1) j * opTjm (n := m + 1) j - opTjm (n := m + 1) j * opTjp (n := m + 1) j) := by
        dsimp only [E, F]
        have h0j : ∀ j : Fin m,
            opT0p hn * opTjm (n := m + 1) j = opTjm (n := m + 1) j * opT0p hn := fun j =>
          sub_eq_zero.mp (comm_opT0p_opTjm hn j)
        have hj0 : ∀ j : Fin m,
            opTjp (n := m + 1) j * opT0m hn = opT0m hn * opTjp (n := m + 1) j := fun j =>
          sub_eq_zero.mp (comm_opTjp_opT0m hn j)
        have hij : ∀ i j : Fin m, i ≠ j →
            opTjp (n := m + 1) i * opTjm (n := m + 1) j = opTjm (n := m + 1) j * opTjp (n := m + 1) i := fun i j h =>
          sub_eq_zero.mp (comm_opTjp_opTjm_ne (n := m + 1) h)
        have hsum_comm :
            (∑ i : Fin m, opTjp (n := m + 1) i) * (∑ j : Fin m, c j • opTjm (n := m + 1) j) -
            (∑ j : Fin m, c j • opTjm (n := m + 1) j) * (∑ i : Fin m, opTjp (n := m + 1) i) =
            ∑ j : Fin m, c j •
              (opTjp (n := m + 1) j * opTjm (n := m + 1) j - opTjm (n := m + 1) j * opTjp (n := m + 1) j) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          simp_rw [Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
          · rw [smul_sub]
          · intro j _ hji
            rw [hij i j hji.symm, sub_self]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hcross1 :
            opT0p hn * (∑ j : Fin m, c j • opTjm (n := m + 1) j) =
            (∑ j : Fin m, c j • opTjm (n := m + 1) j) * opT0p hn := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, h0j j]
        have hcross2 :
            (∑ j : Fin m, opTjp (n := m + 1) j) * ((N : ℚ) • opT0m hn) =
            ((N : ℚ) • opT0m hn) * (∑ j : Fin m, opTjp (n := m + 1) j) := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.sum_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => hj0 j
        have hsplit : ∀ A B C D : Module.End ℚ (Finset (Fin (m + 1)) → ℚ),
            (A + B) * (C + D) - (C + D) * (A + B) =
              (A * C - C * A) + (A * D - D * A) + (B * C - C * B) + (B * D - D * B) := by
          intro A B C D; noncomm_ring
        rw [hsplit, hcross1, sub_self, add_zero, hcross2, sub_self, add_zero, hsum_comm,
          Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
      rw [hcomm]
      refine LinearMap.ext fun v => funext fun S => ?_
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, sl2H_apply]
      rw [comm_opT0p_opT0m hn]
      simp_rw [comm_opTjp_opTjm_same, c]
      have htel := telescope_fin_sum m
        (fun k => ((m + 1) * (m + 2) : ℚ) - (k : ℚ) * ((k : ℚ) + 1))
        (fun x => if x ∈ S then (1 : ℚ) else 0)
      have hrhs :
          ∑ x : Fin (m + 1),
            (if x.1 = m then ((m + 1) * (m + 2) : ℚ) - (m : ℚ) * ((m : ℚ) + 1)
             else (((m + 1) * (m + 2) : ℚ) - (x.1 : ℚ) * ((x.1 : ℚ) + 1)) -
               (((m + 1) * (m + 2) : ℚ) - ((x.1 + 1 : ℕ) : ℚ) * (((x.1 + 1 : ℕ) : ℚ) + 1))) *
              (if x ∈ S then (1 : ℚ) else 0) =
          (2 * subsetWeight S : ℚ) := by
        rw [subsetWeight, Nat.cast_sum, Finset.mul_sum]
        have hS : S = Finset.univ.filter (· ∈ S) := by ext x; simp
        conv_rhs => rw [hS, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hxm : x.1 = m
        · by_cases hxS : x ∈ S <;> simp only [hxm, hxS, ite_true, ite_false] <;> (push_cast; ring)
        · by_cases hxS : x ∈ S <;> simp only [hxm, hxS, ite_true, ite_false] <;> (push_cast; ring)
      have h2Nq : (2 : ℚ) * (N : ℚ) = ((m + 1) * (m + 2) : ℚ) := by exact_mod_cast h2N
      have hlhs :
          (N : ℚ) * ((if (⟨0, hn⟩ : Fin (m + 1)) ∈ S then (1 : ℚ) else -1) * v S) +
            ∑ j : Fin m, (((m + 1) * (m + 2) - (j.1 + 1) * (j.1 + 2) : ℤ) : ℚ) *
              (((if (⟨j.1 + 1, by omega⟩ : Fin (m + 1)) ∈ S then (1 : ℚ) else 0) -
                (if (⟨j.1, by omega⟩ : Fin (m + 1)) ∈ S then (1 : ℚ) else 0)) * v S) =
          ((((m + 1) * (m + 2) : ℚ) - (0 : ℕ) * ((0 : ℕ) + 1)) *
              (if (0 : Fin (m + 1)) ∈ S then (1 : ℚ) else 0) +
            ∑ j : Fin m, (((m + 1) * (m + 2) : ℚ) - ((j.1 + 1 : ℕ) : ℚ) * (((j.1 + 1 : ℕ) : ℚ) + 1)) *
              ((if j.succ ∈ S then (1 : ℚ) else 0) - (if j.castSucc ∈ S then (1 : ℚ) else 0)) -
            (N : ℚ)) * v S := by
        conv_rhs => rw [sub_mul, add_mul, Finset.sum_mul]
        have h0term :
            (N : ℚ) * ((if (⟨0, hn⟩ : Fin (m + 1)) ∈ S then (1 : ℚ) else -1) * v S) =
            ((((m + 1) * (m + 2) : ℚ) - (0 : ℕ) * ((0 : ℕ) + 1)) *
              (if (0 : Fin (m + 1)) ∈ S then (1 : ℚ) else 0)) * v S - (N : ℚ) * v S := by
          have hfin0 : (⟨0, hn⟩ : Fin (m + 1)) = 0 := rfl
          rw [hfin0]
          by_cases h0 : (0 : Fin (m + 1)) ∈ S <;>
            simp only [h0, ite_true, ite_false] <;>
            (rw [← h2Nq]; push_cast; ring)
        have hsumterm :
            ∑ j : Fin m, (((m + 1) * (m + 2) - (j.1 + 1) * (j.1 + 2) : ℤ) : ℚ) *
              (((if (⟨j.1 + 1, by omega⟩ : Fin (m + 1)) ∈ S then (1 : ℚ) else 0) -
                (if (⟨j.1, by omega⟩ : Fin (m + 1)) ∈ S then (1 : ℚ) else 0)) * v S) =
            ∑ j : Fin m,
              ((((m + 1) * (m + 2) : ℚ) - ((j.1 + 1 : ℕ) : ℚ) * (((j.1 + 1 : ℕ) : ℚ) + 1)) *
                ((if j.succ ∈ S then (1 : ℚ) else 0) - (if j.castSucc ∈ S then (1 : ℚ) else 0))) * v S := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : (⟨j.1 + 1, by omega⟩ : Fin (m + 1)) = j.succ := rfl
          have h2 : (⟨j.1, by omega⟩ : Fin (m + 1)) = j.castSucc := rfl
          rw [h1, h2]
          push_cast
          ring
        rw [h0term, hsumterm]
        ring
      rw [hlhs, htel, hrhs]
      push_cast
      ring
    refine symmetricUnimodal_of_palindromic_increasing hpal ?_
    have hdeg : (∏ j ∈ Finset.Icc 1 (m + 1), (1 + (X : Polynomial ℤ) ^ j)).natDegree = N :=
      natDegree_prod_one_add_Icc (m + 1)
    have hcoeff : ∀ i,
        (∏ j ∈ Finset.Icc 1 (m + 1), (1 + (X : Polynomial ℤ) ^ j)).coeff i =
          ((Finset.univ.filter fun S : Finset (Fin (m + 1)) => subsetWeight S = i).card : ℤ) := by
      intro i
      rw [← sum_subsetWeight_eq_prod_one_add, finsetSum_coeff]
      simp_rw [coeff_X_pow, eq_comm]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
    intro i j hij hj
    rw [hdeg] at hj
    rw [hcoeff i, hcoeff j]
    exact_mod_cast card_filter_rising_of_sl2 (subsetWeight (n := m + 1)) N E F hHne hEF hHE hHF hij hj

end HughesTheorem

section SylvesterTheorem

/-- Extend a function on `k`-element subsets of `Fin n` by zero to all subsets. -/
def extCard (n k : ℕ) :
    ({S : Finset (Fin n) // S.card = k} → ℚ) →ₗ[ℚ] (Finset (Fin n) → ℚ) where
  toFun v S := if h : S.card = k then v ⟨S, h⟩ else 0
  map_add' v w := by
    ext S; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by
    ext S; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

/-- Restrict a function on all subsets of `Fin n` to `k`-element subsets. -/
def resCard (n k : ℕ) :
    (Finset (Fin n) → ℚ) →ₗ[ℚ] ({S : Finset (Fin n) // S.card = k} → ℚ) where
  toFun v S := v S.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restrict an endomorphism of `Finset (Fin n) → ℚ` to `k`-element subsets. -/
def restrictCard (n k : ℕ) (T : Module.End ℚ (Finset (Fin n) → ℚ)) :
    Module.End ℚ ({S : Finset (Fin n) // S.card = k} → ℚ) :=
  (resCard n k).comp (T.comp (extCard n k))

/-- `T` preserves the subspace of functions supported on `k`-element subsets. -/
def PreservesCard (n k : ℕ) (T : Module.End ℚ (Finset (Fin n) → ℚ)) : Prop :=
  ∀ v S, S.card ≠ k → T (extCard n k v) S = 0

lemma extCard_resCard_eq {n k : ℕ} {w : Finset (Fin n) → ℚ}
    (hw : ∀ S, S.card ≠ k → w S = 0) :
    extCard n k (resCard n k w) = w := by
  ext S
  simp only [extCard, resCard, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · rfl
  · exact (hw S h).symm

lemma restrictCard_mul {n k : ℕ} {T₁ T₂ : Module.End ℚ (Finset (Fin n) → ℚ)}
    (h₂ : PreservesCard n k T₂) :
    restrictCard n k T₁ * restrictCard n k T₂ = restrictCard n k (T₁ * T₂) := by
  refine LinearMap.ext fun v => funext fun S => ?_
  change T₁ (extCard n k (resCard n k (T₂ (extCard n k v)))) S.1 = T₁ (T₂ (extCard n k v)) S.1
  rw [extCard_resCard_eq (h₂ v)]

lemma restrictCard_add {n k : ℕ} (T₁ T₂ : Module.End ℚ (Finset (Fin n) → ℚ)) :
    restrictCard n k (T₁ + T₂) = restrictCard n k T₁ + restrictCard n k T₂ := by
  refine LinearMap.ext fun v => funext fun S => rfl

lemma restrictCard_sub {n k : ℕ} (T₁ T₂ : Module.End ℚ (Finset (Fin n) → ℚ)) :
    restrictCard n k (T₁ - T₂) = restrictCard n k T₁ - restrictCard n k T₂ := by
  refine LinearMap.ext fun v => funext fun S => rfl

lemma restrictCard_smul {n k : ℕ} (c : ℚ) (T : Module.End ℚ (Finset (Fin n) → ℚ)) :
    restrictCard n k (c • T) = c • restrictCard n k T := by
  refine LinearMap.ext fun v => funext fun S => rfl

lemma restrictCard_neg {n k : ℕ} (T : Module.End ℚ (Finset (Fin n) → ℚ)) :
    restrictCard n k (-T) = -restrictCard n k T := by
  refine LinearMap.ext fun v => funext fun S => rfl

lemma restrictCard_sl2H (n k N : ℕ) :
    restrictCard n k (sl2H (subsetWeight (n := n)) N) =
      sl2H (fun S : {S : Finset (Fin n) // S.card = k} => subsetWeight S.1) N := by
  refine LinearMap.ext fun v => funext fun S => ?_
  simp [restrictCard, resCard, extCard, sl2H, S.2]

lemma sl2H_preservesCard (n k N : ℕ) :
    PreservesCard n k (sl2H (subsetWeight (n := n)) N) := by
  intro v S hS
  simp [sl2H, extCard, hS]

lemma opTjp_preservesCard {n k : ℕ} (j : Fin (n - 1)) :
    PreservesCard n k (opTjp j) := by
  intro v S hS
  simp only [opTjp, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · have hcard : (insert (⟨j.1, by omega⟩ : Fin n) (S.erase ⟨j.1 + 1, by omega⟩)).card = S.card := by
      have ha' : (⟨j.1, by omega⟩ : Fin n) ∉ S.erase ⟨j.1 + 1, by omega⟩ := by simp [h.2]
      rw [Finset.card_insert_of_notMem ha', Finset.card_erase_of_mem h.1]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨_, h.1⟩
      omega
    simp [extCard, hcard, hS]
  · rfl

lemma opTjm_preservesCard {n k : ℕ} (j : Fin (n - 1)) :
    PreservesCard n k (opTjm j) := by
  intro v S hS
  simp only [opTjm, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · have hcard : (insert (⟨j.1 + 1, by omega⟩ : Fin n) (S.erase ⟨j.1, by omega⟩)).card = S.card := by
      have hb' : (⟨j.1 + 1, by omega⟩ : Fin n) ∉ S.erase ⟨j.1, by omega⟩ := by simp [h.2]
      rw [Finset.card_insert_of_notMem hb', Finset.card_erase_of_mem h.1]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨_, h.1⟩
      omega
    simp [extCard, hcard, hS]
  · rfl

lemma preservesCard_sum {n k : ℕ} {α : Type*} (s : Finset α)
    (f : α → Module.End ℚ (Finset (Fin n) → ℚ))
    (hf : ∀ a ∈ s, PreservesCard n k (f a)) :
    PreservesCard n k (∑ a ∈ s, f a) := by
  intro v S hS
  rw [LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero fun a ha => hf a ha v S hS

lemma preservesCard_smul {n k : ℕ} (c : ℚ) {T : Module.End ℚ (Finset (Fin n) → ℚ)}
    (hT : PreservesCard n k T) : PreservesCard n k (c • T) := by
  intro v S hS
  simp [hT v S hS]

lemma two_mul_sum_fin_succ (k : ℕ) :
    2 * ∑ x : Fin k, (x.1 + 1) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

/-- **Sylvester's unimodality core (via `sl₂`)**: for `0 < k < n`, the number of
`k`-element subsets of `Fin n` of weight `i` is non-decreasing for `2 * i ≤ k * (n + 1)`. -/
public theorem card_filter_subsetCard_rising {n k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    {i j : ℕ} (hij : i ≤ j) (hj : 2 * j ≤ k * (n + 1)) :
    (Finset.univ.filter fun S : {S : Finset (Fin n) // S.card = k} => subsetWeight S.1 = i).card ≤
      (Finset.univ.filter fun S : {S : Finset (Fin n) // S.card = k} => subsetWeight S.1 = j).card := by
  cases n with
  | zero => omega
  | succ m =>
    let N : ℕ := k * (m + 2)
    let c : Fin m → ℚ := fun r => ((r.1 + 1 : ℚ) * ((m + 1 : ℚ) - (r.1 + 1 : ℚ)))
    let E₀ : Module.End ℚ (Finset (Fin (m + 1)) → ℚ) := ∑ r : Fin m, opTjp (n := m + 1) r
    let F₀ : Module.End ℚ (Finset (Fin (m + 1)) → ℚ) := ∑ r : Fin m, c r • opTjm (n := m + 1) r
    let H₀ : Module.End ℚ (Finset (Fin (m + 1)) → ℚ) := sl2H (subsetWeight (n := m + 1)) N
    have hE₀_card : PreservesCard (m + 1) k E₀ :=
      preservesCard_sum _ _ fun r _ => opTjp_preservesCard (n := m + 1) r
    have hF₀_card : PreservesCard (m + 1) k F₀ :=
      preservesCard_sum _ _ fun r _ => preservesCard_smul _ (opTjm_preservesCard (n := m + 1) r)
    have hH₀_card : PreservesCard (m + 1) k H₀ := sl2H_preservesCard (m + 1) k N
    let E := restrictCard (m + 1) k E₀
    let F := restrictCard (m + 1) k F₀
    have hH_eq : sl2H (fun S : {S : Finset (Fin (m + 1)) // S.card = k} => subsetWeight S.1) N =
        restrictCard (m + 1) k H₀ := (restrictCard_sl2H (m + 1) k N).symm
    have hHne : sl2H (fun S : {S : Finset (Fin (m + 1)) // S.card = k} => subsetWeight S.1) N ≠ 0 := by
      intro h0
      let emb : Fin k ↪ Fin (m + 1) :=
        ⟨fun x => ⟨x.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      let S₀_val : Finset (Fin (m + 1)) := Finset.univ.map emb
      have hS₀_card : S₀_val.card = k := by simp [S₀_val]
      let S₀ : {S : Finset (Fin (m + 1)) // S.card = k} := ⟨S₀_val, hS₀_card⟩
      have hval := congrArg (fun f => f (fun _ => 1) S₀) h0
      simp only [sl2H_apply, LinearMap.zero_apply, Pi.zero_apply, mul_one] at hval
      have hw : 2 * subsetWeight S₀_val = k * (k + 1) := by
        have : subsetWeight S₀_val = ∑ x : Fin k, (x.1 + 1) := by
          simp only [S₀_val, subsetWeight, Finset.sum_map]
          rfl
        rw [this, two_mul_sum_fin_succ]
      have hlt : 2 * subsetWeight S₀_val < N := by
        rw [hw]
        dsimp only [N]
        have : k + 1 < m + 2 := by omega
        exact Nat.mul_lt_mul_of_pos_left this hk0
      have hltq : (2 * (subsetWeight S₀_val : ℚ)) < (N : ℚ) := by exact_mod_cast hlt
      change ((2 * (subsetWeight S₀_val : ℤ) : ℤ) : ℚ) - (N : ℚ) = 0 at hval
      push_cast at hval
      linarith
    have hHE : sl2H (fun S : {S : Finset (Fin (m + 1)) // S.card = k} => subsetWeight S.1) N * E -
        E * sl2H (fun S : {S : Finset (Fin (m + 1)) // S.card = k} => subsetWeight S.1) N =
        (2 : ℚ) • E := by
      rw [hH_eq, restrictCard_mul hE₀_card, restrictCard_mul hH₀_card, ← restrictCard_sub,
        ← restrictCard_smul]
      congr 1
      dsimp only [E₀, H₀]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => sl2H_comm_opTjp (n := m + 1) N r
    have hHF : sl2H (fun S : {S : Finset (Fin (m + 1)) // S.card = k} => subsetWeight S.1) N * F -
        F * sl2H (fun S : {S : Finset (Fin (m + 1)) // S.card = k} => subsetWeight S.1) N =
        -((2 : ℚ) • F) := by
      rw [hH_eq, restrictCard_mul hF₀_card, restrictCard_mul hH₀_card, ← restrictCard_sub,
        ← restrictCard_smul, ← restrictCard_neg]
      congr 1
      dsimp only [F₀, H₀]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, sl2H_comm_opTjm (n := m + 1) N r,
        smul_neg, smul_comm]
    have hEF : E * F - F * E =
        sl2H (fun S : {S : Finset (Fin (m + 1)) // S.card = k} => subsetWeight S.1) N := by
      rw [hH_eq, restrictCard_mul hF₀_card, restrictCard_mul hE₀_card, ← restrictCard_sub]
      have hsum_comm : E₀ * F₀ - F₀ * E₀ =
          ∑ r : Fin m, c r •
            (opTjp (n := m + 1) r * opTjm (n := m + 1) r -
              opTjm (n := m + 1) r * opTjp (n := m + 1) r) := by
        dsimp only [E₀, F₀]
        have hij' : ∀ a b : Fin m, a ≠ b →
            opTjp (n := m + 1) a * opTjm (n := m + 1) b =
              opTjm (n := m + 1) b * opTjp (n := m + 1) a := fun a b h =>
          sub_eq_zero.mp (comm_opTjp_opTjm_ne (n := m + 1) h)
        rw [Finset.sum_mul, Finset.mul_sum]
        simp_rw [Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
        · rw [smul_sub]
        · intro b _ hba
          rw [hij' a b hba.symm, sub_self]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum_comm]
      refine LinearMap.ext fun v => funext fun S => ?_
      simp only [restrictCard, LinearMap.comp_apply, resCard, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        sl2H_apply, H₀, comm_opTjp_opTjm_same, extCard, S.2, ↓reduceDIte, c]
      have htel := telescope_fin_sum m
        (fun r => (r : ℚ) * ((m + 1 : ℚ) - (r : ℚ)))
        (fun x => if x ∈ S.1 then (1 : ℚ) else 0)
      have hw0 : ((0 : ℕ) : ℚ) * ((m + 1 : ℚ) - (0 : ℕ)) *
          (if (0 : Fin (m + 1)) ∈ S.1 then (1 : ℚ) else 0) = 0 := by simp
      rw [hw0, zero_add] at htel
      have hlhs :
          ∑ r : Fin m, ((r.1 + 1 : ℚ) * ((m + 1 : ℚ) - (r.1 + 1 : ℚ))) *
            (((if (⟨r.1 + 1, by omega⟩ : Fin (m + 1)) ∈ S.1 then (1 : ℚ) else 0) -
              (if (⟨r.1, by omega⟩ : Fin (m + 1)) ∈ S.1 then (1 : ℚ) else 0)) * v S) =
          (∑ r : Fin m, ((r.1 + 1 : ℕ) : ℚ) * ((m + 1 : ℚ) - ((r.1 + 1 : ℕ) : ℚ)) *
            ((if r.succ ∈ S.1 then (1 : ℚ) else 0) - (if r.castSucc ∈ S.1 then (1 : ℚ) else 0))) * v S := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h1 : (⟨r.1 + 1, by omega⟩ : Fin (m + 1)) = r.succ := rfl
        have h2 : (⟨r.1, by omega⟩ : Fin (m + 1)) = r.castSucc := rfl
        rw [h1, h2]
        push_cast
        ring
      have hrhs :
          ∑ x : Fin (m + 1),
            (if x.1 = m then (m : ℚ) * ((m + 1 : ℚ) - (m : ℚ))
             else (x.1 : ℚ) * ((m + 1 : ℚ) - (x.1 : ℚ)) -
               ((x.1 + 1 : ℕ) : ℚ) * ((m + 1 : ℚ) - ((x.1 + 1 : ℕ) : ℚ))) *
              (if x ∈ S.1 then (1 : ℚ) else 0) =
          2 * (subsetWeight S.1 : ℚ) - (N : ℚ) := by
        have hterm : ∀ x : Fin (m + 1),
            (if x.1 = m then (m : ℚ) * ((m + 1 : ℚ) - (m : ℚ))
             else (x.1 : ℚ) * ((m + 1 : ℚ) - (x.1 : ℚ)) -
               ((x.1 + 1 : ℕ) : ℚ) * ((m + 1 : ℚ) - ((x.1 + 1 : ℕ) : ℚ))) *
              (if x ∈ S.1 then (1 : ℚ) else 0) =
            if x ∈ S.1 then 2 * ((x.1 : ℚ) + 1) - ((m + 2 : ℕ) : ℚ) else 0 := by
          intro x
          by_cases hxm : x.1 = m <;> by_cases hxS : x ∈ S.1 <;>
            simp only [hxm, hxS, ite_true, ite_false] <;> (push_cast; ring)
        simp_rw [hterm, ← Finset.sum_filter]
        have hS : Finset.univ.filter (· ∈ S.1) = S.1 := by ext x; simp
        rw [hS, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, S.2]
        rw [subsetWeight, Nat.cast_sum, Finset.mul_sum]
        dsimp only [N]
        push_cast
        ring_nf
      rw [hlhs, htel, hrhs]
      push_cast
      rfl
    exact card_filter_rising_of_sl2
      (fun S : {S : Finset (Fin (m + 1)) // S.card = k} => subsetWeight S.1)
      N E F hHne hEF hHE hHF hij (by have hj' : 2 * j ≤ N := hj; omega)

end SylvesterTheorem

end FlagMajor
