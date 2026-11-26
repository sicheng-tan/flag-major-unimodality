/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Finite-dimensional exterior algebra, CAR calculus, Hodge decomposition, and graded `sl₂`

This file provides the purely finite-dimensional linear-algebraic foundation for our
homogeneous Kähler Hard Lefschetz and Kostant cohomology proofs:

1. `ExtSpace ι := Finset ι → ℂ` with the standard Hermitian inner product `extInner`
   and explicit adjoint `extAdjoint`, plus orthogonal complements `extOrth`.
2. Creation (`extE a`) and annihilation (`extI a`) operators satisfying the canonical
   anticommutation relations (CAR) and `(extE a)† = extI a`.
3. Finite-dimensional Hodge theorem: for any `d : Module.End ℂ W` on a subspace `W ≤ ExtSpace ι`
   with `d * d = 0` and `Δ = d * d† + d† * d`, `ker Δ = ker d ⊓ ker d†` and
   `finrank (ker Δ) + finrank (range d) = finrank (ker d)`.
4. Filtered cochain complex collapse: if `d = d₀ + d_{<0}` respects a finite secondary grading
   and odd `d₀`-cohomology vanishes, then `betti r d = betti r d₀` for all `r`.
5. Graded `sl₂` unimodality over `ℂ`: if a finite-dimensional graded `ℂ`-vector space
   `H = ⨁_{p=0}^D H_p` carries an `sl₂` triple `(H_op, E, F)` with `H_op = (2p - D) • id` on `H_p`,
   then `p ↦ finrank H_p` is nondecreasing for `p ≤ D / 2`.
-/

@[expose] public section

namespace FlagMajor

section ExtInner

variable {ι : Type*} [Fintype ι]

/-- Concrete finite-dimensional exterior algebra over `ℂ`, indexed by subsets of `ι`. -/
abbrev ExtSpace (ι : Type*) := Finset ι → ℂ

/-- Standard Hermitian inner product on `ExtSpace ι`, conjugate-linear in the first argument
and `ℂ`-linear in the second. -/
noncomputable def extInner (u v : ExtSpace ι) : ℂ :=
  ∑ s : Finset ι, star (u s) * v s

lemma extInner_zero_left (v : ExtSpace ι) : extInner (0 : ExtSpace ι) v = 0 := by
  simp [extInner]

lemma extInner_zero_right (u : ExtSpace ι) : extInner u (0 : ExtSpace ι) = 0 := by
  simp [extInner]

lemma extInner_add_left (u₁ u₂ v : ExtSpace ι) :
    extInner (u₁ + u₂) v = extInner u₁ v + extInner u₂ v := by
  simp only [extInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

lemma extInner_add_right (u v₁ v₂ : ExtSpace ι) :
    extInner u (v₁ + v₂) = extInner u v₁ + extInner u v₂ := by
  simp only [extInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma extInner_smul_left (c : ℂ) (u v : ExtSpace ι) :
    extInner (c • u) v = star c * extInner u v := by
  simp only [extInner, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum, mul_assoc]

lemma extInner_smul_right (c : ℂ) (u v : ExtSpace ι) :
    extInner u (c • v) = c * extInner u v := by
  simp only [extInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

lemma extInner_conj_symm (u v : ExtSpace ι) :
    star (extInner u v) = extInner v u := by
  simp only [extInner, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun s _ => mul_comm _ _

lemma extInner_self_eq_zero_iff (u : ExtSpace ι) :
    extInner u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hre : (extInner u u).re = 0 := by rw [h]; simp
    have hre_eq : (extInner u u).re =
        ∑ s : Finset ι, ((u s).re * (u s).re + (u s).im * (u s).im) := by
      change Complex.reAddGroupHom (∑ s : Finset ι, star (u s) * u s) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      change (star (u s) * u s).re = _
      simp [Complex.star_def, Complex.mul_re]
    rw [hre_eq] at hre
    have hnonneg : ∀ s ∈ (Finset.univ : Finset (Finset ι)),
        0 ≤ (u s).re * (u s).re + (u s).im * (u s).im := fun s _ =>
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre
    ext s
    have hs := hzero s (Finset.mem_univ s)
    have h1 : (u s).re * (u s).re = 0 := by nlinarith [mul_self_nonneg (u s).im]
    have h2 : (u s).im * (u s).im = 0 := by nlinarith [mul_self_nonneg (u s).re]
    exact Complex.ext (mul_self_eq_zero.mp h1) (mul_self_eq_zero.mp h2)
  · rintro rfl
    exact extInner_zero_left 0

variable [DecidableEq ι]

/-- Basis vector `e_S` in `ExtSpace ι`. -/
def extBasisVec (S : Finset ι) : ExtSpace ι :=
  Pi.single S (1 : ℂ)

lemma extInner_basisVec_left (S : Finset ι) (v : ExtSpace ι) :
    extInner (extBasisVec S) v = v S := by
  classical
  simp only [extInner, extBasisVec]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hTS
    simp [Pi.single_eq_of_ne hTS]
  · intro h; exact (h (Finset.mem_univ S)).elim

lemma extInner_basisVec_right (u : ExtSpace ι) (S : Finset ι) :
    extInner u (extBasisVec S) = star (u S) := by
  rw [← extInner_conj_symm, extInner_basisVec_left]

lemma eq_sum_extBasisVec (u : ExtSpace ι) :
    u = ∑ S : Finset ι, u S • extBasisVec S := by
  ext T
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, extBasisVec]
  rw [Finset.sum_eq_single T]
  · simp
  · intro S _ hST
    simp [Pi.single_eq_of_ne (Ne.symm hST)]
  · intro h; exact (h (Finset.mem_univ T)).elim

/-- Explicit adjoint of an endomorphism of `ExtSpace ι` with respect to `extInner`. -/
noncomputable def extAdjoint (T : Module.End ℂ (ExtSpace ι)) : Module.End ℂ (ExtSpace ι) where
  toFun v S := extInner (T (extBasisVec S)) v
  map_add' v₁ v₂ := by
    ext S; exact extInner_add_right _ v₁ v₂
  map_smul' c v := by
    ext S; exact extInner_smul_right c _ v

lemma extInner_adjoint (T : Module.End ℂ (ExtSpace ι)) (u v : ExtSpace ι) :
    extInner (T u) v = extInner u (extAdjoint T v) := by
  conv_lhs => rw [eq_sum_extBasisVec u]
  rw [map_sum]
  simp only [extInner, extAdjoint, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    map_smul, Pi.smul_apply, smul_eq_mul, star_sum, star_mul']
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  refine Finset.sum_congr rfl fun T' _ => ?_
  ring

lemma extAdjoint_unique {T S : Module.End ℂ (ExtSpace ι)}
    (h : ∀ u v, extInner (T u) v = extInner u (S v)) :
    extAdjoint T = S := by
  refine LinearMap.ext fun v => funext fun s => ?_
  change extInner (T (extBasisVec s)) v = S v s
  rw [h, extInner_basisVec_left]

lemma extAdjoint_adjoint (T : Module.End ℂ (ExtSpace ι)) :
    extAdjoint (extAdjoint T) = T := by
  refine extAdjoint_unique fun u v => ?_
  rw [← extInner_conj_symm, ← extInner_adjoint, extInner_conj_symm]

lemma extAdjoint_id : extAdjoint (1 : Module.End ℂ (ExtSpace ι)) = 1 :=
  extAdjoint_unique fun _ _ => rfl

lemma extAdjoint_zero : extAdjoint (0 : Module.End ℂ (ExtSpace ι)) = 0 :=
  extAdjoint_unique fun u v => by simp [extInner_zero_left, extInner_zero_right]

lemma extAdjoint_add (T₁ T₂ : Module.End ℂ (ExtSpace ι)) :
    extAdjoint (T₁ + T₂) = extAdjoint T₁ + extAdjoint T₂ :=
  extAdjoint_unique fun u v => by
    simp only [LinearMap.add_apply, extInner_add_left, extInner_add_right, extInner_adjoint]

lemma extAdjoint_sub (T₁ T₂ : Module.End ℂ (ExtSpace ι)) :
    extAdjoint (T₁ - T₂) = extAdjoint T₁ - extAdjoint T₂ :=
  extAdjoint_unique fun u v => by
    have hadd := extAdjoint_add (T₁ - T₂) T₂
    rw [sub_add_cancel] at hadd
    have hsub : extAdjoint (T₁ - T₂) = extAdjoint T₁ - extAdjoint T₂ := eq_sub_of_add_eq hadd.symm
    rw [← hsub, extInner_adjoint]

lemma extAdjoint_neg (T : Module.End ℂ (ExtSpace ι)) :
    extAdjoint (-T) = -extAdjoint T := by
  rw [← zero_sub, extAdjoint_sub, extAdjoint_zero, zero_sub]

lemma extAdjoint_smul (c : ℂ) (T : Module.End ℂ (ExtSpace ι)) :
    extAdjoint (c • T) = star c • extAdjoint T :=
  extAdjoint_unique fun u v => by
    simp only [LinearMap.smul_apply, extInner_smul_left, extInner_smul_right, extInner_adjoint]

lemma extAdjoint_mul (T₁ T₂ : Module.End ℂ (ExtSpace ι)) :
    extAdjoint (T₁ * T₂) = extAdjoint T₂ * extAdjoint T₁ :=
  extAdjoint_unique fun u v => by
    simp only [Module.End.mul_apply, extInner_adjoint]

lemma extAdjoint_sum {α : Type*} (s : Finset α) (f : α → Module.End ℂ (ExtSpace ι)) :
    extAdjoint (∑ a ∈ s, f a) = ∑ a ∈ s, extAdjoint (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using extAdjoint_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, extAdjoint_add, ih]

/-- Orthogonal complement of a subspace `U ≤ ExtSpace ι`. -/
noncomputable def extOrth (U : Submodule ℂ (ExtSpace ι)) : Submodule ℂ (ExtSpace ι) where
  carrier := { v | ∀ u ∈ U, extInner u v = 0 }
  add_mem' {v₁ v₂} hv₁ hv₂ u hu := by rw [extInner_add_right, hv₁ u hu, hv₂ u hu, add_zero]
  zero_mem' u _ := extInner_zero_right u
  smul_mem' c {v} hv u hu := by rw [extInner_smul_right, hv u hu, mul_zero]

omit [DecidableEq ι] in
lemma extOrth_inf_eq_bot (U : Submodule ℂ (ExtSpace ι)) :
    U ⊓ extOrth U = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  exact (extInner_self_eq_zero_iff u).mp (hu.2 u hu.1)

omit [DecidableEq ι] in
lemma extOrth_sup_eq_top (U : Submodule ℂ (ExtSpace ι)) :
    U ⊔ extOrth U = ⊤ := by
  let b := Module.finBasis ℂ U
  let φ : ExtSpace ι →ₗ[ℂ] (Fin (Module.finrank ℂ U) → ℂ) :=
    { toFun := fun v j => extInner (b j).1 v
      map_add' := fun v₁ v₂ => funext fun j => extInner_add_right _ v₁ v₂
      map_smul' := fun c v => funext fun j => extInner_smul_right c _ v }
  have hker : LinearMap.ker φ = extOrth U := by
    ext v
    simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, φ, LinearMap.coe_mk, AddHom.coe_mk,
      extOrth, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro hv u hu
      have hrepr : (∑ j, (b.repr ⟨u, hu⟩ j) • b j : U) = ⟨u, hu⟩ := b.sum_repr ⟨u, hu⟩
      have hu_eq : u = ∑ j, (b.repr ⟨u, hu⟩ j) • (b j).1 := by
        have := congrArg Subtype.val hrepr.symm
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using this
      rw [hu_eq]
      have hsum : ∀ (s : Finset (Fin (Module.finrank ℂ U)))
          (c : Fin (Module.finrank ℂ U) → ℂ),
          extInner (∑ j ∈ s, c j • (b j).1) v = ∑ j ∈ s, star (c j) * extInner (b j).1 v := by
        intro s c
        induction s using Finset.induction_on with
        | empty => simp [extInner_zero_left]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, extInner_add_left, extInner_smul_left, ih]
      rw [hsum]
      exact Finset.sum_eq_zero fun j _ => by rw [hv j, mul_zero]
    · intro hv j
      exact hv (b j).1 (b j).2
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker] at hrn
  have hrange : Module.finrank ℂ (LinearMap.range φ) ≤ Module.finrank ℂ U := by
    calc Module.finrank ℂ (LinearMap.range φ)
        ≤ Module.finrank ℂ (Fin (Module.finrank ℂ U) → ℂ) := Submodule.finrank_le _
      _ = Module.finrank ℂ U := by simp
  have hsum_eq := Submodule.finrank_sup_add_finrank_inf_eq U (extOrth U)
  rw [extOrth_inf_eq_bot, finrank_bot, add_zero] at hsum_eq
  have hge : Module.finrank ℂ (ExtSpace ι) ≤ Module.finrank ℂ ↥(U ⊔ extOrth U) := by omega
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hge)

omit [DecidableEq ι] in
lemma finrank_add_finrank_extOrth (U : Submodule ℂ (ExtSpace ι)) :
    Module.finrank ℂ U + Module.finrank ℂ (extOrth U) = Module.finrank ℂ (ExtSpace ι) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U (extOrth U)
  rw [extOrth_sup_eq_top, extOrth_inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
  exact h.symm

end ExtInner

section CAR

variable {ι : Type*} [LinearOrder ι]

/-- Sign `(-1)^{#{x ∈ S | x < a}}` for inserting or removing `a` in `S`. -/
def extSign (a : ι) (S : Finset ι) : ℂ :=
  (-1 : ℂ) ^ (S.filter (· < a)).card

lemma extSign_sq (a : ι) (S : Finset ι) : extSign a S * extSign a S = 1 := by
  unfold extSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

lemma extSign_erase_self (a : ι) (S : Finset ι) :
    extSign a (S.erase a) = extSign a S := by
  unfold extSign
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hx⟩, hlt⟩; exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩; exact ⟨⟨ne_of_lt hlt, hx⟩, hlt⟩

lemma extSign_insert_self (a : ι) (S : Finset ι) :
    extSign a (insert a S) = extSign a S := by
  unfold extSign
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hlt⟩
    · exact (lt_irrefl _ hlt).elim
    · exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩; exact ⟨Or.inr hx, hlt⟩

lemma extSign_insert_of_lt {a b : ι} (hab : a < b) {S : Finset ι} (ha : a ∉ S) :
    extSign b (insert a S) = -extSign b S := by
  unfold extSign
  have hfilt : (insert a S).filter (· < b) = insert a (S.filter (· < b)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hlt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, hlt⟩
    · rintro (rfl | ⟨hx, hlt⟩)
      · exact ⟨Or.inl rfl, hab⟩
      · exact ⟨Or.inr hx, hlt⟩
  have hnot : a ∉ S.filter (· < b) := by simp [ha]
  rw [hfilt, Finset.card_insert_of_notMem hnot, pow_succ]
  ring

lemma extSign_insert_of_gt {a b : ι} (hab : b < a) (S : Finset ι) :
    extSign b (insert a S) = extSign b S := by
  unfold extSign
  congr 2
  ext x; simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hlt⟩
    · exact (lt_asymm hab hlt).elim
    · exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩; exact ⟨Or.inr hx, hlt⟩

lemma extSign_erase_of_lt {a b : ι} (hab : a < b) {S : Finset ι} (ha : a ∈ S) :
    extSign b (S.erase a) = -extSign b S := by
  have h := extSign_insert_of_lt hab (S := S.erase a) (by simp)
  rw [Finset.insert_erase ha] at h
  rw [h, neg_neg]

lemma extSign_erase_of_gt {a b : ι} (hab : b < a) (S : Finset ι) :
    extSign b (S.erase a) = extSign b S := by
  unfold extSign
  congr 2
  ext x; simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hx⟩, hlt⟩; exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩; exact ⟨⟨ne_of_lt (lt_trans hlt hab), hx⟩, hlt⟩

lemma star_extSign (a : ι) (S : Finset ι) : star (extSign a S) = extSign a S := by
  simp [extSign]

/-- Exterior multiplication (creation) operator `e_a` on `ExtSpace ι`. -/
def extE (a : ι) : Module.End ℂ (ExtSpace ι) where
  toFun v S := if a ∈ S then extSign a S * v (S.erase a) else 0
  map_add' v w := by
    ext S; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c v := by
    ext S; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Interior multiplication (annihilation) operator `i_a` on `ExtSpace ι`. -/
def extI (a : ι) : Module.End ℂ (ExtSpace ι) where
  toFun v S := if a ∉ S then extSign a S * v (insert a S) else 0
  map_add' v w := by
    ext S; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c v := by
    ext S; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

lemma extAdjoint_extE [Fintype ι] (a : ι) : extAdjoint (extE a) = extI a := by
  refine extAdjoint_unique fun u v => ?_
  simp only [extInner, extE, extI, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∑ S : Finset ι,
      star (if a ∈ S then extSign a S * u (S.erase a) else 0) * v S =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => a ∈ S),
        extSign a S * star (u (S.erase a)) * v S := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs
    · simp only [star_mul', star_extSign]
    · simp only [star_zero, zero_mul]
  have h2 : ∑ S : Finset ι,
      star (u S) * (if a ∉ S then extSign a S * v (insert a S) else 0) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => a ∉ S),
        star (u S) * (extSign a S * v (insert a S)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp
  rw [h1, h2]
  refine Finset.sum_bij (fun S _ => S.erase a) ?_ ?_ ?_ ?_
  · intro S _; simp
  · intro S₁ hS₁ S₂ hS₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
    have := congrArg (insert a) h
    rwa [Finset.insert_erase hS₁, Finset.insert_erase hS₂] at this
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact ⟨insert a T, by simp, Finset.erase_insert hT⟩
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [Finset.insert_erase hS, extSign_erase_self]
    ring

lemma extAdjoint_extI [Fintype ι] (a : ι) : extAdjoint (extI a) = extE a := by
  rw [← extAdjoint_extE, extAdjoint_adjoint]

lemma extE_mul_extE_self (a : ι) : extE a * extE a = 0 := by
  refine LinearMap.ext fun v => funext fun S => ?_
  simp only [Module.End.mul_apply, LinearMap.zero_apply, Pi.zero_apply, extE,
    LinearMap.coe_mk, AddHom.coe_mk]
  by_cases ha : a ∈ S <;> simp [ha]

lemma extI_mul_extI_self (a : ι) : extI a * extI a = 0 := by
  refine LinearMap.ext fun v => funext fun S => ?_
  simp only [Module.End.mul_apply, LinearMap.zero_apply, Pi.zero_apply, extI,
    LinearMap.coe_mk, AddHom.coe_mk]
  by_cases ha : a ∈ S <;> simp [ha]

lemma extE_anticomm (a b : ι) : extE a * extE b + extE b * extE a = 0 := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · refine LinearMap.ext fun v => funext fun S => ?_
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply, Pi.add_apply,
      Pi.zero_apply, extE, LinearMap.coe_mk, AddHom.coe_mk]
    have hne : a ≠ b := ne_of_lt hab
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · have hba' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hne.symm, hb⟩
      have hab' : a ∈ S.erase b := Finset.mem_erase.mpr ⟨hne, ha⟩
      simp only [ha, hb, hba', hab', ite_true]
      rw [extSign_erase_of_lt hab ha, extSign_erase_of_gt hab S, Finset.erase_right_comm]
      ring
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  · rw [extE_mul_extE_self, add_zero]
  · rw [add_comm]
    refine LinearMap.ext fun v => funext fun S => ?_
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply, Pi.add_apply,
      Pi.zero_apply, extE, LinearMap.coe_mk, AddHom.coe_mk]
    have hne : b ≠ a := ne_of_lt hba
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · have hab' : a ∈ S.erase b := Finset.mem_erase.mpr ⟨hne.symm, ha⟩
      have hba' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hne, hb⟩
      simp only [ha, hb, hab', hba', ite_true]
      rw [extSign_erase_of_lt hba hb, extSign_erase_of_gt hba S, Finset.erase_right_comm]
      ring
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]

lemma extI_anticomm [Fintype ι] (a b : ι) : extI a * extI b + extI b * extI a = 0 := by
  have h := congrArg extAdjoint (extE_anticomm b a)
  rw [extAdjoint_add, extAdjoint_mul, extAdjoint_mul, extAdjoint_extE, extAdjoint_extE,
    extAdjoint_zero] at h
  exact h

lemma extE_extI_anticomm (a b : ι) :
    extE a * extI b + extI b * extE a = if a = b then 1 else 0 := by
  refine LinearMap.ext fun v => funext fun S => ?_
  simp only [LinearMap.add_apply, Module.End.mul_apply, Pi.add_apply, extE, extI,
    LinearMap.coe_mk, AddHom.coe_mk]
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hne : a ≠ b := ne_of_lt hab
    simp only [hne, ite_false, LinearMap.zero_apply, Pi.zero_apply]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp [ha, hb, hne.symm]
    · have hb' : b ∉ S.erase a := fun h => hb (Finset.mem_of_mem_erase h)
      have ha' : a ∈ insert b S := Finset.mem_insert_of_mem ha
      simp only [ha, hb, hb', ha', not_false_eq_true, ite_true]
      rw [extSign_erase_of_lt hab ha, extSign_insert_of_gt hab S]
      have hcomm : insert b (S.erase a) = (insert b S).erase a := by
        ext x; simp only [Finset.mem_insert, Finset.mem_erase]
        by_cases hx : x = b <;> by_cases hxa : x = a <;> simp_all
      rw [hcomm]
      ring
    · simp [ha, hb]
    · simp [ha, hb, hne]
  · simp only [ite_true, Module.End.one_apply]
    by_cases ha : a ∈ S
    · have ha' : a ∉ S.erase a := Finset.notMem_erase a S
      simp only [ha, ha', not_true_eq_false, not_false_eq_true, ite_true, ite_false,
        Finset.insert_erase ha, extSign_erase_self, add_zero]
      rw [← mul_assoc, extSign_sq, one_mul]
    · have ha' : a ∈ insert a S := Finset.mem_insert_self a S
      simp only [ha, ha', not_false_eq_true, ite_true, ite_false,
        Finset.erase_insert ha, extSign_insert_self, zero_add]
      rw [← mul_assoc, extSign_sq, one_mul]
  · have hne : a ≠ b := ne_of_gt hba
    simp only [hne, ite_false, LinearMap.zero_apply, Pi.zero_apply]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp [ha, hb, hne.symm]
    · have hb' : b ∉ S.erase a := fun h => hb (Finset.mem_of_mem_erase h)
      have ha' : a ∈ insert b S := Finset.mem_insert_of_mem ha
      simp only [ha, hb, hb', ha', not_false_eq_true, ite_true]
      rw [extSign_erase_of_gt hba S, extSign_insert_of_lt hba hb]
      have hcomm : insert b (S.erase a) = (insert b S).erase a := by
        ext x; simp only [Finset.mem_insert, Finset.mem_erase]
        by_cases hx : x = b <;> by_cases hxa : x = a <;> simp_all
      rw [hcomm]
      ring
    · simp [ha, hb]
    · simp [ha, hb, hne]

lemma extE_mul_extI_apply (a : ι) (v : ExtSpace ι) (S : Finset ι) :
    (extE a * extI a) v S = if a ∈ S then v S else 0 := by
  simp only [Module.End.mul_apply, extE, extI, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases ha : a ∈ S
  · have ha' : a ∉ S.erase a := Finset.notMem_erase a S
    simp only [ha, ha', not_false_eq_true, ite_true, Finset.insert_erase ha, extSign_erase_self]
    rw [← mul_assoc, extSign_sq, one_mul]
  · simp [ha]

lemma extI_mul_extE_apply (a : ι) (v : ExtSpace ι) (S : Finset ι) :
    (extI a * extE a) v S = if a ∉ S then v S else 0 := by
  simp only [Module.End.mul_apply, extE, extI, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases ha : a ∈ S
  · simp [ha]
  · have ha' : a ∈ insert a S := Finset.mem_insert_self a S
    simp only [ha, ha', not_false_eq_true, ite_true, Finset.erase_insert ha, extSign_insert_self]
    rw [← mul_assoc, extSign_sq, one_mul]

end CAR

section Hodge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Betti number `dim (ker d ∩ U r) - dim (d (U (r-1)))` of a graded cochain complex
inside a finite-dimensional ambient space. -/
noncomputable def cochainZ {V : Type*} [AddCommGroup V] [Module ℂ V]
    (U : ℕ → Submodule ℂ V) (d : Module.End ℂ V) (r : ℕ) : Submodule ℂ V :=
  U r ⊓ LinearMap.ker d

noncomputable def cochainB {V : Type*} [AddCommGroup V] [Module ℂ V]
    (U : ℕ → Submodule ℂ V) (d : Module.End ℂ V) : ℕ → Submodule ℂ V
  | 0 => ⊥
  | r + 1 => (U r).map d

noncomputable def cochainBetti {V : Type*} [AddCommGroup V] [Module ℂ V]
    (U : ℕ → Submodule ℂ V) (d : Module.End ℂ V) (r : ℕ) : ℕ :=
  Module.finrank ℂ (cochainZ U d r) - Module.finrank ℂ (cochainB U d r)

lemma cochainB_le_cochainZ {V : Type*} [AddCommGroup V] [Module ℂ V]
    (U : ℕ → Submodule ℂ V) (d : Module.End ℂ V)
    (hmap : ∀ r, ∀ x ∈ U r, d x ∈ U (r + 1))
    (hd2 : ∀ r, ∀ x ∈ U r, d (d x) = 0) (r : ℕ) :
    cochainB U d r ≤ cochainZ U d r := by
  cases r with
  | zero => exact bot_le
  | succ r =>
    rintro y ⟨x, hx, rfl⟩
    exact ⟨hmap r x hx, hd2 r x hx⟩

/-- **Finite-dimensional Hodge theorem**: for a graded subspace `U : ℕ → Submodule ℂ (ExtSpace ι)`
with `d` of degree `+1`, `d† = extAdjoint d` of degree `-1`, `d² = 0` on `U`, and
`Δ = d * d† + d† * d`, the harmonic space `U r ⊓ ker Δ` equals `U r ⊓ ker d ⊓ ker d†`
and has `finrank (U r ⊓ ker Δ) = cochainBetti U d r`. -/
lemma hodge_ker_laplacian
    (U : ℕ → Submodule ℂ (ExtSpace ι)) (d : Module.End ℂ (ExtSpace ι))
    (hmap_d : ∀ r, ∀ x ∈ U r, d x ∈ U (r + 1))
    (hmap_adj : ∀ r, ∀ x ∈ U (r + 1), extAdjoint d x ∈ U r)
    (hmap_adj0 : ∀ x ∈ U 0, extAdjoint d x = 0)
    (hd2 : ∀ r, ∀ x ∈ U r, d (d x) = 0) :
    let Δ := d * extAdjoint d + extAdjoint d * d
    (∀ r, U r ⊓ LinearMap.ker Δ = U r ⊓ LinearMap.ker d ⊓ LinearMap.ker (extAdjoint d)) ∧
    (∀ r, Module.finrank ℂ ↥(U r ⊓ LinearMap.ker Δ) = cochainBetti U d r) := by
  intro Δ
  have hker_eq : ∀ x : ExtSpace ι, Δ x = 0 ↔ d x = 0 ∧ extAdjoint d x = 0 := by
    intro x
    constructor
    · intro hΔ
      have h0 : extInner x (Δ x) = 0 := by rw [hΔ, extInner_zero_right]
      have hsplit : extInner x (Δ x) =
          extInner (extAdjoint d x) (extAdjoint d x) + extInner (d x) (d x) := by
        simp only [Δ, LinearMap.add_apply, Module.End.mul_apply, extInner_add_right]
        have h1 : extInner (extAdjoint d x) (extAdjoint d x) = extInner x (d (extAdjoint d x)) := by
          rw [extInner_adjoint, extAdjoint_adjoint]
        have h2 : extInner (d x) (d x) = extInner x (extAdjoint d (d x)) := extInner_adjoint d x (d x)
        rw [h1, h2]
      rw [hsplit] at h0
      have hre : (extInner (extAdjoint d x) (extAdjoint d x)).re +
          (extInner (d x) (d x)).re = 0 := by
        have := congrArg Complex.re h0
        simpa using this
      have hnonneg : ∀ u : ExtSpace ι, 0 ≤ (extInner u u).re := by
        intro u
        have hre_eq : (extInner u u).re =
            ∑ s : Finset ι, ((u s).re * (u s).re + (u s).im * (u s).im) := by
          change Complex.reAddGroupHom (∑ s : Finset ι, star (u s) * u s) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          change (star (u s) * u s).re = _
          simp [Complex.star_def, Complex.mul_re]
        rw [hre_eq]
        exact Finset.sum_nonneg fun s _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      have hre1 : (extInner (extAdjoint d x) (extAdjoint d x)).re = 0 := by
        linarith [hnonneg (extAdjoint d x), hnonneg (d x)]
      have hre2 : (extInner (d x) (d x)).re = 0 := by
        linarith [hnonneg (extAdjoint d x), hnonneg (d x)]
      have him_zero : ∀ u : ExtSpace ι, (extInner u u).im = 0 := by
        intro u
        have h := congrArg Complex.im (extInner_conj_symm u u)
        simp only [Complex.star_def, Complex.conj_im] at h
        linarith
      have h1 : extInner (extAdjoint d x) (extAdjoint d x) = 0 :=
        Complex.ext hre1 (him_zero _)
      have h2 : extInner (d x) (d x) = 0 :=
        Complex.ext hre2 (him_zero _)
      exact ⟨(extInner_self_eq_zero_iff _).mp h2, (extInner_self_eq_zero_iff _).mp h1⟩
    · rintro ⟨hd, hadj⟩
      simp only [Δ, LinearMap.add_apply, Module.End.mul_apply, hd, hadj, map_zero, add_zero]
  have hker_sub : ∀ r, U r ⊓ LinearMap.ker Δ = U r ⊓ LinearMap.ker d ⊓ LinearMap.ker (extAdjoint d) := by
    intro r
    ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker, hker_eq, and_assoc]
  refine ⟨hker_sub, fun r => ?_⟩
  have hB_le_Z : cochainB U d r ≤ cochainZ U d r := cochainB_le_cochainZ U d hmap_d hd2 r
  have hH_le_Z : U r ⊓ LinearMap.ker Δ ≤ cochainZ U d r := by
    rw [hker_sub r]
    exact inf_le_left
  have hdisj : (U r ⊓ LinearMap.ker Δ) ⊓ cochainB U d r = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxH, hxB⟩
    rw [hker_sub r] at hxH
    have hadj : extAdjoint d x = 0 := hxH.2
    cases r with
    | zero => exact hxB
    | succ r =>
      rcases hxB with ⟨y, _, rfl⟩
      have h0 : extInner (d y) (d y) = 0 := by
        rw [extInner_adjoint, hadj, extInner_zero_right]
      exact (extInner_self_eq_zero_iff _).mp h0
  have hΔ_on_B : ∀ x ∈ cochainB U d r, Δ x ∈ cochainB U d r := by
    intro x hx
    cases r with
    | zero =>
      have hx0 : x = 0 := (Submodule.mem_bot ℂ).mp hx
      rw [hx0, map_zero]
      exact Submodule.zero_mem _
    | succ r =>
      have hxZ := hB_le_Z hx
      have hdx : d x = 0 := hxZ.2
      have hΔx : Δ x = d (extAdjoint d x) := by
        simp only [Δ, LinearMap.add_apply, Module.End.mul_apply, hdx, map_zero, add_zero]
      rw [hΔx]
      exact ⟨extAdjoint d x, hmap_adj r x hxZ.1, rfl⟩
  let Δ_B : Module.End ℂ (cochainB U d r) :=
    { toFun := fun x => ⟨Δ x.1, hΔ_on_B x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add Δ x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul Δ c x.1) }
  have hΔ_B_inj : Function.Injective Δ_B := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hΔx : Δ x.1 = 0 := congrArg Subtype.val hx
    have hxU : x.1 ∈ U r := (hB_le_Z x.2).1
    have hmem : x.1 ∈ (U r ⊓ LinearMap.ker Δ) ⊓ cochainB U d r :=
      ⟨⟨hxU, hΔx⟩, x.2⟩
    rw [hdisj, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hΔ_B_surj : Function.Surjective Δ_B :=
    LinearMap.surjective_of_injective hΔ_B_inj
  have hsup : (U r ⊓ LinearMap.ker Δ) ⊔ cochainB U d r = cochainZ U d r := by
    refine le_antisymm (sup_le hH_le_Z hB_le_Z) ?_
    intro x hxZ
    have hΔx_in_B : Δ x ∈ cochainB U d r := by
      have hdx : d x = 0 := hxZ.2
      have hΔx : Δ x = d (extAdjoint d x) := by
        simp only [Δ, LinearMap.add_apply, Module.End.mul_apply, hdx, map_zero, add_zero]
      rw [hΔx]
      cases r with
      | zero =>
        rw [hmap_adj0 x hxZ.1, map_zero]
        exact Submodule.zero_mem _
      | succ r =>
        exact ⟨extAdjoint d x, hmap_adj r x hxZ.1, rfl⟩
    obtain ⟨b, hb⟩ := hΔ_B_surj ⟨Δ x, hΔx_in_B⟩
    have hΔb : Δ b.1 = Δ x := congrArg Subtype.val hb
    have hx_sub : x - b.1 ∈ U r ⊓ LinearMap.ker Δ := by
      refine ⟨Submodule.sub_mem _ hxZ.1 (hB_le_Z b.2).1, ?_⟩
      change Δ (x - b.1) = 0
      rw [map_sub, hΔb, sub_self]
    have hx_eq : x = (x - b.1) + b.1 := by abel
    rw [hx_eq]
    exact Submodule.add_mem_sup hx_sub b.2
  have hfin := Submodule.finrank_sup_add_finrank_inf_eq (U r ⊓ LinearMap.ker Δ) (cochainB U d r)
  rw [hsup, hdisj, finrank_bot, add_zero] at hfin
  unfold cochainBetti
  omega

end Hodge

section FilteredCollapse

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Single step of filtered cochain collapse: if `B r = A r ⊕ G r`, `d` preserves `A` and `B`,
`π (d x) = d₀ (π x)` on `B`, and odd cohomology vanishes for both `(A, d)` and `(G, d₀)`,
then odd cohomology vanishes for `(B, d)` and even Betti numbers add. -/
lemma filtered_collapse_step
    (A B G : ℕ → Submodule ℂ V) (d d₀ : Module.End ℂ V)
    (hAB : ∀ r, A r ≤ B r) (hGB : ∀ r, G r ≤ B r)
    (hsup : ∀ r, A r ⊔ G r = B r) (hinf : ∀ r, A r ⊓ G r = ⊥)
    (hA_d : ∀ r, ∀ x ∈ A r, d x ∈ A (r + 1))
    (hG_d0 : ∀ r, ∀ g ∈ G r, d₀ g ∈ G (r + 1))
    (hdiff : ∀ r, ∀ g ∈ G r, d g - d₀ g ∈ A (r + 1))
    (hd2 : ∀ r, ∀ x ∈ B r, d (d x) = 0)
    (hA_odd : ∀ p, cochainZ A d (2 * p + 1) = cochainB A d (2 * p + 1))
    (hG_odd : ∀ p, cochainZ G d₀ (2 * p + 1) = cochainB G d₀ (2 * p + 1)) :
    (∀ p, cochainZ B d (2 * p + 1) = cochainB B d (2 * p + 1)) ∧
    (∀ p, cochainBetti B d (2 * p) = cochainBetti A d (2 * p) + cochainBetti G d₀ (2 * p)) := by
  have hB_d : ∀ r, ∀ x ∈ B r, d x ∈ B (r + 1) := by
    intro r x hx
    rw [← hsup r] at hx
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, g, hg, rfl⟩
    rw [map_add]
    have h1 : d a ∈ B (r + 1) := hAB (r + 1) (hA_d r a ha)
    have h2 : d g = (d g - d₀ g) + d₀ g := by abel
    have h3 : d g ∈ B (r + 1) := by
      rw [h2]
      exact Submodule.add_mem _ (hAB (r + 1) (hdiff r g hg)) (hGB (r + 1) (hG_d0 r g hg))
    exact Submodule.add_mem _ h1 h3
  -- Unique decomposition `x = a + g` with `a ∈ A r`, `g ∈ G r` for `x ∈ B r`
  have hdecomp : ∀ r, ∀ x ∈ B r, ∃! p : A r × G r, (p.1 : V) + (p.2 : V) = x := by
    intro r x hx
    rw [← hsup r] at hx
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, g, hg, rfl⟩
    refine ⟨(⟨a, ha⟩, ⟨g, hg⟩), rfl, ?_⟩
    rintro ⟨⟨a', ha'⟩, ⟨g', hg'⟩⟩ heq
    have hsub : a' - a = g - g' := by
      have : a' + g' = a + g := heq
      calc a' - a = (a' + g') - g' - a := by abel
        _ = (a + g) - g' - a := by rw [this]
        _ = g - g' := by abel
    have hmem : a' - a ∈ A r ⊓ G r :=
      ⟨Submodule.sub_mem _ ha' ha, hsub ▸ Submodule.sub_mem _ hg hg'⟩
    rw [hinf r, Submodule.mem_bot] at hmem
    have ha_eq : a' = a := sub_eq_zero.mp hmem
    have hg_eq : g' = g := by
      have : g - g' = 0 := hsub ▸ hmem
      exact (sub_eq_zero.mp this).symm
    exact Prod.ext (Subtype.ext ha_eq) (Subtype.ext hg_eq)
  -- Linear projection `π r : B r →ₗ[ℂ] G r` along `A r`
  let π : ∀ r, B r →ₗ[ℂ] G r := fun r =>
    { toFun := fun x => (Classical.choose (hdecomp r x.1 x.2)).2
      map_add' := fun x y => by
        set px := Classical.choose (hdecomp r x.1 x.2)
        set py := Classical.choose (hdecomp r y.1 y.2)
        have hpx : (px.1 : V) + (px.2 : V) = x.1 := (Classical.choose_spec (hdecomp r x.1 x.2)).1
        have hpy : (py.1 : V) + (py.2 : V) = y.1 := (Classical.choose_spec (hdecomp r y.1 y.2)).1
        have hsum : ((px.1 + py.1 : A r) : V) + ((px.2 + py.2 : G r) : V) = (x + y).1 := by
          change (px.1 : V) + (py.1 : V) + ((px.2 : V) + (py.2 : V)) = x.1 + y.1
          rw [← hpx, ← hpy]; abel
        have huniq := (Classical.choose_spec (hdecomp r (x + y).1 (x + y).2)).2
          (px.1 + py.1, px.2 + py.2) hsum
        exact congrArg Prod.snd huniq.symm
      map_smul' := fun c x => by
        set px := Classical.choose (hdecomp r x.1 x.2)
        have hpx : (px.1 : V) + (px.2 : V) = x.1 := (Classical.choose_spec (hdecomp r x.1 x.2)).1
        have hsm : ((c • px.1 : A r) : V) + ((c • px.2 : G r) : V) = (c • x).1 := by
          change c • (px.1 : V) + c • (px.2 : V) = c • x.1
          rw [← smul_add, hpx]
        have huniq := (Classical.choose_spec (hdecomp r (c • x).1 (c • x).2)).2
          (c • px.1, c • px.2) hsm
        exact congrArg Prod.snd huniq.symm }
  have hπ_sub_mem : ∀ r (x : B r), x.1 - (π r x).1 ∈ A r := by
    intro r x
    set px := Classical.choose (hdecomp r x.1 x.2)
    have hpx : (px.1 : V) + (px.2 : V) = x.1 := (Classical.choose_spec (hdecomp r x.1 x.2)).1
    have hsub : x.1 - (π r x).1 = (px.1 : V) := by
      change x.1 - (px.2 : V) = (px.1 : V)
      rw [← hpx]; abel
    rw [hsub]
    exact px.1.2
  have hπ_eq_zero_iff : ∀ r (x : B r), π r x = 0 ↔ x.1 ∈ A r := by
    intro r x
    constructor
    · intro h0
      have h := hπ_sub_mem r x
      rw [h0] at h
      simpa using h
    · intro hxA
      have huniq := (Classical.choose_spec (hdecomp r x.1 x.2)).2 (⟨x.1, hxA⟩, 0) (by simp)
      exact congrArg Prod.snd huniq.symm
  have hπ_on_G : ∀ r (g : G r), π r ⟨g.1, hGB r g.2⟩ = g := by
    intro r g
    have huniq := (Classical.choose_spec (hdecomp r g.1 (hGB r g.2))).2 (0, g) (by simp)
    exact congrArg Prod.snd huniq.symm
  have hπ_d : ∀ r (x : B r),
      (π (r + 1) ⟨d x.1, hB_d r x.1 x.2⟩).1 = d₀ (π r x).1 := by
    intro r x
    set a : V := x.1 - (π r x).1
    have ha : a ∈ A r := hπ_sub_mem r x
    set g : G r := π r x
    have hx : x.1 = a + g.1 := by dsimp [a, g]; abel
    have hdx : d x.1 = (d a + (d g.1 - d₀ g.1)) + d₀ g.1 := by
      rw [hx, map_add]; abel
    have h1 : d a + (d g.1 - d₀ g.1) ∈ A (r + 1) :=
      Submodule.add_mem _ (hA_d r a ha) (hdiff r g.1 g.2)
    have h2 : d₀ g.1 ∈ G (r + 1) := hG_d0 r g.1 g.2
    have huniq := (Classical.choose_spec (hdecomp (r + 1) (d x.1) (hB_d r x.1 x.2))).2
      (⟨d a + (d g.1 - d₀ g.1), h1⟩, ⟨d₀ g.1, h2⟩) hdx.symm
    exact congrArg (fun p => (p.2 : V)) huniq.symm
  -- Part 1: Odd cohomology of `(B, d)` vanishes
  have hB_odd : ∀ p, cochainZ B d (2 * p + 1) = cochainB B d (2 * p + 1) := by
    intro p
    refine le_antisymm ?_ (cochainB_le_cochainZ B d hB_d hd2 (2 * p + 1))
    intro x hxZ
    have hd0_g : d₀ (π (2 * p + 1) ⟨x, hxZ.1⟩).1 = 0 := by
      rw [← hπ_d (2 * p + 1) ⟨x, hxZ.1⟩]
      have hdx : d x = 0 := hxZ.2
      have : (⟨d x, hB_d (2 * p + 1) x hxZ.1⟩ : B (2 * p + 2)) = 0 := Subtype.ext hdx
      rw [this, map_zero]; rfl
    have hg_mem : (π (2 * p + 1) ⟨x, hxZ.1⟩).1 ∈ cochainZ G d₀ (2 * p + 1) :=
      ⟨(π (2 * p + 1) ⟨x, hxZ.1⟩).2, hd0_g⟩
    rw [hG_odd p] at hg_mem
    rcases hg_mem with ⟨y, hyG, hy_eq⟩
    have hdiff_in_A : x - d y ∈ A (2 * p + 1) := by
      have hsub_mem : x - d y ∈ B (2 * p + 1) :=
        Submodule.sub_mem _ hxZ.1 (hB_d (2 * p) y (hGB (2 * p) hyG))
      rw [← hπ_eq_zero_iff (2 * p + 1) ⟨x - d y, hsub_mem⟩]
      apply Subtype.ext
      have hlin : (π (2 * p + 1) ⟨x - d y, hsub_mem⟩).1 =
          (π (2 * p + 1) ⟨x, hxZ.1⟩).1 -
            (π (2 * p + 1) ⟨d y, hB_d (2 * p) y (hGB (2 * p) hyG)⟩).1 := by
        have heq : (⟨x - d y, hsub_mem⟩ : B (2 * p + 1)) =
            ⟨x, hxZ.1⟩ - ⟨d y, hB_d (2 * p) y (hGB (2 * p) hyG)⟩ := rfl
        rw [heq, map_sub]; rfl
      rw [hlin, hπ_d (2 * p) ⟨y, hGB (2 * p) hyG⟩, hπ_on_G (2 * p) ⟨y, hyG⟩, hy_eq, sub_self]
      rfl
    have hdiff_ker : d (x - d y) = 0 := by
      rw [map_sub, hxZ.2, hd2 (2 * p) y (hGB (2 * p) hyG), sub_self]
    have hdiff_B : x - d y ∈ cochainB A d (2 * p + 1) := by
      rw [← hA_odd p]
      exact ⟨hdiff_in_A, hdiff_ker⟩
    rcases hdiff_B with ⟨a, haA, ha_eq⟩
    refine ⟨a + y, Submodule.add_mem _ (hAB (2 * p) haA) (hGB (2 * p) hyG), ?_⟩
    rw [map_add, ha_eq]; abel
  -- Part 2: Even Betti additivity
  refine ⟨hB_odd, fun p => ?_⟩
  -- Map `πZ : cochainZ B d (2p) → cochainZ G d₀ (2p)`
  let πZ : cochainZ B d (2 * p) →ₗ[ℂ] cochainZ G d₀ (2 * p) :=
    { toFun := fun x => ⟨(π (2 * p) ⟨x.1, x.2.1⟩).1,
        ⟨(π (2 * p) ⟨x.1, x.2.1⟩).2, by
          change d₀ (π (2 * p) ⟨x.1, x.2.1⟩).1 = 0
          rw [← hπ_d (2 * p) ⟨x.1, x.2.1⟩]
          have : (⟨d x.1, hB_d (2 * p) x.1 x.2.1⟩ : B (2 * p + 1)) = 0 := Subtype.ext x.2.2
          rw [this, map_zero]; rfl⟩⟩
      map_add' := fun x y => Subtype.ext (by
        change (π (2 * p) ⟨(x + y).1, (x + y).2.1⟩).1 =
          (π (2 * p) ⟨x.1, x.2.1⟩).1 + (π (2 * p) ⟨y.1, y.2.1⟩).1
        have heq : (⟨(x + y).1, (x + y).2.1⟩ : B (2 * p)) = ⟨x.1, x.2.1⟩ + ⟨y.1, y.2.1⟩ := rfl
        rw [heq, map_add]; rfl)
      map_smul' := fun c x => Subtype.ext (by
        change (π (2 * p) ⟨(c • x).1, (c • x).2.1⟩).1 =
          c • (π (2 * p) ⟨x.1, x.2.1⟩).1
        have heq : (⟨(c • x).1, (c • x).2.1⟩ : B (2 * p)) = c • ⟨x.1, x.2.1⟩ := rfl
        rw [heq, map_smul]; rfl) }
  have hπZ_surj : Function.Surjective πZ := by
    intro g
    have hdg_A : d g.1 ∈ A (2 * p + 1) := by
      have h1 := hdiff (2 * p) g.1 g.2.1
      have hg0 : d₀ g.1 = 0 := g.2.2
      rw [hg0, sub_zero] at h1
      exact h1
    have hdg_Z : d g.1 ∈ cochainZ A d (2 * p + 1) :=
      ⟨hdg_A, hd2 (2 * p) g.1 (hGB (2 * p) g.2.1)⟩
    rw [hA_odd p] at hdg_Z
    rcases hdg_Z with ⟨a, haA, ha_eq⟩
    have hxB : g.1 - a ∈ B (2 * p) :=
      Submodule.sub_mem _ (hGB (2 * p) g.2.1) (hAB (2 * p) haA)
    have hxZ : g.1 - a ∈ cochainZ B d (2 * p) :=
      ⟨hxB, by change d (g.1 - a) = 0; rw [map_sub, ha_eq, sub_self]⟩
    refine ⟨⟨g.1 - a, hxZ⟩, Subtype.ext ?_⟩
    change (π (2 * p) ⟨g.1 - a, hxB⟩).1 = g.1
    have heq : (⟨g.1 - a, hxB⟩ : B (2 * p)) = ⟨g.1, hGB (2 * p) g.2.1⟩ - ⟨a, hAB (2 * p) haA⟩ := rfl
    have hπa : π (2 * p) ⟨a, hAB (2 * p) haA⟩ = 0 := (hπ_eq_zero_iff (2 * p) _).mpr haA
    rw [heq, map_sub, hπ_on_G (2 * p) ⟨g.1, g.2.1⟩, hπa, sub_zero]
  have hπZ_ker_finrank : Module.finrank ℂ (LinearMap.ker πZ) = Module.finrank ℂ (cochainZ A d (2 * p)) := by
    let e : LinearMap.ker πZ ≃ₗ[ℂ] cochainZ A d (2 * p) :=
      { toFun := fun x => ⟨x.1.1, ⟨(hπ_eq_zero_iff (2 * p) ⟨x.1.1, x.1.2.1⟩).mp
            (Subtype.ext (by
              have h0 : πZ x.1 = 0 := LinearMap.mem_ker.mp x.2
              exact congrArg (Subtype.val : cochainZ G d₀ (2 * p) → V) h0)), x.1.2.2⟩⟩
        invFun := fun a => ⟨⟨a.1, ⟨hAB (2 * p) a.2.1, a.2.2⟩⟩,
          LinearMap.mem_ker.mpr (Subtype.ext (by
            change (π (2 * p) ⟨a.1, hAB (2 * p) a.2.1⟩).1 = 0
            exact congrArg Subtype.val ((hπ_eq_zero_iff (2 * p) ⟨a.1, hAB (2 * p) a.2.1⟩).mpr a.2.1)))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  have hZ_sum : Module.finrank ℂ (cochainZ B d (2 * p)) =
      Module.finrank ℂ (cochainZ A d (2 * p)) + Module.finrank ℂ (cochainZ G d₀ (2 * p)) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker πZ
    rw [LinearMap.range_eq_top.mpr hπZ_surj, finrank_top, hπZ_ker_finrank] at hrn
    omega
  -- Now compare `cochainB` in degree `2 * p`:
  have hB_sum_succ : ∀ q, Module.finrank ℂ (cochainB B d ((2 * q + 1) + 1)) =
      Module.finrank ℂ (cochainB A d ((2 * q + 1) + 1)) +
      Module.finrank ℂ (cochainB G d₀ ((2 * q + 1) + 1)) := by
    intro q
    set r := 2 * q + 1
    have hB_le_sub : cochainB B d (r + 1) ≤ B (r + 1) :=
      (cochainB_le_cochainZ B d hB_d hd2 (r + 1)).trans inf_le_left
    have hπB_mem : ∀ x (hx : x ∈ cochainB B d (r + 1)),
        (π (r + 1) ⟨x, hB_le_sub hx⟩).1 ∈ cochainB G d₀ (r + 1) := by
      rintro x ⟨y, hyB, rfl⟩
      exact ⟨(π r ⟨y, hyB⟩).1, (π r ⟨y, hyB⟩).2, (hπ_d r ⟨y, hyB⟩).symm⟩
    let πB : cochainB B d (r + 1) →ₗ[ℂ] cochainB G d₀ (r + 1) :=
      { toFun := fun x => ⟨(π (r + 1) ⟨x.1, hB_le_sub x.2⟩).1, hπB_mem x.1 x.2⟩
        map_add' := fun x y => Subtype.ext (by
          change (π (r + 1) ⟨(x + y).1, hB_le_sub (x + y).2⟩).1 =
            (π (r + 1) ⟨x.1, hB_le_sub x.2⟩).1 + (π (r + 1) ⟨y.1, hB_le_sub y.2⟩).1
          have heq : (⟨(x + y).1, hB_le_sub (x + y).2⟩ : B (r + 1)) =
              ⟨x.1, hB_le_sub x.2⟩ + ⟨y.1, hB_le_sub y.2⟩ := rfl
          rw [heq, map_add]; rfl)
        map_smul' := fun c x => Subtype.ext (by
          change (π (r + 1) ⟨(c • x).1, hB_le_sub (c • x).2⟩).1 =
            c • (π (r + 1) ⟨x.1, hB_le_sub x.2⟩).1
          have heq : (⟨(c • x).1, hB_le_sub (c • x).2⟩ : B (r + 1)) =
              c • ⟨x.1, hB_le_sub x.2⟩ := rfl
          rw [heq, map_smul]; rfl) }
    have hπB_surj : Function.Surjective πB := by
      rintro ⟨g, ⟨y, hyG, rfl⟩⟩
      have hdy_mem : d y ∈ cochainB B d (r + 1) := ⟨y, hGB r hyG, rfl⟩
      refine ⟨⟨d y, hdy_mem⟩, Subtype.ext ?_⟩
      change (π (r + 1) ⟨d y, hB_le_sub hdy_mem⟩).1 = d₀ y
      rw [hπ_d r ⟨y, hGB r hyG⟩, hπ_on_G r ⟨y, hyG⟩]
    have hπB_ker_eq : ∀ x : cochainB B d (r + 1),
        πB x = 0 ↔ x.1 ∈ cochainB A d (r + 1) := by
      intro x
      constructor
      · intro h0
        have hxA : x.1 ∈ A (r + 1) :=
          (hπ_eq_zero_iff (r + 1) ⟨x.1, hB_le_sub x.2⟩).mp
            (Subtype.ext (congrArg (Subtype.val : cochainB G d₀ (r + 1) → V) h0))
        rcases x.2 with ⟨y, hyB, hy_eq⟩
        have hd0_py : d₀ (π r ⟨y, hyB⟩).1 = 0 := by
          rw [← hπ_d r ⟨y, hyB⟩]
          have hdyA : d y ∈ A (r + 1) := by rw [hy_eq]; exact hxA
          have hzero := (hπ_eq_zero_iff (r + 1) ⟨d y, hB_d r y hyB⟩).mpr hdyA
          exact congrArg Subtype.val hzero
        have hpy_B : (π r ⟨y, hyB⟩).1 ∈ cochainB G d₀ r := by
          rw [← hG_odd q]
          exact ⟨(π r ⟨y, hyB⟩).2, hd0_py⟩
        rcases hpy_B with ⟨z, hzG, hz_eq⟩
        have hsubA : y - d z ∈ A r := by
          have hsubB : y - d z ∈ B r :=
            Submodule.sub_mem _ hyB (hB_d (2 * q) z (hGB (2 * q) hzG))
          rw [← hπ_eq_zero_iff r ⟨y - d z, hsubB⟩]
          apply Subtype.ext
          have hlin : (π r ⟨y - d z, hsubB⟩).1 =
              (π r ⟨y, hyB⟩).1 - (π r ⟨d z, hB_d (2 * q) z (hGB (2 * q) hzG)⟩).1 := by
            have heq : (⟨y - d z, hsubB⟩ : B r) =
                ⟨y, hyB⟩ - ⟨d z, hB_d (2 * q) z (hGB (2 * q) hzG)⟩ := rfl
            rw [heq, map_sub]; rfl
          rw [hlin, hπ_d (2 * q) ⟨z, hGB (2 * q) hzG⟩, hπ_on_G (2 * q) ⟨z, hzG⟩, hz_eq, sub_self]
          rfl
        exact ⟨y - d z, hsubA, by rw [map_sub, hd2 (2 * q) z (hGB (2 * q) hzG), sub_zero, hy_eq]⟩
      · rintro ⟨a, haA, ha_eq⟩
        apply Subtype.ext
        change (π (r + 1) ⟨x.1, hB_le_sub x.2⟩).1 = 0
        have hxA' : x.1 ∈ A (r + 1) := ha_eq ▸ hA_d r a haA
        exact congrArg Subtype.val ((hπ_eq_zero_iff (r + 1) _).mpr hxA')
    have hπB_ker_finrank : Module.finrank ℂ (LinearMap.ker πB) =
        Module.finrank ℂ (cochainB A d (r + 1)) := by
      let e : LinearMap.ker πB ≃ₗ[ℂ] cochainB A d (r + 1) :=
        { toFun := fun x => ⟨x.1.1, (hπB_ker_eq x.1).mp (LinearMap.mem_ker.mp x.2)⟩
          invFun := fun a =>
            ⟨⟨a.1, by rcases a.2 with ⟨y, hyA, hy_eq⟩; exact ⟨y, hAB r hyA, hy_eq⟩⟩,
             LinearMap.mem_ker.mpr ((hπB_ker_eq _).mpr a.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker πB
    rw [LinearMap.range_eq_top.mpr hπB_surj, finrank_top, hπB_ker_finrank] at hrn
    omega
  have hB_sum : Module.finrank ℂ (cochainB B d (2 * p)) =
      Module.finrank ℂ (cochainB A d (2 * p)) + Module.finrank ℂ (cochainB G d₀ (2 * p)) := by
    cases p with
    | zero =>
      rw [Nat.mul_zero, cochainB, cochainB, cochainB, finrank_bot]
    | succ q =>
      have h2p : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
      rw [h2p]
      exact hB_sum_succ q
  -- Subtract `hB_sum` from `hZ_sum` using `B ≤ Z`
  have h1 : Module.finrank ℂ (cochainB A d (2 * p)) ≤ Module.finrank ℂ (cochainZ A d (2 * p)) :=
    Submodule.finrank_mono (cochainB_le_cochainZ A d hA_d (fun r x hx => hd2 r x (hAB r hx)) (2 * p))
  have h2 : Module.finrank ℂ (cochainB G d₀ (2 * p)) ≤ Module.finrank ℂ (cochainZ G d₀ (2 * p)) := by
    refine Submodule.finrank_mono (cochainB_le_cochainZ G d₀ hG_d0 ?_ (2 * p))
    intro r g hg
    have hd_sq : d (d g) = 0 := hd2 r g (hGB r hg)
    have hπ2 := hπ_d (r + 1) ⟨d g, hB_d r g (hGB r hg)⟩
    rw [hπ_d r ⟨g, hGB r hg⟩, hπ_on_G r ⟨g, hg⟩] at hπ2
    have h0 : (⟨d (d g), hB_d (r + 1) (d g) (hB_d r g (hGB r hg))⟩ : B (r + 2)) = 0 :=
      Subtype.ext hd_sq
    rw [h0, map_zero] at hπ2
    exact hπ2.symm
  unfold cochainBetti
  omega

/-- **Filtered cochain collapse theorem** (induction over a finite filtration `0, ..., M`):
if `C r = ⨁_{w ≤ M} G w r` (`F w r = ⨆_{w' < w} G w' r`), `d` preserves `F`, `d - d₀`
strictly lowers the filtration index, `d² = 0` on `C`, and odd `d₀`-cohomology vanishes
on every `G w`, then `cochainBetti C d (2 * p) = ∑ w ∈ Finset.range (M + 1), cochainBetti (G w) d₀ (2 * p)`. -/
lemma filtered_collapse
    (M : ℕ) (G : ℕ → ℕ → Submodule ℂ V) (d d₀ : Module.End ℂ V)
    (hdisj : ∀ w r, (⨆ w' < w, G w' r) ⊓ G w r = ⊥)
    (hG_d0 : ∀ w r, ∀ g ∈ G w r, d₀ g ∈ G w (r + 1))
    (hdiff : ∀ w r, ∀ g ∈ G w r, d g - d₀ g ∈ ⨆ w' < w, G w' (r + 1))
    (hd2 : ∀ w ≤ M, ∀ r, ∀ x ∈ G w r, d (d x) = 0)
    (hG_odd : ∀ w ≤ M, ∀ p, cochainZ (G w) d₀ (2 * p + 1) = cochainB (G w) d₀ (2 * p + 1)) :
    let F : ℕ → ℕ → Submodule ℂ V := fun m r => ⨆ w < m, G w r
    (∀ p, cochainZ (F (M + 1)) d (2 * p + 1) = cochainB (F (M + 1)) d (2 * p + 1)) ∧
    (∀ p, cochainBetti (F (M + 1)) d (2 * p) =
      ∑ w ∈ Finset.range (M + 1), cochainBetti (G w) d₀ (2 * p)) := by
  intro F
  have hF_succ : ∀ m r, F (m + 1) r = F m r ⊔ G m r := by
    intro m r
    dsimp [F]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun w hw => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hw with hlt | rfl
      · exact le_sup_of_le_left (le_iSup₂ (f := fun w (_ : w < m) => G w r) w hlt)
      · exact le_sup_right
    · refine sup_le ?_ (le_iSup₂ (f := fun w (_ : w < m + 1) => G w r) m (Nat.lt_succ_self m))
      exact iSup₂_le fun w hw => le_iSup₂ (f := fun w (_ : w < m + 1) => G w r) w (Nat.lt_succ_of_lt hw)
  have hF_d : ∀ m r, ∀ x ∈ F m r, d x ∈ F m (r + 1) := by
    intro m
    induction m with
    | zero =>
      intro r x hx
      have h0 : F 0 r = ⊥ := by simp [F]
      rw [h0, Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact Submodule.zero_mem _
    | succ m ih =>
      intro r x hx
      rw [hF_succ m r] at hx
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, g, hg, rfl⟩
      rw [map_add, hF_succ m (r + 1)]
      have h1 : d a ∈ F m (r + 1) ⊔ G m (r + 1) := Submodule.mem_sup_left (ih r a ha)
      have h2 : d g = (d g - d₀ g) + d₀ g := by abel
      have h3 : d g ∈ F m (r + 1) ⊔ G m (r + 1) := by
        rw [h2]
        exact Submodule.add_mem_sup (hdiff m r g hg) (hG_d0 m r g hg)
      exact Submodule.add_mem _ h1 h3
  have hF_d2 : ∀ m ≤ M + 1, ∀ r, ∀ x ∈ F m r, d (d x) = 0 := by
    intro m hm
    induction m with
    | zero =>
      intro r x hx
      have h0 : F 0 r = ⊥ := by simp [F]
      rw [h0, Submodule.mem_bot] at hx
      rw [hx, map_zero, map_zero]
    | succ m ih =>
      intro r x hx
      rw [hF_succ m r] at hx
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, g, hg, rfl⟩
      rw [map_add, map_add, ih (by omega) r a ha, hd2 m (by omega) r g hg, add_zero]
  suffices h : ∀ m ≤ M + 1,
      (∀ p, cochainZ (F m) d (2 * p + 1) = cochainB (F m) d (2 * p + 1)) ∧
      (∀ p, cochainBetti (F m) d (2 * p) =
        ∑ w ∈ Finset.range m, cochainBetti (G w) d₀ (2 * p)) from
    h (M + 1) le_rfl
  intro m hm
  induction m with
  | zero =>
    have hF0 : ∀ r, F 0 r = ⊥ := fun r => by simp [F]
    constructor
    · intro p
      have hZ0 : cochainZ (F 0) d (2 * p + 1) = ⊥ := by
        rw [cochainZ, hF0, bot_inf_eq]
      have hB0 : cochainB (F 0) d (2 * p + 1) = ⊥ := by
        simp [cochainB, hF0]
      rw [hZ0, hB0]
    · intro p
      have hZ0 : cochainZ (F 0) d (2 * p) = ⊥ := by
        rw [cochainZ, hF0, bot_inf_eq]
      rw [cochainBetti, hZ0, finrank_bot, Nat.zero_sub, Finset.sum_range_zero]
  | succ m ih =>
    obtain ⟨hodd_m, hbetti_m⟩ := ih (by omega)
    have hstep := filtered_collapse_step (F m) (F (m + 1)) (G m) d d₀
      (fun r => by rw [hF_succ]; exact le_sup_left)
      (fun r => by rw [hF_succ]; exact le_sup_right)
      (fun r => (hF_succ m r).symm)
      (fun r => hdisj m r)
      (fun r => hF_d m r)
      (fun r => hG_d0 m r)
      (fun r => hdiff m r)
      (fun r => hF_d2 (m + 1) hm r)
      hodd_m
      (hG_odd m (by omega))
    refine ⟨hstep.1, fun p => ?_⟩
    rw [hstep.2 p, hbetti_m p, Finset.sum_range_succ]

end FilteredCollapse

section GradedSl2Complex

/-- **Graded `sl₂` unimodality over `ℂ`**: if a finite-dimensional `ℂ`-vector space `H` has
subspaces `Hdeg p` on which `Hop` acts by `(2p - D : ℂ)`, `E` maps `Hdeg p → Hdeg (p + 1)`,
and `(Hop, E, F)` satisfies the `sl₂` commutation relations, then `finrank (Hdeg p)` is
nondecreasing for `p ≤ D / 2`. -/
public theorem finrank_rising_of_graded_sl2
    {H : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    (Hdeg : ℕ → Submodule ℂ H) (D : ℕ) (Hop E F : Module.End ℂ H)
    (hHop : ∀ p, ∀ v ∈ Hdeg p, Hop v = (((2 * p : ℤ) - D) : ℂ) • v)
    (hEmap : ∀ p, ∀ v ∈ Hdeg p, E v ∈ Hdeg (p + 1))
    (hEF : E * F - F * E = Hop)
    (hHE : Hop * E - E * Hop = (2 : ℂ) • E)
    (hHF : Hop * F - F * Hop = -((2 : ℂ) • F)) :
    ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ D / 2 →
      Module.finrank ℂ (Hdeg i) ≤ Module.finrank ℂ (Hdeg j) := by
  have hstep : ∀ p, 2 * p < D →
      Module.finrank ℂ (Hdeg p) ≤ Module.finrank ℂ (Hdeg (p + 1)) := by
    intro p hp
    let Ep : Hdeg p →ₗ[ℂ] Hdeg (p + 1) :=
      { toFun := fun v => ⟨E v.1, hEmap p v.1 v.2⟩
        map_add' := fun v w => Subtype.ext (map_add E v.1 w.1)
        map_smul' := fun c v => Subtype.ext (map_smul E c v.1) }
    have hinj : Function.Injective Ep := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hEv : E v.1 = 0 := congrArg Subtype.val hv
      by_contra hvne
      have hv1ne : v.1 ≠ 0 := fun h => hvne (Subtype.ext h)
      have hHv : Hop v.1 = (((2 * p : ℤ) - D) : ℂ) • v.1 := hHop p v.1 v.2
      have hHne : Hop ≠ 0 := by
        intro h0
        rw [h0, LinearMap.zero_apply] at hHv
        have hsc : (((2 * p : ℤ) - D) : ℂ) ≠ 0 := by
          intro hc
          have hz : (2 * p : ℤ) - D = 0 := by exact_mod_cast hc
          omega
        exact hv1ne ((smul_eq_zero.mp hHv.symm).resolve_left hsc)
      let _ : LieRing (Module.End ℂ H) := LieRing.ofAssociativeRing
      have t : IsSl2Triple Hop E F :=
        { h_ne_zero := hHne
          lie_e_f := hEF
          lie_h_e_nsmul := by
            change Hop * E - E * Hop = 2 • E
            rw [hHE, two_smul, two_smul]
          lie_h_f_nsmul := by
            change Hop * F - F * Hop = -(2 • F)
            rw [hHF, two_smul, two_smul] }
      have hprim : t.HasPrimitiveVectorWith v.1 (((2 * p : ℤ) - D) : ℂ) :=
        { ne_zero := hv1ne
          lie_h := hHv
          lie_e := hEv }
      obtain ⟨m, hm⟩ := hprim.exists_nat (R := ℂ)
      have hz : (2 * p : ℤ) - D = (m : ℤ) := by exact_mod_cast hm
      omega
    exact LinearMap.finrank_le_finrank_of_injective hinj
  intro i j hij hj
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hij
    exact le_rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact le_rfl
    · exact le_trans (ih (by omega) (by omega)) (hstep j (by omega))

end GradedSl2Complex

end FlagMajor
