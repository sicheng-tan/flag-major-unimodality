/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FlagMajor.KostantLaplacian

/-!
# Betti Number Identity and Proof of ABR Conjecture 5.3

This file completes the algebraic Kähler Hard Lefschetz proof of Adin–Brenti–Roichman
Conjecture 5.3 (`abrPoly_symmetricUnimodal_kahler`):

1. **Part A — Koszul Tensor Isomorphism**:
   `koszulEquiv n k : ExtSpace (MIdx n k) ≃ₗ[ℂ] Module.End ℂ (ExtSpace (PhiU n k))`
   intertwines `lActionMat A` with `[lRepU A, ·]`, `dPos` with `dU * ·`, `dNeg` with
   `-(parityOp * · * dU†)`, and `laplacian0` with `laplacianU * · + · * laplacianU`.
   Combining with `homLSubspace_eq_bot_of_ne` and `finrank_homLSubspace_diag`,
   odd `d0`-harmonics vanish and even `d0`-harmonics have dimension `#{w ∈ W^J | |Φ_w| = p}`.
2. **Part B — `posWeight` Filtration Collapse**:
   Splitting `dUnscaled = d0 + dCross`, `d0` preserves `posWeight` while `dCross` strictly
   increases `posWeight`. Applying `hodge_ker_laplacian` and `filtered_collapse` yields
   `cochainBetti (invDeg n k) (dUnscaled n k) (2 * p) = #{w : MinCosetRep n k | (phiW w).card = p}`.
3. **Part C — Symmetric Unimodality of `abrPoly n k`**:
   Combining with `cochainBetti_dUnscaled_rising`, `card_minCoset_eq_abrPoly_coeff`,
   `card_phiU_eq_abrPoly_natDegree`, and `abrPoly_palindromic` proves
   `SymmetricUnimodalPoly (abrPoly n k)` for all `k < n`.
-/

@[expose] public section

namespace FlagMajor

open scoped Matrix BigOperators

section SingleSidedDifferentialSq

/-! ### `dU² = 0` on `ExtSpace (PhiU n k)` -/

private lemma sum6_sub_betti {α M : Type*} [Fintype α] [AddCommGroup M]
    (f g : α → α → α → α → α → α → M) :
    (∑ a, ∑ b, ∑ c, ∑ p, ∑ q, ∑ r, (f a b c p q r - g a b c p q r)) =
    (∑ a, ∑ b, ∑ c, ∑ p, ∑ q, ∑ r, f a b c p q r) -
    (∑ a, ∑ b, ∑ c, ∑ p, ∑ q, ∑ r, g a b c p q r) := by
  simp only [Finset.sum_sub_distrib]

/-- `u_+` is a Lie subalgebra, so its Chevalley–Eilenberg differential satisfies `dU² = 0`. -/
lemma dU_sq (n k : ℕ) : dU n k * dU n k = 0 := by
  let S : Module.End ℂ (ExtSpace (PhiU n k)) :=
    ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
      ((fConst a b c : ℝ) : ℂ) • (extE a * extE b * extI c)
  suffices hS2 : S * S = 0 by
    unfold dU
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hS2, smul_zero]
  have hexp : S * S =
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        ∑ u : PhiU n k, ∑ v : PhiU n k, ∑ w : PhiU n k,
          (((fConst a b c : ℝ) : ℂ) * ((fConst u v w : ℝ) : ℂ)) •
            (extE a * extE b * ((if c = u then extE v else 0) - (if c = v then extE u else 0)) * extI w)) +
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        ∑ u : PhiU n k, ∑ v : PhiU n k, ∑ w : PhiU n k,
          (((fConst a b c : ℝ) : ℂ) * ((fConst u v w : ℝ) : ℂ)) •
            (extE a * extE b * extE u * extE v * extI c * extI w)) := by
    simp_rw [S, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    simp_rw [← Finset.sum_add_distrib, ← smul_add]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    congr 1
    have hm : (extE a * extE b * extI c) * (extE u * extE v * extI w) =
        extE a * extE b * (extI c * (extE u * extE v)) * extI w := by simp only [mul_assoc]
    rw [hm, extI_mul_extE_extE, mul_add, add_mul]; simp only [mul_assoc]; convert rfl
  have hQ0 : ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
      ∑ u : PhiU n k, ∑ v : PhiU n k, ∑ w : PhiU n k,
        (((fConst a b c : ℝ) : ℂ) * ((fConst u v w : ℝ) : ℂ)) •
          (extE a * extE b * extE u * extE v * extI c * extI w) = 0 := by
    set Q : Module.End ℂ (ExtSpace (PhiU n k)) :=
      ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        ∑ u : PhiU n k, ∑ v : PhiU n k, ∑ w : PhiU n k,
          (((fConst a b c : ℝ) : ℂ) * ((fConst u v w : ℝ) : ℂ)) •
            (extE a * extE b * extE u * extE v * extI c * extI w)
    have hneg : Q = -Q := by
      let F : (PhiU n k × PhiU n k × PhiU n k) → (PhiU n k × PhiU n k × PhiU n k) →
          Module.End ℂ (ExtSpace (PhiU n k)) :=
        fun p q => (((fConst p.1 p.2.1 p.2.2 : ℝ) : ℂ) * ((fConst q.1 q.2.1 q.2.2 : ℝ) : ℂ)) •
          (extE p.1 * extE p.2.1 * extE q.1 * extE q.2.1 * extI p.2.2 * extI q.2.2)
      have hQF : Q = ∑ p : PhiU n k × PhiU n k × PhiU n k,
          ∑ q : PhiU n k × PhiU n k × PhiU n k, F p q := by
        simp only [Q, F, Fintype.sum_prod_type]
      rw [hQF]
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [F]
      rw [mul_comm, ← smul_neg]
      congr 1
      calc extE q.1 * extE q.2.1 * extE p.1 * extE p.2.1 * extI q.2.2 * extI p.2.2
          = (extE q.1 * extE q.2.1 * extE p.1 * extE p.2.1) * (extI q.2.2 * extI p.2.2) := by
              simp only [mul_assoc]
        _ = (extE p.1 * extE p.2.1 * extE q.1 * extE q.2.1) * (-(extI p.2.2 * extI q.2.2)) := by
              rw [extE_swap_pairs, extI_mul_extI_neg]
        _ = -(extE p.1 * extE p.2.1 * extE q.1 * extE q.2.1 * extI p.2.2 * extI q.2.2) := by
              rw [end_mul_neg]; simp only [mul_assoc]
    have h2Q : (2 : ℂ) • Q = 0 := by
      have hQQ : Q + Q = 0 := by
        calc Q + Q = Q + (-Q) := by nth_rw 2 [hneg]
          _ = 0 := add_neg_cancel Q
      rwa [show (2 : ℂ) • Q = Q + Q by rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]]
    have hhalf := congrArg (fun T : Module.End ℂ (ExtSpace (PhiU n k)) => (1 / 2 : ℂ) • T) h2Q
    simpa [smul_smul] using hhalf
  have hA0 : ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
      ∑ u : PhiU n k, ∑ v : PhiU n k, ∑ w : PhiU n k,
        (((fConst a b c : ℝ) : ℂ) * ((fConst u v w : ℝ) : ℂ)) •
          (extE a * extE b * ((if c = u then extE v else 0) - (if c = v then extE u else 0)) * extI w) = 0 := by
    have hcoll :
        (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          ∑ u : PhiU n k, ∑ v : PhiU n k, ∑ w : PhiU n k,
            (((fConst a b c : ℝ) : ℂ) * ((fConst u v w : ℝ) : ℂ)) •
              (extE a * extE b * ((if c = u then extE v else 0) - (if c = v then extE u else 0)) * extI w)) =
        (2 : ℂ) • (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ v : PhiU n k, ∑ w : PhiU n k,
          ((soForm (soBracket (soBracket (rootMat a.1) (rootMat b.1)) (rootMat v.1)) (rootMat w.1)ᵀ : ℝ) : ℂ) •
            (extE a * extE b * extE v * extI w)) := by
      have hsp : ∀ a b c u v w : PhiU n k,
          (((fConst a b c : ℝ) : ℂ) * ((fConst u v w : ℝ) : ℂ)) •
            (extE a * extE b * ((if c = u then extE v else 0) - (if c = v then extE u else 0)) * extI w) =
          (((fConst a b c : ℝ) : ℂ) * ((fConst u v w : ℝ) : ℂ)) •
            (extE a * extE b * (if c = u then extE v else 0) * extI w) -
          (((fConst a b c : ℝ) : ℂ) * ((fConst u v w : ℝ) : ℂ)) •
            (extE a * extE b * (if c = v then extE u else 0) * extI w) := fun a b c u v w => by
        rw [end_mul_sub, end_sub_mul, end_smul_sub]
      simp_rw [hsp]
      rw [sum6_sub_betti]
      have hP1 : (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          ∑ u : PhiU n k, ∑ v : PhiU n k, ∑ w : PhiU n k,
            (((fConst a b c : ℝ) : ℂ) * ((fConst u v w : ℝ) : ℂ)) •
              (extE a * extE b * (if c = u then extE v else 0) * extI w)) =
          ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ v : PhiU n k, ∑ w : PhiU n k,
            ((soForm (soBracket (soBracket (rootMat a.1) (rootMat b.1)) (rootMat v.1)) (rootMat w.1)ᵀ : ℝ) : ℂ) •
              (extE a * extE b * extE v * extI w) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hstep : ∀ c : PhiU n k,
            (∑ u : PhiU n k, ∑ v : PhiU n k, ∑ w : PhiU n k,
              (((fConst a b c : ℝ) : ℂ) * ((fConst u v w : ℝ) : ℂ)) •
                (extE a * extE b * (if c = u then extE v else 0) * extI w)) =
            ∑ v : PhiU n k, ∑ w : PhiU n k,
              (((fConst a b c : ℝ) : ℂ) * ((fConst c v w : ℝ) : ℂ)) •
                (extE a * extE b * extE v * extI w) := by
          intro c
          rw [Finset.sum_eq_single c]
          · simp
          · intro u _ huc; simp [Ne.symm huc]
          · intro h; exact (h (Finset.mem_univ c)).elim
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [finset_sum_smul]
        congr 1
        have hparse := soForm_parseval_U
          (X := soBracket (rootMat a.1) (rootMat b.1))
          (Y := soBracket (rootMat v.1) (rootMat w.1)ᵀ)
          (isSoMat_bracket (isSoMat_rootMat a.1) (isSoMat_rootMat b.1))
          (by have ha : (0 : ℝ) < (zWeight n k a.1 : ℝ) := by exact_mod_cast a.2
              have hb : (0 : ℝ) < (zWeight n k b.1 : ℝ) := by exact_mod_cast b.2
              linarith : (0 : ℝ) < (zWeight n k a.1 : ℝ) + (zWeight n k b.1 : ℝ))
          (by
            have hj := soBracket_jacobi (zMat n k) (rootMat a.1) (rootMat b.1)
            have h1' : soBracket (soBracket (zMat n k) (rootMat a.1)) (rootMat b.1) =
                (zWeight n k a.1 : ℝ) • soBracket (rootMat a.1) (rootMat b.1) := by
              rw [soBracket_zMat_root, soBracket_smul_left]
            have h2' : soBracket (soBracket (rootMat b.1) (zMat n k)) (rootMat a.1) =
                (zWeight n k b.1 : ℝ) • soBracket (rootMat a.1) (rootMat b.1) := by
              rw [soBracket_skew (rootMat b.1), soBracket_zMat_root,
                ← neg_one_smul ℝ ((zWeight n k b.1 : ℝ) • rootMat b.1), soBracket_smul_left,
                soBracket_smul_left, soBracket_skew (rootMat b.1), smul_neg, neg_one_smul, neg_neg]
            have h3' : soBracket (soBracket (rootMat a.1) (rootMat b.1)) (zMat n k) =
                -soBracket (zMat n k) (soBracket (rootMat a.1) (rootMat b.1)) := soBracket_skew _ _
            rw [h1', h2', h3'] at hj
            ext r s
            have hrs := congrFun (congrFun hj r) s
            simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.smul_apply,
              smul_eq_mul] at hrs ⊢
            linarith)
        have hR : ∑ c : PhiU n k, fConst a b c * fConst c v w =
            soForm (soBracket (soBracket (rootMat a.1) (rootMat b.1)) (rootMat v.1)) (rootMat w.1)ᵀ := by
          rw [soForm_bracket, hparse]
          refine Finset.sum_congr rfl fun c _ => by rw [fConst, fConst, soForm_bracket, soForm_bracket]
        rw [← hR, ofReal_finset_sum]
        refine Finset.sum_congr rfl fun c _ => by rw [Complex.ofReal_mul]
      have hP2 : (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          ∑ u : PhiU n k, ∑ v : PhiU n k, ∑ w : PhiU n k,
            (((fConst a b c : ℝ) : ℂ) * ((fConst u v w : ℝ) : ℂ)) •
              (extE a * extE b * (if c = v then extE u else 0) * extI w)) =
          -(∑ a : PhiU n k, ∑ b : PhiU n k, ∑ v : PhiU n k, ∑ w : PhiU n k,
            ((soForm (soBracket (soBracket (rootMat a.1) (rootMat b.1)) (rootMat v.1)) (rootMat w.1)ᵀ : ℝ) : ℂ) •
              (extE a * extE b * extE v * extI w)) := by
        rw [← hP1, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [fConst_skew u v w, Complex.ofReal_neg, mul_neg, neg_smul, neg_neg]
      rw [hP1, hP2, sub_neg_eq_add]
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    rw [hcoll]
    set J : Module.End ℂ (ExtSpace (PhiU n k)) :=
      ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ v : PhiU n k, ∑ w : PhiU n k,
        ((soForm (soBracket (soBracket (rootMat a.1) (rootMat b.1)) (rootMat v.1)) (rootMat w.1)ᵀ : ℝ) : ℂ) •
          (extE a * extE b * extE v * extI w)
    have hJcyc1 : J = ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ v : PhiU n k, ∑ w : PhiU n k,
        ((soForm (soBracket (soBracket (rootMat b.1) (rootMat v.1)) (rootMat a.1)) (rootMat w.1)ᵀ : ℝ) : ℂ) •
          (extE a * extE b * extE v * extI w) := by
      dsimp only [J]
      calc ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ v : PhiU n k, ∑ w : PhiU n k,
              ((soForm (soBracket (soBracket (rootMat a.1) (rootMat b.1)) (rootMat v.1)) (rootMat w.1)ᵀ : ℝ) : ℂ) •
                (extE a * extE b * extE v * extI w)
          = ∑ a : PhiU n k, ∑ v : PhiU n k, ∑ b : PhiU n k, ∑ w : PhiU n k,
              ((soForm (soBracket (soBracket (rootMat a.1) (rootMat b.1)) (rootMat v.1)) (rootMat w.1)ᵀ : ℝ) : ℂ) •
                (extE a * extE b * extE v * extI w) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ v : PhiU n k, ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ w : PhiU n k,
              ((soForm (soBracket (soBracket (rootMat a.1) (rootMat b.1)) (rootMat v.1)) (rootMat w.1)ᵀ : ℝ) : ℂ) •
                (extE a * extE b * extE v * extI w) := Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
              rw [extE_cycle3 a b v]
    have hJcyc2 : J = ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ v : PhiU n k, ∑ w : PhiU n k,
        ((soForm (soBracket (soBracket (rootMat v.1) (rootMat a.1)) (rootMat b.1)) (rootMat w.1)ᵀ : ℝ) : ℂ) •
          (extE a * extE b * extE v * extI w) := by
      rw [hJcyc1]
      calc ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ v : PhiU n k, ∑ w : PhiU n k,
              ((soForm (soBracket (soBracket (rootMat b.1) (rootMat v.1)) (rootMat a.1)) (rootMat w.1)ᵀ : ℝ) : ℂ) •
                (extE a * extE b * extE v * extI w)
          = ∑ a : PhiU n k, ∑ v : PhiU n k, ∑ b : PhiU n k, ∑ w : PhiU n k,
              ((soForm (soBracket (soBracket (rootMat b.1) (rootMat v.1)) (rootMat a.1)) (rootMat w.1)ᵀ : ℝ) : ℂ) •
                (extE a * extE b * extE v * extI w) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ v : PhiU n k, ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ w : PhiU n k,
              ((soForm (soBracket (soBracket (rootMat b.1) (rootMat v.1)) (rootMat a.1)) (rootMat w.1)ᵀ : ℝ) : ℂ) •
                (extE a * extE b * extE v * extI w) := Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
              rw [extE_cycle3 a b v]
    have h3J : (3 : ℂ) • J = 0 := by
      have h3 : (3 : ℂ) • J = J + J + J := by
        rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num]; simp [add_smul]
      rw [h3]
      conv_lhs => arg 1; arg 2; rw [hJcyc1]
      conv_lhs => arg 2; rw [hJcyc2]
      dsimp only [J]
      simp_rw [← Finset.sum_add_distrib, ← add_smul]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => ?_
      have hj : soForm (soBracket (soBracket (rootMat a.1) (rootMat b.1)) (rootMat v.1)) (rootMat w.1)ᵀ +
          soForm (soBracket (soBracket (rootMat b.1) (rootMat v.1)) (rootMat a.1)) (rootMat w.1)ᵀ +
          soForm (soBracket (soBracket (rootMat v.1) (rootMat a.1)) (rootMat b.1)) (rootMat w.1)ᵀ = 0 := by
        rw [← soForm_add_left, ← soForm_add_left, soBracket_jacobi, soForm_zero_left]
      have hC : ((soForm (soBracket (soBracket (rootMat a.1) (rootMat b.1)) (rootMat v.1)) (rootMat w.1)ᵀ : ℝ) : ℂ) +
          ((soForm (soBracket (soBracket (rootMat b.1) (rootMat v.1)) (rootMat a.1)) (rootMat w.1)ᵀ : ℝ) : ℂ) +
          ((soForm (soBracket (soBracket (rootMat v.1) (rootMat a.1)) (rootMat b.1)) (rootMat w.1)ᵀ : ℝ) : ℂ) = 0 := by
        exact_mod_cast hj
      rw [hC, zero_smul]
    have hJ0 : J = 0 := by
      have h := congrArg (fun T : Module.End ℂ (ExtSpace (PhiU n k)) => (1 / 3 : ℂ) • T) h3J
      simpa [smul_smul] using h
    rw [hJ0, smul_zero]
  rw [hexp, hA0, hQ0, add_zero]

lemma extAdjoint_dU_sq (n k : ℕ) : extAdjoint (dU n k) * extAdjoint (dU n k) = 0 := by
  rw [← extAdjoint_mul, dU_sq, extAdjoint_zero]

end SingleSidedDifferentialSq

section KoszulTensorIsomorphism

/-! ### Part A: Koszul isomorphism `ExtSpace (MIdx n k) ≃ₗ[ℂ] Module.End ℂ (ExtSpace (PhiU n k))` -/

/-- Combine `S, T : Finset (PhiU n k)` into a subset of `MIdx n k`. -/
noncomputable def mkMIdx {n k : ℕ} (S T : Finset (PhiU n k)) : Finset (MIdx n k) :=
  S.image MIdx.pos ∪ T.image MIdx.neg

/-- Positive-root part of `X : Finset (MIdx n k)`. -/
noncomputable def posPart {n k : ℕ} (X : Finset (MIdx n k)) : Finset (PhiU n k) :=
  Finset.univ.filter fun a => MIdx.pos a ∈ X

/-- Negative-root part of `X : Finset (MIdx n k)`. -/
noncomputable def negPart {n k : ℕ} (X : Finset (MIdx n k)) : Finset (PhiU n k) :=
  Finset.univ.filter fun a => MIdx.neg a ∈ X

lemma mem_mkMIdx_pos {n k : ℕ} (S T : Finset (PhiU n k)) (a : PhiU n k) :
    MIdx.pos a ∈ mkMIdx S T ↔ a ∈ S := by
  simp [mkMIdx]

lemma mem_mkMIdx_neg {n k : ℕ} (S T : Finset (PhiU n k)) (a : PhiU n k) :
    MIdx.neg a ∈ mkMIdx S T ↔ a ∈ T := by
  simp [mkMIdx]

lemma posPart_mkMIdx {n k : ℕ} (S T : Finset (PhiU n k)) : posPart (mkMIdx S T) = S := by
  ext a; simp [posPart, mem_mkMIdx_pos]

lemma negPart_mkMIdx {n k : ℕ} (S T : Finset (PhiU n k)) : negPart (mkMIdx S T) = T := by
  ext a; simp [negPart, mem_mkMIdx_neg]

lemma mkMIdx_posPart_negPart {n k : ℕ} (X : Finset (MIdx n k)) :
    mkMIdx (posPart X) (negPart X) = X := by
  ext x; cases x with
  | pos a => simp [mkMIdx, posPart]
  | neg a => simp [mkMIdx, negPart]

lemma mkMIdx_erase_pos {n k : ℕ} (a : PhiU n k) (S T : Finset (PhiU n k)) :
    (mkMIdx S T).erase (MIdx.pos a) = mkMIdx (S.erase a) T := by
  ext x; cases x with
  | pos u => simp [mkMIdx]
  | neg u => simp [mkMIdx]

lemma mkMIdx_insert_pos {n k : ℕ} (a : PhiU n k) (S T : Finset (PhiU n k)) :
    insert (MIdx.pos a) (mkMIdx S T) = mkMIdx (insert a S) T := by
  ext x; cases x with
  | pos u => simp [mkMIdx]
  | neg u => simp [mkMIdx]

lemma mkMIdx_erase_neg {n k : ℕ} (b : PhiU n k) (S T : Finset (PhiU n k)) :
    (mkMIdx S T).erase (MIdx.neg b) = mkMIdx S (T.erase b) := by
  ext x; cases x with
  | pos u => simp [mkMIdx]
  | neg u => simp [mkMIdx]

lemma mkMIdx_insert_neg {n k : ℕ} (b : PhiU n k) (S T : Finset (PhiU n k)) :
    insert (MIdx.neg b) (mkMIdx S T) = mkMIdx S (insert b T) := by
  ext x; cases x with
  | pos u => simp [mkMIdx]
  | neg u => simp [mkMIdx]

lemma card_filter_pos_mkMIdx {n k : ℕ} (S T : Finset (PhiU n k)) :
    ((mkMIdx S T).filter (fun x => x.isPos)).card = S.card := by
  have heq : (mkMIdx S T).filter (fun x => x.isPos) = S.image MIdx.pos := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, mkMIdx, Finset.mem_union]
    cases x with
    | pos a => simp [MIdx.isPos]
    | neg a => simp [MIdx.isPos]
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => by injection h)]

lemma card_filter_neg_mkMIdx {n k : ℕ} (S T : Finset (PhiU n k)) :
    ((mkMIdx S T).filter (fun x => x.isNeg)).card = T.card := by
  have heq : (mkMIdx S T).filter (fun x => x.isNeg) = T.image MIdx.neg := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, mkMIdx, Finset.mem_union]
    cases x with
    | pos a => simp [MIdx.isNeg]
    | neg a => simp [MIdx.isNeg]
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => by injection h)]

/-- Koszul interleaving sign `κ(S, T) = (-1)^{#{(u, v) ∈ S × T | v < u}}`. -/
noncomputable def koszulSign {n k : ℕ} (S T : Finset (PhiU n k)) : ℂ :=
  (-1 : ℂ) ^ ((S ×ˢ T).filter (fun p => p.2 < p.1)).card

lemma koszulSign_sq {n k : ℕ} (S T : Finset (PhiU n k)) :
    koszulSign S T * koszulSign S T = 1 := by
  unfold koszulSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

lemma mIdx_pos_lt_pos {n k : ℕ} (a b : PhiU n k) :
    MIdx.pos a < MIdx.pos b ↔ a < b := by
  change mIdxCode (MIdx.pos a) < mIdxCode (MIdx.pos b) ↔ PosRoot.toCode a.1 < PosRoot.toCode b.1
  simp only [mIdxCode]; omega

lemma mIdx_neg_lt_pos {n k : ℕ} (a b : PhiU n k) :
    MIdx.neg a < MIdx.pos b ↔ a < b := by
  change mIdxCode (MIdx.neg a) < mIdxCode (MIdx.pos b) ↔ PosRoot.toCode a.1 < PosRoot.toCode b.1
  simp only [mIdxCode]; omega

lemma mIdx_pos_lt_neg {n k : ℕ} (a b : PhiU n k) :
    MIdx.pos a < MIdx.neg b ↔ a ≤ b := by
  change mIdxCode (MIdx.pos a) < mIdxCode (MIdx.neg b) ↔ PosRoot.toCode a.1 ≤ PosRoot.toCode b.1
  simp only [mIdxCode]; omega

lemma mIdx_neg_lt_neg {n k : ℕ} (a b : PhiU n k) :
    MIdx.neg a < MIdx.neg b ↔ a < b := by
  change mIdxCode (MIdx.neg a) < mIdxCode (MIdx.neg b) ↔ PosRoot.toCode a.1 < PosRoot.toCode b.1
  simp only [mIdxCode]; omega

lemma extSign_pos_mkMIdx {n k : ℕ} (a : PhiU n k) (S T : Finset (PhiU n k)) :
    extSign (MIdx.pos a) (mkMIdx S T) = extSign a S * (-1 : ℂ) ^ (T.filter (· < a)).card := by
  unfold extSign
  rw [← pow_add]
  congr 1
  have hpart : (mkMIdx S T).filter (· < MIdx.pos a) =
      (S.filter (· < a)).image MIdx.pos ∪ (T.filter (· < a)).image MIdx.neg := by
    ext x; cases x with
    | pos u => simp [mkMIdx, mIdx_pos_lt_pos]
    | neg v => simp [mkMIdx, mIdx_neg_lt_pos]
  have hdisj : Disjoint ((S.filter (· < a)).image MIdx.pos) ((T.filter (· < a)).image MIdx.neg) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨v, _, h⟩; exact nomatch h
  rw [hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => by injection h),
    Finset.card_image_of_injective _ (fun _ _ h => by injection h)]

lemma extSign_neg_mkMIdx {n k : ℕ} (b : PhiU n k) (S T : Finset (PhiU n k)) :
    extSign (MIdx.neg b) (mkMIdx S T) = (-1 : ℂ) ^ (S.filter (· ≤ b)).card * extSign b T := by
  unfold extSign
  rw [← pow_add]
  congr 1
  have hpart : (mkMIdx S T).filter (· < MIdx.neg b) =
      (S.filter (· ≤ b)).image MIdx.pos ∪ (T.filter (· < b)).image MIdx.neg := by
    ext x; cases x with
    | pos u => simp [mkMIdx, mIdx_pos_lt_neg]
    | neg v => simp [mkMIdx, mIdx_neg_lt_neg]
  have hdisj : Disjoint ((S.filter (· ≤ b)).image MIdx.pos) ((T.filter (· < b)).image MIdx.neg) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨v, _, h⟩; exact nomatch h
  rw [hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => by injection h),
    Finset.card_image_of_injective _ (fun _ _ h => by injection h)]

lemma koszulSign_insert_left {n k : ℕ} {a : PhiU n k} {S : Finset (PhiU n k)}
    (ha : a ∉ S) (T : Finset (PhiU n k)) :
    koszulSign (insert a S) T = (-1 : ℂ) ^ (T.filter (· < a)).card * koszulSign S T := by
  unfold koszulSign
  rw [← pow_add]
  congr 1
  have hpart : ((insert a S) ×ˢ T).filter (fun p => p.2 < p.1) =
      (T.filter (· < a)).image (fun v => (a, v)) ∪ (S ×ˢ T).filter (fun p => p.2 < p.1) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl | hu, hv⟩, hlt⟩
      · exact Or.inl ⟨v, ⟨hv, hlt⟩, rfl, rfl⟩
      · exact Or.inr ⟨⟨hu, hv⟩, hlt⟩
    · rintro (⟨v', ⟨hv', hlt⟩, rfl, rfl⟩ | ⟨⟨hu, hv⟩, hlt⟩)
      · exact ⟨⟨Or.inl rfl, hv'⟩, hlt⟩
      · exact ⟨⟨Or.inr hu, hv⟩, hlt⟩
  have hdisj : Disjoint ((T.filter (· < a)).image (fun v => (a, v)))
      ((S ×ˢ T).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rcases Finset.mem_image.mp h1 with ⟨v, _, rfl⟩
    exact ha (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
  rw [hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]

lemma koszulSign_erase_left {n k : ℕ} {a : PhiU n k} {S : Finset (PhiU n k)}
    (ha : a ∈ S) (T : Finset (PhiU n k)) :
    koszulSign S T = (-1 : ℂ) ^ (T.filter (· < a)).card * koszulSign (S.erase a) T := by
  have h := koszulSign_insert_left (Finset.notMem_erase a S) T
  rwa [Finset.insert_erase ha] at h

lemma koszulSign_insert_right {n k : ℕ} (S : Finset (PhiU n k)) {b : PhiU n k}
    {T : Finset (PhiU n k)} (hb : b ∉ T) :
    koszulSign S (insert b T) = (-1 : ℂ) ^ (S.filter (b < ·)).card * koszulSign S T := by
  unfold koszulSign
  rw [← pow_add]
  congr 1
  have hpart : (S ×ˢ insert b T).filter (fun p => p.2 < p.1) =
      (S.filter (b < ·)).image (fun u => (u, b)) ∪ (S ×ˢ T).filter (fun p => p.2 < p.1) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, rfl | hv⟩, hlt⟩
      · exact Or.inl ⟨u, ⟨hu, hlt⟩, rfl, rfl⟩
      · exact Or.inr ⟨⟨hu, hv⟩, hlt⟩
    · rintro (⟨u', ⟨hu', hlt⟩, rfl, rfl⟩ | ⟨⟨hu, hv⟩, hlt⟩)
      · exact ⟨⟨hu', Or.inl rfl⟩, hlt⟩
      · exact ⟨⟨hu, Or.inr hv⟩, hlt⟩
  have hdisj : Disjoint ((S.filter (b < ·)).image (fun u => (u, b)))
      ((S ×ˢ T).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
    exact hb (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
  rw [hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]

lemma koszulSign_erase_right {n k : ℕ} (S : Finset (PhiU n k)) {b : PhiU n k}
    {T : Finset (PhiU n k)} (hb : b ∈ T) :
    koszulSign S T = (-1 : ℂ) ^ (S.filter (b < ·)).card * koszulSign S (T.erase b) := by
  have h := koszulSign_insert_right S (Finset.notMem_erase b T)
  rwa [Finset.insert_erase hb] at h

lemma card_filter_le_add_gt {ι : Type*} [LinearOrder ι] (S : Finset ι) (b : ι) :
    (S.filter (· ≤ b)).card + (S.filter (b < ·)).card = S.card := by
  have hpart : S = S.filter (· ≤ b) ∪ S.filter (b < ·) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx; rcases le_or_gt x b with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint (S.filter (· ≤ b)) (S.filter (b < ·)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact not_lt.mpr (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [← Finset.card_union_of_disjoint hdisj, ← hpart]

/-- Parity grading operator `(parityOp w) S = (-1)^|S| * w S`. -/
def parityOp {ι : Type*} : Module.End ℂ (ExtSpace ι) where
  toFun w S := (-1 : ℂ) ^ S.card * w S
  map_add' u v := by ext S; simp only [Pi.add_apply]; ring
  map_smul' c v := by ext S; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma parityOp_mul_self {ι : Type*} :
    parityOp (ι := ι) * parityOp = 1 := by
  refine LinearMap.ext fun w => funext fun S => ?_
  simp only [Module.End.mul_apply, Module.End.one_apply, parityOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

lemma parityOp_comm_extE {ι : Type*} [Fintype ι] [LinearOrder ι] (a : ι) :
    parityOp * extE a = -(extE a * parityOp) := by
  refine LinearMap.ext fun w => funext fun S => ?_
  simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, parityOp, extE,
    LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with ha
  · have hcard : S.card = (S.erase a).card + 1 := (Finset.card_erase_add_one ha).symm
    rw [hcard, pow_succ]; ring
  · ring

lemma parityOp_comm_extI {ι : Type*} [Fintype ι] [LinearOrder ι] (a : ι) :
    parityOp * extI a = -(extI a * parityOp) := by
  refine LinearMap.ext fun w => funext fun S => ?_
  simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, parityOp, extI,
    LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with ha
  · ring
  · have hcard : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
    rw [hcard, pow_succ]; ring

lemma parityOp_comm_dU (n k : ℕ) : parityOp * dU n k = -(dU n k * parityOp) := by
  unfold dU
  rw [mul_smul_comm, smul_mul_assoc, ← smul_neg]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_neg_distrib, ← smul_neg]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  congr 1
  calc parityOp * (extE a * extE b * extI c)
      = (parityOp * extE a) * extE b * extI c := by simp only [mul_assoc]
    _ = -((extE a * (parityOp * extE b)) * extI c) := by
          rw [parityOp_comm_extE, end_neg_mul, end_neg_mul]; simp only [mul_assoc]
    _ = extE a * extE b * (parityOp * extI c) := by
          rw [parityOp_comm_extE, end_mul_neg, end_neg_mul, neg_neg]; simp only [mul_assoc]
    _ = -(extE a * extE b * extI c * parityOp) := by
          rw [parityOp_comm_extI, end_mul_neg]; simp only [mul_assoc]

lemma parityOp_comm_extAdjoint_dU (n k : ℕ) :
    parityOp * extAdjoint (dU n k) = -(extAdjoint (dU n k) * parityOp) := by
  have hp : extAdjoint (parityOp (ι := PhiU n k)) = parityOp := by
    refine extAdjoint_unique fun u v => ?_
    simp only [extInner, parityOp, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [star_mul', star_pow, star_neg, star_one]; ring
  have h := congrArg extAdjoint (parityOp_comm_dU n k)
  rw [extAdjoint_mul, extAdjoint_neg, extAdjoint_mul, hp] at h
  have hneg := congrArg Neg.neg h
  simpa only [neg_neg] using hneg.symm

lemma parityOp_comm_lRepU {n k : ℕ} (A : SoMat n) :
    parityOp * lRepU (n := n) (k := k) A = lRepU (n := n) (k := k) A * parityOp := by
  unfold lRepU
  rw [end_mul_neg, end_neg_mul]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  calc parityOp * (extE a * extI b)
      = (parityOp * extE a) * extI b := by rw [mul_assoc]
    _ = -(extE a * (parityOp * extI b)) := by rw [parityOp_comm_extE, end_neg_mul, mul_assoc]
    _ = extE a * extI b * parityOp := by rw [parityOp_comm_extI, end_mul_neg, neg_neg, mul_assoc]

/-- **Koszul tensor isomorphism** `ExtSpace (MIdx n k) ≃ₗ[ℂ] Module.End ℂ (ExtSpace (PhiU n k))`. -/
noncomputable def koszulEquiv (n k : ℕ) :
    ExtSpace (MIdx n k) ≃ₗ[ℂ] Module.End ℂ (ExtSpace (PhiU n k)) where
  toFun v :=
    { toFun := fun w S => ∑ T : Finset (PhiU n k), koszulSign S T * v (mkMIdx S T) * w T
      map_add' := fun w₁ w₂ => by
        ext S; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        ext S; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => by ring }
  invFun L := fun X => koszulSign (posPart X) (negPart X) * L (extBasisVec (negPart X)) (posPart X)
  map_add' v₁ v₂ := by
    refine LinearMap.ext fun w => funext fun S => ?_
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => by ring
  map_smul' c v := by
    refine LinearMap.ext fun w => funext fun S => ?_
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  left_inv v := by
    ext X
    simp only [LinearMap.coe_mk, AddHom.coe_mk, extBasisVec]
    rw [Finset.sum_eq_single (negPart X)]
    · simp only [Pi.single_eq_same, mul_one, mkMIdx_posPart_negPart]
      rw [← mul_assoc, koszulSign_sq, one_mul]
    · intro T _ hT; simp [Pi.single_eq_of_ne (M := fun _ => ℂ) hT]
    · intro h; exact (h (Finset.mem_univ _)).elim
  right_inv L := by
    refine LinearMap.ext fun w => funext fun S => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, posPart_mkMIdx, negPart_mkMIdx]
    have h1 : ∀ T : Finset (PhiU n k),
        koszulSign S T * (koszulSign S T * L (extBasisVec T) S) * w T =
        w T * L (extBasisVec T) S := fun T => by
      rw [← mul_assoc (koszulSign S T), koszulSign_sq, one_mul, mul_comm]
    simp_rw [h1]
    have hw := eq_sum_extBasisVec w
    conv_rhs => rw [hw]
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]

lemma koszulEquiv_apply_basis {n k : ℕ} (v : ExtSpace (MIdx n k)) (S T : Finset (PhiU n k)) :
    (koszulEquiv n k v (extBasisVec T)) S = koszulSign S T * v (mkMIdx S T) := by
  simp only [koszulEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, extBasisVec]
  rw [Finset.sum_eq_single T]
  · simp
  · intro T' _ hT'; simp [Pi.single_eq_of_ne (M := fun _ => ℂ) hT']
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma end_ext_on_extBasisVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L₁ L₂ : Module.End ℂ (ExtSpace ι)}
    (h : ∀ S T : Finset ι, (L₁ (extBasisVec T)) S = (L₂ (extBasisVec T)) S) : L₁ = L₂ := by
  refine LinearMap.ext fun w => funext fun S => ?_
  rw [eq_sum_extBasisVec w, map_sum, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun T _ => by rw [h S T]

lemma extE_extBasisVec {ι : Type*} [Fintype ι] [LinearOrder ι] (a : ι) (T : Finset ι) :
    extE a (extBasisVec T) = if a ∉ T then extSign a T • extBasisVec (insert a T) else 0 := by
  ext T'
  simp only [extE, extBasisVec, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases ha : a ∉ T
  · simp only [ha, not_false_eq_true, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    by_cases h1 : a ∈ T'
    · simp only [h1, ↓reduceIte]
      by_cases h2 : T'.erase a = T
      · have hT' : T' = insert a T := by rw [← h2, Finset.insert_erase h1]
        subst hT'
        simp [Finset.erase_insert ha, extSign_insert_self]
      · have hne : T' ≠ insert a T := fun h => h2 (by rw [h, Finset.erase_insert ha])
        simp [Pi.single_eq_of_ne (M := fun _ => ℂ) h2, Pi.single_eq_of_ne (M := fun _ => ℂ) hne]
    · have hne : T' ≠ insert a T := fun h => h1 (by rw [h]; exact Finset.mem_insert_self a T)
      simp [h1, Pi.single_eq_of_ne (M := fun _ => ℂ) hne]
  · push Not at ha
    simp only [ha, not_true_eq_false, ↓reduceIte, Pi.zero_apply]
    split_ifs with h1
    · have hne : T'.erase a ≠ T := fun h => Finset.notMem_erase a T' (h ▸ ha)
      simp [Pi.single_eq_of_ne (M := fun _ => ℂ) hne]
    · rfl

lemma extI_extBasisVec {ι : Type*} [Fintype ι] [LinearOrder ι] (a : ι) (T : Finset ι) :
    extI a (extBasisVec T) = if a ∈ T then extSign a T • extBasisVec (T.erase a) else 0 := by
  ext T'
  simp only [extI, extBasisVec, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases ha : a ∈ T
  · simp only [ha, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    by_cases h1 : a ∈ T'
    · have hne : T' ≠ T.erase a := fun h => Finset.notMem_erase a T (h ▸ h1)
      simp [h1, Pi.single_eq_of_ne (M := fun _ => ℂ) hne]
    · simp only [h1, not_false_eq_true, ↓reduceIte]
      by_cases h2 : insert a T' = T
      · have hT' : T' = T.erase a := by rw [← h2, Finset.erase_insert h1]
        subst hT'
        simp [Finset.insert_erase ha, extSign_erase_self]
      · have hne : T' ≠ T.erase a := fun h => h2 (by rw [h, Finset.insert_erase ha])
        simp [Pi.single_eq_of_ne (M := fun _ => ℂ) h2, Pi.single_eq_of_ne (M := fun _ => ℂ) hne]
  · simp only [ha, ↓reduceIte, Pi.zero_apply]
    split_ifs with h1
    · rfl
    · have hne : insert a T' ≠ T := fun h => ha (h ▸ Finset.mem_insert_self a T')
      simp [Pi.single_eq_of_ne (M := fun _ => ℂ) hne]

lemma extE_extBasisVec_phiU {n k : ℕ} (a : PhiU n k) (T : Finset (PhiU n k)) :
    extE a (extBasisVec T) = if a ∉ T then extSign a T • extBasisVec (insert a T) else 0 := by
  convert extE_extBasisVec a T

lemma extI_extBasisVec_phiU {n k : ℕ} (a : PhiU n k) (T : Finset (PhiU n k)) :
    extI a (extBasisVec T) = if a ∈ T then extSign a T • extBasisVec (T.erase a) else 0 := by
  convert extI_extBasisVec a T

lemma koszulEquiv_eP {n k : ℕ} (a : PhiU n k) (v : ExtSpace (MIdx n k)) :
    koszulEquiv n k (eP a v) = extE a * koszulEquiv n k v := by
  refine end_ext_on_extBasisVec fun S T => ?_
  rw [koszulEquiv_apply_basis, Module.End.mul_apply]
  simp only [eP, extE, LinearMap.coe_mk, AddHom.coe_mk, mem_mkMIdx_pos, mkMIdx_erase_pos]
  split_ifs with ha
  · rw [koszulEquiv_apply_basis, extSign_pos_mkMIdx, koszulSign_erase_left ha T]
    have hsq : (-1 : ℂ) ^ (T.filter (· < a)).card * (-1 : ℂ) ^ (T.filter (· < a)).card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hcalc : (-1 : ℂ) ^ (T.filter (· < a)).card * koszulSign (S.erase a) T *
          (extSign a S * (-1 : ℂ) ^ (T.filter (· < a)).card * v (mkMIdx (S.erase a) T)) =
        extSign a S * (koszulSign (S.erase a) T * v (mkMIdx (S.erase a) T)) := by
      calc (-1 : ℂ) ^ (T.filter (· < a)).card * koszulSign (S.erase a) T *
            (extSign a S * (-1 : ℂ) ^ (T.filter (· < a)).card * v (mkMIdx (S.erase a) T))
          = ((-1 : ℂ) ^ (T.filter (· < a)).card * (-1 : ℂ) ^ (T.filter (· < a)).card) *
            (extSign a S * (koszulSign (S.erase a) T * v (mkMIdx (S.erase a) T))) := by ring
        _ = extSign a S * (koszulSign (S.erase a) T * v (mkMIdx (S.erase a) T)) := by rw [hsq, one_mul]
    convert hcalc
  · ring

lemma koszulEquiv_iP {n k : ℕ} (a : PhiU n k) (v : ExtSpace (MIdx n k)) :
    koszulEquiv n k (iP a v) = extI a * koszulEquiv n k v := by
  refine end_ext_on_extBasisVec fun S T => ?_
  rw [koszulEquiv_apply_basis, Module.End.mul_apply]
  simp only [iP, extI, LinearMap.coe_mk, AddHom.coe_mk, mem_mkMIdx_pos, mkMIdx_insert_pos]
  split_ifs with ha
  · ring
  · rw [koszulEquiv_apply_basis, extSign_pos_mkMIdx]
    have hcalc : koszulSign S T * (extSign a S * (-1 : ℂ) ^ (T.filter (· < a)).card * v (mkMIdx (insert a S) T)) =
        extSign a S * (koszulSign (insert a S) T * v (mkMIdx (insert a S) T)) := by
      rw [koszulSign_insert_left ha T]; ring
    convert hcalc

lemma koszulEquiv_eM {n k : ℕ} (b : PhiU n k) (v : ExtSpace (MIdx n k)) :
    koszulEquiv n k (eM b v) = parityOp * koszulEquiv n k v * extI b := by
  refine end_ext_on_extBasisVec fun S T => ?_
  rw [koszulEquiv_apply_basis]
  simp only [Module.End.mul_apply, extI_extBasisVec_phiU, eM, extE, LinearMap.coe_mk, AddHom.coe_mk,
    mem_mkMIdx_neg, mkMIdx_erase_neg]
  split_ifs with hb
  · rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
    simp only [parityOp, LinearMap.coe_mk, AddHom.coe_mk, koszulEquiv_apply_basis]
    rw [extSign_neg_mkMIdx, koszulSign_erase_right S hb]
    have hcard : (-1 : ℂ) ^ (S.filter (b < ·)).card * (-1 : ℂ) ^ (S.filter (· ≤ b)).card =
        (-1 : ℂ) ^ S.card := by
      rw [← pow_add, add_comm, card_filter_le_add_gt]
    calc (-1 : ℂ) ^ (S.filter (b < ·)).card * koszulSign S (T.erase b) *
          ((-1 : ℂ) ^ (S.filter (· ≤ b)).card * extSign b T * v (mkMIdx S (T.erase b)))
        = ((-1 : ℂ) ^ (S.filter (b < ·)).card * (-1 : ℂ) ^ (S.filter (· ≤ b)).card) *
          (extSign b T * (koszulSign S (T.erase b) * v (mkMIdx S (T.erase b)))) := by ring
      _ = extSign b T * ((-1 : ℂ) ^ S.card * (koszulSign S (T.erase b) * v (mkMIdx S (T.erase b)))) := by
          rw [hcard]; ring
  · simp

lemma koszulEquiv_iM {n k : ℕ} (b : PhiU n k) (v : ExtSpace (MIdx n k)) :
    koszulEquiv n k (iM b v) = parityOp * koszulEquiv n k v * extE b := by
  refine end_ext_on_extBasisVec fun S T => ?_
  rw [koszulEquiv_apply_basis]
  simp only [Module.End.mul_apply, extE_extBasisVec_phiU, iM, extI, LinearMap.coe_mk, AddHom.coe_mk,
    mem_mkMIdx_neg, mkMIdx_insert_neg]
  split_ifs with hb
  · simp
  · rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
    simp only [parityOp, LinearMap.coe_mk, AddHom.coe_mk, koszulEquiv_apply_basis]
    rw [extSign_neg_mkMIdx, koszulSign_insert_right S hb]
    have hcard : (-1 : ℂ) ^ (S.filter (· ≤ b)).card * (-1 : ℂ) ^ (S.filter (b < ·)).card =
        (-1 : ℂ) ^ S.card := by
      rw [← pow_add, card_filter_le_add_gt]
    have hsq : (-1 : ℂ) ^ (S.filter (b < ·)).card * (-1 : ℂ) ^ (S.filter (b < ·)).card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc koszulSign S T * ((-1 : ℂ) ^ (S.filter (· ≤ b)).card * extSign b T * v (mkMIdx S (insert b T)))
        = 1 * (koszulSign S T * ((-1 : ℂ) ^ (S.filter (· ≤ b)).card * extSign b T * v (mkMIdx S (insert b T)))) := by ring
      _ = ((-1 : ℂ) ^ (S.filter (b < ·)).card * (-1 : ℂ) ^ (S.filter (b < ·)).card) *
          (koszulSign S T * ((-1 : ℂ) ^ (S.filter (· ≤ b)).card * extSign b T * v (mkMIdx S (insert b T)))) := by rw [hsq]
      _ = ((-1 : ℂ) ^ (S.filter (· ≤ b)).card * (-1 : ℂ) ^ (S.filter (b < ·)).card) *
          ((-1 : ℂ) ^ (S.filter (b < ·)).card * koszulSign S T * extSign b T * v (mkMIdx S (insert b T))) := by ring
      _ = extSign b T * ((-1 : ℂ) ^ S.card * ((-1 : ℂ) ^ (S.filter (b < ·)).card * koszulSign S T *
            v (mkMIdx S (insert b T)))) := by rw [hcard]; ring

lemma koszulEquiv_eM_iM {n k : ℕ} (a b : PhiU n k) (v : ExtSpace (MIdx n k)) :
    koszulEquiv n k ((eM b * iM a) v) = koszulEquiv n k v * (extE a * extI b) := by
  rw [Module.End.mul_apply, koszulEquiv_eM, koszulEquiv_iM]
  calc parityOp * (parityOp * koszulEquiv n k v * extE a) * extI b
      = (parityOp * parityOp) * koszulEquiv n k v * (extE a * extI b) := by simp only [mul_assoc]
    _ = koszulEquiv n k v * (extE a * extI b) := by rw [parityOp_mul_self, one_mul]

/-- `koszulEquiv` intertwines `lActionMat A` (for `A ∈ l`) with the commutator `[lRepU A, ·]`. -/
lemma koszulEquiv_lActionMat {n k : ℕ} {A : SoMat n}
    (_hA : IsSoMat A) (hAz : soBracket (zMat n k) A = 0) (v : ExtSpace (MIdx n k)) :
    koszulEquiv n k (lActionMat (n := n) (k := k) A v) =
      lRepU A * koszulEquiv n k v - koszulEquiv n k v * lRepU A := by
  have hPN : ∀ a b : PhiU n k,
      soForm (soBracket A (basisMat (MIdx.pos a))) (dualMat (MIdx.neg b)) = 0 := by
    intro a b; by_contra h
    -- Direct check via `soBracket_zMat_basisMat` and `soBracket_zMat_dualMat`:
    have h1 : ((zWeight n k a.1 : ℝ) + (zWeight n k b.1 : ℝ)) *
        soForm (soBracket A (basisMat (MIdx.pos a))) (dualMat (MIdx.neg b)) = 0 := by
      have hbr : soForm (soBracket (zMat n k) (soBracket A (basisMat (MIdx.pos a)))) (dualMat (MIdx.neg b)) +
          soForm (soBracket A (basisMat (MIdx.pos a))) (soBracket (zMat n k) (dualMat (MIdx.neg b))) = 0 := by
        rw [soForm_bracket, soForm_symm (zMat n k), soForm_bracket,
          soBracket_skew (dualMat (MIdx.neg b)) (zMat n k), soForm_neg_right, neg_add_cancel]
      rw [soBracket_zMat_of_comm hAz (soBracket_zMat_basisMat (MIdx.pos a)),
        soBracket_zMat_dualMat (MIdx.neg b), signedW, signedW, neg_neg,
        soForm_smul_left, soForm_smul_right] at hbr
      linarith
    have ha : (0 : ℝ) < (zWeight n k a.1 : ℝ) := by exact_mod_cast a.2
    have hb : (0 : ℝ) < (zWeight n k b.1 : ℝ) := by exact_mod_cast b.2
    exact h ((mul_eq_zero.mp h1).resolve_left (by linarith))
  have hNP : ∀ a b : PhiU n k,
      soForm (soBracket A (basisMat (MIdx.neg a))) (dualMat (MIdx.pos b)) = 0 := by
    intro a b; by_contra h
    have h1 : (-(zWeight n k a.1 : ℝ) - (zWeight n k b.1 : ℝ)) *
        soForm (soBracket A (basisMat (MIdx.neg a))) (dualMat (MIdx.pos b)) = 0 := by
      have hbr : soForm (soBracket (zMat n k) (soBracket A (basisMat (MIdx.neg a)))) (dualMat (MIdx.pos b)) +
          soForm (soBracket A (basisMat (MIdx.neg a))) (soBracket (zMat n k) (dualMat (MIdx.pos b))) = 0 := by
        rw [soForm_bracket, soForm_symm (zMat n k), soForm_bracket,
          soBracket_skew (dualMat (MIdx.pos b)) (zMat n k), soForm_neg_right, neg_add_cancel]
      rw [soBracket_zMat_of_comm hAz (soBracket_zMat_basisMat (MIdx.neg a)),
        soBracket_zMat_dualMat (MIdx.pos b), signedW, signedW,
        soForm_smul_left, soForm_smul_right] at hbr
      linarith
    have ha : (0 : ℝ) < (zWeight n k a.1 : ℝ) := by exact_mod_cast a.2
    have hb : (0 : ℝ) < (zWeight n k b.1 : ℝ) := by exact_mod_cast b.2
    exact h ((mul_eq_zero.mp h1).resolve_left (by linarith))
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
    simp_rw [hPN, hNP, hNN, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, add_zero, zero_add]
    have hsw : (∑ a : PhiU n k, ∑ b : PhiU n k,
          ((-M b a : ℝ) : ℂ) • (extE (MIdx.neg a) * extI (MIdx.neg b))) =
        ∑ a : PhiU n k, ∑ b : PhiU n k, -(((M a b : ℝ) : ℂ) • (eM b * iM a)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.ofReal_neg, end_neg_smul]; rfl
    rw [hsw, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [end_smul_sub, sub_eq_add_neg]; rfl
  rw [hlA]
  simp only [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    map_neg, map_sum, map_smul, map_sub]
  have hterm : ∀ a b : PhiU n k,
      koszulEquiv n k ((eP a * iP b) v) - koszulEquiv n k ((eM b * iM a) v) =
      (extE a * extI b) * koszulEquiv n k v - koszulEquiv n k v * (extE a * extI b) := by
    intro a b
    rw [Module.End.mul_apply, koszulEquiv_eP, koszulEquiv_iP, koszulEquiv_eM_iM, mul_assoc]
  simp_rw [hterm, end_smul_sub, Finset.sum_sub_distrib, neg_sub]
  unfold lRepU
  rw [end_neg_mul, end_mul_neg, sub_neg_eq_add, neg_add_eq_sub]
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  rfl

/-- Positive-sector differential `dPos` on `ExtSpace (MIdx n k)`. -/
noncomputable def dPos (n k : ℕ) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  (-(1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
    ((fConst a b c : ℝ) : ℂ) • (eP a * eP b * iP c)

/-- Negative-sector differential `dNeg` on `ExtSpace (MIdx n k)`. -/
noncomputable def dNeg (n k : ℕ) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  ((1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
    ((fConst a b c : ℝ) : ℂ) • (eM a * eM b * iM c)

/-- Uncoupled differential `d0 = dPos + dNeg` (the `posWeight`-preserving part of `dUnscaled`). -/
noncomputable def d0 (n k : ℕ) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  dPos n k + dNeg n k

/-- Uncoupled Laplacian `Δ0 = d0 * d0† + d0† * d0`. -/
noncomputable def laplacian0 (n k : ℕ) : Module.End ℂ (ExtSpace (MIdx n k)) :=
  d0 n k * extAdjoint (d0 n k) + extAdjoint (d0 n k) * d0 n k

lemma extAdjoint_dPos (n k : ℕ) :
    extAdjoint (dPos n k) =
      (-(1 / 2 : ℂ)) • ∑ p : PhiU n k, ∑ q : PhiU n k, ∑ r : PhiU n k,
        ((fConst p q r : ℝ) : ℂ) • (eP r * iP q * iP p) := by
  unfold dPos
  rw [extAdjoint_smul, star_neg_half]
  refine congrArg ((-(1 / 2 : ℂ)) • ·) ?_
  simp_rw [extAdjoint_sum, extAdjoint_smul, extAdjoint_mul, eP, iP, extAdjoint_extE, extAdjoint_extI,
    Complex.star_def, Complex.conj_ofReal, mul_assoc]

lemma extAdjoint_dNeg (n k : ℕ) :
    extAdjoint (dNeg n k) =
      ((1 / 2 : ℂ)) • ∑ p : PhiU n k, ∑ q : PhiU n k, ∑ r : PhiU n k,
        ((fConst p q r : ℝ) : ℂ) • (eM r * iM q * iM p) := by
  unfold dNeg
  have sh : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    simp only [Complex.star_def, map_div₀, map_one, map_ofNat]
  rw [extAdjoint_smul, sh]
  refine congrArg ((1 / 2 : ℂ) • ·) ?_
  simp_rw [extAdjoint_sum, extAdjoint_smul, extAdjoint_mul, eM, iM, extAdjoint_extE, extAdjoint_extI,
    Complex.star_def, Complex.conj_ofReal, mul_assoc]

lemma koszulEquiv_dPos {n k : ℕ} (v : ExtSpace (MIdx n k)) :
    koszulEquiv n k (dPos n k v) = dU n k * koszulEquiv n k v := by
  unfold dPos dU
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, smul_mul_assoc,
    Finset.sum_mul]
  refine congrArg ((-(1 / 2 : ℂ)) • ·) ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  refine congrArg (((fConst a b c : ℝ) : ℂ) • ·) ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, koszulEquiv_eP, koszulEquiv_eP, koszulEquiv_iP]
  simp only [mul_assoc]

lemma koszulEquiv_extAdjoint_dPos {n k : ℕ} (v : ExtSpace (MIdx n k)) :
    koszulEquiv n k (extAdjoint (dPos n k) v) = extAdjoint (dU n k) * koszulEquiv n k v := by
  rw [extAdjoint_dPos, extAdjoint_dU]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, smul_mul_assoc,
    Finset.sum_mul]
  refine congrArg ((-(1 / 2 : ℂ)) • ·) ?_
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => ?_
  refine congrArg (((fConst p q r : ℝ) : ℂ) • ·) ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, koszulEquiv_eP, koszulEquiv_iP, koszulEquiv_iP]
  simp only [mul_assoc]

lemma koszulEquiv_dNeg {n k : ℕ} (v : ExtSpace (MIdx n k)) :
    koszulEquiv n k (dNeg n k v) = -(parityOp * koszulEquiv n k v * extAdjoint (dU n k)) := by
  unfold dNeg
  rw [extAdjoint_dU]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, mul_smul_comm,
    Finset.mul_sum, ← neg_smul, neg_neg]
  refine congrArg ((1 / 2 : ℂ) • ·) ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  refine congrArg (((fConst a b c : ℝ) : ℂ) • ·) ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, koszulEquiv_eM, koszulEquiv_eM, koszulEquiv_iM]
  calc parityOp * (parityOp * (parityOp * koszulEquiv n k v * extE c) * extI b) * extI a
      = parityOp * ((parityOp * parityOp) * koszulEquiv n k v) * (extE c * extI b * extI a) := by
          simp only [mul_assoc]
    _ = parityOp * koszulEquiv n k v * (extE c * extI b * extI a) := by
          rw [parityOp_mul_self, one_mul]

lemma koszulEquiv_extAdjoint_dNeg {n k : ℕ} (v : ExtSpace (MIdx n k)) :
    koszulEquiv n k (extAdjoint (dNeg n k) v) = -(parityOp * koszulEquiv n k v * dU n k) := by
  rw [extAdjoint_dNeg]
  unfold dU
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, mul_smul_comm,
    Finset.mul_sum, ← neg_smul, neg_neg]
  refine congrArg ((1 / 2 : ℂ) • ·) ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  refine congrArg (((fConst a b c : ℝ) : ℂ) • ·) ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, koszulEquiv_eM, koszulEquiv_iM, koszulEquiv_iM]
  calc parityOp * (parityOp * (parityOp * koszulEquiv n k v * extE a) * extE b) * extI c
      = parityOp * ((parityOp * parityOp) * koszulEquiv n k v) * (extE a * extE b * extI c) := by
          simp only [mul_assoc]
    _ = parityOp * koszulEquiv n k v * (extE a * extE b * extI c) := by
          rw [parityOp_mul_self, one_mul]

lemma koszulEquiv_laplacian0 {n k : ℕ} (v : ExtSpace (MIdx n k)) :
    koszulEquiv n k (laplacian0 n k v) =
      laplacianU n k * koszulEquiv n k v + koszulEquiv n k v * laplacianU n k := by
  have hd_par : dU n k * parityOp = -(parityOp * dU n k) := by
    have h := congrArg Neg.neg (parityOp_comm_dU n k)
    simpa only [neg_neg] using h.symm
  have hdT_par : extAdjoint (dU n k) * parityOp = -(parityOp * extAdjoint (dU n k)) := by
    have h := congrArg Neg.neg (parityOp_comm_extAdjoint_dU n k)
    simpa only [neg_neg] using h.symm
  have h1 : koszulEquiv n k (d0 n k (extAdjoint (d0 n k) v)) =
      dU n k * extAdjoint (dU n k) * koszulEquiv n k v +
      koszulEquiv n k v * (dU n k * extAdjoint (dU n k)) +
      (parityOp * dU n k * koszulEquiv n k v * dU n k -
       parityOp * extAdjoint (dU n k) * koszulEquiv n k v * extAdjoint (dU n k)) := by
    simp only [d0, extAdjoint_add, LinearMap.add_apply, map_add, koszulEquiv_dPos, koszulEquiv_dNeg,
      koszulEquiv_extAdjoint_dPos, koszulEquiv_extAdjoint_dNeg]
    have hc1 : dU n k * -(parityOp * koszulEquiv n k v * dU n k) =
        parityOp * dU n k * koszulEquiv n k v * dU n k := by
      rw [end_mul_neg, ← mul_assoc, ← mul_assoc, hd_par, end_neg_mul, end_neg_mul, neg_neg]
    have hc3 : -(parityOp * -(parityOp * koszulEquiv n k v * dU n k) * extAdjoint (dU n k)) =
        koszulEquiv n k v * (dU n k * extAdjoint (dU n k)) := by
      rw [end_mul_neg, end_neg_mul, neg_neg]
      calc parityOp * (parityOp * koszulEquiv n k v * dU n k) * extAdjoint (dU n k)
          = (parityOp * parityOp) * koszulEquiv n k v * (dU n k * extAdjoint (dU n k)) := by
              simp only [mul_assoc]
        _ = koszulEquiv n k v * (dU n k * extAdjoint (dU n k)) := by
              rw [parityOp_mul_self, one_mul]
    rw [hc1, hc3]
    simp only [mul_assoc]; abel
  have h2 : koszulEquiv n k (extAdjoint (d0 n k) (d0 n k v)) =
      extAdjoint (dU n k) * dU n k * koszulEquiv n k v +
      koszulEquiv n k v * (extAdjoint (dU n k) * dU n k) +
      (parityOp * extAdjoint (dU n k) * koszulEquiv n k v * extAdjoint (dU n k) -
       parityOp * dU n k * koszulEquiv n k v * dU n k) := by
    simp only [d0, extAdjoint_add, LinearMap.add_apply, map_add, koszulEquiv_dPos, koszulEquiv_dNeg,
      koszulEquiv_extAdjoint_dPos, koszulEquiv_extAdjoint_dNeg]
    have hc1 : extAdjoint (dU n k) * -(parityOp * koszulEquiv n k v * extAdjoint (dU n k)) =
        parityOp * extAdjoint (dU n k) * koszulEquiv n k v * extAdjoint (dU n k) := by
      rw [end_mul_neg, ← mul_assoc, ← mul_assoc, hdT_par, end_neg_mul, end_neg_mul, neg_neg]
    have hc3 : -(parityOp * -(parityOp * koszulEquiv n k v * extAdjoint (dU n k)) * dU n k) =
        koszulEquiv n k v * (extAdjoint (dU n k) * dU n k) := by
      rw [end_mul_neg, end_neg_mul, neg_neg]
      calc parityOp * (parityOp * koszulEquiv n k v * extAdjoint (dU n k)) * dU n k
          = (parityOp * parityOp) * koszulEquiv n k v * (extAdjoint (dU n k) * dU n k) := by
              simp only [mul_assoc]
        _ = koszulEquiv n k v * (extAdjoint (dU n k) * dU n k) := by
              rw [parityOp_mul_self, one_mul]
    rw [hc1, hc3]
    simp only [mul_assoc]; abel
  unfold laplacian0 laplacianU
  simp only [LinearMap.add_apply, Module.End.mul_apply, map_add]
  rw [h1, h2, add_mul, mul_add]
  abel

lemma d0_sq {n k : ℕ} (v : ExtSpace (MIdx n k)) : d0 n k (d0 n k v) = 0 := by
  apply (koszulEquiv n k).injective
  rw [map_zero]
  simp only [d0, LinearMap.add_apply, map_add, koszulEquiv_dPos, koszulEquiv_dNeg]
  have h1 : dU n k * (dU n k * koszulEquiv n k v) = 0 := by
    rw [← mul_assoc, dU_sq, zero_mul]
  have h2 : -(parityOp * -(parityOp * koszulEquiv n k v * extAdjoint (dU n k)) * extAdjoint (dU n k)) = 0 := by
    rw [end_mul_neg, end_neg_mul, neg_neg]
    calc parityOp * (parityOp * koszulEquiv n k v * extAdjoint (dU n k)) * extAdjoint (dU n k)
        = (parityOp * parityOp) * koszulEquiv n k v * (extAdjoint (dU n k) * extAdjoint (dU n k)) := by
            simp only [mul_assoc]
      _ = 0 := by rw [extAdjoint_dU_sq, mul_zero]
  have h3 : dU n k * -(parityOp * koszulEquiv n k v * extAdjoint (dU n k)) +
      -(parityOp * (dU n k * koszulEquiv n k v) * extAdjoint (dU n k)) = 0 := by
    have hd_par : dU n k * parityOp = -(parityOp * dU n k) := by
      have h := congrArg Neg.neg (parityOp_comm_dU n k)
      simpa only [neg_neg] using h.symm
    rw [end_mul_neg, ← mul_assoc, ← mul_assoc, hd_par, end_neg_mul, end_neg_mul, neg_neg]
    simp only [mul_assoc, add_neg_cancel]
  rw [h1, h2, zero_add, add_zero, add_comm]
  exact h3

lemma d0_preserves_inv {n k : ℕ} :
    (∀ v ∈ invSubspace n k, d0 n k v ∈ invSubspace n k) ∧
    (∀ v ∈ invSubspace n k, extAdjoint (d0 n k) v ∈ invSubspace n k) := by
  have hcomm : ∀ A : SoMat n, IsSoMat A → soBracket (zMat n k) A = 0 →
      soBracket (zMat n k) Aᵀ = 0 →
      lActionMat (n := n) (k := k) A * d0 n k = d0 n k * lActionMat A := by
    intro A hA hAz hATz
    refine LinearMap.ext fun v => (koszulEquiv n k).injective ?_
    have hd : lRepU (n := n) (k := k) A * dU n k = dU n k * lRepU A := comm_lRepU_dU hA hAz
    have hdT : lRepU (n := n) (k := k) A * extAdjoint (dU n k) = extAdjoint (dU n k) * lRepU A := by
      have h := congrArg extAdjoint (comm_lRepU_dU (isSoMat_transpose hA) hATz)
      rw [extAdjoint_mul, extAdjoint_mul, extAdjoint_lRepU, Matrix.transpose_transpose] at h
      exact h.symm
    have hp := parityOp_comm_lRepU (n := n) (k := k) A
    simp only [Module.End.mul_apply, d0, LinearMap.add_apply, map_add,
      koszulEquiv_lActionMat hA hAz, koszulEquiv_dPos, koszulEquiv_dNeg]
    set T := koszulEquiv n k v
    have hPos_eq :
        lRepU A * (dU n k * T) - dU n k * T * lRepU A =
        dU n k * (lRepU A * T - T * lRepU A) := by
      rw [end_mul_sub, ← mul_assoc, hd, mul_assoc, mul_assoc]
    have hNeg_eq :
        lRepU A * -(parityOp * T * extAdjoint (dU n k)) -
        -(parityOp * T * extAdjoint (dU n k)) * lRepU A =
        -(parityOp * (lRepU A * T - T * lRepU A) * extAdjoint (dU n k)) := by
      rw [end_mul_neg, end_neg_mul, end_mul_sub, end_sub_mul, neg_sub]
      have h1 : lRepU A * (parityOp * T * extAdjoint (dU n k)) =
          parityOp * (lRepU A * T) * extAdjoint (dU n k) := by
        calc lRepU A * (parityOp * T * extAdjoint (dU n k))
            = (lRepU A * parityOp) * T * extAdjoint (dU n k) := by simp only [mul_assoc]
          _ = (parityOp * lRepU A) * T * extAdjoint (dU n k) := by rw [hp]
          _ = parityOp * (lRepU A * T) * extAdjoint (dU n k) := by simp only [mul_assoc]
      have h2 : parityOp * T * extAdjoint (dU n k) * lRepU A =
          parityOp * (T * lRepU A) * extAdjoint (dU n k) := by
        calc parityOp * T * extAdjoint (dU n k) * lRepU A
            = parityOp * T * (extAdjoint (dU n k) * lRepU A) := by simp only [mul_assoc]
          _ = parityOp * T * (lRepU A * extAdjoint (dU n k)) := by rw [hdT]
          _ = parityOp * (T * lRepU A) * extAdjoint (dU n k) := by simp only [mul_assoc]
      rw [h1, h2]; abel
    rw [hPos_eq, hNeg_eq]
  refine preserves_invSubspace_of_comm (d0 n k) ?_ ?_ ?_
  · intro i
    exact hcomm (cartanMat i) (isSoMat_cartanMat i) (soBracket_zMat_cartan n k i)
      (by rw [cartanMat_transpose]; exact soBracket_zMat_cartan n k i)
  · intro β
    exact hcomm (rootMat β.1) (isSoMat_rootMat β.1)
      (by rw [soBracket_zMat_root, β.2, Nat.cast_zero, zero_smul])
      (by rw [soBracket_zMat_rootT, β.2, Nat.cast_zero, neg_zero, zero_smul])
  · intro β
    exact hcomm (rootMat β.1)ᵀ (isSoMat_transpose (isSoMat_rootMat β.1))
      (by rw [soBracket_zMat_rootT, β.2, Nat.cast_zero, neg_zero, zero_smul])
      (by rw [Matrix.transpose_transpose, soBracket_zMat_root, β.2, Nat.cast_zero, zero_smul])

lemma d0_maps_deg {n k : ℕ} (r : ℕ) {v : ExtSpace (MIdx n k)} (hv : v ∈ degSubspace r) :
    d0 n k v ∈ degSubspace (r + 1) := by
  have hterm : ∀ x y z : MIdx n k, (extE x * extE y * extI z) v ∈ degSubspace (r + 1) := by
    intro x y z
    cases r with
    | zero =>
      rw [Module.End.mul_apply, extI_deg_zero z hv, map_zero]; exact Submodule.zero_mem _
    | succ r =>
      rw [mul_assoc, Module.End.mul_apply, Module.End.mul_apply]
      exact extE_maps_deg x (r + 1) (extE_maps_deg y r (extI_maps_deg z r hv))
  simp only [d0, dPos, dNeg, eP, eM, iP, iM, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply]
  refine Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hterm _ _ _)))
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hterm _ _ _)))

lemma extAdjoint_d0_maps_deg {n k : ℕ} (r : ℕ) {v : ExtSpace (MIdx n k)}
    (hv : v ∈ degSubspace (r + 1)) : extAdjoint (d0 n k) v ∈ degSubspace r := by
  have hterm : ∀ x y z : MIdx n k, (extE z * extI y * extI x) v ∈ degSubspace r := by
    intro x y z
    cases r with
    | zero =>
      rw [Module.End.mul_apply, Module.End.mul_apply]
      have h1 : extI x v ∈ degSubspace 0 := extI_maps_deg x 0 hv
      rw [extI_deg_zero y h1, map_zero]; exact Submodule.zero_mem _
    | succ r =>
      rw [Module.End.mul_apply, Module.End.mul_apply]
      exact extE_maps_deg z r (extI_maps_deg y r (extI_maps_deg x (r + 1) hv))
  rw [d0, extAdjoint_add, extAdjoint_dPos, extAdjoint_dNeg]
  simp only [eP, eM, iP, iM, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  refine Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ =>
      Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (hterm _ _ _)))
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ =>
      Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (hterm _ _ _)))

lemma extAdjoint_d0_deg_zero {n k : ℕ} {v : ExtSpace (MIdx n k)} (hv : v ∈ degSubspace 0) :
    extAdjoint (d0 n k) v = 0 := by
  rw [d0, extAdjoint_add, extAdjoint_dPos, extAdjoint_dNeg]
  simp only [eP, eM, iP, iM, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  have h1 : ∀ x y z : MIdx n k, (extE z * extI y * extI x) v = 0 := fun x y z => by
    rw [Module.End.mul_apply, extI_deg_zero x hv, map_zero]
  simp [h1]

lemma laplacian0_eq_laplacianPos_add_laplacianNeg (n k : ℕ) :
    laplacian0 n k =
      (dPos n k * extAdjoint (dPos n k) + extAdjoint (dPos n k) * dPos n k) +
      (dNeg n k * extAdjoint (dNeg n k) + extAdjoint (dNeg n k) * dNeg n k) := by
  refine LinearMap.ext fun v => (koszulEquiv n k).injective ?_
  rw [koszulEquiv_laplacian0]
  simp only [LinearMap.add_apply, Module.End.mul_apply, map_add, koszulEquiv_dPos, koszulEquiv_dNeg,
    koszulEquiv_extAdjoint_dPos, koszulEquiv_extAdjoint_dNeg]
  have hN1 : -(parityOp * -(parityOp * koszulEquiv n k v * dU n k) * extAdjoint (dU n k)) =
      koszulEquiv n k v * (dU n k * extAdjoint (dU n k)) := by
    rw [end_mul_neg, end_neg_mul, neg_neg]
    calc parityOp * (parityOp * koszulEquiv n k v * dU n k) * extAdjoint (dU n k)
        = (parityOp * parityOp) * koszulEquiv n k v * (dU n k * extAdjoint (dU n k)) := by
            simp only [mul_assoc]
      _ = koszulEquiv n k v * (dU n k * extAdjoint (dU n k)) := by rw [parityOp_mul_self, one_mul]
  have hN2 : -(parityOp * -(parityOp * koszulEquiv n k v * extAdjoint (dU n k)) * dU n k) =
      koszulEquiv n k v * (extAdjoint (dU n k) * dU n k) := by
    rw [end_mul_neg, end_neg_mul, neg_neg]
    calc parityOp * (parityOp * koszulEquiv n k v * extAdjoint (dU n k)) * dU n k
        = (parityOp * parityOp) * koszulEquiv n k v * (extAdjoint (dU n k) * dU n k) := by
            simp only [mul_assoc]
      _ = koszulEquiv n k v * (extAdjoint (dU n k) * dU n k) := by rw [parityOp_mul_self, one_mul]
  rw [hN1, hN2]
  unfold laplacianU
  rw [add_mul, mul_add]
  simp only [mul_assoc]

/-- Harmonic characterization for `laplacian0`:
`laplacian0 v = 0 ↔ laplacianU * koszulEquiv v = 0 ∧ koszulEquiv v * laplacianU = 0`. -/
lemma ker_laplacian0_iff {n k : ℕ} (v : ExtSpace (MIdx n k)) :
    laplacian0 n k v = 0 ↔
      laplacianU n k * koszulEquiv n k v = 0 ∧ koszulEquiv n k v * laplacianU n k = 0 := by
  constructor
  · intro h0
    have hsplit : extInner v (laplacian0 n k v) =
        (extInner (extAdjoint (dPos n k) v) (extAdjoint (dPos n k) v) +
         extInner (dPos n k v) (dPos n k v)) +
        (extInner (extAdjoint (dNeg n k) v) (extAdjoint (dNeg n k) v) +
         extInner (dNeg n k v) (dNeg n k v)) := by
      rw [laplacian0_eq_laplacianPos_add_laplacianNeg]
      simp only [LinearMap.add_apply, Module.End.mul_apply, extInner_add_right]
      have h1 : extInner (extAdjoint (dPos n k) v) (extAdjoint (dPos n k) v) =
          extInner v (dPos n k (extAdjoint (dPos n k) v)) := by
        rw [extInner_adjoint, extAdjoint_adjoint]
      have h2 : extInner (dPos n k v) (dPos n k v) =
          extInner v (extAdjoint (dPos n k) (dPos n k v)) := extInner_adjoint _ _ _
      have h3 : extInner (extAdjoint (dNeg n k) v) (extAdjoint (dNeg n k) v) =
          extInner v (dNeg n k (extAdjoint (dNeg n k) v)) := by
        rw [extInner_adjoint, extAdjoint_adjoint]
      have h4 : extInner (dNeg n k v) (dNeg n k v) =
          extInner v (extAdjoint (dNeg n k) (dNeg n k v)) := extInner_adjoint _ _ _
      rw [h1, h2, h3, h4]
    rw [h0, extInner_zero_right] at hsplit
    have hnonneg : ∀ u : ExtSpace (MIdx n k), 0 ≤ (extInner u u).re := by
      intro u
      have hre_eq : (extInner u u).re =
          ∑ s : Finset (MIdx n k), ((u s).re * (u s).re + (u s).im * (u s).im) := by
        change Complex.reAddGroupHom (∑ s : Finset (MIdx n k), star (u s) * u s) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        change (star (u s) * u s).re = _
        simp [Complex.star_def, Complex.mul_re]
      rw [hre_eq]
      exact Finset.sum_nonneg fun s _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have him_zero : ∀ u : ExtSpace (MIdx n k), (extInner u u).im = 0 := by
      intro u
      have h := congrArg Complex.im (extInner_conj_symm u u)
      simp only [Complex.star_def, Complex.conj_im] at h; linarith
    have hre := congrArg Complex.re hsplit.symm
    simp only [Complex.add_re, Complex.zero_re] at hre
    have hzero_of_re : ∀ u : ExtSpace (MIdx n k), (extInner u u).re = 0 → u = 0 := fun u hu =>
      (extInner_self_eq_zero_iff u).mp (Complex.ext hu (him_zero u))
    have hp1 : extAdjoint (dPos n k) v = 0 := hzero_of_re _ (by
      linarith [hnonneg (extAdjoint (dPos n k) v), hnonneg (dPos n k v),
        hnonneg (extAdjoint (dNeg n k) v), hnonneg (dNeg n k v)])
    have hp2 : dPos n k v = 0 := hzero_of_re _ (by
      linarith [hnonneg (extAdjoint (dPos n k) v), hnonneg (dPos n k v),
        hnonneg (extAdjoint (dNeg n k) v), hnonneg (dNeg n k v)])
    have hn1 : extAdjoint (dNeg n k) v = 0 := hzero_of_re _ (by
      linarith [hnonneg (extAdjoint (dPos n k) v), hnonneg (dPos n k v),
        hnonneg (extAdjoint (dNeg n k) v), hnonneg (dNeg n k v)])
    have hn2 : dNeg n k v = 0 := hzero_of_re _ (by
      linarith [hnonneg (extAdjoint (dPos n k) v), hnonneg (dPos n k v),
        hnonneg (extAdjoint (dNeg n k) v), hnonneg (dNeg n k v)])
    have hP0 : (dPos n k * extAdjoint (dPos n k) + extAdjoint (dPos n k) * dPos n k) v = 0 := by
      simp [hp1, hp2]
    have hN0 : (dNeg n k * extAdjoint (dNeg n k) + extAdjoint (dNeg n k) * dNeg n k) v = 0 := by
      simp [hn1, hn2]
    constructor
    · have h := congrArg (koszulEquiv n k) hP0
      simp only [LinearMap.add_apply, Module.End.mul_apply, map_add, map_zero,
        koszulEquiv_dPos, koszulEquiv_extAdjoint_dPos] at h
      rw [laplacianU, add_mul, mul_assoc, mul_assoc]
      exact h
    · have h := congrArg (koszulEquiv n k) hN0
      simp only [LinearMap.add_apply, Module.End.mul_apply, map_add, map_zero,
        koszulEquiv_dNeg, koszulEquiv_extAdjoint_dNeg] at h
      have h1 : -(parityOp * -(parityOp * koszulEquiv n k v * dU n k) * extAdjoint (dU n k)) =
          koszulEquiv n k v * (dU n k * extAdjoint (dU n k)) := by
        rw [end_mul_neg, end_neg_mul, neg_neg]
        calc parityOp * (parityOp * koszulEquiv n k v * dU n k) * extAdjoint (dU n k)
            = (parityOp * parityOp) * koszulEquiv n k v * (dU n k * extAdjoint (dU n k)) := by
                simp only [mul_assoc]
          _ = koszulEquiv n k v * (dU n k * extAdjoint (dU n k)) := by rw [parityOp_mul_self, one_mul]
      have h2 : -(parityOp * -(parityOp * koszulEquiv n k v * extAdjoint (dU n k)) * dU n k) =
          koszulEquiv n k v * (extAdjoint (dU n k) * dU n k) := by
        rw [end_mul_neg, end_neg_mul, neg_neg]
        calc parityOp * (parityOp * koszulEquiv n k v * extAdjoint (dU n k)) * dU n k
            = (parityOp * parityOp) * koszulEquiv n k v * (extAdjoint (dU n k) * dU n k) := by
                simp only [mul_assoc]
          _ = koszulEquiv n k v * (extAdjoint (dU n k) * dU n k) := by rw [parityOp_mul_self, one_mul]
      rw [h1, h2] at h
      rw [laplacianU, mul_add]
      exact h
  · rintro ⟨h1, h2⟩
    apply (koszulEquiv n k).injective
    rw [koszulEquiv_laplacian0, h1, h2, add_zero, map_zero]

/-- Exact linear isomorphism identifying bidegree-`(p, q)` `l`-invariant `d0`-harmonics
with `homLSubspace n k p q`. -/
noncomputable def bideg_inv_ker_laplacian0_equiv (n k p q : ℕ) :
    ↥(invSubspace n k ⊓ bidegSubspace p q ⊓ LinearMap.ker (laplacian0 n k)) ≃ₗ[ℂ]
      homLSubspace n k p q := by
  have hmem : ∀ v : ExtSpace (MIdx n k),
      v ∈ invSubspace n k ⊓ bidegSubspace p q ⊓ LinearMap.ker (laplacian0 n k) ↔
      koszulEquiv n k v ∈ homLSubspace n k p q := by
    intro v
    simp only [Submodule.mem_inf, mem_invSubspace_iff, LinearMap.mem_ker, ker_laplacian0_iff]
    have hcomm_iff : ∀ A : SoMat n, IsSoMat A → soBracket (zMat n k) A = 0 →
        (lActionMat (n := n) (k := k) A v = 0 ↔
          lRepU A * koszulEquiv n k v = koszulEquiv n k v * lRepU A) := by
      intro A hA hAz
      constructor
      · intro h0
        have h := congrArg (koszulEquiv n k) h0
        rw [koszulEquiv_lActionMat hA hAz, map_zero] at h
        exact sub_eq_zero.mp h
      · intro hc
        apply (koszulEquiv n k).injective
        rw [koszulEquiv_lActionMat hA hAz, hc, sub_self, map_zero]
    have hbideg_iff : v ∈ bidegSubspace p q ↔
        ∀ S T : Finset (PhiU n k), (koszulEquiv n k v (extBasisVec T)) S ≠ 0 →
          S.card = p ∧ T.card = q := by
      constructor
      · intro hv S T hne
        rw [koszulEquiv_apply_basis] at hne
        have hv0 : v (mkMIdx S T) ≠ 0 := fun h0 => hne (by simp [h0])
        by_contra hnot
        have h1 : ((mkMIdx S T).filter (fun x => x.isPos)).card = S.card := card_filter_pos_mkMIdx S T
        have h2 : ((mkMIdx S T).filter (fun x => x.isNeg)).card = T.card := card_filter_neg_mkMIdx S T
        exact hv0 (hv (mkMIdx S T) (by rw [h1, h2]; exact not_and_or.mp hnot))
      · intro hv X hnot
        by_contra hX
        have hne : (koszulEquiv n k v (extBasisVec (negPart X))) (posPart X) ≠ 0 := by
          rw [koszulEquiv_apply_basis, mkMIdx_posPart_negPart]
          intro h0
          have hsq := congrArg (koszulSign (posPart X) (negPart X) * ·) h0
          rw [← mul_assoc, koszulSign_sq, one_mul, mul_zero] at hsq
          exact hX hsq
        have hpq := hv (posPart X) (negPart X) hne
        have h1 : (X.filter (fun x => x.isPos)).card = (posPart X).card := by
          conv_lhs => rw [← mkMIdx_posPart_negPart X]
          exact card_filter_pos_mkMIdx _ _
        have h2 : (X.filter (fun x => x.isNeg)).card = (negPart X).card := by
          conv_lhs => rw [← mkMIdx_posPart_negPart X]
          exact card_filter_neg_mkMIdx _ _
        rcases hnot with h | h
        · exact h (h1.trans hpq.1)
        · exact h (h2.trans hpq.2)
    constructor
    · rintro ⟨⟨⟨hH, hP, hM⟩, hbi⟩, ⟨hL1, hL2⟩⟩
      exact ⟨fun i => (hcomm_iff (cartanMat i) (isSoMat_cartanMat i) (soBracket_zMat_cartan n k i)).mp (hH i),
        fun β => (hcomm_iff (rootMat β.1) (isSoMat_rootMat β.1)
          (by rw [soBracket_zMat_root, β.2, Nat.cast_zero, zero_smul])).mp (hP β),
        fun β => (hcomm_iff (rootMat β.1)ᵀ (isSoMat_transpose (isSoMat_rootMat β.1))
          (by rw [soBracket_zMat_rootT, β.2, Nat.cast_zero, neg_zero, zero_smul])).mp (hM β),
        hL1, hL2, hbideg_iff.mp hbi⟩
    · rintro ⟨hH, hP, hM, hL1, hL2, hbi⟩
      exact ⟨⟨⟨fun i => (hcomm_iff (cartanMat i) (isSoMat_cartanMat i) (soBracket_zMat_cartan n k i)).mpr (hH i),
        fun β => (hcomm_iff (rootMat β.1) (isSoMat_rootMat β.1)
          (by rw [soBracket_zMat_root, β.2, Nat.cast_zero, zero_smul])).mpr (hP β),
        fun β => (hcomm_iff (rootMat β.1)ᵀ (isSoMat_transpose (isSoMat_rootMat β.1))
          (by rw [soBracket_zMat_rootT, β.2, Nat.cast_zero, neg_zero, zero_smul])).mpr (hM β)⟩,
        hbideg_iff.mpr hbi⟩, ⟨hL1, hL2⟩⟩
  exact
    { toFun := fun v => ⟨koszulEquiv n k v.1, (hmem v.1).mp v.2⟩
      invFun := fun T => ⟨(koszulEquiv n k).symm T.1,
        (hmem _).mpr (by simpa only [LinearEquiv.apply_symm_apply] using T.2)⟩
      left_inv := fun v => Subtype.ext ((koszulEquiv n k).symm_apply_apply v.1)
      right_inv := fun T => Subtype.ext ((koszulEquiv n k).apply_symm_apply T.1)
      map_add' := fun u v => Subtype.ext (map_add (koszulEquiv n k) u.1 v.1)
      map_smul' := fun c v => Subtype.ext (map_smul (koszulEquiv n k) c v.1) }

/-- `bidegProj p q` commutes with `laplacian0`! -/
lemma bidegProj_comm_laplacian0 {n k : ℕ} (p q : ℕ) (v : ExtSpace (MIdx n k)) :
    laplacian0 n k (bidegProj p q v) = bidegProj p q (laplacian0 n k v) := by
  -- Compute directly via `koszulEquiv` since `laplacianU` preserves `degSubspace`!
  apply (koszulEquiv n k).injective
  rw [koszulEquiv_laplacian0]
  have hkb : ∀ u : ExtSpace (MIdx n k), ∀ S T : Finset (PhiU n k),
      (koszulEquiv n k (bidegProj p q u) (extBasisVec T)) S =
      if S.card = p ∧ T.card = q then (koszulEquiv n k u (extBasisVec T)) S else 0 := by
    intro u S T
    rw [koszulEquiv_apply_basis, koszulEquiv_apply_basis]
    simp only [bidegProj, LinearMap.coe_mk, AddHom.coe_mk, card_filter_pos_mkMIdx,
      card_filter_neg_mkMIdx]
    split_ifs <;> ring
  refine end_ext_on_extBasisVec fun S T => ?_
  rw [hkb (laplacian0 n k v) S T, koszulEquiv_laplacian0]
  simp only [LinearMap.add_apply, Module.End.mul_apply]
  have hL_deg : ∀ (r : ℕ) (w : ExtSpace (PhiU n k)),
      w ∈ degSubspace r → laplacianU n k w ∈ degSubspace r := fun r w hw => laplacianU_maps_deg r hw
  have hA : (laplacianU n k (koszulEquiv n k (bidegProj p q v) (extBasisVec T))) S =
      if S.card = p ∧ T.card = q then (laplacianU n k (koszulEquiv n k v (extBasisVec T))) S else 0 := by
    by_cases hT : T.card = q
    · have hproj_w : koszulEquiv n k (bidegProj p q v) (extBasisVec T) =
          fun S' => if S'.card = p then (koszulEquiv n k v (extBasisVec T)) S' else 0 := by
        ext S'; rw [hkb]; simp [hT]
      -- Decompose `w := koszulEquiv v (extBasisVec T)` into `w_p + w_rest`!
      set w := koszulEquiv n k v (extBasisVec T)
      let wp : ExtSpace (PhiU n k) := fun S' => if S'.card = p then w S' else 0
      let wr : ExtSpace (PhiU n k) := fun S' => if S'.card ≠ p then w S' else 0
      have hw_eq : w = wp + wr := by
        ext S'; simp only [Pi.add_apply, wp, wr]; by_cases h : S'.card = p <;> simp [h]
      have hwp_deg : wp ∈ degSubspace p := fun S' hS' => by simp [wp, hS']
      have hwr_deg : laplacianU n k wr S = if S.card = p then 0 else laplacianU n k wr S := by
        -- `wr = ∑_{r ≠ p} wr_r`, each in `degSubspace r`, preserved by `laplacianU`!
        have hwr_sum : wr = ∑ r ∈ (Finset.range (Fintype.card (PhiU n k) + 1)).filter (· ≠ p),
            (fun S' : Finset (PhiU n k) => if S'.card = r then w S' else 0) := by
          ext S'
          simp only [wr, Finset.sum_apply]
          by_cases hSp : S'.card = p
          · simp only [hSp, ne_eq, not_true_eq_false, ↓reduceIte]
            symm; refine Finset.sum_eq_zero fun r hr => ?_
            have hrp : r ≠ p := (Finset.mem_filter.mp hr).2
            simp [Ne.symm hrp]
          · simp only [hSp, ne_eq, not_false_eq_true, ↓reduceIte]
            symm
            rw [Finset.sum_eq_single S'.card]
            · simp
            · intro r _ hr; simp [Ne.symm hr]
            · intro hnot
              exfalso; apply hnot
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S')), hSp⟩
        split_ifs with hSp
        · rw [hwr_sum, map_sum, Finset.sum_apply]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hdeg : (fun S' : Finset (PhiU n k) => if S'.card = r then w S' else 0) ∈ degSubspace r :=
            fun S' hS' => by simp [hS']
          exact laplacianU_maps_deg r hdeg S (by rw [hSp]; exact Ne.symm (Finset.mem_filter.mp hr).2)
        · rfl
      rw [hproj_w]
      change laplacianU n k wp S = if S.card = p ∧ T.card = q then laplacianU n k w S else 0
      simp only [hT, and_true]
      by_cases hSp : S.card = p
      · simp only [hSp, ↓reduceIte]
        rw [hw_eq, map_add, Pi.add_apply]
        rw [hwr_deg]; simp [hSp]
      · simp only [hSp, ↓reduceIte]
        exact laplacianU_maps_deg p hwp_deg S hSp
    · have hzero : koszulEquiv n k (bidegProj p q v) (extBasisVec T) = 0 := by
        ext S'; rw [hkb]; simp [hT]
      rw [hzero, map_zero]; simp [hT]
  have hB : (koszulEquiv n k (bidegProj p q v) (laplacianU n k (extBasisVec T))) S =
      if S.card = p ∧ T.card = q then (koszulEquiv n k v (laplacianU n k (extBasisVec T))) S else 0 := by
    have hT_deg : extBasisVec T ∈ degSubspace T.card := fun T' hT' => by
      simp only [extBasisVec]
      have hne : T' ≠ T := fun h => hT' (h ▸ rfl)
      simp [hne]
    have hLT_deg : laplacianU n k (extBasisVec T) ∈ degSubspace T.card :=
      laplacianU_maps_deg T.card hT_deg
    rw [eq_sum_extBasisVec (laplacianU n k (extBasisVec T)), map_sum, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hkb]
    by_cases hSp : S.card = p
    · by_cases hTq : T.card = q
      · simp only [hSp, hTq, and_self, ↓reduceIte]
        refine Finset.sum_congr rfl fun T' _ => ?_
        by_cases hT' : T'.card = q
        · simp [hT']
        · have h0 : (laplacianU n k (extBasisVec T)) T' = 0 := hLT_deg T' (by rw [hTq]; exact hT')
          simp [h0]
      · simp only [hSp, hTq, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun T' _ => ?_
        by_cases hT' : T'.card = q
        · have h0 : (laplacianU n k (extBasisVec T)) T' = 0 := hLT_deg T' (by rw [hT']; exact Ne.symm hTq)
          simp [h0]
        · simp [hT']
    · simp only [hSp, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  simp only [Pi.add_apply]
  rw [hA, hB]
  split_ifs <;> simp

private lemma sum_bidegProj_of_deg {n k : ℕ} (r : ℕ) {v : ExtSpace (MIdx n k)}
    (hv : v ∈ degSubspace r) :
    ∑ a ∈ Finset.range (r + 1), bidegProj a (r - a) v = v := by
  ext X
  simp only [Finset.sum_apply, bidegProj, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hX : X.card = r
  · rw [Finset.sum_eq_single (X.filter (fun x => x.isPos)).card]
    · have htot := card_filter_pos_add_neg X
      have hneg : (X.filter (fun x => x.isNeg)).card = r - (X.filter (fun x => x.isPos)).card := by omega
      simp [hneg]
    · intro a _ hne; simp [Ne.symm hne]
    · intro hnot
      have hle : (X.filter (fun x => x.isPos)).card ≤ r := by
        have := Finset.card_filter_le X (fun x => x.isPos); omega
      exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).elim
  · rw [hv X hX]
    refine Finset.sum_eq_zero fun a ha => ?_
    split_ifs with h
    · exfalso; have hle := Finset.mem_range.mp ha; have := card_filter_pos_add_neg X; omega
    · rfl

/-- Odd `d0`-harmonics vanish on `invDeg n k (2 * p + 1)`. -/
lemma invDeg_odd_inf_ker_laplacian0_eq_bot (n k p : ℕ) :
    invDeg n k (2 * p + 1) ⊓ LinearMap.ker (laplacian0 n k) = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨⟨hv_inv, hv_deg⟩, hv_ker⟩
  rw [Submodule.mem_bot]
  have hsum := sum_bidegProj_of_deg (2 * p + 1) hv_deg
  rw [← hsum]
  refine Finset.sum_eq_zero fun a ha => ?_
  have hab_ne : a ≠ (2 * p + 1) - a := by
    have := Finset.mem_range.mp ha; omega
  have hmem : bidegProj a (2 * p + 1 - a) v ∈
      invSubspace n k ⊓ bidegSubspace a (2 * p + 1 - a) ⊓ LinearMap.ker (laplacian0 n k) :=
    ⟨⟨bidegProj_mem_invSubspace a (2 * p + 1 - a) hv_inv, bidegProj_mem a (2 * p + 1 - a) v⟩, by
      change laplacian0 n k (bidegProj a (2 * p + 1 - a) v) = 0
      rw [bidegProj_comm_laplacian0, LinearMap.mem_ker.mp hv_ker, map_zero]⟩
  have hbot : homLSubspace n k a (2 * p + 1 - a) = ⊥ := homLSubspace_eq_bot_of_ne hab_ne
  let heq := bideg_inv_ker_laplacian0_equiv n k a (2 * p + 1 - a) ⟨_, hmem⟩
  have h0 : heq = 0 := Subtype.ext ((Submodule.mem_bot ℂ).mp (hbot ▸ heq.2))
  have h1 : (⟨bidegProj a (2 * p + 1 - a) v, hmem⟩ :
      ↥(invSubspace n k ⊓ bidegSubspace a (2 * p + 1 - a) ⊓ LinearMap.ker (laplacian0 n k))) = 0 :=
    (bideg_inv_ker_laplacian0_equiv n k a (2 * p + 1 - a)).injective
      (h0.trans (map_zero _).symm)
  exact congrArg Subtype.val h1

/-- Even `d0`-harmonics on `invDeg n k (2 * p)` have dimension `#{w ∈ W^J | |Φ_w| = p}`. -/
lemma finrank_invDeg_even_inf_ker_laplacian0 (n k p : ℕ) :
    Module.finrank ℂ ↥(invDeg n k (2 * p) ⊓ LinearMap.ker (laplacian0 n k)) =
      ((Finset.univ : Finset (MinCosetRep n k)).filter (fun w => (phiW w).card = p)).card := by
  have heq_sub : invDeg n k (2 * p) ⊓ LinearMap.ker (laplacian0 n k) =
      invSubspace n k ⊓ bidegSubspace p p ⊓ LinearMap.ker (laplacian0 n k) := by
    refine le_antisymm ?_ ?_
    · rintro v ⟨⟨hv_inv, hv_deg⟩, hv_ker⟩
      have hsum := sum_bidegProj_of_deg (2 * p) hv_deg
      have hv_eq : v = bidegProj p p v := by
        conv_lhs => rw [← hsum]
        rw [Finset.sum_eq_single p]
        · have : 2 * p - p = p := by omega
          rw [this]
        · intro a ha hap
          have hab_ne : a ≠ 2 * p - a := by have := Finset.mem_range.mp ha; omega
          have hmem : bidegProj a (2 * p - a) v ∈
              invSubspace n k ⊓ bidegSubspace a (2 * p - a) ⊓ LinearMap.ker (laplacian0 n k) :=
            ⟨⟨bidegProj_mem_invSubspace a (2 * p - a) hv_inv, bidegProj_mem a (2 * p - a) v⟩, by
              change laplacian0 n k (bidegProj a (2 * p - a) v) = 0
              rw [bidegProj_comm_laplacian0, LinearMap.mem_ker.mp hv_ker, map_zero]⟩
          have hbot := homLSubspace_eq_bot_of_ne (n := n) (k := k) hab_ne
          let heq := bideg_inv_ker_laplacian0_equiv n k a (2 * p - a) ⟨_, hmem⟩
          have h0 : heq = 0 := Subtype.ext ((Submodule.mem_bot ℂ).mp (hbot ▸ heq.2))
          have h1 : (⟨bidegProj a (2 * p - a) v, hmem⟩ :
              ↥(invSubspace n k ⊓ bidegSubspace a (2 * p - a) ⊓ LinearMap.ker (laplacian0 n k))) = 0 :=
            (bideg_inv_ker_laplacian0_equiv n k a (2 * p - a)).injective
              (h0.trans (map_zero _).symm)
          exact congrArg Subtype.val h1
        · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
      refine ⟨⟨hv_inv, ?_⟩, hv_ker⟩
      rw [hv_eq]; exact bidegProj_mem p p v
    · rintro v ⟨⟨hv_inv, hv_bi⟩, hv_ker⟩
      refine ⟨⟨hv_inv, ?_⟩, hv_ker⟩
      intro X hX
      apply hv_bi X
      by_contra h
      push Not at h
      have htot := card_filter_pos_add_neg X
      omega
  rw [heq_sub, (bideg_inv_ker_laplacian0_equiv n k p p).finrank_eq, finrank_homLSubspace_diag]

end KoszulTensorIsomorphism

section PosWeightFiltrationCollapse

/-! ### Part B: `posWeight` filtration and `filtered_collapse` -/

/-- Total `z`-weight of the positive-root indices in `X : Finset (MIdx n k)`. -/
noncomputable def posWeight {n k : ℕ} (X : Finset (MIdx n k)) : ℕ :=
  ∑ a ∈ posPart X, zWeight n k a.1

/-- Maximum possible `posWeight`: `M = ∑_{a ∈ PhiU} zWeight a`. -/
def posWeightMax (n k : ℕ) : ℕ :=
  ∑ a : PhiU n k, zWeight n k a.1

lemma posWeight_le_max {n k : ℕ} (X : Finset (MIdx n k)) :
    posWeight X ≤ posWeightMax n k :=
  Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Subspace of `ExtSpace (MIdx n k)` homogeneous of `posWeight = w`. -/
def posWeightSubspace (n k w : ℕ) : Submodule ℂ (ExtSpace (MIdx n k)) where
  carrier := { v | ∀ X : Finset (MIdx n k), posWeight X ≠ w → v X = 0 }
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {u v} hu hv X hX => by simp [hu X hX, hv X hX]
  smul_mem' := fun c {v} hv X hX => by simp [hv X hX]

/-- Coordinate projection onto `posWeightSubspace n k w`. -/
noncomputable def posWeightProj (n k w : ℕ) : Module.End ℂ (ExtSpace (MIdx n k)) where
  toFun v X := if posWeight X = w then v X else 0
  map_add' u v := by ext X; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c v := by ext X; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

lemma posWeightProj_mem (n k w : ℕ) (v : ExtSpace (MIdx n k)) :
    posWeightProj n k w v ∈ posWeightSubspace n k w := fun X hX => by
  simp [posWeightProj, hX]

lemma sum_posWeightProj {n k : ℕ} (v : ExtSpace (MIdx n k)) :
    ∑ w ∈ Finset.range (posWeightMax n k + 1), posWeightProj n k w v = v := by
  ext X
  simp only [Finset.sum_apply, posWeightProj, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single (posWeight X)]
  · simp
  · intro w _ hw; simp [Ne.symm hw]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (posWeight_le_max X)))).elim

lemma posWeightProj_maps_deg {n k : ℕ} (w r : ℕ) {v : ExtSpace (MIdx n k)}
    (hv : v ∈ degSubspace r) : posWeightProj n k w v ∈ degSubspace r := by
  intro X hX
  simp only [posWeightProj, LinearMap.coe_mk, AddHom.coe_mk, hv X hX, ite_self]

lemma posWeight_insert_pos {n k : ℕ} {a : PhiU n k} {X : Finset (MIdx n k)}
    (ha : MIdx.pos a ∉ X) :
    posWeight (insert (MIdx.pos a) X) = posWeight X + zWeight n k a.1 := by
  have heq : posPart (insert (MIdx.pos a) X) = insert a (posPart X) := by
    ext u; simp [posPart]
  have hnot : a ∉ posPart X := by simp [posPart, ha]
  unfold posWeight
  rw [heq, Finset.sum_insert hnot, add_comm]

lemma posWeight_erase_pos {n k : ℕ} {a : PhiU n k} {X : Finset (MIdx n k)}
    (ha : MIdx.pos a ∈ X) :
    posWeight (X.erase (MIdx.pos a)) + zWeight n k a.1 = posWeight X := by
  have h := posWeight_insert_pos (a := a) (X := X.erase (MIdx.pos a)) (Finset.notMem_erase _ _)
  rw [Finset.insert_erase ha] at h
  exact h.symm

lemma posWeight_insert_neg {n k : ℕ} (a : PhiU n k) (X : Finset (MIdx n k)) :
    posWeight (insert (MIdx.neg a) X) = posWeight X := by
  have heq : posPart (insert (MIdx.neg a) X) = posPart X := by
    ext u; simp [posPart]
  unfold posWeight; rw [heq]

lemma posWeight_erase_neg {n k : ℕ} (a : PhiU n k) (X : Finset (MIdx n k)) :
    posWeight (X.erase (MIdx.neg a)) = posWeight X := by
  have heq : posPart (X.erase (MIdx.neg a)) = posPart X := by
    ext u; simp [posPart]
  unfold posWeight; rw [heq]

/-- `posWeightProj` commutes with `lActionMat A` for `A ∈ l`, hence preserves `invSubspace`. -/
lemma posWeightProj_comm_lActionMat {n k : ℕ} (w : ℕ) {A : SoMat n}
    (hAz : soBracket (zMat n k) A = 0) (v : ExtSpace (MIdx n k)) :
    lActionMat (n := n) (k := k) A (posWeightProj n k w v) =
      posWeightProj n k w (lActionMat (n := n) (k := k) A v) := by
  have hwt_eq : ∀ x y : MIdx n k,
      soForm (soBracket A (basisMat x)) (dualMat y) ≠ 0 → signedW x = signedW y := by
    intro x y hne
    have h1 : (signedW x - signedW y) * soForm (soBracket A (basisMat x)) (dualMat y) = 0 := by
      have hbr : soForm (soBracket (zMat n k) (soBracket A (basisMat x))) (dualMat y) +
          soForm (soBracket A (basisMat x)) (soBracket (zMat n k) (dualMat y)) = 0 := by
        rw [soForm_bracket, soForm_symm (zMat n k), soForm_bracket,
          soBracket_skew (dualMat y) (zMat n k), soForm_neg_right, neg_add_cancel]
      rw [soBracket_zMat_of_comm hAz (soBracket_zMat_basisMat x),
        soBracket_zMat_dualMat y, soForm_smul_left, soForm_smul_right] at hbr
      linarith
    linarith [(mul_eq_zero.mp h1).resolve_right hne]
  have hterm : ∀ x y : MIdx n k, signedW x = signedW y →
      (extE x * extI y) (posWeightProj n k w v) = posWeightProj n k w ((extE x * extI y) v) := by
    intro x y hxy
    ext X
    simp only [Module.End.mul_apply, extE, extI, posWeightProj, LinearMap.coe_mk, AddHom.coe_mk]
    cases x with
    | pos a =>
      cases y with
      | pos b =>
        have hzw : zWeight n k a.1 = zWeight n k b.1 := by
          simp only [signedW] at hxy; exact_mod_cast hxy
        by_cases ha : MIdx.pos a ∈ X
        · by_cases hb : MIdx.pos b ∈ X.erase (MIdx.pos a)
          · simp [ha, hb]
          · have hpw : posWeight (insert (MIdx.pos b) (X.erase (MIdx.pos a))) = posWeight X := by
              rw [posWeight_insert_pos hb]; have := posWeight_erase_pos ha; omega
            simp only [ha, hb, ↓reduceIte, hpw]
            split_ifs <;> ring
        · simp [ha]
      | neg b =>
        exfalso
        simp only [signedW] at hxy
        have ha : (0 : ℝ) < zWeight n k a.1 := by exact_mod_cast a.2
        have hb : (0 : ℝ) < zWeight n k b.1 := by exact_mod_cast b.2
        linarith
    | neg a =>
      cases y with
      | pos b =>
        exfalso
        simp only [signedW] at hxy
        have ha : (0 : ℝ) < zWeight n k a.1 := by exact_mod_cast a.2
        have hb : (0 : ℝ) < zWeight n k b.1 := by exact_mod_cast b.2
        linarith
      | neg b =>
        by_cases ha : MIdx.neg a ∈ X
        · by_cases hb : MIdx.neg b ∈ X.erase (MIdx.neg a)
          · simp [ha, hb]
          · have hpw : posWeight (insert (MIdx.neg b) (X.erase (MIdx.neg a))) = posWeight X := by
              rw [posWeight_insert_neg, posWeight_erase_neg]
            simp only [ha, hb, ↓reduceIte, hpw]
            split_ifs <;> ring
        · simp [ha]
  unfold lActionMat
  simp only [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_neg, map_sum, map_smul]
  refine congrArg Neg.neg ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hform : soForm (soBracket A (basisMat x)) (dualMat y) = 0
  · simp [hform]
  · rw [hterm x y (hwt_eq x y hform)]

lemma posWeightProj_mem_invSubspace {n k : ℕ} (w : ℕ) {v : ExtSpace (MIdx n k)}
    (hv : v ∈ invSubspace n k) : posWeightProj n k w v ∈ invSubspace n k := by
  rw [mem_invSubspace_iff] at hv ⊢
  refine ⟨fun i => ?_, fun β => ?_, fun β => ?_⟩
  · rw [posWeightProj_comm_lActionMat w (soBracket_zMat_cartan n k i), hv.1 i, map_zero]
  · rw [posWeightProj_comm_lActionMat w (by rw [soBracket_zMat_root, β.2, Nat.cast_zero, zero_smul]),
      hv.2.1 β, map_zero]
  · rw [posWeightProj_comm_lActionMat w (by rw [soBracket_zMat_rootT, β.2, Nat.cast_zero, neg_zero, zero_smul]),
      hv.2.2 β, map_zero]

lemma d0_maps_posWeight {n k : ℕ} (w : ℕ) {v : ExtSpace (MIdx n k)}
    (hv : v ∈ posWeightSubspace n k w) : d0 n k v ∈ posWeightSubspace n k w := by
  have hP : ∀ a b c : PhiU n k, fConst a b c ≠ 0 →
      (eP a * eP b * iP c) v ∈ posWeightSubspace n k w := by
    intro a b c hfc X hXw
    have hwt := fConst_weight hfc
    simp only [Module.End.mul_apply, eP, iP, extE, extI, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with ha hb hc
    · ring
    · have hpw : posWeight (insert (MIdx.pos c) ((X.erase (MIdx.pos a)).erase (MIdx.pos b))) = posWeight X := by
        rw [posWeight_insert_pos hc]
        have h1 := posWeight_erase_pos hb
        have h2 := posWeight_erase_pos ha
        omega
      rw [hv _ (by rw [hpw]; exact hXw)]; ring
    · ring
    · rfl
  have hN : ∀ a b c : PhiU n k,
      (eM a * eM b * iM c) v ∈ posWeightSubspace n k w := by
    intro a b c X hXw
    simp only [Module.End.mul_apply, eM, iM, extE, extI, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with ha hb hc
    · ring
    · have hpw : posWeight (insert (MIdx.neg c) ((X.erase (MIdx.neg a)).erase (MIdx.neg b))) = posWeight X := by
        rw [posWeight_insert_neg, posWeight_erase_neg, posWeight_erase_neg]
      rw [hv _ (by rw [hpw]; exact hXw)]; ring
    · ring
    · rfl
  simp only [d0, dPos, dNeg, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  refine Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.sum_mem _ fun c _ => ?_))
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hN a b c)))
  by_cases hfc : fConst a b c = 0
  · simp [hfc]
  · exact Submodule.smul_mem _ _ (hP a b c hfc)

lemma extAdjoint_d0_maps_posWeight {n k : ℕ} (w : ℕ) {v : ExtSpace (MIdx n k)}
    (hv : v ∈ posWeightSubspace n k w) : extAdjoint (d0 n k) v ∈ posWeightSubspace n k w := by
  have hP : ∀ p q r : PhiU n k, fConst p q r ≠ 0 →
      (eP r * iP q * iP p) v ∈ posWeightSubspace n k w := by
    intro p q r hfc X hXw
    have hwt := fConst_weight hfc
    simp only [Module.End.mul_apply, eP, iP, extE, extI, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hr : MIdx.pos r ∈ X
    · by_cases hq : MIdx.pos q ∈ X.erase (MIdx.pos r)
      · simp [hr, hq]
      · by_cases hp : MIdx.pos p ∈ insert (MIdx.pos q) (X.erase (MIdx.pos r))
        · simp [hr, hq, hp]
        · simp only [hr, hq, hp, not_false_eq_true, ↓reduceIte]
          have hpw : posWeight (insert (MIdx.pos p) (insert (MIdx.pos q) (X.erase (MIdx.pos r)))) = posWeight X := by
            rw [posWeight_insert_pos hp, posWeight_insert_pos hq]
            have h1 := posWeight_erase_pos hr
            omega
          rw [hv _ (by rw [hpw]; exact hXw)]; ring
    · simp [hr]
  have hN : ∀ p q r : PhiU n k,
      (eM r * iM q * iM p) v ∈ posWeightSubspace n k w := by
    intro p q r X hXw
    simp only [Module.End.mul_apply, eM, iM, extE, extI, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hr : MIdx.neg r ∈ X
    · by_cases hq : MIdx.neg q ∈ X.erase (MIdx.neg r)
      · simp [hr, hq]
      · by_cases hp : MIdx.neg p ∈ insert (MIdx.neg q) (X.erase (MIdx.neg r))
        · simp [hr, hq, hp]
        · simp only [hr, hq, hp, not_false_eq_true, ↓reduceIte]
          have hpw : posWeight (insert (MIdx.neg p) (insert (MIdx.neg q) (X.erase (MIdx.neg r)))) = posWeight X := by
            rw [posWeight_insert_neg, posWeight_insert_neg, posWeight_erase_neg]
          rw [hv _ (by rw [hpw]; exact hXw)]; ring
    · simp [hr]
  rw [d0, extAdjoint_add, extAdjoint_dPos, extAdjoint_dNeg]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  refine Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ =>
      Submodule.sum_mem _ fun r _ => ?_))
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ =>
      Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hN p q r)))
  by_cases hfc : fConst p q r = 0
  · simp [hfc]
  · exact Submodule.smul_mem _ _ (hP p q r hfc)

/-- `dUnscaled - d0` strictly increases `posWeight`! -/
lemma dUnscaled_sub_d0_strict_posWeight {n k : ℕ} (w : ℕ) {v : ExtSpace (MIdx n k)}
    (hv : v ∈ posWeightSubspace n k w) (X : Finset (MIdx n k))
    (hX : (dUnscaled n k v - d0 n k v) X ≠ 0) : w < posWeight X := by
  -- Express `dUnscaled - d0` as the sum over the 4 cross-sector `(x, y, z)` combinations!
  have hsplit : dUnscaled n k - d0 n k =
      (-(1 / 2 : ℂ)) •
        ((∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
            ((cUnscaled (MIdx.pos a) (MIdx.neg b) (MIdx.pos c) : ℝ) : ℂ) • (eP a * eM b * iP c)) +
         (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
            ((cUnscaled (MIdx.pos a) (MIdx.neg b) (MIdx.neg c) : ℝ) : ℂ) • (eP a * eM b * iM c)) +
         (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
            ((cUnscaled (MIdx.neg a) (MIdx.pos b) (MIdx.pos c) : ℝ) : ℂ) • (eM a * eP b * iP c)) +
         (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
            ((cUnscaled (MIdx.neg a) (MIdx.pos b) (MIdx.neg c) : ℝ) : ℂ) • (eM a * eP b * iM c))) := by
    have hdU_exp : dUnscaled n k =
        d0 n k + (-(1 / 2 : ℂ)) •
          ((∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
              ((cUnscaled (MIdx.pos a) (MIdx.neg b) (MIdx.pos c) : ℝ) : ℂ) • (eP a * eM b * iP c)) +
           (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
              ((cUnscaled (MIdx.pos a) (MIdx.neg b) (MIdx.neg c) : ℝ) : ℂ) • (eP a * eM b * iM c)) +
           (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
              ((cUnscaled (MIdx.neg a) (MIdx.pos b) (MIdx.pos c) : ℝ) : ℂ) • (eM a * eP b * iP c)) +
           (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
              ((cUnscaled (MIdx.neg a) (MIdx.pos b) (MIdx.neg c) : ℝ) : ℂ) • (eM a * eP b * iM c))) := by
      unfold dUnscaled d0 dPos dNeg
      simp_rw [sum_mIdx, Finset.sum_add_distrib, cUnscaled_pos_pos_pos, cUnscaled_pos_pos_neg,
        cUnscaled_neg_neg_pos, cUnscaled_neg_neg_neg, Complex.ofReal_zero, zero_smul,
        Finset.sum_const_zero, add_zero, zero_add]
      have hNNN : (-(1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
            ((-fConst a b c : ℝ) : ℂ) • (extE (MIdx.neg a) * extE (MIdx.neg b) * extI (MIdx.neg c)) =
          (1 / 2 : ℂ) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
            ((fConst a b c : ℝ) : ℂ) • (eM a * eM b * iM c) := by
        simp_rw [Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib, smul_neg, ← neg_smul, neg_neg]
        rfl
      simp only [smul_add, eP, eM, iP, iM] at hNNN ⊢
      rw [hNNN]
      abel
    rw [hdU_exp, add_sub_cancel_left]
  by_contra hle
  push Not at hle
  apply hX
  change ((dUnscaled n k - d0 n k) v) X = 0
  rw [hsplit]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply, Pi.smul_apply,
    Pi.add_apply, Finset.sum_apply, smul_eq_mul]
  have h1 : ∀ a b c : PhiU n k,
      ((cUnscaled (MIdx.pos a) (MIdx.neg b) (MIdx.pos c) : ℝ) : ℂ) * ((eP a * eM b * iP c) v X) = 0 := by
    intro a b c
    by_cases hfc : cUnscaled (MIdx.pos a) (MIdx.neg b) (MIdx.pos c) = 0
    · simp [hfc]
    · have hw := cUnscaled_weight hfc
      simp only [signedW] at hw
      have hwt : zWeight n k c.1 + zWeight n k b.1 = zWeight n k a.1 := by
        have hR : (zWeight n k c.1 : ℝ) + (zWeight n k b.1 : ℝ) = (zWeight n k a.1 : ℝ) := by linarith
        exact_mod_cast hR
      have hbpos : 0 < zWeight n k b.1 := b.2
      simp only [Module.End.mul_apply, eP, eM, iP, extE, extI, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with ha hb hc
      · ring
      · have hpw : posWeight (insert (MIdx.pos c) ((X.erase (MIdx.pos a)).erase (MIdx.neg b))) +
            zWeight n k b.1 = posWeight X := by
          rw [posWeight_insert_pos hc, posWeight_erase_neg]
          have h1 := posWeight_erase_pos ha
          omega
        have hne : posWeight (insert (MIdx.pos c) ((X.erase (MIdx.pos a)).erase (MIdx.neg b))) ≠ w := by omega
        rw [hv _ hne]; ring
      · ring
      · ring
  have h2 : ∀ a b c : PhiU n k,
      ((cUnscaled (MIdx.pos a) (MIdx.neg b) (MIdx.neg c) : ℝ) : ℂ) * ((eP a * eM b * iM c) v X) = 0 := by
    intro a b c
    have hapos : 0 < zWeight n k a.1 := a.2
    simp only [Module.End.mul_apply, eP, eM, iM, extE, extI, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with ha hb hc
    · ring
    · have hpw : posWeight (insert (MIdx.neg c) ((X.erase (MIdx.pos a)).erase (MIdx.neg b))) +
          zWeight n k a.1 = posWeight X := by
        rw [posWeight_insert_neg, posWeight_erase_neg]
        exact posWeight_erase_pos ha
      have hne : posWeight (insert (MIdx.neg c) ((X.erase (MIdx.pos a)).erase (MIdx.neg b))) ≠ w := by omega
      rw [hv _ hne]; ring
    · ring
    · ring
  have h3 : ∀ a b c : PhiU n k,
      ((cUnscaled (MIdx.neg a) (MIdx.pos b) (MIdx.pos c) : ℝ) : ℂ) * ((eM a * eP b * iP c) v X) = 0 := by
    intro a b c
    by_cases hfc : cUnscaled (MIdx.neg a) (MIdx.pos b) (MIdx.pos c) = 0
    · simp [hfc]
    · have hw := cUnscaled_weight hfc
      simp only [signedW] at hw
      have hwt : zWeight n k c.1 + zWeight n k a.1 = zWeight n k b.1 := by
        have hR : (zWeight n k c.1 : ℝ) + (zWeight n k a.1 : ℝ) = (zWeight n k b.1 : ℝ) := by linarith
        exact_mod_cast hR
      have hapos : 0 < zWeight n k a.1 := a.2
      simp only [Module.End.mul_apply, eM, eP, iP, extE, extI, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with ha hb hc
      · ring
      · have hpw : posWeight (insert (MIdx.pos c) ((X.erase (MIdx.neg a)).erase (MIdx.pos b))) +
            zWeight n k a.1 = posWeight X := by
          rw [posWeight_insert_pos hc]
          have h1 := posWeight_erase_pos hb
          rw [posWeight_erase_neg] at h1
          omega
        have hne : posWeight (insert (MIdx.pos c) ((X.erase (MIdx.neg a)).erase (MIdx.pos b))) ≠ w := by omega
        rw [hv _ hne]; ring
      · ring
      · ring
  have h4 : ∀ a b c : PhiU n k,
      ((cUnscaled (MIdx.neg a) (MIdx.pos b) (MIdx.neg c) : ℝ) : ℂ) * ((eM a * eP b * iM c) v X) = 0 := by
    intro a b c
    have hbpos : 0 < zWeight n k b.1 := b.2
    simp only [Module.End.mul_apply, eM, eP, iM, extE, extI, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with ha hb hc
    · ring
    · have hpw : posWeight (insert (MIdx.neg c) ((X.erase (MIdx.neg a)).erase (MIdx.pos b))) +
          zWeight n k b.1 = posWeight X := by
        rw [posWeight_insert_neg]
        have h1 := posWeight_erase_pos hb
        rwa [posWeight_erase_neg] at h1
      have hne : posWeight (insert (MIdx.neg c) ((X.erase (MIdx.neg a)).erase (MIdx.pos b))) ≠ w := by omega
      rw [hv _ hne]; ring
    · ring
    · ring
  simp only [h1, h2, h3, h4, Finset.sum_const_zero, add_zero, mul_zero]

private lemma posWeightProj_comm_laplacian0 {n k : ℕ} (w : ℕ) (u : ExtSpace (MIdx n k)) :
    laplacian0 n k (posWeightProj n k w u) = posWeightProj n k w (laplacian0 n k u) := by
  have hlap_pw : ∀ w', ∀ x ∈ posWeightSubspace n k w',
      laplacian0 n k x ∈ posWeightSubspace n k w' := fun w' x hx => by
    simp only [laplacian0, LinearMap.add_apply, Module.End.mul_apply]
    exact Submodule.add_mem _ (d0_maps_posWeight w' (extAdjoint_d0_maps_posWeight w' hx))
      (extAdjoint_d0_maps_posWeight w' (d0_maps_posWeight w' hx))
  ext X
  by_cases hXw : posWeight X = w
  · have hrhs : posWeightProj n k w (laplacian0 n k u) X = laplacian0 n k u X := by
      simp only [posWeightProj, LinearMap.coe_mk, AddHom.coe_mk, hXw, ↓reduceIte]
    rw [hrhs]
    conv_rhs => rw [← sum_posWeightProj u, map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single w]
    · intro w' _ hne
      exact hlap_pw w' (posWeightProj n k w' u) (posWeightProj_mem n k w' u) X
        (by rw [hXw]; exact Ne.symm hne)
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (by rw [← hXw]; exact posWeight_le_max X)))).elim
  · have hrhs : posWeightProj n k w (laplacian0 n k u) X = 0 := by
      simp only [posWeightProj, LinearMap.coe_mk, AddHom.coe_mk, hXw, ↓reduceIte]
    rw [hrhs]
    exact hlap_pw w (posWeightProj n k w u) (posWeightProj_mem n k w u) X hXw

/-- **Main Betti Number Identity**:
`cochainBetti (invDeg n k) (dUnscaled n k) (2 * p) = #{w : MinCosetRep n k | (phiW w).card = p}`. -/
public theorem cochainBetti_dUnscaled_eq_card_minCoset (n k p : ℕ) :
    cochainBetti (invDeg n k) (dUnscaled n k) (2 * p) =
      ((Finset.univ : Finset (MinCosetRep n k)).filter (fun w => (phiW w).card = p)).card := by
  let M := posWeightMax n k
  let G : ℕ → ℕ → Submodule ℂ (ExtSpace (MIdx n k)) := fun idx r =>
    if idx ≤ M then invDeg n k r ⊓ posWeightSubspace n k (M - idx) else ⊥
  -- Check `G` satisfies all hypotheses of `filtered_collapse`!
  have hG_support : ∀ idx r, ∀ v ∈ G idx r, ∀ X : Finset (MIdx n k), v X ≠ 0 →
      idx ≤ M ∧ posWeight X = M - idx := by
    intro idx r v hv X hX
    dsimp only [G] at hv
    split_ifs at hv with hle
    · refine ⟨hle, ?_⟩
      by_contra hne
      exact hX (hv.2 X hne)
    · rw [Submodule.mem_bot] at hv; rw [hv] at hX; exact (hX rfl).elim
  have hF_support : ∀ idx ≤ M, ∀ r, ∀ v ∈ (⨆ idx' < idx, G idx' r), ∀ X : Finset (MIdx n k), v X ≠ 0 →
      M - idx < posWeight X := by
    intro idx hidx r
    let S : Submodule ℂ (ExtSpace (MIdx n k)) :=
      { carrier := { v | ∀ X : Finset (MIdx n k), v X ≠ 0 → M - idx < posWeight X }
        zero_mem' := fun _ h => (h rfl).elim
        add_mem' := fun {u v} hu hv X hX => by
          by_cases huX : u X ≠ 0
          · exact hu X huX
          · push Not at huX
            exact hv X (fun h0 => hX (by simp [huX, h0]))
        smul_mem' := fun c {v} hv X hX => hv X (fun h0 => hX (by simp [h0])) }
    suffices hle : (⨆ idx' < idx, G idx' r) ≤ S from fun v hv => hle hv
    refine iSup₂_le fun idx' hlt v hv X hX => ?_
    have ⟨h1, h2⟩ := hG_support idx' r v hv X hX
    omega
  have hdisj : ∀ idx r, (⨆ idx' < idx, G idx' r) ⊓ G idx r = ⊥ := by
    intro idx r
    rw [eq_bot_iff]
    rintro v ⟨h1, h2⟩
    rw [Submodule.mem_bot]
    ext X
    by_contra hX
    have ⟨hle, hb⟩ := hG_support idx r v h2 X hX
    have ha := hF_support idx hle r v h1 X hX
    omega
  have hG_d0 : ∀ idx r, ∀ g ∈ G idx r, d0 n k g ∈ G idx (r + 1) := by
    intro idx r g hg
    dsimp only [G] at hg ⊢
    split_ifs at hg ⊢ with hle
    · exact ⟨⟨d0_preserves_inv.1 g hg.1.1, d0_maps_deg r hg.1.2⟩,
        d0_maps_posWeight (M - idx) hg.2⟩
    · rw [Submodule.mem_bot] at hg; rw [hg, map_zero]; exact Submodule.zero_mem _
  have hG_d0_adj : ∀ idx r, ∀ g ∈ G idx (r + 1), extAdjoint (d0 n k) g ∈ G idx r := by
    intro idx r g hg
    dsimp only [G] at hg ⊢
    split_ifs at hg ⊢ with hle
    · exact ⟨⟨d0_preserves_inv.2 g hg.1.1, extAdjoint_d0_maps_deg r hg.1.2⟩,
        extAdjoint_d0_maps_posWeight (M - idx) hg.2⟩
    · rw [Submodule.mem_bot] at hg; rw [hg, map_zero]; exact Submodule.zero_mem _
  have hG_d0_adj0 : ∀ idx, ∀ g ∈ G idx 0, extAdjoint (d0 n k) g = 0 := by
    intro idx g hg
    dsimp only [G] at hg
    split_ifs at hg with hle
    · exact extAdjoint_d0_deg_zero hg.1.2
    · rw [Submodule.mem_bot] at hg; rw [hg, map_zero]
  have hdiff : ∀ idx r, ∀ g ∈ G idx r,
      dUnscaled n k g - d0 n k g ∈ ⨆ idx' < idx, G idx' (r + 1) := by
    intro idx r g hg
    dsimp only [G] at hg
    split_ifs at hg with hle
    · set y := dUnscaled n k g - d0 n k g
      have hy_inv : y ∈ invSubspace n k :=
        Submodule.sub_mem _ (dUnscaled_preserves_inv.1 g hg.1.1) (d0_preserves_inv.1 g hg.1.1)
      have hy_deg : y ∈ degSubspace (r + 1) :=
        Submodule.sub_mem _ (dUnscaled_maps_deg r hg.1.2) (d0_maps_deg r hg.1.2)
      rw [← sum_posWeightProj y]
      refine Submodule.sum_mem _ fun w hw => ?_
      have hwM : w ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
      by_cases hgt : M - idx < w
      · have hlt : M - w < idx := by omega
        have hmemG : posWeightProj n k w y ∈ G (M - w) (r + 1) := by
          dsimp only [G]
          have hmw : M - w ≤ M := Nat.sub_le M w
          simp only [hmw, ↓reduceIte]
          have hsub : M - (M - w) = w := Nat.sub_sub_self hwM
          rw [hsub]
          exact ⟨⟨posWeightProj_mem_invSubspace w hy_inv, posWeightProj_maps_deg w (r + 1) hy_deg⟩,
            posWeightProj_mem n k w y⟩
        exact le_iSup₂ (f := fun idx' (_ : idx' < idx) => G idx' (r + 1)) (M - w) hlt hmemG
      · have hzero : posWeightProj n k w y = 0 := by
          ext X
          simp only [posWeightProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
          split_ifs with hXw
          · by_contra hyX
            have hstrict := dUnscaled_sub_d0_strict_posWeight (M - idx) hg.2 X hyX
            omega
          · rfl
        rw [hzero]; exact Submodule.zero_mem _
    · rw [Submodule.mem_bot] at hg; rw [hg, map_zero, map_zero, sub_self]; exact Submodule.zero_mem _
  have hd2 : ∀ idx ≤ M, ∀ r, ∀ x ∈ G idx r, dUnscaled n k (dUnscaled n k x) = 0 := by
    intro idx hle r x hx
    dsimp only [G] at hx
    simp only [hle, ↓reduceIte] at hx
    exact dUnscaled_sq_on_inv hx.1.1
  have hHodge : ∀ idx,
      (∀ r, Module.finrank ℂ ↥(G idx r ⊓ LinearMap.ker (laplacian0 n k)) =
        cochainBetti (G idx) (d0 n k) r) :=
    fun idx => (hodge_ker_laplacian (G idx) (d0 n k) (hG_d0 idx) (hG_d0_adj idx)
      (hG_d0_adj0 idx) (fun _ x _ => d0_sq x)).2
  have hG_odd : ∀ idx ≤ M, ∀ q,
      cochainZ (G idx) (d0 n k) (2 * q + 1) = cochainB (G idx) (d0 n k) (2 * q + 1) := by
    intro idx hle q
    have hB_le_Z := cochainB_le_cochainZ (G idx) (d0 n k) (hG_d0 idx) (fun _ x _ => d0_sq x) (2 * q + 1)
    have hker_bot : G idx (2 * q + 1) ⊓ LinearMap.ker (laplacian0 n k) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      dsimp only [G] at hx
      simp only [hle, ↓reduceIte] at hx
      have : x ∈ invDeg n k (2 * q + 1) ⊓ LinearMap.ker (laplacian0 n k) := ⟨hx.1.1, hx.2⟩
      rwa [invDeg_odd_inf_ker_laplacian0_eq_bot] at this
    have hbetti0 : cochainBetti (G idx) (d0 n k) (2 * q + 1) = 0 := by
      rw [← hHodge idx (2 * q + 1), hker_bot, finrank_bot]
    have hfin_le := Submodule.finrank_mono hB_le_Z
    unfold cochainBetti at hbetti0
    exact (Submodule.eq_of_le_of_finrank_eq hB_le_Z (by omega)).symm
  have hcoll := (filtered_collapse M G (dUnscaled n k) (d0 n k) hdisj hG_d0 hdiff hd2 hG_odd).2 p
  -- Identify `F (M + 1) r = invDeg n k r`!
  have hF_eq : ∀ r, (⨆ idx < M + 1, G idx r) = invDeg n k r := by
    intro r
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun idx hlt => ?_
      dsimp only [G]
      have hle : idx ≤ M := Nat.lt_succ_iff.mp hlt
      simp only [hle, ↓reduceIte]
      exact inf_le_left
    · intro v hv
      rw [← sum_posWeightProj v]
      refine Submodule.sum_mem _ fun w hw => ?_
      have hwM : w ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
      have hlt : M - w < M + 1 := by omega
      have hmemG : posWeightProj n k w v ∈ G (M - w) r := by
        dsimp only [G]
        have hmw : M - w ≤ M := Nat.sub_le M w
        simp only [hmw, ↓reduceIte, Nat.sub_sub_self hwM]
        exact ⟨⟨posWeightProj_mem_invSubspace w hv.1, posWeightProj_maps_deg w r hv.2⟩,
          posWeightProj_mem n k w v⟩
      exact le_iSup₂ (f := fun idx (_ : idx < M + 1) => G idx r) (M - w) hlt hmemG
  have hbetti_F : cochainBetti (fun r => ⨆ idx < M + 1, G idx r) (dUnscaled n k) (2 * p) =
      cochainBetti (invDeg n k) (dUnscaled n k) (2 * p) := by
    have hfn : (fun r => ⨆ idx < M + 1, G idx r) = invDeg n k := funext hF_eq
    rw [hfn]
  rw [← hbetti_F, hcoll]
  -- Sum `cochainBetti (G idx) d0 (2*p) = finrank (G idx (2*p) ⊓ ker Δ0)` = `finrank (invDeg (2*p) ⊓ ker Δ0)`!
  simp_rw [← hHodge _ (2 * p)]
  have hsum_finrank :
      ∑ idx ∈ Finset.range (M + 1),
        Module.finrank ℂ ↥(G idx (2 * p) ⊓ LinearMap.ker (laplacian0 n k)) =
      Module.finrank ℂ ↥(invDeg n k (2 * p) ⊓ LinearMap.ker (laplacian0 n k)) := by
    -- Prove by induction on `m ≤ M + 1` that `∑_{idx < m} finrank (G idx ⊓ K) = finrank ((⨆ idx < m, G idx) ⊓ K)`!
    let K := LinearMap.ker (laplacian0 n k)
    have hK_proj : ∀ w, ∀ v ∈ K, posWeightProj n k w v ∈ K := fun w v hv => by
      change laplacian0 n k (posWeightProj n k w v) = 0
      rw [posWeightProj_comm_laplacian0 w v, LinearMap.mem_ker.mp hv, map_zero]
    suffices hind : ∀ m ≤ M + 1,
        ∑ idx ∈ Finset.range m, Module.finrank ℂ ↥(G idx (2 * p) ⊓ K) =
        Module.finrank ℂ ↥((⨆ idx < m, G idx (2 * p)) ⊓ K) by
      rw [hind (M + 1) le_rfl, hF_eq (2 * p)]
    intro m hm
    induction m with
    | zero =>
      have hbot : (⨆ idx, ⨆ (_ : idx < 0), G idx (2 * p)) = ⊥ := by simp
      rw [hbot, bot_inf_eq, finrank_bot, Finset.range_zero, Finset.sum_empty]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hF_succ : (⨆ idx < m + 1, G idx (2 * p)) =
          (⨆ idx < m, G idx (2 * p)) ⊔ G m (2 * p) := by
        refine le_antisymm ?_ ?_
        · refine iSup₂_le fun idx hlt => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
          · exact le_sup_of_le_left (le_iSup₂ (f := fun idx (_ : idx < m) => G idx (2 * p)) idx h)
          · exact le_sup_right
        · refine sup_le (iSup₂_le fun idx h => le_iSup₂ (f := fun idx (_ : idx < m + 1) => G idx (2 * p)) idx (Nat.lt_succ_of_lt h))
            (le_iSup₂ (f := fun idx (_ : idx < m + 1) => G idx (2 * p)) m (Nat.lt_succ_self m))
      have hsupK : ((⨆ idx < m, G idx (2 * p)) ⊓ K) ⊔ (G m (2 * p) ⊓ K) =
          (⨆ idx < m + 1, G idx (2 * p)) ⊓ K := by
        rw [hF_succ]
        refine le_antisymm (sup_le (inf_le_inf_right K le_sup_left) (inf_le_inf_right K le_sup_right)) ?_
        rintro v ⟨hvF, hvK⟩
        rcases Submodule.mem_sup.mp hvF with ⟨a, ha, b, hb, rfl⟩
        -- Since `a` has `posWeight > M - m` and `b` has `posWeight = M - m`, `b = posWeightProj (M - m) (a + b) ∈ K`!
        have hb_eq : b = posWeightProj n k (M - m) (a + b) := by
          ext X
          simp only [posWeightProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
          by_cases hX : posWeight X = M - m
          · simp only [hX, ↓reduceIte]
            have ha0 : a X = 0 := by
              by_contra hne
              have := hF_support m (by omega) (2 * p) a ha X hne
              omega
            rw [ha0, zero_add]
          · simp only [hX, ↓reduceIte]
            by_contra hbX
            have := (hG_support m (2 * p) b hb X hbX).2
            exact hX this
        have hbK : b ∈ K := hb_eq ▸ hK_proj (M - m) (a + b) hvK
        have haK : a ∈ K := by
          have : a = (a + b) - b := by abel
          rw [this]; exact Submodule.sub_mem K hvK hbK
        exact Submodule.add_mem_sup ⟨ha, haK⟩ ⟨hb, hbK⟩
      have hinfK : ((⨆ idx < m, G idx (2 * p)) ⊓ K) ⊓ (G m (2 * p) ⊓ K) = ⊥ := by
        rw [eq_bot_iff]; intro v hv
        have : v ∈ (⨆ idx < m, G idx (2 * p)) ⊓ G m (2 * p) := ⟨hv.1.1, hv.2.1⟩
        rwa [hdisj m (2 * p)] at this
      have hfin := Submodule.finrank_sup_add_finrank_inf_eq
        ((⨆ idx < m, G idx (2 * p)) ⊓ K) (G m (2 * p) ⊓ K)
      rw [hsupK, hinfK, finrank_bot, add_zero] at hfin
      exact hfin.symm
  rw [hsum_finrank, finrank_invDeg_even_inf_ker_laplacian0]

end PosWeightFiltrationCollapse

section AbrUnimodalityTheorem

/-! ### Part C: Proof of ABR Conjecture 5.3 (`abrPoly_symmetricUnimodal_kahler`) -/

/-- **Adin–Brenti–Roichman Conjecture 5.3 (proved unconditionally for all `k ≤ n`)**:
`abrPoly n k` is symmetric and unimodal for every `k ≤ n`. -/
public theorem abrPoly_symmetricUnimodal_kahler (n k : ℕ) (hk : k ≤ n) :
    SymmetricUnimodalPoly (abrPoly n k) := by
  refine symmetricUnimodal_of_palindromic_increasing (abrPoly_palindromic n k hk) ?_
  intro i j hij hj
  rw [← card_phiU_eq_abrPoly_natDegree n k hk] at hj
  have hrise := cochainBetti_dUnscaled_rising n k hij hj
  rw [cochainBetti_dUnscaled_eq_card_minCoset n k i,
      cochainBetti_dUnscaled_eq_card_minCoset n k j] at hrise
  rw [← card_minCoset_eq_abrPoly_coeff n k i hk,
      ← card_minCoset_eq_abrPoly_coeff n k j hk]
  exact_mod_cast hrise

end AbrUnimodalityTheorem

end FlagMajor

