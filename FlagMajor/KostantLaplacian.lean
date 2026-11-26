/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FlagMajor.KahlerLefschetz
public import FlagMajor.ParabolicWeyl

/-!
# Kostant's Laplacian Formula and Harmonic Multiplicity on `⋀ u_+^*`

This file proves Kostant's cohomology theorem for the nilradical `u_+` of the parabolic
subalgebra `l ⊕ u_+` of `so(2n+1, ℝ)` (`l = gl(n-k) ⊕ so(2k+1)`), without external
Lie representation theory dependencies:

1. **Kostant's Laplacian Formula** (`laplacianU_eq_kostant`):
   `laplacianU = -(1/2) • casimirLU + ∑ a : PhiU, ⟨α_a, ρ_u⟩ • (e_a * i_a)`.
2. **Highest-weight eigenvalue & harmonic vectors** (`laplacianU_of_isHWVec`,
   `extBasisVec_phiW_isHWVec_and_ker`, `hw_ker_laplacianU_eq_smul`):
   On any `l`-highest-weight vector `v` of weight `μ`,
   `laplacianU v = (1/2)(‖ρ‖² - ‖ρ + μ‖²) • v`.
   By `kostant_norm_phiU_eq_iff`, the `l`-highest-weight vectors in `ker (laplacianU)` are
   precisely the scalar multiples of `extBasisVec (phiW w)` for `w : MinCosetRep n k`.
3. **Harmonic multiplicity** (`homLSubspace_eq_bot_of_ne`, `finrank_homLSubspace_diag`):
   Orthogonal decomposition `ker (laplacianU) = ⨁_{w ∈ W^J} cyclicL w` implies
   `homLSubspace n k p q = ⊥` for `p ≠ q` and
   `Module.finrank ℂ (homLSubspace n k p p) = #{w : MinCosetRep n k | (phiW w).card = p}`.
-/

@[expose] public section

namespace FlagMajor

open scoped Matrix BigOperators

section KostantLaplacianFormula

/-! ### Section 1: Single-sided differential `dU`, `l`-action `lRepU`, and Kostant's formula -/

/-- Single-sided Chevalley–Eilenberg differential `d_u` on `ExtSpace (PhiU n k)`. -/
noncomputable def dU (n k : ℕ) : Module.End ℂ (ExtSpace (PhiU n k)) :=
  (-(1 / 2 : ℂ)) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
    ((fConst a b c : ℝ) : ℂ) • (extE a * extE b * extI c)

/-- Single-sided Hodge Laplacian `Δ_u = d_u d_u† + d_u† d_u` on `ExtSpace (PhiU n k)`. -/
noncomputable def laplacianU (n k : ℕ) : Module.End ℂ (ExtSpace (PhiU n k)) :=
  dU n k * extAdjoint (dU n k) + extAdjoint (dU n k) * dU n k

/-- Single-sided `l`-action `ρ_+(A)` on `ExtSpace (PhiU n k)` for `A : SoMat n`. -/
noncomputable def lRepU {n k : ℕ} (A : SoMat n) : Module.End ℂ (ExtSpace (PhiU n k)) :=
  -∑ a : PhiU n k, ∑ b : PhiU n k,
    ((soForm (soBracket A (rootMat a.1)) (rootMat b.1)ᵀ : ℝ) : ℂ) • (extE a * extI b)

/-- Casimir operator of the Levi subalgebra `l` acting on `ExtSpace (PhiU n k)`. -/
noncomputable def casimirLU (n k : ℕ) : Module.End ℂ (ExtSpace (PhiU n k)) :=
  (∑ i : Fin n, lRepU (cartanMat i) * lRepU (cartanMat i)) +
  (∑ β : PhiJ n k,
    (lRepU (rootMat β.1) * lRepU (rootMat β.1)ᵀ +
     lRepU (rootMat β.1)ᵀ * lRepU (rootMat β.1)))

lemma star_neg_half : star (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
  simp only [Complex.star_def, map_neg, map_div₀, map_one, map_ofNat]

lemma extAdjoint_extE_phiU {n k : ℕ} (a : PhiU n k) :
    extAdjoint (extE a) = extI a := by
  convert extAdjoint_extE a

lemma extAdjoint_extI_phiU {n k : ℕ} (a : PhiU n k) :
    extAdjoint (extI a) = extE a := by
  convert extAdjoint_extI a

private lemma sum4_sub {α M : Type*} [Fintype α] [AddCommGroup M]
    (f g : α → α → α → α → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, (f a b c d - g a b c d)) =
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) - (∑ a, ∑ b, ∑ c, ∑ d, g a b c d) := by
  simp only [Finset.sum_sub_distrib]

private lemma sum4_add {α M : Type*} [Fintype α] [AddCommGroup M]
    (f g : α → α → α → α → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, (f a b c d + g a b c d)) =
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) + (∑ a, ∑ b, ∑ c, ∑ d, g a b c d) := by
  simp only [Finset.sum_add_distrib]

private lemma sum4_neg {α M : Type*} [Fintype α] [AddCommGroup M]
    (f : α → α → α → α → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, (-f a b c d)) = -(∑ a, ∑ b, ∑ c, ∑ d, f a b c d) := by
  simp only [Finset.sum_neg_distrib]

private lemma sum6_add {α M : Type*} [Fintype α] [AddCommGroup M]
    (f g : α → α → α → α → α → α → M) :
    (∑ a, ∑ b, ∑ c, ∑ p, ∑ q, ∑ r, (f a b c p q r + g a b c p q r)) =
    (∑ a, ∑ b, ∑ c, ∑ p, ∑ q, ∑ r, f a b c p q r) +
    (∑ a, ∑ b, ∑ c, ∑ p, ∑ q, ∑ r, g a b c p q r) := by
  simp only [Finset.sum_add_distrib]

private lemma sum6_sub {α M : Type*} [Fintype α] [AddCommGroup M]
    (f g : α → α → α → α → α → α → M) :
    (∑ a, ∑ b, ∑ c, ∑ p, ∑ q, ∑ r, (f a b c p q r - g a b c p q r)) =
    (∑ a, ∑ b, ∑ c, ∑ p, ∑ q, ∑ r, f a b c p q r) -
    (∑ a, ∑ b, ∑ c, ∑ p, ∑ q, ∑ r, g a b c p q r) := by
  simp only [Finset.sum_sub_distrib]

private lemma sum6_neg {α M : Type*} [Fintype α] [AddCommGroup M]
    (f : α → α → α → α → α → α → M) :
    (∑ a, ∑ b, ∑ c, ∑ p, ∑ q, ∑ r, (-f a b c p q r)) =
    -(∑ a, ∑ b, ∑ c, ∑ p, ∑ q, ∑ r, f a b c p q r) := by
  simp only [Finset.sum_neg_distrib]

private lemma sum5_reord {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : α → α → α → α → α → M) :
    (∑ x, ∑ b, ∑ q, ∑ p, ∑ a, f x b q p a) =
    ∑ a, ∑ b, ∑ p, ∑ q, ∑ x, f x b q p a := by
  calc (∑ x, ∑ b, ∑ q, ∑ p, ∑ a, f x b q p a)
      = ∑ x, ∑ b, ∑ p, ∑ q, ∑ a, f x b q p a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ b, ∑ p, ∑ a, ∑ q, f x b q p a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ b, ∑ a, ∑ p, ∑ q, f x b q p a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ a, ∑ b, ∑ p, ∑ q, f x b q p a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ x, ∑ b, ∑ p, ∑ q, f x b q p a := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ x, ∑ p, ∑ q, f x b q p a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ p, ∑ x, ∑ q, f x b q p a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ p, ∑ q, ∑ x, f x b q p a :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma extAdjoint_dU (n k : ℕ) :
    extAdjoint (dU n k) =
      (-(1 / 2 : ℂ)) • ∑ p : PhiU n k, ∑ q : PhiU n k, ∑ r : PhiU n k,
        ((fConst p q r : ℝ) : ℂ) • (extE r * extI q * extI p) := by
  unfold dU
  rw [extAdjoint_smul, star_neg_half]
  refine congrArg ((-(1 / 2 : ℂ)) • ·) ?_
  simp_rw [extAdjoint_sum, extAdjoint_smul, extAdjoint_mul, extAdjoint_extE_phiU,
    extAdjoint_extI_phiU, Complex.star_def, Complex.conj_ofReal, mul_assoc]

lemma extAdjoint_laplacianU (n k : ℕ) :
    extAdjoint (laplacianU n k) = laplacianU n k := by
  unfold laplacianU
  rw [extAdjoint_add, extAdjoint_mul, extAdjoint_mul, extAdjoint_adjoint]

lemma dU_maps_deg {n k : ℕ} (r : ℕ) {v : ExtSpace (PhiU n k)} (hv : v ∈ degSubspace r) :
    dU n k v ∈ degSubspace (r + 1) := by
  have hterm : ∀ a b c : PhiU n k, (extE a * extE b * extI c) v ∈ degSubspace (r + 1) := by
    intro a b c
    cases r with
    | zero =>
      rw [Module.End.mul_apply, extI_deg_zero c hv, map_zero]
      exact Submodule.zero_mem _
    | succ r =>
      rw [mul_assoc, Module.End.mul_apply, Module.End.mul_apply]
      exact extE_maps_deg a (r + 1) (extE_maps_deg b r (extI_maps_deg c r hv))
  simp only [dU, LinearMap.smul_apply, LinearMap.sum_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hterm a b c))

lemma extAdjoint_dU_maps_deg {n k : ℕ} (r : ℕ) {v : ExtSpace (PhiU n k)}
    (hv : v ∈ degSubspace (r + 1)) : extAdjoint (dU n k) v ∈ degSubspace r := by
  have hterm : ∀ p q s : PhiU n k, (extE s * extI q * extI p) v ∈ degSubspace r := by
    intro p q s
    cases r with
    | zero =>
      rw [Module.End.mul_apply, Module.End.mul_apply]
      have h1 : extI p v ∈ degSubspace 0 := extI_maps_deg p 0 hv
      rw [extI_deg_zero q h1, map_zero]
      exact Submodule.zero_mem _
    | succ r =>
      rw [Module.End.mul_apply, Module.End.mul_apply]
      exact extE_maps_deg s r (extI_maps_deg q r (extI_maps_deg p (r + 1) hv))
  rw [extAdjoint_dU]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ =>
    Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (hterm p q s))

lemma extAdjoint_dU_deg_zero {n k : ℕ} {v : ExtSpace (PhiU n k)} (hv : v ∈ degSubspace 0) :
    extAdjoint (dU n k) v = 0 := by
  rw [extAdjoint_dU]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  rw [Finset.sum_eq_zero, smul_zero]
  intro p _
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => ?_
  rw [Module.End.mul_apply, extI_deg_zero p hv, map_zero, smul_zero]

lemma laplacianU_maps_deg {n k : ℕ} (r : ℕ) {v : ExtSpace (PhiU n k)} (hv : v ∈ degSubspace r) :
    laplacianU n k v ∈ degSubspace r := by
  simp only [laplacianU, LinearMap.add_apply, Module.End.mul_apply]
  refine Submodule.add_mem _ ?_ (extAdjoint_dU_maps_deg r (dU_maps_deg r hv))
  cases r with
  | zero =>
    rw [extAdjoint_dU_deg_zero hv, map_zero]
    exact Submodule.zero_mem _
  | succ r =>
    exact dU_maps_deg r (extAdjoint_dU_maps_deg r hv)

lemma extAdjoint_lRepU {n k : ℕ} (A : SoMat n) :
    extAdjoint (lRepU (n := n) (k := k) A) = lRepU (n := n) (k := k) Aᵀ := by
  unfold lRepU
  rw [extAdjoint_neg, extAdjoint_sum]
  refine congrArg Neg.neg ?_
  simp_rw [extAdjoint_sum, extAdjoint_smul, extAdjoint_mul, extAdjoint_extE_phiU,
    extAdjoint_extI_phiU, Complex.star_def, Complex.conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  refine congrArg (fun r : ℝ => (r : ℂ) • (extE b * extI a)) ?_
  rw [soForm_bracket, ← soForm_transpose, soBracket_transpose, Matrix.transpose_transpose,
    soForm_neg_right, soBracket_skew (rootMat a.1)ᵀ (rootMat b.1), soForm_neg_right, neg_neg,
    ← soForm_bracket]

lemma lRepU_add {n k : ℕ} (A B : SoMat n) :
    lRepU (n := n) (k := k) (A + B) = lRepU A + lRepU B := by
  unfold lRepU
  rw [← neg_add, ← Finset.sum_add_distrib]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [soBracket_add_left, soForm_add_left, Complex.ofReal_add, add_smul]

lemma lRepU_smul {n k : ℕ} (c : ℝ) (A : SoMat n) :
    lRepU (n := n) (k := k) (c • A) = (c : ℂ) • lRepU A := by
  unfold lRepU
  rw [smul_neg, Finset.smul_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [soBracket_smul_left, soForm_smul_left, Complex.ofReal_mul, smul_smul]

lemma lRepU_zero {n k : ℕ} : lRepU (n := n) (k := k) (0 : SoMat n) = 0 := by
  unfold lRepU
  have h : ∀ a b : PhiU n k, soForm (soBracket (0 : SoMat n) (rootMat a.1)) (rootMat b.1)ᵀ = 0 := by
    intro a b; simp [soBracket, soForm_zero_left]
  simp [h]

lemma lRepU_sum {n k : ℕ} {α : Type*} (s : Finset α) (f : α → SoMat n) :
    lRepU (n := n) (k := k) (∑ x ∈ s, f x) = ∑ x ∈ s, lRepU (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lRepU_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lRepU_add, ih]

lemma lRepU_maps_deg {n k : ℕ} (A : SoMat n) (r : ℕ)
    {v : ExtSpace (PhiU n k)} (hv : v ∈ degSubspace r) :
    lRepU A v ∈ degSubspace r := by
  have hterm : ∀ a b : PhiU n k, (extE a * extI b) v ∈ degSubspace r := by
    intro a b
    cases r with
    | zero =>
      rw [Module.End.mul_apply, extI_deg_zero b hv, map_zero]
      exact Submodule.zero_mem _
    | succ r =>
      exact extE_maps_deg a r (extI_maps_deg b r hv)
  simp only [lRepU, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (hterm a b))

/-- Parseval identity restricted to `u_+`: if `IsSoMat X` and `[zMat, X] = w • X` with `0 < w`,
then `soForm X Y = ∑ c : PhiU, soForm X X_cᵀ * soForm X_c Y`. -/
lemma soForm_parseval_U {n k : ℕ} {X Y : SoMat n} (hX : IsSoMat X) {w : ℝ} (hw : 0 < w)
    (hXw : soBracket (zMat n k) X = w • X) :
    soForm X Y = ∑ c : PhiU n k, soForm X (rootMat c.1)ᵀ * soForm (rootMat c.1) Y := by
  have horth : ∀ Z : SoMat n, ∀ z : ℝ, soBracket (zMat n k) Z = z • Z → w + z ≠ 0 →
      soForm X Z = 0 := by
    intro Z z hZz hne
    have h1 : (w + z) * soForm X Z = 0 := by
      have hbr : soForm (soBracket (zMat n k) X) Z + soForm X (soBracket (zMat n k) Z) = 0 := by
        rw [soForm_bracket, soForm_symm (zMat n k), soForm_bracket, soBracket_skew Z (zMat n k),
          soForm_neg_right, neg_add_cancel]
      rw [hXw, hZz, soForm_smul_left, soForm_smul_right] at hbr
      linarith
    exact (mul_eq_zero.mp h1).resolve_left hne
  rw [soForm_parseval hX,
    sum_posRoot_split n k (fun α => soForm X (rootMat α)ᵀ * soForm (rootMat α) Y)]
  have hH : ∑ i : Fin n, soForm X (cartanMat i) * soForm (cartanMat i) Y = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [horth (cartanMat i) 0 (by rw [soBracket_zMat_cartan, zero_smul]) (by linarith), zero_mul]
  have hJ : ∑ γ : PhiJ n k, soForm X (rootMat γ.1)ᵀ * soForm (rootMat γ.1) Y = 0 :=
    Finset.sum_eq_zero fun γ _ => by
      have h0 := horth (rootMat γ.1)ᵀ 0
        (by rw [soBracket_zMat_rootT, γ.2, Nat.cast_zero, neg_zero]) (by linarith)
      rw [h0, zero_mul]
  have hNeg : ∑ α : PosRoot n, soForm X (rootMat α) * soForm (rootMat α)ᵀ Y = 0 :=
    Finset.sum_eq_zero fun α _ => by
      have hnn : (0 : ℝ) ≤ (zWeight n k α : ℝ) := Nat.cast_nonneg _
      have h0 := horth (rootMat α) (zWeight n k α : ℝ) (soBracket_zMat_root n k α) (by linarith)
      rw [h0, zero_mul]
  rw [hH, hJ, hNeg, zero_add, zero_add, add_zero]

/-- Parseval identity restricted to `u_-`: if `IsSoMat X` and `[zMat, X] = (-w) • X` with `0 < w`,
then `soForm X Y = ∑ c : PhiU, soForm X X_c * soForm X_cᵀ Y`. -/
lemma soForm_parseval_U_swap {n k : ℕ} {X Y : SoMat n} (hX : IsSoMat X) {w : ℝ} (hw : 0 < w)
    (hXw : soBracket (zMat n k) X = (-w) • X) :
    soForm X Y = ∑ c : PhiU n k, soForm X (rootMat c.1) * soForm (rootMat c.1)ᵀ Y := by
  have horth : ∀ Z : SoMat n, ∀ z : ℝ, soBracket (zMat n k) Z = z • Z → -w + z ≠ 0 →
      soForm X Z = 0 := by
    intro Z z hZz hne
    have h1 : (-w + z) * soForm X Z = 0 := by
      have hbr : soForm (soBracket (zMat n k) X) Z + soForm X (soBracket (zMat n k) Z) = 0 := by
        rw [soForm_bracket, soForm_symm (zMat n k), soForm_bracket, soBracket_skew Z (zMat n k),
          soForm_neg_right, neg_add_cancel]
      rw [hXw, hZz, soForm_smul_left, soForm_smul_right] at hbr
      linarith
    exact (mul_eq_zero.mp h1).resolve_left hne
  rw [soForm_parseval hX,
    sum_posRoot_split n k (fun α => soForm X (rootMat α) * soForm (rootMat α)ᵀ Y)]
  have hH : ∑ i : Fin n, soForm X (cartanMat i) * soForm (cartanMat i) Y = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [horth (cartanMat i) 0 (by rw [soBracket_zMat_cartan, zero_smul]) (by linarith), zero_mul]
  have hJ : ∑ γ : PhiJ n k, soForm X (rootMat γ.1) * soForm (rootMat γ.1)ᵀ Y = 0 :=
    Finset.sum_eq_zero fun γ _ => by
      have h0 := horth (rootMat γ.1) 0
        (by rw [soBracket_zMat_root, γ.2, Nat.cast_zero]) (by linarith)
      rw [h0, zero_mul]
  have hPos : ∑ α : PosRoot n, soForm X (rootMat α)ᵀ * soForm (rootMat α) Y = 0 :=
    Finset.sum_eq_zero fun α _ => by
      have hnn : (0 : ℝ) ≤ (zWeight n k α : ℝ) := Nat.cast_nonneg _
      have h0 := horth (rootMat α)ᵀ (-(zWeight n k α : ℝ)) (soBracket_zMat_rootT n k α) (by linarith)
      rw [h0, zero_mul]
  rw [hH, hPos, hJ, zero_add, zero_add, zero_add]

lemma lRepU_cartan {n k : ℕ} (i : Fin n) :
    lRepU (n := n) (k := k) (cartanMat i) =
      -∑ a : PhiU n k, ((rootVec a.1 i : ℝ) : ℂ) • (extE a * extI a) := by
  unfold lRepU
  refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
  have hterm : ∀ b : PhiU n k,
      ((soForm (soBracket (cartanMat i) (rootMat a.1)) (rootMat b.1)ᵀ : ℝ) : ℂ) • (extE a * extI b) =
      if b = a then ((rootVec a.1 i : ℝ) : ℂ) • (extE a * extI a) else 0 := by
    intro b
    rw [soBracket_cartan_root, soForm_smul_left, soForm_root_rootT]
    by_cases hba : b = a
    · subst hba; simp
    · have hne : a.1 ≠ b.1 := fun h => hba (Subtype.ext h.symm)
      simp [hba, hne]
  simp_rw [hterm]
  simp

lemma lRepU_cartan_apply {n k : ℕ} (i : Fin n) (v : ExtSpace (PhiU n k)) (S : Finset (PhiU n k)) :
    lRepU (cartanMat i) v S = ((-rootSumU S i : ℝ) : ℂ) * v S := by
  rw [lRepU_cartan]
  simp only [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, Pi.neg_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, extE_mul_extI_apply, mul_ite, mul_zero,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [← Finset.sum_mul, rootSumU, Complex.ofReal_neg, ofReal_finset_sum, neg_mul]

lemma lRepU_cartan_extBasisVec {n k : ℕ} (i : Fin n) (S : Finset (PhiU n k)) :
    lRepU (cartanMat i) (extBasisVec S) = ((-rootSumU S i : ℝ) : ℂ) • extBasisVec S := by
  ext T
  rw [lRepU_cartan_apply]
  simp only [extBasisVec, Pi.smul_apply, smul_eq_mul]
  by_cases h : T = S <;> simp [h]

lemma sum_rhoU_num_eq (n k : ℕ) :
    ∑ a : PhiU n k, ((vecDot (rootVec a.1) (rhoUVec n k) : ℝ) : ℂ) • (extE a * extI a) =
      -∑ i : Fin n, ((rhoUVec n k i : ℝ) : ℂ) • lRepU (cartanMat i) := by
  simp_rw [lRepU_cartan, smul_neg, Finset.sum_neg_distrib, neg_neg, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [finset_sum_smul]
  congr 1
  rw [vecDot, ofReal_finset_sum]
  refine Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_mul, mul_comm]

lemma comm_lRepU_extE {n k : ℕ} (A : SoMat n) (u : PhiU n k) :
    lRepU A * extE u - extE u * lRepU A =
      -∑ a : PhiU n k, ((soForm (soBracket A (rootMat a.1)) (rootMat u.1)ᵀ : ℝ) : ℂ) • extE a := by
  unfold lRepU
  rw [end_comm_neg_left]
  congr 1
  rw [Finset.sum_mul, Finset.mul_sum, end_sum_sub]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, end_sum_sub]
  have hterm : ∀ b : PhiU n k,
      (((soForm (soBracket A (rootMat a.1)) (rootMat b.1)ᵀ : ℝ) : ℂ) • (extE a * extI b)) * extE u -
      extE u * (((soForm (soBracket A (rootMat a.1)) (rootMat b.1)ᵀ : ℝ) : ℂ) • (extE a * extI b)) =
      if b = u then ((soForm (soBracket A (rootMat a.1)) (rootMat u.1)ᵀ : ℝ) : ℂ) • extE a else 0 := by
    intro b
    rw [smul_mul_assoc, mul_smul_comm, ← end_smul_sub, comm_extE_extI_extE]
    split_ifs with h
    · subst h; rfl
    · simp
  simp_rw [hterm]
  simp

lemma comm_lRepU_extI {n k : ℕ} (A : SoMat n) (v : PhiU n k) :
    lRepU A * extI v - extI v * lRepU A =
      ∑ b : PhiU n k, ((soForm (soBracket A (rootMat v.1)) (rootMat b.1)ᵀ : ℝ) : ℂ) • extI b := by
  unfold lRepU
  rw [end_comm_neg_left, Finset.sum_mul, Finset.mul_sum, end_sum_sub]
  have hterm : ∀ a : PhiU n k,
      (∑ b : PhiU n k, ((soForm (soBracket A (rootMat a.1)) (rootMat b.1)ᵀ : ℝ) : ℂ) • (extE a * extI b)) * extI v -
      extI v * (∑ b : PhiU n k, ((soForm (soBracket A (rootMat a.1)) (rootMat b.1)ᵀ : ℝ) : ℂ) • (extE a * extI b)) =
      if a = v then -∑ b : PhiU n k,
        ((soForm (soBracket A (rootMat v.1)) (rootMat b.1)ᵀ : ℝ) : ℂ) • extI b else 0 := by
    intro a
    rw [Finset.sum_mul, Finset.mul_sum, end_sum_sub]
    split_ifs with ha
    · subst ha
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, ← end_smul_sub, comm_extE_extI_extI]
      simp
    · refine Finset.sum_eq_zero fun b _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, ← end_smul_sub, comm_extE_extI_extI]
      simp [ha]
  simp_rw [hterm]
  simp

/-- Normal ordering of `lRepU A * lRepU B` for any `A, B ∈ l`. -/
lemma lRepU_mul_normal {n k : ℕ} {A B : SoMat n}
    (hA : IsSoMat A) (hAz : soBracket (zMat n k) A = 0) :
    lRepU (n := n) (k := k) A * lRepU B =
      (∑ a : PhiU n k, ∑ d : PhiU n k,
        ((soForm (soBracket B (soBracket A (rootMat a.1))) (rootMat d.1)ᵀ : ℝ) : ℂ) • (extE a * extI d)) -
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
        (((soForm (soBracket A (rootMat a.1)) (rootMat p.1)ᵀ : ℝ) : ℂ) *
         ((soForm (soBracket B (rootMat b.1)) (rootMat q.1)ᵀ : ℝ) : ℂ)) •
          (extE a * extE b * extI p * extI q)) := by
  have h1 : lRepU (n := n) (k := k) A * lRepU B =
      ∑ a : PhiU n k, ∑ p : PhiU n k, ∑ b : PhiU n k, ∑ q : PhiU n k,
        (((soForm (soBracket A (rootMat a.1)) (rootMat p.1)ᵀ : ℝ) : ℂ) *
         ((soForm (soBracket B (rootMat b.1)) (rootMat q.1)ᵀ : ℝ) : ℂ)) •
          ((extE a * extI p) * (extE b * extI q)) := by
    unfold lRepU
    rw [neg_mul_neg]
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hcar : ∀ a p b q : PhiU n k,
      (extE a * extI p) * (extE b * extI q) =
        (if p = b then extE a * extI q else 0) - extE a * extE b * extI p * extI q := by
    intro a p b q
    have hpb : extI p * extE b = (if p = b then (1 : Module.End ℂ (ExtSpace (PhiU n k))) else 0) -
        extE b * extI p := by
      have h := extE_extI_anticomm b p
      by_cases h' : p = b
      · subst h'; simp only [↓reduceIte] at h ⊢; exact eq_sub_of_add_eq' h
      · have h'' : b ≠ p := Ne.symm h'
        simp only [h', h'', ↓reduceIte] at h ⊢; exact eq_sub_of_add_eq' h
    calc (extE a * extI p) * (extE b * extI q)
        = extE a * (extI p * extE b) * extI q := by simp only [mul_assoc]
      _ = extE a * ((if p = b then 1 else 0) - extE b * extI p) * extI q := by rw [hpb]
      _ = extE a * (if p = b then 1 else 0) * extI q - extE a * extE b * extI p * extI q := by
            rw [end_mul_sub, end_sub_mul]; simp only [mul_assoc]
      _ = (if p = b then extE a * extI q else 0) - extE a * extE b * extI p * extI q := by
            split_ifs <;> simp
  rw [h1]
  have hsplit : ∀ a p b q : PhiU n k,
      (((soForm (soBracket A (rootMat a.1)) (rootMat p.1)ᵀ : ℝ) : ℂ) *
       ((soForm (soBracket B (rootMat b.1)) (rootMat q.1)ᵀ : ℝ) : ℂ)) •
        ((extE a * extI p) * (extE b * extI q)) =
      (((soForm (soBracket A (rootMat a.1)) (rootMat p.1)ᵀ : ℝ) : ℂ) *
       ((soForm (soBracket B (rootMat b.1)) (rootMat q.1)ᵀ : ℝ) : ℂ)) •
        (if p = b then extE a * extI q else 0) -
      (((soForm (soBracket A (rootMat a.1)) (rootMat p.1)ᵀ : ℝ) : ℂ) *
       ((soForm (soBracket B (rootMat b.1)) (rootMat q.1)ᵀ : ℝ) : ℂ)) •
        (extE a * extE b * extI p * extI q) := fun a p b q => by
    rw [hcar, end_smul_sub]
  simp_rw [hsplit]
  rw [sum4_sub]
  refine congrArg₂ (· - ·) ?_ ?_
  · -- 2-op contraction term
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcollapse :
        (∑ p : PhiU n k, ∑ b : PhiU n k, ∑ q : PhiU n k,
          (((soForm (soBracket A (rootMat a.1)) (rootMat p.1)ᵀ : ℝ) : ℂ) *
           ((soForm (soBracket B (rootMat b.1)) (rootMat q.1)ᵀ : ℝ) : ℂ)) •
            (if p = b then extE a * extI q else 0)) =
        ∑ d : PhiU n k, ∑ p : PhiU n k,
          (((soForm (soBracket A (rootMat a.1)) (rootMat p.1)ᵀ : ℝ) : ℂ) *
           ((soForm (soBracket B (rootMat p.1)) (rootMat d.1)ᵀ : ℝ) : ℂ)) •
            (extE a * extI d) := by
      rw [Finset.sum_comm]
      calc ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
              (((soForm (soBracket A (rootMat a.1)) (rootMat p.1)ᵀ : ℝ) : ℂ) *
               ((soForm (soBracket B (rootMat b.1)) (rootMat q.1)ᵀ : ℝ) : ℂ)) •
                (if p = b then extE a * extI q else 0)
          = ∑ b : PhiU n k, ∑ q : PhiU n k,
              (((soForm (soBracket A (rootMat a.1)) (rootMat b.1)ᵀ : ℝ) : ℂ) *
               ((soForm (soBracket B (rootMat b.1)) (rootMat q.1)ᵀ : ℝ) : ℂ)) •
                (extE a * extI q) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_eq_single b]
              · simp
              · intro p _ hpb; simp [hpb]
              · intro h; exact (h (Finset.mem_univ b)).elim
        _ = ∑ q : PhiU n k, ∑ b : PhiU n k,
              (((soForm (soBracket A (rootMat a.1)) (rootMat b.1)ᵀ : ℝ) : ℂ) *
               ((soForm (soBracket B (rootMat b.1)) (rootMat q.1)ᵀ : ℝ) : ℂ)) •
                (extE a * extI q) := Finset.sum_comm
    rw [hcollapse]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [finset_sum_smul]
    congr 1
    have hparse := soForm_parseval_U
      (X := soBracket A (rootMat a.1)) (Y := soBracket (rootMat d.1)ᵀ B)
      (isSoMat_bracket hA (isSoMat_rootMat a.1))
      (by exact_mod_cast a.2 : (0 : ℝ) < (zWeight n k a.1 : ℝ))
      (soBracket_zMat_of_comm hAz (soBracket_zMat_root n k a.1))
    have hR : ∑ p : PhiU n k,
        soForm (soBracket A (rootMat a.1)) (rootMat p.1)ᵀ *
        soForm (soBracket B (rootMat p.1)) (rootMat d.1)ᵀ =
        soForm (soBracket B (soBracket A (rootMat a.1))) (rootMat d.1)ᵀ := by
      have hstep : soForm (soBracket B (soBracket A (rootMat a.1))) (rootMat d.1)ᵀ =
          soForm (soBracket A (rootMat a.1)) (soBracket (rootMat d.1)ᵀ B) := by
        rw [soBracket_skew B, soForm_neg_left, soForm_bracket, soBracket_skew (rootMat d.1)ᵀ B,
          soForm_neg_right]
      rw [hstep, hparse]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h2 : soForm (soBracket B (rootMat p.1)) (rootMat d.1)ᵀ =
          soForm (rootMat p.1) (soBracket (rootMat d.1)ᵀ B) := by
        rw [soBracket_skew B, soForm_neg_left, soForm_bracket, soBracket_skew (rootMat d.1)ᵀ B,
          soForm_neg_right]
      rw [h2]
    rw [← hR, ofReal_finset_sum]
    refine Finset.sum_congr rfl fun p _ => by rw [Complex.ofReal_mul]
  · -- 4-op term: swap the middle two sums `p` and `b`
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- Lie algebra homomorphism `[lRepU A, lRepU B] = lRepU [A, B]` for `A, B ∈ l`. -/
lemma lRepU_bracket {n k : ℕ} {A B : SoMat n}
    (hA : IsSoMat A) (hAz : soBracket (zMat n k) A = 0)
    (hB : IsSoMat B) (hBz : soBracket (zMat n k) B = 0) :
    lRepU (n := n) (k := k) A * lRepU B - lRepU B * lRepU A = lRepU (soBracket A B) := by
  rw [lRepU_mul_normal hA hAz, lRepU_mul_normal hB hBz]
  have h4eq :
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
        (((soForm (soBracket B (rootMat a.1)) (rootMat p.1)ᵀ : ℝ) : ℂ) *
         ((soForm (soBracket A (rootMat b.1)) (rootMat q.1)ᵀ : ℝ) : ℂ)) •
          (extE a * extE b * extI p * extI q)) =
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
        (((soForm (soBracket A (rootMat a.1)) (rootMat p.1)ᵀ : ℝ) : ℂ) *
         ((soForm (soBracket B (rootMat b.1)) (rootMat q.1)ᵀ : ℝ) : ℂ)) •
          (extE a * extE b * extI p * extI q)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [mul_comm]
    congr 1
    calc extE b * extE a * extI q * extI p
        = (-(extE a * extE b)) * (extI q * extI p) := by rw [extE_mul_extE_neg b a, mul_assoc]
      _ = (-(extE a * extE b)) * (-(extI p * extI q)) := by rw [extI_mul_extI_neg q p]
      _ = extE a * extE b * extI p * extI q := by rw [neg_mul_neg]; simp only [mul_assoc]
  rw [h4eq, sub_sub_sub_cancel_right]
  unfold lRepU
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← end_sub_smul, ← neg_smul]
  congr 1
  have hjac : soForm (soBracket B (soBracket A (rootMat a.1))) (rootMat d.1)ᵀ -
      soForm (soBracket A (soBracket B (rootMat a.1))) (rootMat d.1)ᵀ =
      -soForm (soBracket (soBracket A B) (rootMat a.1)) (rootMat d.1)ᵀ := by
    have hj := soBracket_jacobi A B (rootMat a.1)
    have h0 : soForm (soBracket (soBracket A B) (rootMat a.1) +
        soBracket (soBracket B (rootMat a.1)) A +
        soBracket (soBracket (rootMat a.1) A) B) (rootMat d.1)ᵀ = 0 := by
      rw [hj, soForm_zero_left]
    rw [soForm_add_left, soForm_add_left,
      soBracket_skew (soBracket B (rootMat a.1)) A, soForm_neg_left,
      soBracket_skew (rootMat a.1) A, soBracket_skew (-(soBracket A (rootMat a.1))) B,
      ← neg_one_smul ℝ (soBracket A (rootMat a.1)), soBracket_smul_right,
      neg_one_smul, neg_neg] at h0
    linarith
  exact_mod_cast hjac

/-- Every `A ∈ l` commutes with `dU`. -/
lemma comm_lRepU_dU {n k : ℕ} {A : SoMat n}
    (hA : IsSoMat A) (hAz : soBracket (zMat n k) A = 0) :
    lRepU (n := n) (k := k) A * dU n k = dU n k * lRepU (n := n) (k := k) A := by
  rw [← sub_eq_zero]
  unfold dU
  rw [mul_smul_comm, smul_mul_assoc, ← end_smul_sub]
  suffices hsum : ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
      ((fConst a b c : ℝ) : ℂ) •
        (lRepU A * (extE a * extE b * extI c) - (extE a * extE b * extI c) * lRepU A) = 0 by
    have h0 :
        lRepU A * (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
            ((fConst a b c : ℝ) : ℂ) • (extE a * extE b * extI c)) -
        (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
            ((fConst a b c : ℝ) : ℂ) • (extE a * extE b * extI c)) * lRepU A = 0 := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, end_sum_sub,
        mul_smul_comm, smul_mul_assoc, ← end_smul_sub]
      exact hsum
    rw [h0, smul_zero]
  have hexp : ∀ a b c : PhiU n k,
      lRepU A * (extE a * extE b * extI c) - (extE a * extE b * extI c) * lRepU A =
      (-∑ u : PhiU n k, ((soForm (soBracket A (rootMat u.1)) (rootMat a.1)ᵀ : ℝ) : ℂ) •
          (extE u * extE b * extI c)) +
      (-∑ u : PhiU n k, ((soForm (soBracket A (rootMat u.1)) (rootMat b.1)ᵀ : ℝ) : ℂ) •
          (extE a * extE u * extI c)) +
      (∑ u : PhiU n k, ((soForm (soBracket A (rootMat c.1)) (rootMat u.1)ᵀ : ℝ) : ℂ) •
          (extE a * extE b * extI u)) := by
    intro a b c
    rw [end_comm_mul3, comm_lRepU_extE, comm_lRepU_extE, comm_lRepU_extI]
    simp only [end_neg_mul, end_mul_neg, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, mul_assoc]
  simp_rw [hexp, smul_add, Finset.sum_add_distrib]
  have hS1 : (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
      ((fConst a b c : ℝ) : ℂ) •
        (-∑ u : PhiU n k, ((soForm (soBracket A (rootMat u.1)) (rootMat a.1)ᵀ : ℝ) : ℂ) •
          (extE u * extE b * extI c))) =
      ∑ u : PhiU n k, ∑ v : PhiU n k, ∑ w : PhiU n k,
        ((-soForm (soBracket (soBracket A (rootMat u.1)) (rootMat v.1)) (rootMat w.1)ᵀ : ℝ) : ℂ) •
          (extE u * extE v * extI w) := by
    simp_rw [smul_neg, Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib, ← neg_smul]
    calc ∑ a : PhiU n k, ∑ v : PhiU n k, ∑ w : PhiU n k, ∑ u : PhiU n k,
          (-(((fConst a v w : ℝ) : ℂ) * ((soForm (soBracket A (rootMat u.1)) (rootMat a.1)ᵀ : ℝ) : ℂ))) •
            (extE u * extE v * extI w)
        = ∑ v : PhiU n k, ∑ a : PhiU n k, ∑ w : PhiU n k, ∑ u : PhiU n k,
          (-(((fConst a v w : ℝ) : ℂ) * ((soForm (soBracket A (rootMat u.1)) (rootMat a.1)ᵀ : ℝ) : ℂ))) •
            (extE u * extE v * extI w) := Finset.sum_comm
      _ = ∑ v : PhiU n k, ∑ w : PhiU n k, ∑ a : PhiU n k, ∑ u : PhiU n k,
          (-(((fConst a v w : ℝ) : ℂ) * ((soForm (soBracket A (rootMat u.1)) (rootMat a.1)ᵀ : ℝ) : ℂ))) •
            (extE u * extE v * extI w) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ v : PhiU n k, ∑ w : PhiU n k, ∑ u : PhiU n k, ∑ a : PhiU n k,
          (-(((fConst a v w : ℝ) : ℂ) * ((soForm (soBracket A (rootMat u.1)) (rootMat a.1)ᵀ : ℝ) : ℂ))) •
            (extE u * extE v * extI w) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ v : PhiU n k, ∑ u : PhiU n k, ∑ w : PhiU n k, ∑ a : PhiU n k,
          (-(((fConst a v w : ℝ) : ℂ) * ((soForm (soBracket A (rootMat u.1)) (rootMat a.1)ᵀ : ℝ) : ℂ))) •
            (extE u * extE v * extI w) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ u : PhiU n k, ∑ v : PhiU n k, ∑ w : PhiU n k, ∑ a : PhiU n k,
          (-(((fConst a v w : ℝ) : ℂ) * ((soForm (soBracket A (rootMat u.1)) (rootMat a.1)ᵀ : ℝ) : ℂ))) •
            (extE u * extE v * extI w) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
            Finset.sum_congr rfl fun w _ => ?_
          rw [finset_sum_smul]
          congr 1
          have hparse := soForm_parseval_U
            (X := soBracket A (rootMat u.1)) (Y := soBracket (rootMat v.1) (rootMat w.1)ᵀ)
            (isSoMat_bracket hA (isSoMat_rootMat u.1))
            (by exact_mod_cast u.2 : (0 : ℝ) < (zWeight n k u.1 : ℝ))
            (soBracket_zMat_of_comm hAz (soBracket_zMat_root n k u.1))
          have hR : ∑ a : PhiU n k, fConst a v w * soForm (soBracket A (rootMat u.1)) (rootMat a.1)ᵀ =
              soForm (soBracket (soBracket A (rootMat u.1)) (rootMat v.1)) (rootMat w.1)ᵀ := by
            rw [soForm_bracket, hparse]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [fConst, soForm_bracket, mul_comm]
          rw [← hR, Complex.ofReal_neg, ofReal_finset_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_mul]
  have hS2 : (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
      ((fConst a b c : ℝ) : ℂ) •
        (-∑ u : PhiU n k, ((soForm (soBracket A (rootMat u.1)) (rootMat b.1)ᵀ : ℝ) : ℂ) •
          (extE a * extE u * extI c))) =
      ∑ u : PhiU n k, ∑ v : PhiU n k, ∑ w : PhiU n k,
        ((-soForm (soBracket (rootMat u.1) (soBracket A (rootMat v.1))) (rootMat w.1)ᵀ : ℝ) : ℂ) •
          (extE u * extE v * extI w) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [smul_neg, Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib, ← neg_smul]
    calc ∑ b : PhiU n k, ∑ w : PhiU n k, ∑ v : PhiU n k,
          (-(((fConst u b w : ℝ) : ℂ) * ((soForm (soBracket A (rootMat v.1)) (rootMat b.1)ᵀ : ℝ) : ℂ))) •
            (extE u * extE v * extI w)
        = ∑ w : PhiU n k, ∑ b : PhiU n k, ∑ v : PhiU n k,
          (-(((fConst u b w : ℝ) : ℂ) * ((soForm (soBracket A (rootMat v.1)) (rootMat b.1)ᵀ : ℝ) : ℂ))) •
            (extE u * extE v * extI w) := Finset.sum_comm
      _ = ∑ w : PhiU n k, ∑ v : PhiU n k, ∑ b : PhiU n k,
          (-(((fConst u b w : ℝ) : ℂ) * ((soForm (soBracket A (rootMat v.1)) (rootMat b.1)ᵀ : ℝ) : ℂ))) •
            (extE u * extE v * extI w) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ v : PhiU n k, ∑ w : PhiU n k, ∑ b : PhiU n k,
          (-(((fConst u b w : ℝ) : ℂ) * ((soForm (soBracket A (rootMat v.1)) (rootMat b.1)ᵀ : ℝ) : ℂ))) •
            (extE u * extE v * extI w) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
          rw [finset_sum_smul]
          congr 1
          have hparse := soForm_parseval_U
            (X := soBracket A (rootMat v.1)) (Y := soBracket (rootMat w.1)ᵀ (rootMat u.1))
            (isSoMat_bracket hA (isSoMat_rootMat v.1))
            (by exact_mod_cast v.2 : (0 : ℝ) < (zWeight n k v.1 : ℝ))
            (soBracket_zMat_of_comm hAz (soBracket_zMat_root n k v.1))
          have hR : ∑ b : PhiU n k, fConst u b w * soForm (soBracket A (rootMat v.1)) (rootMat b.1)ᵀ =
              soForm (soBracket (rootMat u.1) (soBracket A (rootMat v.1))) (rootMat w.1)ᵀ := by
            have hstep : soForm (soBracket (rootMat u.1) (soBracket A (rootMat v.1))) (rootMat w.1)ᵀ =
                soForm (soBracket A (rootMat v.1)) (soBracket (rootMat w.1)ᵀ (rootMat u.1)) := by
              rw [soForm_bracket, soForm_symm, soForm_bracket, soForm_symm]
            rw [hstep, hparse]
            refine Finset.sum_congr rfl fun b _ => ?_
            have hc : fConst u b w = soForm (rootMat b.1) (soBracket (rootMat w.1)ᵀ (rootMat u.1)) := by
              rw [fConst, soForm_bracket, soForm_symm, soForm_bracket, soForm_symm]
            rw [hc, mul_comm]
          rw [← hR, Complex.ofReal_neg, ofReal_finset_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b _ => by rw [Complex.ofReal_mul]
  have hS3 : (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
      ((fConst a b c : ℝ) : ℂ) •
        (∑ u : PhiU n k, ((soForm (soBracket A (rootMat c.1)) (rootMat u.1)ᵀ : ℝ) : ℂ) •
          (extE a * extE b * extI u))) =
      ∑ u : PhiU n k, ∑ v : PhiU n k, ∑ w : PhiU n k,
        ((soForm (soBracket A (soBracket (rootMat u.1) (rootMat v.1))) (rootMat w.1)ᵀ : ℝ) : ℂ) •
          (extE u * extE v * extI w) := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [finset_sum_smul]
    congr 1
    have hparse := soForm_parseval_U_swap
      (X := soBracket A (rootMat w.1)ᵀ) (Y := soBracket (rootMat u.1) (rootMat v.1))
      (isSoMat_bracket hA (isSoMat_transpose (isSoMat_rootMat w.1)))
      (by exact_mod_cast w.2 : (0 : ℝ) < (zWeight n k w.1 : ℝ))
      (soBracket_zMat_of_comm hAz (soBracket_zMat_rootT n k w.1))
    have hR : ∑ c : PhiU n k, fConst u v c * soForm (soBracket A (rootMat c.1)) (rootMat w.1)ᵀ =
        soForm (soBracket A (soBracket (rootMat u.1) (rootMat v.1))) (rootMat w.1)ᵀ := by
      have hstep : soForm (soBracket A (soBracket (rootMat u.1) (rootMat v.1))) (rootMat w.1)ᵀ =
          -soForm (soBracket A (rootMat w.1)ᵀ) (soBracket (rootMat u.1) (rootMat v.1)) := by
        rw [soBracket_skew A, soForm_neg_left, soForm_bracket, soForm_symm]
      rw [hstep, hparse, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have h1 : soForm (soBracket A (rootMat c.1)) (rootMat w.1)ᵀ =
          -soForm (soBracket A (rootMat w.1)ᵀ) (rootMat c.1) := by
        rw [soForm_bracket, soBracket_skew (rootMat c.1), soForm_neg_right, ← soForm_bracket]
      rw [h1, fConst, soForm_symm (rootMat c.1)ᵀ]; ring
    rw [← hR, ofReal_finset_sum]
    refine Finset.sum_congr rfl fun c _ => by rw [Complex.ofReal_mul]
  rw [hS1, hS2, hS3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [← add_smul, ← add_smul]
  have hjac : -soForm (soBracket (soBracket A (rootMat u.1)) (rootMat v.1)) (rootMat w.1)ᵀ +
      -soForm (soBracket (rootMat u.1) (soBracket A (rootMat v.1))) (rootMat w.1)ᵀ +
      soForm (soBracket A (soBracket (rootMat u.1) (rootMat v.1))) (rootMat w.1)ᵀ = 0 := by
    have hj := soBracket_jacobi A (rootMat u.1) (rootMat v.1)
    have h0 : soForm (soBracket (soBracket A (rootMat u.1)) (rootMat v.1) +
        soBracket (soBracket (rootMat u.1) (rootMat v.1)) A +
        soBracket (soBracket (rootMat v.1) A) (rootMat u.1)) (rootMat w.1)ᵀ = 0 := by
      rw [hj, soForm_zero_left]
    rw [soForm_add_left, soForm_add_left,
      soBracket_skew (soBracket (rootMat u.1) (rootMat v.1)) A, soForm_neg_left,
      soBracket_skew (rootMat v.1) A, soBracket_skew (-(soBracket A (rootMat v.1))) (rootMat u.1),
      ← neg_one_smul ℝ (soBracket A (rootMat v.1)), soBracket_smul_right,
      neg_one_smul, neg_neg] at h0
    linarith
  have hC : ((-soForm (soBracket (soBracket A (rootMat u.1)) (rootMat v.1)) (rootMat w.1)ᵀ : ℝ) : ℂ) +
      ((-soForm (soBracket (rootMat u.1) (soBracket A (rootMat v.1))) (rootMat w.1)ᵀ : ℝ) : ℂ) +
      ((soForm (soBracket A (soBracket (rootMat u.1) (rootMat v.1))) (rootMat w.1)ᵀ : ℝ) : ℂ) = 0 := by
    exact_mod_cast hjac
  rw [hC, zero_smul]

lemma comm_lRepU_laplacianU {n k : ℕ} {A : SoMat n}
    (hA : IsSoMat A) (hAz : soBracket (zMat n k) A = 0)
    (hATz : soBracket (zMat n k) Aᵀ = 0) :
    lRepU (n := n) (k := k) A * laplacianU n k = laplacianU n k * lRepU (n := n) (k := k) A := by
  have hd : lRepU (n := n) (k := k) A * dU n k = dU n k * lRepU A := comm_lRepU_dU hA hAz
  have hdT : lRepU (n := n) (k := k) A * extAdjoint (dU n k) = extAdjoint (dU n k) * lRepU A := by
    have h := congrArg extAdjoint (comm_lRepU_dU (isSoMat_transpose hA) hATz)
    rw [extAdjoint_mul, extAdjoint_mul, extAdjoint_lRepU, Matrix.transpose_transpose] at h
    exact h.symm
  unfold laplacianU
  rw [mul_add, add_mul, ← mul_assoc, hd, mul_assoc, hdT, ← mul_assoc,
    ← mul_assoc (lRepU A), hdT, mul_assoc (extAdjoint (dU n k)), hd, ← mul_assoc]

/-- Exact CAR anticommutator `{e_a e_b i_c, e_r i_q i_p}` in normal order (6-op terms cancel!). -/
private lemma anticomm_e2i_ei2 {ι : Type*} [Fintype ι] [LinearOrder ι] (a b c p q r : ι) :
    (extE a * extE b * extI c) * (extE r * extI q * extI p) +
    (extE r * extI q * extI p) * (extE a * extE b * extI c) =
      (if c = r then extE a * extE b * extI q * extI p else 0) +
      ((if p = a then (if q = b then extE r * extI c else 0) else 0) -
       (if p = b then (if q = a then extE r * extI c else 0) else 0)) +
      (-(if p = a then extE r * extE b * extI q * extI c else 0) +
       (if p = b then extE r * extE a * extI q * extI c else 0) +
       (if q = a then extE r * extE b * extI p * extI c else 0) -
       (if q = b then extE r * extE a * extI p * extI c else 0)) := by
  have hcr : extI c * extE r = (if c = r then (1 : Module.End ℂ (ExtSpace ι)) else 0) - extE r * extI c := by
    have h := extE_extI_anticomm r c
    have hi : (if r = c then (1 : Module.End ℂ (ExtSpace ι)) else 0) = if c = r then 1 else 0 := by
      simp only [eq_comm]
    rw [hi] at h; exact eq_sub_of_add_eq' h
  have h1 : (extE a * extE b * extI c) * (extE r * extI q * extI p) =
      (if c = r then extE a * extE b * extI q * extI p else 0) -
      extE a * extE b * extE r * extI c * extI q * extI p := by
    calc (extE a * extE b * extI c) * (extE r * extI q * extI p)
        = extE a * extE b * (extI c * extE r) * extI q * extI p := by simp only [mul_assoc]
      _ = extE a * extE b * ((if c = r then 1 else 0) - extE r * extI c) * extI q * extI p := by rw [hcr]
      _ = extE a * extE b * (if c = r then 1 else 0) * extI q * extI p -
            extE a * extE b * extE r * extI c * extI q * extI p := by
            rw [end_mul_sub, end_sub_mul, end_sub_mul]; simp only [mul_assoc]
      _ = (if c = r then extE a * extE b * extI q * extI p else 0) -
            extE a * extE b * extE r * extI c * extI q * extI p := by split_ifs <;> simp
  have hqb : extI q * extE b = (if q = b then (1 : Module.End ℂ (ExtSpace ι)) else 0) - extE b * extI q := by
    have h := extE_extI_anticomm b q
    have hi : (if b = q then (1 : Module.End ℂ (ExtSpace ι)) else 0) = if q = b then 1 else 0 := by
      simp only [eq_comm]
    rw [hi] at h; exact eq_sub_of_add_eq' h
  have hqa : extI q * extE a = (if q = a then (1 : Module.End ℂ (ExtSpace ι)) else 0) - extE a * extI q := by
    have h := extE_extI_anticomm a q
    have hi : (if a = q then (1 : Module.End ℂ (ExtSpace ι)) else 0) = if q = a then 1 else 0 := by
      simp only [eq_comm]
    rw [hi] at h; exact eq_sub_of_add_eq' h
  have hmid : extI q * extI p * (extE a * extE b) =
      ((if p = a then (if q = b then (1 : Module.End ℂ (ExtSpace ι)) else 0) else 0) -
       (if p = b then (if q = a then 1 else 0) else 0)) +
      (-(if p = a then extE b * extI q else 0) +
       (if p = b then extE a * extI q else 0) +
       (if q = a then extE b * extI p else 0) -
       (if q = b then extE a * extI p else 0)) +
      extE a * extE b * extI q * extI p := by
    have hp := extI_mul_extE_extE p a b
    have hq := extI_mul_extE_extE q a b
    have hstep1 : extI q * extI p * (extE a * extE b) =
        extI q * ((if p = a then extE b else 0) - (if p = b then extE a else 0)) +
        extI q * (extE a * extE b) * extI p := by
      calc extI q * extI p * (extE a * extE b)
          = extI q * (extI p * (extE a * extE b)) := by simp only [mul_assoc]
        _ = extI q * ((if p = a then extE b else 0) - (if p = b then extE a else 0) +
              extE a * extE b * extI p) := by rw [hp]
        _ = _ := by rw [mul_add]; simp only [mul_assoc]
    have ha1 : extI q * (if p = a then extE b else 0) =
        (if p = a then (if q = b then (1 : Module.End ℂ (ExtSpace ι)) else 0) else 0) -
        (if p = a then extE b * extI q else 0) := by
      by_cases hpa : p = a
      · simp only [hpa, ↓reduceIte, hqb]
      · simp [hpa]
    have ha2 : extI q * (if p = b then extE a else 0) =
        (if p = b then (if q = a then (1 : Module.End ℂ (ExtSpace ι)) else 0) else 0) -
        (if p = b then extE a * extI q else 0) := by
      by_cases hpb : p = b
      · simp only [hpb, ↓reduceIte, hqa]
      · simp [hpb]
    have ha3 : extI q * (extE a * extE b) * extI p =
        (if q = a then extE b * extI p else 0) - (if q = b then extE a * extI p else 0) +
        extE a * extE b * extI q * extI p := by
      rw [hq, add_mul, end_sub_mul]
      have t1 : (if q = a then extE b else 0) * extI p = if q = a then extE b * extI p else 0 := by
        split_ifs <;> simp
      have t2 : (if q = b then extE a else 0) * extI p = if q = b then extE a * extI p else 0 := by
        split_ifs <;> simp
      rw [t1, t2]
    rw [hstep1, end_mul_sub, ha1, ha2, ha3]
    abel
  have h2 : (extE r * extI q * extI p) * (extE a * extE b * extI c) =
      ((if p = a then (if q = b then extE r * extI c else 0) else 0) -
       (if p = b then (if q = a then extE r * extI c else 0) else 0)) +
      (-(if p = a then extE r * extE b * extI q * extI c else 0) +
       (if p = b then extE r * extE a * extI q * extI c else 0) +
       (if q = a then extE r * extE b * extI p * extI c else 0) -
       (if q = b then extE r * extE a * extI p * extI c else 0)) +
      extE r * extE a * extE b * extI q * extI p * extI c := by
    have hassoc : (extE r * extI q * extI p) * (extE a * extE b * extI c) =
        extE r * (extI q * extI p * (extE a * extE b)) * extI c := by simp only [mul_assoc]
    rw [hassoc, hmid]
    simp only [mul_add, add_mul, end_mul_sub, end_sub_mul, end_mul_neg, end_neg_mul]
    have s1 : extE r * (if p = a then if q = b then (1 : Module.End ℂ (ExtSpace ι)) else 0 else 0) * extI c =
        if p = a then if q = b then extE r * extI c else 0 else 0 := by split_ifs <;> simp
    have s2 : extE r * (if p = b then if q = a then (1 : Module.End ℂ (ExtSpace ι)) else 0 else 0) * extI c =
        if p = b then if q = a then extE r * extI c else 0 else 0 := by split_ifs <;> simp
    have s3 : extE r * (if p = a then extE b * extI q else 0) * extI c =
        if p = a then extE r * extE b * extI q * extI c else 0 := by split_ifs <;> simp [mul_assoc]
    have s4 : extE r * (if p = b then extE a * extI q else 0) * extI c =
        if p = b then extE r * extE a * extI q * extI c else 0 := by split_ifs <;> simp [mul_assoc]
    have s5 : extE r * (if q = a then extE b * extI p else 0) * extI c =
        if q = a then extE r * extE b * extI p * extI c else 0 := by split_ifs <;> simp [mul_assoc]
    have s6 : extE r * (if q = b then extE a * extI p else 0) * extI c =
        if q = b then extE r * extE a * extI p * extI c else 0 := by split_ifs <;> simp [mul_assoc]
    rw [s1, s2, s3, s4, s5, s6]
    simp only [mul_assoc]
  have h6 : extE r * extE a * extE b * extI q * extI p * extI c =
      extE a * extE b * extE r * extI c * extI q * extI p := by
    have he : extE r * extE a * extE b = extE a * extE b * extE r := (extE_cycle3 r a b).symm
    have hi : extI q * extI p * extI c = extI c * extI q * extI p := by
      calc extI q * extI p * extI c
          = extI q * (extI p * extI c) := by rw [mul_assoc]
        _ = extI q * (-(extI c * extI p)) := by rw [extI_mul_extI_neg p c]
        _ = -((extI q * extI c) * extI p) := by rw [end_mul_neg, mul_assoc]
        _ = -((-(extI c * extI q)) * extI p) := by rw [extI_mul_extI_neg q c]
        _ = extI c * extI q * extI p := by rw [end_neg_mul, neg_neg]
    calc extE r * extE a * extE b * extI q * extI p * extI c
        = (extE r * extE a * extE b) * (extI q * extI p * extI c) := by simp only [mul_assoc]
      _ = (extE a * extE b * extE r) * (extI c * extI q * extI p) := by rw [he, hi]
      _ = extE a * extE b * extE r * extI c * extI q * extI p := by simp only [mul_assoc]
  rw [h1, h2, h6]
  abel

lemma casimirLEntry_symm {n k : ℕ} (a b : PhiU n k) :
    casimirLEntry a b = casimirLEntry b a := by
  have h1 := kostant_quadratic_eq a b
  have h2 := kostant_quadratic_eq b a
  have hsum : (∑ p : PhiU n k, ∑ q : PhiU n k,
      soForm (soBracket (rootMat p.1) (rootMat q.1)) (rootMat a.1)ᵀ *
      soForm (soBracket (rootMat p.1) (rootMat q.1)) (rootMat b.1)ᵀ) =
      ∑ p : PhiU n k, ∑ q : PhiU n k,
      soForm (soBracket (rootMat p.1) (rootMat q.1)) (rootMat b.1)ᵀ *
      soForm (soBracket (rootMat p.1) (rootMat q.1)) (rootMat a.1)ᵀ :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => mul_comm _ _
  by_cases hab : a = b
  · subst hab; rfl
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ↓reduceIte, add_zero] at h1 h2
    linarith

private lemma laplacianU_expand_start (n k : ℕ) :
    laplacianU n k =
      (1 / 4 : ℂ) • ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        ∑ p : PhiU n k, ∑ q : PhiU n k, ∑ r : PhiU n k,
          (((fConst a b c : ℝ) : ℂ) * ((fConst p q r : ℝ) : ℂ)) •
            ((extE a * extE b * extI c) * (extE r * extI q * extI p) +
             (extE r * extI q * extI p) * (extE a * extE b * extI c)) := by
  unfold laplacianU
  rw [extAdjoint_dU, dU]
  have hc : (-(1 / 2 : ℂ)) * (-(1 / 2 : ℂ)) = (1 / 4 : ℂ) := by ring
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hc,
      smul_mul_assoc, mul_smul_comm, smul_smul, hc, ← smul_add]
  refine congrArg ((1 / 4 : ℂ) • ·) ?_
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hswap :
      (∑ p : PhiU n k, ∑ q : PhiU n k, ∑ r : PhiU n k,
        ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
          (((fConst p q r : ℝ) : ℂ) * ((fConst a b c : ℝ) : ℂ)) •
            ((extE r * extI q * extI p) * (extE a * extE b * extI c))) =
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
        ∑ p : PhiU n k, ∑ q : PhiU n k, ∑ r : PhiU n k,
          (((fConst a b c : ℝ) : ℂ) * ((fConst p q r : ℝ) : ℂ)) •
            ((extE r * extI q * extI p) * (extE a * extE b * extI c))) := by
    let G : (PhiU n k × PhiU n k × PhiU n k) → (PhiU n k × PhiU n k × PhiU n k) →
        Module.End ℂ (ExtSpace (PhiU n k)) :=
      fun u v => (((fConst v.1 v.2.1 v.2.2 : ℝ) : ℂ) * ((fConst u.1 u.2.1 u.2.2 : ℝ) : ℂ)) •
        ((extE u.2.2 * extI u.2.1 * extI u.1) * (extE v.1 * extE v.2.1 * extI v.2.2))
    have h1 : ∀ x y z u v w : PhiU n k,
        ((fConst x y z : ℝ) : ℂ) * ((fConst u v w : ℝ) : ℂ) =
        ((fConst u v w : ℝ) : ℂ) * ((fConst x y z : ℝ) : ℂ) := fun _ _ _ _ _ _ => mul_comm _ _
    calc _ = ∑ u : PhiU n k × PhiU n k × PhiU n k, ∑ v : PhiU n k × PhiU n k × PhiU n k, G u v := by
            simp only [G, Fintype.sum_prod_type, h1]
      _ = ∑ v : PhiU n k × PhiU n k × PhiU n k, ∑ u : PhiU n k × PhiU n k × PhiU n k, G u v :=
            Finset.sum_comm
      _ = _ := by simp only [G, Fintype.sum_prod_type]
  rw [hswap, ← sum6_add]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => (smul_add _ _ _).symm

private lemma laplacianU_expand_P1 (n k : ℕ) :
    (1 / 4 : ℂ) • (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
      ∑ p : PhiU n k, ∑ q : PhiU n k, ∑ r : PhiU n k,
        (((fConst a b c : ℝ) : ℂ) * ((fConst p q r : ℝ) : ℂ)) •
          (if c = r then extE a * extE b * extI q * extI p else 0)) =
    (-(1 / 4 : ℂ)) • (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
      ((∑ x : PhiU n k, fConst a b x * fConst p q x : ℝ) : ℂ) •
        (extE a * extE b * extI p * extI q)) := by
  have hcoll : ∀ a b c p q : PhiU n k,
      (∑ r : PhiU n k, (((fConst a b c : ℝ) : ℂ) * ((fConst p q r : ℝ) : ℂ)) •
        (if c = r then extE a * extE b * extI q * extI p else 0)) =
      -((((fConst a b c : ℝ) : ℂ) * ((fConst p q c : ℝ) : ℂ)) •
        (extE a * extE b * extI p * extI q)) := by
    intro a b c p q
    rw [Finset.sum_eq_single c]
    · simp only [↓reduceIte, ← smul_neg]
      congr 1
      rw [mul_assoc (extE a * extE b), extI_mul_extI_neg q p, end_mul_neg]; simp only [mul_assoc]
    · intro r _ hrc; simp [Ne.symm hrc]
    · intro h; exact (h (Finset.mem_univ c)).elim
  simp_rw [hcoll, Finset.sum_neg_distrib, smul_neg, ← neg_smul]
  refine congrArg ((-(1 / 4 : ℂ)) • ·) ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc ∑ c : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
          (((fConst a b c : ℝ) : ℂ) * ((fConst p q c : ℝ) : ℂ)) •
            (extE a * extE b * extI p * extI q)
      = ∑ p : PhiU n k, ∑ c : PhiU n k, ∑ q : PhiU n k,
          (((fConst a b c : ℝ) : ℂ) * ((fConst p q c : ℝ) : ℂ)) •
            (extE a * extE b * extI p * extI q) := Finset.sum_comm
    _ = ∑ p : PhiU n k, ∑ q : PhiU n k, ∑ c : PhiU n k,
          (((fConst a b c : ℝ) : ℂ) * ((fConst p q c : ℝ) : ℂ)) •
            (extE a * extE b * extI p * extI q) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [finset_sum_smul, ofReal_finset_sum]
          congr 1; refine Finset.sum_congr rfl fun x _ => by rw [Complex.ofReal_mul]

private lemma laplacianU_expand_P2 (n k : ℕ) :
    (1 / 4 : ℂ) • (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
      ∑ p : PhiU n k, ∑ q : PhiU n k, ∑ r : PhiU n k,
        (((fConst a b c : ℝ) : ℂ) * ((fConst p q r : ℝ) : ℂ)) •
          ((if p = a then if q = b then extE r * extI c else 0 else 0) -
           (if p = b then if q = a then extE r * extI c else 0 else 0))) =
    (1 / 2 : ℂ) • (∑ c : PhiU n k, ∑ r : PhiU n k,
      ((∑ p : PhiU n k, ∑ q : PhiU n k, fConst p q c * fConst p q r : ℝ) : ℂ) •
        (extE r * extI c)) := by
  have hcoll : ∀ a b c : PhiU n k,
      (∑ p : PhiU n k, ∑ q : PhiU n k, ∑ r : PhiU n k,
        (((fConst a b c : ℝ) : ℂ) * ((fConst p q r : ℝ) : ℂ)) •
          ((if p = a then if q = b then extE r * extI c else 0 else 0) -
           (if p = b then if q = a then extE r * extI c else 0 else 0))) =
      ∑ r : PhiU n k,
        ((2 : ℂ) * (((fConst a b c : ℝ) : ℂ) * ((fConst a b r : ℝ) : ℂ))) • (extE r * extI c) := by
    intro a b c
    simp_rw [end_smul_sub, Finset.sum_sub_distrib]
    have hA : (∑ p : PhiU n k, ∑ q : PhiU n k, ∑ r : PhiU n k,
        (((fConst a b c : ℝ) : ℂ) * ((fConst p q r : ℝ) : ℂ)) •
          (if p = a then if q = b then extE r * extI c else 0 else 0)) =
        ∑ r : PhiU n k, (((fConst a b c : ℝ) : ℂ) * ((fConst a b r : ℝ) : ℂ)) • (extE r * extI c) := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro q _ hqb; simp [hqb]
        · intro h; exact (h (Finset.mem_univ b)).elim
      · intro p _ hpa; simp [hpa]
      · intro h; exact (h (Finset.mem_univ a)).elim
    have hB : (∑ p : PhiU n k, ∑ q : PhiU n k, ∑ r : PhiU n k,
        (((fConst a b c : ℝ) : ℂ) * ((fConst p q r : ℝ) : ℂ)) •
          (if p = b then if q = a then extE r * extI c else 0 else 0)) =
        ∑ r : PhiU n k, (-(((fConst a b c : ℝ) : ℂ) * ((fConst a b r : ℝ) : ℂ))) • (extE r * extI c) := by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun r _ => ?_
          simp only [↓reduceIte]
          rw [fConst_skew b a r, Complex.ofReal_neg, mul_neg, neg_neg]
        · intro q _ hqa; simp [hqa]
        · intro h; exact (h (Finset.mem_univ a)).elim
      · intro p _ hpb; simp [hpb]
      · intro h; exact (h (Finset.mem_univ b)).elim
    rw [hA, hB, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← end_sub_smul]; congr 1; ring
  simp_rw [hcoll, ← smul_smul (2 : ℂ), ← Finset.smul_sum, smul_smul]
  have h24 : (1 / 4 : ℂ) * 2 = (1 / 2 : ℂ) := by ring
  rw [h24]
  refine congrArg ((1 / 2 : ℂ) • ·) ?_
  calc ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k, ∑ r : PhiU n k,
          (((fConst a b c : ℝ) : ℂ) * ((fConst a b r : ℝ) : ℂ)) • (extE r * extI c)
      = ∑ a : PhiU n k, ∑ c : PhiU n k, ∑ b : PhiU n k, ∑ r : PhiU n k,
          (((fConst a b c : ℝ) : ℂ) * ((fConst a b r : ℝ) : ℂ)) • (extE r * extI c) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c : PhiU n k, ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ r : PhiU n k,
          (((fConst a b c : ℝ) : ℂ) * ((fConst a b r : ℝ) : ℂ)) • (extE r * extI c) := Finset.sum_comm
    _ = ∑ c : PhiU n k, ∑ a : PhiU n k, ∑ r : PhiU n k, ∑ b : PhiU n k,
          (((fConst a b c : ℝ) : ℂ) * ((fConst a b r : ℝ) : ℂ)) • (extE r * extI c) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c : PhiU n k, ∑ r : PhiU n k, ∑ a : PhiU n k, ∑ b : PhiU n k,
          (((fConst a b c : ℝ) : ℂ) * ((fConst a b r : ℝ) : ℂ)) • (extE r * extI c) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
          simp_rw [finset_sum_smul, ofReal_finset_sum]
          congr 1; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [Complex.ofReal_mul]

private lemma laplacianU_expand_P3 (n k : ℕ) :
    (1 / 4 : ℂ) • (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
      ∑ p : PhiU n k, ∑ q : PhiU n k, ∑ r : PhiU n k,
        (((fConst a b c : ℝ) : ℂ) * ((fConst p q r : ℝ) : ℂ)) •
          (-(if p = a then extE r * extE b * extI q * extI c else 0) +
           (if p = b then extE r * extE a * extI q * extI c else 0) +
           (if q = a then extE r * extE b * extI p * extI c else 0) -
           (if q = b then extE r * extE a * extI p * extI c else 0))) =
    -(∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
      ((∑ x : PhiU n k, fConst x b q * fConst x p a : ℝ) : ℂ) •
        (extE a * extE b * extI p * extI q)) := by
  let Sbase : Module.End ℂ (ExtSpace (PhiU n k)) :=
    ∑ x : PhiU n k, ∑ b : PhiU n k, ∑ q : PhiU n k, ∑ p : PhiU n k, ∑ a : PhiU n k,
      (((fConst x b q : ℝ) : ℂ) * ((fConst x p a : ℝ) : ℂ)) •
        (extE a * extE b * extI p * extI q)
  have hSbase : Sbase =
      ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
        ((∑ x : PhiU n k, fConst x b q * fConst x p a : ℝ) : ℂ) •
          (extE a * extE b * extI p * extI q) := by
    dsimp only [Sbase]
    rw [sum5_reord (fun x b q p a => (((fConst x b q : ℝ) : ℂ) * ((fConst x p a : ℝ) : ℂ)) •
      (extE a * extE b * extI p * extI q))]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [finset_sum_smul, ofReal_finset_sum]
    congr 1; refine Finset.sum_congr rfl fun x _ => by rw [Complex.ofReal_mul]
  have hsplit : ∀ a b c p q r : PhiU n k,
      (((fConst a b c : ℝ) : ℂ) * ((fConst p q r : ℝ) : ℂ)) •
        (-(if p = a then extE r * extE b * extI q * extI c else 0) +
         (if p = b then extE r * extE a * extI q * extI c else 0) +
         (if q = a then extE r * extE b * extI p * extI c else 0) -
         (if q = b then extE r * extE a * extI p * extI c else 0)) =
      -((((fConst a b c : ℝ) : ℂ) * ((fConst p q r : ℝ) : ℂ)) •
          (if p = a then extE r * extE b * extI q * extI c else 0)) +
      (((fConst a b c : ℝ) : ℂ) * ((fConst p q r : ℝ) : ℂ)) •
        (if p = b then extE r * extE a * extI q * extI c else 0) +
      (((fConst a b c : ℝ) : ℂ) * ((fConst p q r : ℝ) : ℂ)) •
        (if q = a then extE r * extE b * extI p * extI c else 0) -
      (((fConst a b c : ℝ) : ℂ) * ((fConst p q r : ℝ) : ℂ)) •
        (if q = b then extE r * extE a * extI p * extI c else 0) := fun a b c p q r => by
    rw [end_smul_sub, smul_add, smul_add, smul_neg]
  simp_rw [hsplit]
  rw [sum6_sub, sum6_add, sum6_add, sum6_neg]
  have hT1 : (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
      ∑ p : PhiU n k, ∑ q : PhiU n k, ∑ r : PhiU n k,
        (((fConst a b c : ℝ) : ℂ) * ((fConst p q r : ℝ) : ℂ)) •
          (if p = a then extE r * extE b * extI q * extI c else 0)) = Sbase := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro p _ hpa; simp [hpa]
    · intro h; exact (h (Finset.mem_univ a)).elim
  have hT2 : (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
      ∑ p : PhiU n k, ∑ q : PhiU n k, ∑ r : PhiU n k,
        (((fConst a b c : ℝ) : ℂ) * ((fConst p q r : ℝ) : ℂ)) •
          (if p = b then extE r * extE a * extI q * extI c else 0)) = -Sbase := by
    rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, fConst_skew a b c, Complex.ofReal_neg, neg_mul, neg_smul,
        Finset.sum_neg_distrib, neg_neg]
    · intro p _ hpb; simp [hpb]
    · intro h; exact (h (Finset.mem_univ b)).elim
  have hT3 : (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
      ∑ p : PhiU n k, ∑ q : PhiU n k, ∑ r : PhiU n k,
        (((fConst a b c : ℝ) : ℂ) * ((fConst p q r : ℝ) : ℂ)) •
          (if q = a then extE r * extE b * extI p * extI c else 0)) = -Sbase := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, fConst_skew p a, Complex.ofReal_neg, mul_neg, neg_smul,
        Finset.sum_neg_distrib, neg_neg]
    · intro q _ hqa; simp [hqa]
    · intro h; exact (h (Finset.mem_univ a)).elim
  have hT4 : (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ c : PhiU n k,
      ∑ p : PhiU n k, ∑ q : PhiU n k, ∑ r : PhiU n k,
        (((fConst a b c : ℝ) : ℂ) * ((fConst p q r : ℝ) : ℂ)) •
          (if q = b then extE r * extE a * extI p * extI c else 0)) = Sbase := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun r _ => ?_
      simp only [↓reduceIte, fConst_skew a b c, fConst_skew p b r, Complex.ofReal_neg, neg_mul_neg]
    · intro q _ hqb; simp [hqb]
    · intro h; exact (h (Finset.mem_univ b)).elim
  rw [hT1, hT2, hT3, hT4, ← hSbase]
  have h4 : -Sbase + -Sbase + -Sbase - Sbase = (-4 : ℂ) • Sbase := by
    rw [show (-4 : ℂ) • Sbase = -((4 : ℂ) • Sbase) by rw [neg_smul],
      show (4 : ℂ) • Sbase = Sbase + Sbase + Sbase + Sbase by
        rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num]; simp [add_smul]]
    abel
  rw [h4, smul_smul, show (1 / 4 : ℂ) * (-4 : ℂ) = -1 by ring, neg_one_smul]

private lemma laplacianU_expand (n k : ℕ) :
    laplacianU n k =
      ((1 / 2 : ℂ)) • (∑ c : PhiU n k, ∑ r : PhiU n k,
        ((∑ p : PhiU n k, ∑ q : PhiU n k, fConst p q c * fConst p q r : ℝ) : ℂ) •
          (extE r * extI c)) +
      ((-(1 / 4 : ℂ)) • (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
        ((∑ x : PhiU n k, fConst a b x * fConst p q x : ℝ) : ℂ) •
          (extE a * extE b * extI p * extI q)) -
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
        ((∑ x : PhiU n k, fConst x b q * fConst x p a : ℝ) : ℂ) •
          (extE a * extE b * extI p * extI q))) := by
  rw [laplacianU_expand_start]
  have hsp : ∀ a b c p q r : PhiU n k,
      (((fConst a b c : ℝ) : ℂ) * ((fConst p q r : ℝ) : ℂ)) •
        ((extE a * extE b * extI c) * (extE r * extI q * extI p) +
         (extE r * extI q * extI p) * (extE a * extE b * extI c)) =
      (((fConst a b c : ℝ) : ℂ) * ((fConst p q r : ℝ) : ℂ)) •
        (if c = r then extE a * extE b * extI q * extI p else 0) +
      (((fConst a b c : ℝ) : ℂ) * ((fConst p q r : ℝ) : ℂ)) •
        ((if p = a then if q = b then extE r * extI c else 0 else 0) -
         (if p = b then if q = a then extE r * extI c else 0 else 0)) +
      (((fConst a b c : ℝ) : ℂ) * ((fConst p q r : ℝ) : ℂ)) •
        (-(if p = a then extE r * extE b * extI q * extI c else 0) +
         (if p = b then extE r * extE a * extI q * extI c else 0) +
         (if q = a then extE r * extE b * extI p * extI c else 0) -
         (if q = b then extE r * extE a * extI p * extI c else 0)) := fun a b c p q r => by
    rw [anticomm_e2i_ei2, smul_add, smul_add]; convert rfl
  simp_rw [hsp]
  rw [sum6_add, sum6_add, smul_add, smul_add, laplacianU_expand_P1, laplacianU_expand_P2,
    laplacianU_expand_P3]
  abel

private noncomputable def casimirKl {n k : ℕ} (a p b q : PhiU n k) : ℝ :=
  (∑ i : Fin n, soForm (soBracket (cartanMat i) (rootMat a.1)) (rootMat p.1)ᵀ *
    soForm (soBracket (cartanMat i) (rootMat b.1)) (rootMat q.1)ᵀ) +
  (∑ β : PhiJ n k,
    (soForm (soBracket (rootMat β.1) (rootMat a.1)) (rootMat p.1)ᵀ *
      soForm (soBracket (rootMat β.1)ᵀ (rootMat b.1)) (rootMat q.1)ᵀ +
     soForm (soBracket (rootMat β.1)ᵀ (rootMat a.1)) (rootMat p.1)ᵀ *
      soForm (soBracket (rootMat β.1) (rootMat b.1)) (rootMat q.1)ᵀ))

private lemma casimirLU_normal (n k : ℕ) :
    casimirLU n k =
      (∑ a : PhiU n k, ∑ d : PhiU n k, ((casimirLEntry a d : ℝ) : ℂ) • (extE a * extI d)) -
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
        ((casimirKl a p b q : ℝ) : ℂ) • (extE a * extE b * extI p * extI q)) := by
  unfold casimirLU
  have hH : ∀ i : Fin n, lRepU (n := n) (k := k) (cartanMat i) * lRepU (cartanMat i) =
      (∑ a : PhiU n k, ∑ d : PhiU n k,
        ((soForm (soBracket (cartanMat i) (soBracket (cartanMat i) (rootMat a.1))) (rootMat d.1)ᵀ : ℝ) : ℂ) •
          (extE a * extI d)) -
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
        (((soForm (soBracket (cartanMat i) (rootMat a.1)) (rootMat p.1)ᵀ : ℝ) : ℂ) *
         ((soForm (soBracket (cartanMat i) (rootMat b.1)) (rootMat q.1)ᵀ : ℝ) : ℂ)) •
          (extE a * extE b * extI p * extI q)) :=
    fun i => lRepU_mul_normal (isSoMat_cartanMat i) (soBracket_zMat_cartan n k i)
  have hJ1 : ∀ β : PhiJ n k, lRepU (n := n) (k := k) (rootMat β.1) * lRepU (rootMat β.1)ᵀ =
      (∑ a : PhiU n k, ∑ d : PhiU n k,
        ((soForm (soBracket (rootMat β.1)ᵀ (soBracket (rootMat β.1) (rootMat a.1))) (rootMat d.1)ᵀ : ℝ) : ℂ) •
          (extE a * extI d)) -
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
        (((soForm (soBracket (rootMat β.1) (rootMat a.1)) (rootMat p.1)ᵀ : ℝ) : ℂ) *
         ((soForm (soBracket (rootMat β.1)ᵀ (rootMat b.1)) (rootMat q.1)ᵀ : ℝ) : ℂ)) •
          (extE a * extE b * extI p * extI q)) :=
    fun β => lRepU_mul_normal (isSoMat_rootMat β.1) (by rw [soBracket_zMat_root, β.2, Nat.cast_zero, zero_smul])
  have hJ2 : ∀ β : PhiJ n k, lRepU (n := n) (k := k) (rootMat β.1)ᵀ * lRepU (rootMat β.1) =
      (∑ a : PhiU n k, ∑ d : PhiU n k,
        ((soForm (soBracket (rootMat β.1) (soBracket (rootMat β.1)ᵀ (rootMat a.1))) (rootMat d.1)ᵀ : ℝ) : ℂ) •
          (extE a * extI d)) -
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
        (((soForm (soBracket (rootMat β.1)ᵀ (rootMat a.1)) (rootMat p.1)ᵀ : ℝ) : ℂ) *
         ((soForm (soBracket (rootMat β.1) (rootMat b.1)) (rootMat q.1)ᵀ : ℝ) : ℂ)) •
          (extE a * extE b * extI p * extI q)) :=
    fun β => lRepU_mul_normal (isSoMat_transpose (isSoMat_rootMat β.1))
      (by rw [soBracket_zMat_rootT, β.2, Nat.cast_zero, neg_zero, zero_smul])
  simp_rw [hH, hJ1, hJ2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [show ∀ u₁ v₁ u₂ v₂ u₃ v₃ : Module.End ℂ (ExtSpace (PhiU n k)),
    (u₁ - v₁) + ((u₂ - v₂) + (u₃ - v₃)) = (u₁ + (u₃ + u₂)) - (v₁ + (v₂ + v₃)) by
      intro _ _ _ _ _ _; abel]
  refine congrArg₂ (· - ·) ?_ ?_
  · have hsw : ∀ {α : Type} [Fintype α] (g : α → PhiU n k → PhiU n k → Module.End ℂ (ExtSpace (PhiU n k))),
        (∑ x : α, ∑ a : PhiU n k, ∑ d : PhiU n k, g x a d) =
        ∑ a : PhiU n k, ∑ d : PhiU n k, ∑ x : α, g x a d := by
      intro α _ g
      calc ∑ x : α, ∑ a : PhiU n k, ∑ d : PhiU n k, g x a d
          = ∑ a : PhiU n k, ∑ x : α, ∑ d : PhiU n k, g x a d := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw (fun (i : Fin n) a d => ((soForm (soBracket (cartanMat i) (soBracket (cartanMat i) (rootMat a.1))) (rootMat d.1)ᵀ : ℝ) : ℂ) • (extE a * extI d)),
      hsw (fun (β : PhiJ n k) a d => ((soForm (soBracket (rootMat β.1) (soBracket (rootMat β.1)ᵀ (rootMat a.1))) (rootMat d.1)ᵀ : ℝ) : ℂ) • (extE a * extI d)),
      hsw (fun (β : PhiJ n k) a d => ((soForm (soBracket (rootMat β.1)ᵀ (soBracket (rootMat β.1) (rootMat a.1))) (rootMat d.1)ᵀ : ℝ) : ℂ) • (extE a * extI d)),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_add_distrib]
    simp_rw [← add_smul, finset_sum_smul]
    rw [← add_smul]
    congr 1
    unfold casimirLEntry
    rw [Complex.ofReal_add, ofReal_finset_sum, ofReal_finset_sum]
    congr 1; refine Finset.sum_congr rfl fun β _ => by rw [Complex.ofReal_add]
  · have hsw4 : ∀ {α : Type} [Fintype α]
        (g : α → PhiU n k → PhiU n k → PhiU n k → PhiU n k → Module.End ℂ (ExtSpace (PhiU n k))),
        (∑ x : α, ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k, g x a b p q) =
        ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k, ∑ x : α, g x a b p q := by
      intro α _ g
      let G : α → (PhiU n k × PhiU n k × PhiU n k × PhiU n k) → Module.End ℂ (ExtSpace (PhiU n k)) :=
        fun x t => g x t.1 t.2.1 t.2.2.1 t.2.2.2
      calc _ = ∑ x : α, ∑ t : PhiU n k × PhiU n k × PhiU n k × PhiU n k, G x t := by
              simp only [G, Fintype.sum_prod_type]
        _ = ∑ t : PhiU n k × PhiU n k × PhiU n k × PhiU n k, ∑ x : α, G x t := Finset.sum_comm
        _ = _ := by simp only [G, Fintype.sum_prod_type]
    rw [hsw4 (fun (i : Fin n) a b p q => (((soForm (soBracket (cartanMat i) (rootMat a.1)) (rootMat p.1)ᵀ : ℝ) : ℂ) * ((soForm (soBracket (cartanMat i) (rootMat b.1)) (rootMat q.1)ᵀ : ℝ) : ℂ)) • (extE a * extE b * extI p * extI q)),
      hsw4 (fun (β : PhiJ n k) a b p q => (((soForm (soBracket (rootMat β.1) (rootMat a.1)) (rootMat p.1)ᵀ : ℝ) : ℂ) * ((soForm (soBracket (rootMat β.1)ᵀ (rootMat b.1)) (rootMat q.1)ᵀ : ℝ) : ℂ)) • (extE a * extE b * extI p * extI q)),
      hsw4 (fun (β : PhiJ n k) a b p q => (((soForm (soBracket (rootMat β.1)ᵀ (rootMat a.1)) (rootMat p.1)ᵀ : ℝ) : ℂ) * ((soForm (soBracket (rootMat β.1) (rootMat b.1)) (rootMat q.1)ᵀ : ℝ) : ℂ)) • (extE a * extE b * extI p * extI q)),
      ← sum4_add, ← sum4_add]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_add_distrib]
    simp_rw [← add_smul, finset_sum_smul]
    rw [← add_smul]
    congr 1
    unfold casimirKl
    rw [Complex.ofReal_add, ofReal_finset_sum, ofReal_finset_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_mul]
    · refine Finset.sum_congr rfl fun β _ => by rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]

private lemma laplacianU_match_2op (n k : ℕ) :
    (1 / 2 : ℂ) • (∑ c : PhiU n k, ∑ r : PhiU n k,
      ((∑ p : PhiU n k, ∑ q : PhiU n k, fConst p q c * fConst p q r : ℝ) : ℂ) •
        (extE r * extI c)) =
    (-(1 / 2 : ℂ)) • (∑ a : PhiU n k, ∑ d : PhiU n k, ((casimirLEntry a d : ℝ) : ℂ) • (extE a * extI d)) +
    ∑ a : PhiU n k, ((vecDot (rootVec a.1) (rhoUVec n k) : ℝ) : ℂ) • (extE a * extI a) := by
  rw [Finset.sum_comm]
  simp_rw [Finset.smul_sum, smul_smul]
  have hterm : ∀ r c : PhiU n k,
      ((1 / 2 : ℂ) * ((∑ p : PhiU n k, ∑ q : PhiU n k, fConst p q c * fConst p q r : ℝ) : ℂ)) •
        (extE r * extI c) =
      ((-(1 / 2 : ℂ) * ((casimirLEntry r c : ℝ) : ℂ)) • (extE r * extI c)) +
      (if c = r then ((vecDot (rootVec r.1) (rhoUVec n k) : ℝ) : ℂ) • (extE r * extI r) else 0) := by
    intro r c
    have hq := kostant_quadratic_eq c r
    rw [casimirLEntry_symm c r] at hq
    have hC : (1 / 2 : ℂ) * ((∑ p : PhiU n k, ∑ q : PhiU n k, fConst p q c * fConst p q r : ℝ) : ℂ) =
        -(1 / 2 : ℂ) * ((casimirLEntry r c : ℝ) : ℂ) +
        if c = r then ((vecDot (rootVec r.1) (rhoUVec n k) : ℝ) : ℂ) else 0 := by
      have hq' : (1 / 2 : ℝ) * ∑ p : PhiU n k, ∑ q : PhiU n k, fConst p q c * fConst p q r =
          -(1 / 2 : ℝ) * casimirLEntry r c +
          if c = r then vecDot (rootVec r.1) (rhoUVec n k) else 0 := by
        by_cases hcr : c = r
        · subst hcr; simpa [fConst] using hq
        · simpa [fConst, hcr] using hq
      have hC' : (((1 / 2 : ℝ) * ∑ p : PhiU n k, ∑ q : PhiU n k, fConst p q c * fConst p q r : ℝ) : ℂ) =
          (((-(1 / 2 : ℝ) * casimirLEntry r c +
            if c = r then vecDot (rootVec r.1) (rhoUVec n k) else 0) : ℝ) : ℂ) := by
        rw [hq']
      simpa [apply_ite Complex.ofReal] using hC'
    rw [hC, add_smul]
    congr 1
    split_ifs with h
    · subst h; rfl
    · simp
  simp_rw [hterm, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) rfl ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  simp

private lemma laplacianU_match_4op (n k : ℕ) :
    ((-(1 / 4 : ℂ)) • (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
      ((∑ x : PhiU n k, fConst a b x * fConst p q x : ℝ) : ℂ) •
        (extE a * extE b * extI p * extI q)) -
    (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
      ((∑ x : PhiU n k, fConst x b q * fConst x p a : ℝ) : ℂ) •
        (extE a * extE b * extI p * extI q))) =
    (1 / 2 : ℂ) • (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
      ((casimirKl a p b q : ℝ) : ℂ) • (extE a * extE b * extI p * extI q)) := by
  have hKl : ∀ a b p q : PhiU n k,
      casimirKl a p b q = soForm (soBracket (rootMat a.1) (rootMat p.1)ᵀ) (soBracket (rootMat b.1) (rootMat q.1)ᵀ) -
        (∑ x : PhiU n k, fConst x p a * fConst x b q) -
        (∑ x : PhiU n k, fConst x a p * fConst x q b) := by
    intro a b p q
    have hparse := soForm_parseval (Y := soBracket (rootMat b.1) (rootMat q.1)ᵀ)
      (isSoMat_bracket (isSoMat_rootMat a.1) (isSoMat_transpose (isSoMat_rootMat p.1)))
    rw [sum_posRoot_split n k (fun α => soForm (soBracket (rootMat a.1) (rootMat p.1)ᵀ) (rootMat α)ᵀ *
        soForm (rootMat α) (soBracket (rootMat b.1) (rootMat q.1)ᵀ)),
        sum_posRoot_split n k (fun α => soForm (soBracket (rootMat a.1) (rootMat p.1)ᵀ) (rootMat α) *
        soForm (rootMat α)ᵀ (soBracket (rootMat b.1) (rootMat q.1)ᵀ))] at hparse
    have hm : ∀ A : SoMat n, ∀ u v : PhiU n k,
        soForm (soBracket (rootMat u.1) (rootMat v.1)ᵀ) A =
        soForm (soBracket A (rootMat u.1)) (rootMat v.1)ᵀ := fun A u v => by
      rw [soForm_symm, soForm_bracket]
    have hf1 : ∀ x u v : PhiU n k,
        soForm (soBracket (rootMat u.1) (rootMat v.1)ᵀ) (rootMat x.1)ᵀ = fConst x v u := fun x u v => by
      rw [soBracket_skew (rootMat u.1), soForm_neg_left, soForm_bracket, ← soForm_transpose,
        Matrix.transpose_transpose, soBracket_transpose, Matrix.transpose_transpose, soForm_neg_right,
        neg_neg, soBracket_skew (rootMat u.1)ᵀ (rootMat x.1), soForm_neg_right, ← soForm_bracket,
        soBracket_skew (rootMat v.1) (rootMat x.1), soForm_neg_left, neg_neg, fConst]
    have hf2 : ∀ x u v : PhiU n k,
        soForm (rootMat x.1) (soBracket (rootMat u.1) (rootMat v.1)ᵀ) = fConst x u v := fun x u v => by
      rw [← soForm_bracket, fConst]
    have hH_eq : (∑ i : Fin n, soForm (soBracket (rootMat a.1) (rootMat p.1)ᵀ) (cartanMat i) *
        soForm (cartanMat i) (soBracket (rootMat b.1) (rootMat q.1)ᵀ)) =
        ∑ i : Fin n, soForm (soBracket (cartanMat i) (rootMat a.1)) (rootMat p.1)ᵀ *
          soForm (soBracket (cartanMat i) (rootMat b.1)) (rootMat q.1)ᵀ :=
      Finset.sum_congr rfl fun i _ => by rw [hm, soForm_symm (cartanMat i), hm]
    have hJ1_eq : (∑ β : PhiJ n k, soForm (soBracket (rootMat a.1) (rootMat p.1)ᵀ) (rootMat β.1)ᵀ *
        soForm (rootMat β.1) (soBracket (rootMat b.1) (rootMat q.1)ᵀ)) =
        ∑ β : PhiJ n k, soForm (soBracket (rootMat β.1)ᵀ (rootMat a.1)) (rootMat p.1)ᵀ *
          soForm (soBracket (rootMat β.1) (rootMat b.1)) (rootMat q.1)ᵀ :=
      Finset.sum_congr rfl fun β _ => by rw [hm, soForm_symm (rootMat β.1), hm]
    have hJ2_eq : (∑ β : PhiJ n k, soForm (soBracket (rootMat a.1) (rootMat p.1)ᵀ) (rootMat β.1) *
        soForm (rootMat β.1)ᵀ (soBracket (rootMat b.1) (rootMat q.1)ᵀ)) =
        ∑ β : PhiJ n k, soForm (soBracket (rootMat β.1) (rootMat a.1)) (rootMat p.1)ᵀ *
          soForm (soBracket (rootMat β.1)ᵀ (rootMat b.1)) (rootMat q.1)ᵀ :=
      Finset.sum_congr rfl fun β _ => by rw [hm, soForm_symm (rootMat β.1)ᵀ, hm]
    have hU1_eq : (∑ x : PhiU n k, soForm (soBracket (rootMat a.1) (rootMat p.1)ᵀ) (rootMat x.1)ᵀ *
        soForm (rootMat x.1) (soBracket (rootMat b.1) (rootMat q.1)ᵀ)) =
        ∑ x : PhiU n k, fConst x p a * fConst x b q :=
      Finset.sum_congr rfl fun x _ => by rw [hf1, hf2]
    have hU2_eq : (∑ x : PhiU n k, soForm (soBracket (rootMat a.1) (rootMat p.1)ᵀ) (rootMat x.1) *
        soForm (rootMat x.1)ᵀ (soBracket (rootMat b.1) (rootMat q.1)ᵀ)) =
        ∑ x : PhiU n k, fConst x a p * fConst x q b :=
      Finset.sum_congr rfl fun x _ => by
        rw [soForm_symm _ (rootMat x.1), hf2, soForm_symm (rootMat x.1)ᵀ, hf1]
    rw [hH_eq, hJ1_eq, hJ2_eq, hU1_eq, hU2_eq] at hparse
    unfold casimirKl
    rw [Finset.sum_add_distrib]
    linarith
  have hKl_split : ∀ a b p q : PhiU n k,
      ((casimirKl a p b q : ℝ) : ℂ) • (extE a * extE b * extI p * extI q) =
      ((soForm (soBracket (rootMat a.1) (rootMat p.1)ᵀ) (soBracket (rootMat b.1) (rootMat q.1)ᵀ) : ℝ) : ℂ) •
        (extE a * extE b * extI p * extI q) -
      ((∑ x : PhiU n k, fConst x p a * fConst x b q : ℝ) : ℂ) •
        (extE a * extE b * extI p * extI q) -
      ((∑ x : PhiU n k, fConst x a p * fConst x q b : ℝ) : ℂ) •
        (extE a * extE b * extI p * extI q) := fun a b p q => by
    rw [hKl, Complex.ofReal_sub, Complex.ofReal_sub, end_sub_smul, end_sub_smul]
  simp_rw [hKl_split]
  rw [sum4_sub, sum4_sub]
  have hU_eq :
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
        ((∑ x : PhiU n k, fConst x a p * fConst x q b : ℝ) : ℂ) •
          (extE a * extE b * extI p * extI q)) =
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
        ((∑ x : PhiU n k, fConst x b q * fConst x p a : ℝ) : ℂ) •
          (extE a * extE b * extI p * extI q)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hop : extE b * extE a * extI q * extI p = extE a * extE b * extI p * extI q := by
      calc extE b * extE a * extI q * extI p
          = (-(extE a * extE b)) * (extI q * extI p) := by rw [extE_mul_extE_neg b a, mul_assoc]
        _ = (-(extE a * extE b)) * (-(extI p * extI q)) := by rw [extI_mul_extI_neg q p]
        _ = extE a * extE b * extI p * extI q := by rw [neg_mul_neg]; simp only [mul_assoc]
    rw [hop]
  have hU1_comm :
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
        ((∑ x : PhiU n k, fConst x p a * fConst x b q : ℝ) : ℂ) •
          (extE a * extE b * extI p * extI q)) =
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
        ((∑ x : PhiU n k, fConst x b q * fConst x p a : ℝ) : ℂ) •
          (extE a * extE b * extI p * extI q)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    congr 1; congr 1; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hJac_sum :
      (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
        ((soForm (soBracket (rootMat a.1) (rootMat p.1)ᵀ) (soBracket (rootMat b.1) (rootMat q.1)ᵀ) : ℝ) : ℂ) •
          (extE a * extE b * extI p * extI q)) =
      (-(1 / 2 : ℂ)) • (∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
        ((∑ x : PhiU n k, fConst a b x * fConst p q x : ℝ) : ℂ) •
          (extE a * extE b * extI p * extI q)) := by
    set M4 : Module.End ℂ (ExtSpace (PhiU n k)) :=
      ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
        ((soForm (soBracket (rootMat a.1) (rootMat p.1)ᵀ) (soBracket (rootMat b.1) (rootMat q.1)ᵀ) : ℝ) : ℂ) •
          (extE a * extE b * extI p * extI q)
    have hM4_swap : M4 =
        ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
          ((-soForm (soBracket (rootMat b.1) (rootMat p.1)ᵀ) (soBracket (rootMat a.1) (rootMat q.1)ᵀ) : ℝ) : ℂ) •
            (extE a * extE b * extI p * extI q) := by
      dsimp only [M4]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Complex.ofReal_neg, neg_smul, extE_mul_extE_neg b a, end_neg_mul, end_neg_mul,
        smul_neg]
    have h2M4 : (2 : ℂ) • M4 =
        -(∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
          ((∑ x : PhiU n k, fConst a b x * fConst p q x : ℝ) : ℂ) •
            (extE a * extE b * extI p * extI q)) := by
      rw [show (2 : ℂ) • M4 = M4 + M4 by rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]]
      nth_rw 2 [hM4_swap]
      dsimp only [M4]
      rw [← sum4_add, ← sum4_neg]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [← add_smul, ← neg_smul]
      congr 1
      have hJac_ab :
          soForm (soBracket (rootMat a.1) (rootMat p.1)ᵀ) (soBracket (rootMat b.1) (rootMat q.1)ᵀ) +
          -soForm (soBracket (rootMat b.1) (rootMat p.1)ᵀ) (soBracket (rootMat a.1) (rootMat q.1)ᵀ) =
          -(∑ x : PhiU n k, fConst a b x * fConst p q x) := by
        have h1 : soForm (soBracket (rootMat a.1) (rootMat p.1)ᵀ) (soBracket (rootMat b.1) (rootMat q.1)ᵀ) =
            soForm (soBracket (soBracket (rootMat a.1) (rootMat p.1)ᵀ) (rootMat b.1)) (rootMat q.1)ᵀ :=
          (soForm_bracket _ _ _).symm
        have h2 : -soForm (soBracket (rootMat b.1) (rootMat p.1)ᵀ) (soBracket (rootMat a.1) (rootMat q.1)ᵀ) =
            soForm (soBracket (soBracket (rootMat p.1)ᵀ (rootMat b.1)) (rootMat a.1)) (rootMat q.1)ᵀ := by
          rw [← soForm_bracket, soBracket_skew (rootMat b.1) (rootMat p.1)ᵀ,
            ← neg_one_smul ℝ (soBracket (rootMat p.1)ᵀ (rootMat b.1)), soBracket_smul_left,
            neg_one_smul, soForm_neg_left, neg_neg]
        have h3 : soBracket (soBracket (rootMat a.1) (rootMat p.1)ᵀ) (rootMat b.1) +
            soBracket (soBracket (rootMat p.1)ᵀ (rootMat b.1)) (rootMat a.1) =
            soBracket (soBracket (rootMat a.1) (rootMat b.1)) (rootMat p.1)ᵀ := by
          have hj := soBracket_jacobi (rootMat a.1) (rootMat p.1)ᵀ (rootMat b.1)
          have hsk : soBracket (soBracket (rootMat b.1) (rootMat a.1)) (rootMat p.1)ᵀ =
              -soBracket (soBracket (rootMat a.1) (rootMat b.1)) (rootMat p.1)ᵀ := by
            rw [soBracket_skew (rootMat b.1), ← neg_one_smul ℝ (soBracket (rootMat a.1) (rootMat b.1)),
              soBracket_smul_left, neg_one_smul]
          rw [hsk] at hj
          ext r s
          have hrs := congrFun (congrFun hj r) s
          simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at hrs ⊢
          linarith
        rw [h1, h2, ← soForm_add_left, h3, soForm_bracket]
        have hparse := soForm_parseval_U
          (X := soBracket (rootMat a.1) (rootMat b.1))
          (Y := soBracket (rootMat p.1)ᵀ (rootMat q.1)ᵀ)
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
        rw [hparse, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hfx : soForm (rootMat x.1) (soBracket (rootMat p.1)ᵀ (rootMat q.1)ᵀ) = -fConst p q x := by
          rw [← soForm_transpose, soBracket_transpose, Matrix.transpose_transpose,
            Matrix.transpose_transpose, soForm_neg_right, soForm_symm, fConst]
        rw [hfx]; simp only [fConst]; ring
      exact_mod_cast hJac_ab
    calc M4 = (1 / 2 : ℂ) • ((2 : ℂ) • M4) := by rw [smul_smul]; norm_num
      _ = _ := by rw [h2M4, smul_neg, ← neg_smul]
  rw [hJac_sum, hU1_comm, hU_eq, end_smul_sub, end_smul_sub, smul_smul]
  have hc1 : (1 / 2 : ℂ) * (-(1 / 2 : ℂ)) = -(1 / 4 : ℂ) := by ring
  rw [hc1]
  set B := ∑ a : PhiU n k, ∑ b : PhiU n k, ∑ p : PhiU n k, ∑ q : PhiU n k,
    ((∑ x : PhiU n k, fConst x b q * fConst x p a : ℝ) : ℂ) •
      (extE a * extE b * extI p * extI q)
  have hhalf : (1 / 2 : ℂ) • B + (1 / 2 : ℂ) • B = B := by
    rw [← add_smul]; norm_num
  rw [sub_sub, hhalf]

/-- **Kostant's Laplacian Formula** on `ExtSpace (PhiU n k)`:
`Δ_u = -(1/2) casimirLU + ∑_{a ∈ PhiU} ⟨α_a, ρ_u⟩ e_a i_a`. -/
public theorem laplacianU_eq_kostant (n k : ℕ) :
    laplacianU n k =
      (-(1 / 2 : ℂ)) • casimirLU n k +
      ∑ a : PhiU n k, ((vecDot (rootVec a.1) (rhoUVec n k) : ℝ) : ℂ) • (extE a * extI a) := by
  rw [laplacianU_expand, laplacianU_match_2op, laplacianU_match_4op, casimirLU_normal,
    end_smul_sub, neg_smul, neg_smul, sub_neg_eq_add]
  abel

end KostantLaplacianFormula

section HighestWeightAndHarmonics

/-! ### Section 2: `l`-weights, highest-weight vectors, and harmonic characterization -/

/-- Cartan weight vector predicate for `lRepU` on `ExtSpace (PhiU n k)`. -/
def IsWeightVec {n k : ℕ} (μ : Fin n → ℝ) (v : ExtSpace (PhiU n k)) : Prop :=
  ∀ i : Fin n, lRepU (cartanMat i) v = (μ i : ℂ) • v

/-- `l`-highest-weight vector predicate on `ExtSpace (PhiU n k)`. -/
def IsHWVec {n k : ℕ} (μ : Fin n → ℝ) (v : ExtSpace (PhiU n k)) : Prop :=
  IsWeightVec μ v ∧ ∀ β : PhiJ n k, lRepU (rootMat β.1) v = 0

lemma isWeightVec_iff_support {n k : ℕ} (μ : Fin n → ℝ) (v : ExtSpace (PhiU n k)) :
    IsWeightVec μ v ↔ ∀ S : Finset (PhiU n k), v S ≠ 0 → -rootSumU S = μ := by
  constructor
  · intro hv S hS
    ext i
    have hi := congrFun (hv i) S
    rw [lRepU_cartan_apply, Pi.smul_apply, smul_eq_mul] at hi
    have heq : ((-rootSumU S i : ℝ) : ℂ) = (μ i : ℂ) := mul_right_cancel₀ hS hi
    exact_mod_cast heq
  · intro hsup i
    ext S
    rw [lRepU_cartan_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hS : v S = 0
    · simp [hS]
    · have hμ := congrFun (hsup S hS) i
      simp only [Pi.neg_apply] at hμ
      rw [hμ]

/-- **Kostant's eigenvalue formula**: on any `l`-highest-weight vector `v` of weight `μ`,
`laplacianU v = (1/2)(‖ρ‖² - ‖ρ + μ‖²) • v`. -/
public theorem laplacianU_of_isHWVec {n k : ℕ} {μ : Fin n → ℝ} {v : ExtSpace (PhiU n k)}
    (hv : IsHWVec μ v) :
    laplacianU n k v =
      (((1 / 2 : ℝ) * (vecDot (rhoVec n) (rhoVec n) -
        vecDot (rhoVec n + μ) (rhoVec n + μ)) : ℝ) : ℂ) • v := by
  rw [laplacianU_eq_kostant, sum_rhoU_num_eq]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.sum_apply]
  have hwt : ∀ i : Fin n, lRepU (n := n) (k := k) (cartanMat i) v = (μ i : ℂ) • v := hv.1
  have hcas : casimirLU n k v =
      ((vecDot μ μ + 2 * vecDot μ (rhoJVec n k) : ℝ) : ℂ) • v := by
    unfold casimirLU
    simp only [LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply]
    have hH : (∑ i : Fin n, lRepU (cartanMat i) (lRepU (cartanMat i) v)) =
        ((vecDot μ μ : ℝ) : ℂ) • v := by
      have hterm : ∀ i : Fin n, lRepU (cartanMat i) (lRepU (cartanMat i) v) =
          ((μ i * μ i : ℝ) : ℂ) • v := fun i => by
        rw [hwt i, map_smul, hwt i, smul_smul, Complex.ofReal_mul]
      simp_rw [hterm, finset_sum_smul, ← ofReal_finset_sum]
      rfl
    have hJ : (∑ β : PhiJ n k,
        (lRepU (rootMat β.1) (lRepU (rootMat β.1)ᵀ v) +
         lRepU (rootMat β.1)ᵀ (lRepU (rootMat β.1) v))) =
        ((2 * vecDot μ (rhoJVec n k) : ℝ) : ℂ) • v := by
      have hterm : ∀ β : PhiJ n k,
          lRepU (rootMat β.1) (lRepU (rootMat β.1)ᵀ v) +
          lRepU (rootMat β.1)ᵀ (lRepU (rootMat β.1) v) =
          ((vecDot (rootVec β.1) μ : ℝ) : ℂ) • v := by
        intro β
        rw [hv.2 β, map_zero, add_zero]
        have hbr := lRepU_bracket (n := n) (k := k)
          (isSoMat_rootMat β.1) (by rw [soBracket_zMat_root, β.2, Nat.cast_zero, zero_smul])
          (isSoMat_transpose (isSoMat_rootMat β.1))
          (by rw [soBracket_zMat_rootT, β.2, Nat.cast_zero, neg_zero, zero_smul])
        have hval := congrArg (fun f : Module.End ℂ (ExtSpace (PhiU n k)) => f v) hbr
        simp only [LinearMap.sub_apply, Module.End.mul_apply, hv.2 β, map_zero, sub_zero] at hval
        rw [hval, soBracket_root_rootT_self, lRepU_sum]
        simp only [LinearMap.sum_apply, lRepU_smul, LinearMap.smul_apply]
        simp_rw [hwt, smul_smul, finset_sum_smul, ← Complex.ofReal_mul, ← ofReal_finset_sum]
        rfl
      simp_rw [hterm, finset_sum_smul, ← ofReal_finset_sum]
      congr 1; congr 1
      rw [vecDot, Finset.mul_sum]
      have h2j : ∀ i : Fin n, 2 * (μ i * rhoJVec n k i) = ∑ β : PhiJ n k, μ i * rootVec β.1 i := by
        intro i
        simp only [rhoJVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by ring
      simp_rw [h2j]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [vecDot]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hH, hJ, ← add_smul, ← Complex.ofReal_add]
  have hrhoU : (∑ i : Fin n, ((rhoUVec n k i : ℝ) : ℂ) • lRepU (cartanMat i) v) =
      ((vecDot μ (rhoUVec n k) : ℝ) : ℂ) • v := by
    simp_rw [hwt, smul_smul, finset_sum_smul, ← Complex.ofReal_mul, ← ofReal_finset_sum]
    congr 1; congr 1
    rw [vecDot]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hcas, hrhoU, smul_smul, ← neg_smul, ← add_smul]
  congr 1
  have halg : -(1 / 2 : ℝ) * (vecDot μ μ + 2 * vecDot μ (rhoJVec n k)) + -vecDot μ (rhoUVec n k) =
      (1 / 2 : ℝ) * (vecDot (rhoVec n) (rhoVec n) - vecDot (rhoVec n + μ) (rhoVec n + μ)) := by
    have hsum : vecDot μ (rhoJVec n k) + vecDot μ (rhoUVec n k) = vecDot μ (rhoVec n) := by
      rw [← vecDot_add_right]
      have hrho : rhoJVec n k + rhoUVec n k = rhoVec n := funext (rhoJVec_add_rhoUVec n k)
      rw [hrho]
    have hexp : vecDot (rhoVec n + μ) (rhoVec n + μ) =
        vecDot (rhoVec n) (rhoVec n) + 2 * vecDot μ (rhoVec n) + vecDot μ μ := by
      rw [vecDot_add_left, vecDot_add_right, vecDot_add_right, vecDot_comm (rhoVec n) μ]
      ring
    linarith
  have hC : ((-(1 / 2 : ℝ) * (vecDot μ μ + 2 * vecDot μ (rhoJVec n k)) + -vecDot μ (rhoUVec n k) : ℝ) : ℂ) =
      (((1 / 2 : ℝ) * (vecDot (rhoVec n) (rhoVec n) - vecDot (rhoVec n + μ) (rhoVec n + μ)) : ℝ) : ℂ) := by
    rw [halg]
  simpa only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat] using hC

/-- Every `l`-highest-weight vector in `ker (laplacianU)` is either `0` or a scalar multiple of
`extBasisVec (phiW w)` for a unique `w : MinCosetRep n k`. -/
lemma hw_ker_laplacianU_eq_smul {n k : ℕ} {μ : Fin n → ℝ} {v : ExtSpace (PhiU n k)}
    (hv : IsHWVec μ v) (hker : laplacianU n k v = 0) (hne : v ≠ 0) :
    ∃! w : MinCosetRep n k,
      μ = signedPermRho w.1 - rhoVec n ∧ v = v (phiW w) • extBasisVec (phiW w) := by
  have hsupp : ∃ S : Finset (PhiU n k), v S ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  rcases hsupp with ⟨S₀, hS₀⟩
  have hμ_eq : -rootSumU S₀ = μ := (isWeightVec_iff_support μ v).mp hv.1 S₀ hS₀
  have heig := laplacianU_of_isHWVec hv
  rw [hker] at heig
  have hsc0 : (((1 / 2 : ℝ) * (vecDot (rhoVec n) (rhoVec n) -
      vecDot (rhoVec n + μ) (rhoVec n + μ)) : ℝ) : ℂ) = 0 :=
    (smul_eq_zero.mp heig.symm).resolve_right hne
  have hscR : (1 / 2 : ℝ) * (vecDot (rhoVec n) (rhoVec n) -
      vecDot (rhoVec n + μ) (rhoVec n + μ)) = 0 := by exact_mod_cast hsc0
  have hnorm : vecDot (rhoVec n - rootSumU S₀) (rhoVec n - rootSumU S₀) =
      vecDot (rhoVec n) (rhoVec n) := by
    have hrm : rhoVec n + μ = rhoVec n - rootSumU S₀ := by rw [← hμ_eq]; abel
    rw [hrm] at hscR; linarith
  obtain ⟨w, hS₀w, _⟩ := (kostant_norm_phiU_eq_iff S₀).mp hnorm
  subst hS₀w
  have hμw : μ = signedPermRho w.1 - rhoVec n := by
    rw [← hμ_eq]
    have h := rhoVec_sub_rootSumU_phiW w
    ext i
    have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.neg_apply] at hi ⊢
    linarith
  have hv_eq : v = v (phiW w) • extBasisVec (phiW w) := by
    ext T
    simp only [Pi.smul_apply, smul_eq_mul, extBasisVec]
    by_cases hT : T = phiW w
    · subst hT; simp
    · simp only [Pi.single_eq_of_ne hT, mul_zero]
      by_contra hTv
      have hTμ : -rootSumU T = μ := (isWeightVec_iff_support μ v).mp hv.1 T hTv
      have hTnorm : vecDot (rhoVec n - rootSumU T) (rhoVec n - rootSumU T) =
          vecDot (rhoVec n) (rhoVec n) := by
        have : rhoVec n - rootSumU T = rhoVec n - rootSumU (phiW w) := by
          ext i
          have h1 := congrFun hTμ i
          have h2 := congrFun hμ_eq i
          simp only [Pi.neg_apply, Pi.sub_apply] at h1 h2 ⊢
          linarith
        rw [this]; exact hnorm
      obtain ⟨w', hTw', _⟩ := (kostant_norm_phiU_eq_iff T).mp hTnorm
      have hw'eq : w' = w := by
        apply Subtype.ext; apply signedPermRho_injective
        rw [← rhoVec_sub_rootSumU_phiW w', ← rhoVec_sub_rootSumU_phiW w, ← hTw']
        ext i
        have h1 := congrFun hTμ i
        have h2 := congrFun hμ_eq i
        simp only [Pi.neg_apply, Pi.sub_apply] at h1 h2 ⊢
        linarith
      subst hw'eq
      exact hT hTw'
  refine ⟨w, ⟨hμw, hv_eq⟩, ?_⟩
  rintro w' ⟨hμw', _⟩
  apply Subtype.ext; apply signedPermRho_injective
  ext i
  have h1 := congrFun hμw i; have h2 := congrFun hμw' i
  simp only [Pi.sub_apply] at h1 h2
  linarith

/-- Root weight conservation for `soForm [X_β, X_a] X_bᵀ ≠ 0` (`β ∈ PhiJ`, `a, b ∈ PhiU`). -/
lemma rootVec_eq_of_soForm_bracket_phiJ_pos {n k : ℕ} {β : PhiJ n k} {a b : PhiU n k}
    (h : soForm (soBracket (rootMat β.1) (rootMat a.1)) (rootMat b.1)ᵀ ≠ 0) :
    rootVec b.1 = rootVec a.1 + rootVec β.1 := by
  ext i
  have hc := weight_conservation (soBracket_cartan_root i β.1) (soBracket_cartan_root i a.1)
    (soBracket_cartan_rootT i b.1) h
  simp only [Pi.add_apply]
  linarith

/-- Root weight conservation for `soForm [X_βᵀ, X_a] X_bᵀ ≠ 0` (`β ∈ PhiJ`, `a, b ∈ PhiU`). -/
lemma rootVec_eq_of_soForm_bracket_phiJ_neg {n k : ℕ} {β : PhiJ n k} {a b : PhiU n k}
    (h : soForm (soBracket (rootMat β.1)ᵀ (rootMat a.1)) (rootMat b.1)ᵀ ≠ 0) :
    rootVec a.1 = rootVec b.1 + rootVec β.1 := by
  ext i
  have hc := weight_conservation (soBracket_cartan_rootT i β.1) (soBracket_cartan_root i a.1)
    (soBracket_cartan_rootT i b.1) h
  simp only [Pi.add_apply]
  linarith

/-- Every Kostant basis vector `extBasisVec (phiW w)` (`w : MinCosetRep n k`) is an
`l`-highest-weight vector of weight `w(ρ) - ρ` and lies in `ker (laplacianU n k)`. -/
lemma extBasisVec_phiW_isHWVec_and_ker {n k : ℕ} (w : MinCosetRep n k) :
    IsHWVec (signedPermRho w.1 - rhoVec n) (extBasisVec (phiW w)) ∧
    laplacianU n k (extBasisVec (phiW w)) = 0 := by
  have hwt : IsWeightVec (signedPermRho w.1 - rhoVec n) (extBasisVec (phiW w)) := by
    intro i
    rw [lRepU_cartan_extBasisVec]
    congr 1; congr 1
    have h := congrFun (rhoVec_sub_rootSumU_phiW w) i
    simp only [Pi.sub_apply] at h ⊢
    linarith
  have hhw : ∀ β : PhiJ n k, lRepU (rootMat β.1) (extBasisVec (phiW w)) = 0 := by
    intro β
    unfold lRepU
    simp only [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_eq_zero, neg_zero]
    intro a _
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hform : soForm (soBracket (rootMat β.1) (rootMat a.1)) (rootMat b.1)ᵀ = 0
    · simp [hform]
    · have hrv := rootVec_eq_of_soForm_bracket_phiJ_pos hform
      have hterm0 : (extE a * extI b) (extBasisVec (phiW w)) = 0 := by
        ext T
        simp only [Module.End.mul_apply, extE, extI, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply, extBasisVec]
        split_ifs with ha hb
        · ring
        · by_cases hEq : insert b (T.erase a) = phiW w
          · exfalso
            have hb_mem : b ∈ phiW w := by rw [← hEq]; exact Finset.mem_insert_self b _
            have ha_not : a ∉ phiW w := by
              intro ha_in
              rw [← hEq] at ha_in
              rcases Finset.mem_insert.mp ha_in with rfl | ha_er
              · have hβ0 : rootVec β.1 = 0 := by
                  ext i; have := congrFun hrv i; simp only [Pi.add_apply, Pi.zero_apply] at this ⊢; linarith
                have hpos := vecDot_rootVec_rhoVec_pos β.1
                rw [hβ0, vecDot] at hpos; simp at hpos
              · exact (Finset.mem_erase.mp ha_er).1 rfl
            have hb_lt : vecDot (rootVec b.1) (signedPermRho w.1) < 0 := mem_phiW_iff.mp hb_mem
            have ha_gt : 0 < vecDot (rootVec a.1) (signedPermRho w.1) := by
              have hne := vecDot_rootVec_signedPermRho_ne_zero a.1 w.1
              have hnot : ¬(vecDot (rootVec a.1) (signedPermRho w.1) < 0) :=
                fun hlt => ha_not (mem_phiW_iff.mpr hlt)
              rcases lt_or_gt_of_ne hne with h | h
              · exact absurd h hnot
              · exact h
            have hβ_gt : 0 < vecDot (rootVec β.1) (signedPermRho w.1) := w.2 β
            have hadd : vecDot (rootVec b.1) (signedPermRho w.1) =
                vecDot (rootVec a.1) (signedPermRho w.1) + vecDot (rootVec β.1) (signedPermRho w.1) := by
              rw [hrv, vecDot_add_left]
            linarith
          · rw [mul_eq_zero]; right; rw [mul_eq_zero]; right
            convert Pi.single_eq_of_ne (M := fun _ => ℂ) hEq 1
        · rfl
      rw [hterm0, smul_zero]
  have hHW : IsHWVec (signedPermRho w.1 - rhoVec n) (extBasisVec (phiW w)) := ⟨hwt, hhw⟩
  refine ⟨hHW, ?_⟩
  rw [laplacianU_of_isHWVec hHW]
  have hadd : rhoVec n + (signedPermRho w.1 - rhoVec n) = signedPermRho w.1 := by abel
  rw [hadd, vecDot_signedPermRho_self]
  simp

end HighestWeightAndHarmonics

section RepTheoryAndHarmonicMultiplicity

/-! ### Section 3: Zero-dependency representation theory of `l` and harmonic multiplicity -/

/-- An `l`-submodule of `ExtSpace (PhiU n k)`. -/
def IsLSubmodule {n k : ℕ} (W : Submodule ℂ (ExtSpace (PhiU n k))) : Prop :=
  (∀ i : Fin n, ∀ v ∈ W, lRepU (cartanMat i) v ∈ W) ∧
  (∀ β : PhiJ n k, ∀ v ∈ W, lRepU (rootMat β.1) v ∈ W) ∧
  (∀ β : PhiJ n k, ∀ v ∈ W, lRepU (rootMat β.1)ᵀ v ∈ W)

lemma isLSubmodule_ker_laplacianU (n k : ℕ) :
    IsLSubmodule (LinearMap.ker (laplacianU n k)) := by
  refine ⟨fun i v hv => ?_, fun β v hv => ?_, fun β v hv => ?_⟩
  · change laplacianU n k (lRepU (cartanMat i) v) = 0
    have hc := congrArg (fun f : Module.End ℂ (ExtSpace (PhiU n k)) => f v)
      (comm_lRepU_laplacianU (isSoMat_cartanMat i) (soBracket_zMat_cartan n k i)
        (by rw [cartanMat_transpose]; exact soBracket_zMat_cartan n k i))
    simp only [Module.End.mul_apply, LinearMap.mem_ker.mp hv, map_zero] at hc
    exact hc.symm
  · change laplacianU n k (lRepU (rootMat β.1) v) = 0
    have hc := congrArg (fun f : Module.End ℂ (ExtSpace (PhiU n k)) => f v)
      (comm_lRepU_laplacianU (isSoMat_rootMat β.1)
        (by rw [soBracket_zMat_root, β.2, Nat.cast_zero, zero_smul])
        (by rw [soBracket_zMat_rootT, β.2, Nat.cast_zero, neg_zero, zero_smul]))
    simp only [Module.End.mul_apply, LinearMap.mem_ker.mp hv, map_zero] at hc
    exact hc.symm
  · change laplacianU n k (lRepU (rootMat β.1)ᵀ v) = 0
    have hc := congrArg (fun f : Module.End ℂ (ExtSpace (PhiU n k)) => f v)
      (comm_lRepU_laplacianU (isSoMat_transpose (isSoMat_rootMat β.1))
        (by rw [soBracket_zMat_rootT, β.2, Nat.cast_zero, neg_zero, zero_smul])
        (by rw [Matrix.transpose_transpose, soBracket_zMat_root, β.2, Nat.cast_zero, zero_smul]))
    simp only [Module.End.mul_apply, LinearMap.mem_ker.mp hv, map_zero] at hc
    exact hc.symm

lemma isLSubmodule_degSubspace (n k r : ℕ) :
    IsLSubmodule (degSubspace (ι := PhiU n k) r) :=
  ⟨fun i _ hv => lRepU_maps_deg (cartanMat i) r hv,
   fun β _ hv => lRepU_maps_deg (rootMat β.1) r hv,
   fun β _ hv => lRepU_maps_deg (rootMat β.1)ᵀ r hv⟩

lemma isLSubmodule_inf {n k : ℕ} {W₁ W₂ : Submodule ℂ (ExtSpace (PhiU n k))}
    (h₁ : IsLSubmodule W₁) (h₂ : IsLSubmodule W₂) : IsLSubmodule (W₁ ⊓ W₂) :=
  ⟨fun i v hv => ⟨h₁.1 i v hv.1, h₂.1 i v hv.2⟩,
   fun β v hv => ⟨h₁.2.1 β v hv.1, h₂.2.1 β v hv.2⟩,
   fun β v hv => ⟨h₁.2.2 β v hv.1, h₂.2.2 β v hv.2⟩⟩

lemma isLSubmodule_extOrth {n k : ℕ} {W : Submodule ℂ (ExtSpace (PhiU n k))}
    (hW : IsLSubmodule W) : IsLSubmodule (extOrth W) := by
  refine ⟨fun i v hv u hu => ?_, fun β v hv u hu => ?_, fun β v hv u hu => ?_⟩
  · have h := extInner_adjoint (lRepU (cartanMat i)) u v
    rw [extAdjoint_lRepU, cartanMat_transpose] at h
    rw [← h]; exact hv (lRepU (cartanMat i) u) (hW.1 i u hu)
  · have h := extInner_adjoint (lRepU (rootMat β.1)ᵀ) u v
    rw [extAdjoint_lRepU, Matrix.transpose_transpose] at h
    rw [← h]; exact hv (lRepU (rootMat β.1)ᵀ u) (hW.2.2 β u hu)
  · have h := extInner_adjoint (lRepU (rootMat β.1)) u v
    rw [extAdjoint_lRepU] at h
    rw [← h]; exact hv (lRepU (rootMat β.1) u) (hW.2.1 β u hu)

lemma exists_unique_orth_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℂ (ExtSpace ι)) (v : ExtSpace ι) :
    ∃! p : W × extOrth W, (p.1 : ExtSpace ι) + p.2 = v := by
  have hv : v ∈ W ⊔ extOrth W := by rw [extOrth_sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, rfl⟩
  refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl, ?_⟩
  rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ heq
  have hsub : a' - a = b - b' := by
    have : a' + b' = a + b := heq
    calc a' - a = (a' + b') - b' - a := by abel
      _ = (a + b) - b' - a := by rw [this]
      _ = b - b' := by abel
  have hmem : a' - a ∈ W ⊓ extOrth W :=
    ⟨Submodule.sub_mem _ ha' ha, hsub ▸ Submodule.sub_mem _ hb hb'⟩
  rw [extOrth_inf_eq_bot, Submodule.mem_bot] at hmem
  have ha_eq : a' = a := sub_eq_zero.mp hmem
  have hb_eq : b' = b := (sub_eq_zero.mp (hsub ▸ hmem)).symm
  exact Prod.ext (Subtype.ext ha_eq) (Subtype.ext hb_eq)

/-- Orthogonal projection onto any submodule `W : Submodule ℂ (ExtSpace ι)`. -/
noncomputable def orthProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℂ (ExtSpace ι)) : Module.End ℂ (ExtSpace ι) where
  toFun v := (Classical.choose (exists_unique_orth_decomp W v)).1.1
  map_add' u v := by
    set pu := Classical.choose (exists_unique_orth_decomp W u)
    set pv := Classical.choose (exists_unique_orth_decomp W v)
    have hpu := (Classical.choose_spec (exists_unique_orth_decomp W u)).1
    have hpv := (Classical.choose_spec (exists_unique_orth_decomp W v)).1
    have hsum : ((pu.1 + pv.1 : W) : ExtSpace ι) + ((pu.2 + pv.2 : extOrth W) : ExtSpace ι) = u + v := by
      change (pu.1 : ExtSpace ι) + pv.1 + ((pu.2 : ExtSpace ι) + pv.2) = u + v
      rw [← hpu, ← hpv]; abel
    have huniq := (Classical.choose_spec (exists_unique_orth_decomp W (u + v))).2 (pu.1 + pv.1, pu.2 + pv.2) hsum
    exact congrArg (fun p => (p.1 : ExtSpace ι)) huniq.symm
  map_smul' c v := by
    set pv := Classical.choose (exists_unique_orth_decomp W v)
    have hpv := (Classical.choose_spec (exists_unique_orth_decomp W v)).1
    have hsm : ((c • pv.1 : W) : ExtSpace ι) + ((c • pv.2 : extOrth W) : ExtSpace ι) = c • v := by
      change c • (pv.1 : ExtSpace ι) + c • (pv.2 : ExtSpace ι) = c • v
      rw [← smul_add, hpv]
    have huniq := (Classical.choose_spec (exists_unique_orth_decomp W (c • v))).2 (c • pv.1, c • pv.2) hsm
    exact congrArg (fun p => (p.1 : ExtSpace ι)) huniq.symm

lemma orthProj_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℂ (ExtSpace ι)) (v : ExtSpace ι) : orthProj W v ∈ W :=
  (Classical.choose (exists_unique_orth_decomp W v)).1.2

lemma sub_orthProj_mem_extOrth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℂ (ExtSpace ι)) (v : ExtSpace ι) : v - orthProj W v ∈ extOrth W := by
  set p := Classical.choose (exists_unique_orth_decomp W v)
  have hp : (p.1 : ExtSpace ι) + p.2 = v := (Classical.choose_spec (exists_unique_orth_decomp W v)).1
  have hsub : v - (p.1 : ExtSpace ι) = (p.2 : ExtSpace ι) := by rw [← hp]; abel_nf
  change v - (p.1 : ExtSpace ι) ∈ extOrth W
  rw [hsub]
  exact p.2.2

lemma orthProj_eq_self_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℂ (ExtSpace ι)) {v : ExtSpace ι} (hv : v ∈ W) :
    orthProj W v = v := by
  have hmem : v - orthProj W v ∈ W ⊓ extOrth W :=
    ⟨Submodule.sub_mem _ hv (orthProj_mem W v), sub_orthProj_mem_extOrth W v⟩
  rw [extOrth_inf_eq_bot, Submodule.mem_bot] at hmem
  exact (sub_eq_zero.mp hmem).symm

lemma orthProj_eq_zero_of_mem_extOrth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℂ (ExtSpace ι)) {v : ExtSpace ι} (hv : v ∈ extOrth W) :
    orthProj W v = 0 := by
  have hmem : orthProj W v ∈ W ⊓ extOrth W := by
    refine ⟨orthProj_mem W v, ?_⟩
    have hsub := sub_orthProj_mem_extOrth W v
    have heq : orthProj W v = v - (v - orthProj W v) := by abel
    rw [heq]
    exact Submodule.sub_mem _ hv hsub
  rw [extOrth_inf_eq_bot, Submodule.mem_bot] at hmem
  exact hmem

lemma comm_orthProj_of_preserves {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℂ (ExtSpace ι)) (T : Module.End ℂ (ExtSpace ι))
    (hW : ∀ v ∈ W, T v ∈ W) (hO : ∀ v ∈ extOrth W, T v ∈ extOrth W) :
    T * orthProj W = orthProj W * T := by
  refine LinearMap.ext fun v => ?_
  have hdecomp : v = orthProj W v + (v - orthProj W v) := by abel
  have hT : T v = T (orthProj W v) + T (v - orthProj W v) := by
    conv_lhs => rw [hdecomp]
    rw [map_add]
  have h1 : orthProj W (T v) = T (orthProj W v) := by
    rw [hT, map_add, orthProj_eq_self_of_mem W (hW _ (orthProj_mem W v)),
      orthProj_eq_zero_of_mem_extOrth W (hO _ (sub_orthProj_mem_extOrth W v)), add_zero]
  exact h1.symm

/-- Coordinate projection onto a Cartan weight `μ : Fin n → ℝ`. -/
noncomputable def weightProj {n k : ℕ} (μ : Fin n → ℝ) :
    Module.End ℂ (ExtSpace (PhiU n k)) := by
  classical
  exact
    { toFun := fun v S => if -rootSumU S = μ then v S else 0
      map_add' := fun u v => by ext S; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => by
        ext S; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }

lemma isWeightVec_weightProj {n k : ℕ} (μ : Fin n → ℝ) (v : ExtSpace (PhiU n k)) :
    IsWeightVec μ (weightProj μ v) := by
  classical
  rw [isWeightVec_iff_support]
  intro S hS
  simp only [weightProj, LinearMap.coe_mk, AddHom.coe_mk] at hS
  by_contra hne
  simp [hne] at hS

lemma weightProj_mem_of_isLSubmodule {n k : ℕ} {W : Submodule ℂ (ExtSpace (PhiU n k))}
    (hW : IsLSubmodule W) (μ : Fin n → ℝ) {v : ExtSpace (PhiU n k)} (hv : v ∈ W) :
    weightProj μ v ∈ W := by
  classical
  -- Induct on the finite set `F` of weights `≠ μ` appearing in the support of `v`!
  suffices h : ∀ (F : Finset (Fin n → ℝ)), μ ∉ F →
      ∀ u ∈ W, (∀ S : Finset (PhiU n k), u S ≠ 0 → -rootSumU S ∈ insert μ F) →
      weightProj μ u ∈ W by
    let F := ((Finset.univ : Finset (Finset (PhiU n k))).image (fun S => -rootSumU S)).erase μ
    exact h F (Finset.notMem_erase μ _) v hv (fun S _ => by
      by_cases hμ : -rootSumU S = μ
      · exact Finset.mem_insert.mpr (Or.inl hμ)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr
          ⟨hμ, Finset.mem_image_of_mem _ (Finset.mem_univ S)⟩)))
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _ u hu hsupp
    have heq : weightProj μ u = u := by
      ext S
      simp only [weightProj, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases huS : u S = 0
      · simp [huS]
      · have hmem := hsupp S huS
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hmem
        simp [hmem]
    rw [heq]; exact hu
  | insert ν F hνF ih =>
    intro hμ_not u hu hsupp
    have hμν : μ ≠ ν := fun h => hμ_not (h ▸ Finset.mem_insert_self ν F)
    have hμF : μ ∉ F := fun h => hμ_not (Finset.mem_insert_of_mem h)
    obtain ⟨i, hi⟩ : ∃ i : Fin n, μ i ≠ ν i := Function.ne_iff.mp hμν
    let c : ℂ := (((μ i - ν i : ℝ) : ℂ))⁻¹
    let u' : ExtSpace (PhiU n k) := c • (lRepU (cartanMat i) u - (ν i : ℂ) • u)
    have hu'W : u' ∈ W :=
      Submodule.smul_mem _ c (Submodule.sub_mem _ (hW.1 i u hu) (Submodule.smul_mem _ _ hu))
    have hneC : ((μ i - ν i : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have hR : μ i - ν i = 0 := by exact_mod_cast h0
      exact hi (sub_eq_zero.mp hR)
    have hu'_supp : ∀ S : Finset (PhiU n k), u' S ≠ 0 → -rootSumU S ∈ insert μ F := by
      intro S hS
      have hSval : u' S = c * (((-rootSumU S i : ℝ) : ℂ) - (ν i : ℂ)) * u S := by
        simp only [u', Pi.smul_apply, Pi.sub_apply, smul_eq_mul, lRepU_cartan_apply]
        ring
      have huS : u S ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hSval; exact hS hSval
      have hmem := hsupp S huS
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact Finset.mem_insert_self μ F |> fun hm => h1 ▸ hm
      · rcases Finset.mem_insert.mp h2 with hν | hF
        · exfalso
          have hi' : (-rootSumU S) i = ν i := congrFun hν i
          simp only [Pi.neg_apply] at hi'
          rw [hi', sub_self, mul_zero, zero_mul] at hSval
          exact hS hSval
        · exact Finset.mem_insert_of_mem hF
    have hproj_eq : weightProj μ u' = weightProj μ u := by
      ext S
      simp only [weightProj, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h
      · have hi' : (-rootSumU S) i = μ i := congrFun h i
        simp only [Pi.neg_apply] at hi'
        simp only [u', Pi.smul_apply, Pi.sub_apply, smul_eq_mul, lRepU_cartan_apply, hi']
        have hsub : ((μ i : ℂ) * u S - (ν i : ℂ) * u S) = ((μ i - ν i : ℝ) : ℂ) * u S := by
          rw [Complex.ofReal_sub]; ring
        rw [hsub, ← mul_assoc, inv_mul_cancel₀ hneC, one_mul]
      · rfl
    rw [← hproj_eq]
    exact ih hμF u' hu'W hu'_supp

/-- Every nonzero `l`-submodule `W` contains a nonzero `l`-highest-weight vector. -/
lemma exists_nonzero_hwVec_of_isLSubmodule {n k : ℕ} {W : Submodule ℂ (ExtSpace (PhiU n k))}
    (hW : IsLSubmodule W) (hne : W ≠ ⊥) :
    ∃ (μ : Fin n → ℝ) (v : ExtSpace (PhiU n k)), v ∈ W ∧ v ≠ 0 ∧ IsHWVec μ v := by
  classical
  let allW : Finset (Fin n → ℝ) :=
    (Finset.univ : Finset (Finset (PhiU n k))).image (fun S => -rootSumU S)
  let M : Finset (Fin n → ℝ) := allW.filter fun μ => ∃ v ∈ W, v ≠ 0 ∧ IsWeightVec μ v
  have hM_ne : M.Nonempty := by
    have hex : ∃ v ∈ W, v ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (eq_bot_iff.mpr fun v hv => (Submodule.mem_bot ℂ).mpr (h v hv))
    rcases hex with ⟨v, hvW, hvne⟩
    have hS : ∃ S : Finset (PhiU n k), v S ≠ 0 := by
      by_contra h; push Not at h; exact hvne (funext h)
    rcases hS with ⟨S, hSv⟩
    refine ⟨-rootSumU S, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ S),
      weightProj (-rootSumU S) v, weightProj_mem_of_isLSubmodule hW (-rootSumU S) hvW, ?_,
      isWeightVec_weightProj (-rootSumU S) v⟩⟩
    intro h0
    have := congrFun h0 S
    simp [weightProj] at this
    exact hSv this
  obtain ⟨μ₀, hμ₀M, hmax⟩ := Finset.exists_max_image M (fun μ => vecDot μ (rhoVec n)) hM_ne
  rcases (Finset.mem_filter.mp hμ₀M).2 with ⟨v, hvW, hvne, hvwt⟩
  refine ⟨μ₀, v, hvW, hvne, hvwt, fun β => ?_⟩
  by_contra hβne
  have hβW : lRepU (rootMat β.1) v ∈ W := hW.2.1 β v hvW
  have hβwt : IsWeightVec (μ₀ + rootVec β.1) (lRepU (rootMat β.1) v) := by
    intro i
    have hbr := lRepU_bracket (n := n) (k := k)
      (isSoMat_cartanMat i) (soBracket_zMat_cartan n k i)
      (isSoMat_rootMat β.1) (by rw [soBracket_zMat_root, β.2, Nat.cast_zero, zero_smul])
    have hval := congrArg (fun f : Module.End ℂ (ExtSpace (PhiU n k)) => f v) hbr
    simp only [LinearMap.sub_apply, Module.End.mul_apply, soBracket_cartan_root, lRepU_smul,
      LinearMap.smul_apply, hvwt i, map_smul] at hval
    have hadd : lRepU (cartanMat i) (lRepU (rootMat β.1) v) =
        ((μ₀ i : ℂ) + (rootVec β.1 i : ℂ)) • lRepU (rootMat β.1) v := by
      rw [add_smul]
      exact eq_add_of_sub_eq' hval
    simpa only [Pi.add_apply, Complex.ofReal_add] using hadd
  have hS : ∃ S : Finset (PhiU n k), (lRepU (rootMat β.1) v) S ≠ 0 := by
    by_contra h; push Not at h; exact hβne (funext h)
  rcases hS with ⟨S, hSv⟩
  have hmem : μ₀ + rootVec β.1 ∈ M := by
    refine Finset.mem_filter.mpr ⟨?_, lRepU (rootMat β.1) v, hβW, hβne, hβwt⟩
    have heq := (isWeightVec_iff_support _ _).mp hβwt S hSv
    rw [← heq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ S)
  have hle := hmax (μ₀ + rootVec β.1) hmem
  rw [vecDot_add_left] at hle
  linarith [vecDot_rootVec_rhoVec_pos β.1]

/-- Cyclic `l`-submodule generated by `extBasisVec (phiW w)` (infimum of all `l`-submodules
containing `extBasisVec (phiW w)`). -/
def cyclicL {n k : ℕ} (w : MinCosetRep n k) : Submodule ℂ (ExtSpace (PhiU n k)) :=
  sInf { W : Submodule ℂ (ExtSpace (PhiU n k)) | IsLSubmodule W ∧ extBasisVec (phiW w) ∈ W }

lemma isLSubmodule_cyclicL {n k : ℕ} (w : MinCosetRep n k) : IsLSubmodule (cyclicL w) := by
  refine ⟨fun i v hv => ?_, fun β v hv => ?_, fun β v hv => ?_⟩
  · exact Submodule.mem_sInf.mpr fun W hW => hW.1.1 i v (Submodule.mem_sInf.mp hv W hW)
  · exact Submodule.mem_sInf.mpr fun W hW => hW.1.2.1 β v (Submodule.mem_sInf.mp hv W hW)
  · exact Submodule.mem_sInf.mpr fun W hW => hW.1.2.2 β v (Submodule.mem_sInf.mp hv W hW)

lemma extBasisVec_phiW_mem_cyclicL {n k : ℕ} (w : MinCosetRep n k) :
    extBasisVec (phiW w) ∈ cyclicL w :=
  Submodule.mem_sInf.mpr fun _ hW => hW.2

lemma cyclicL_le_of_isLSubmodule {n k : ℕ} (w : MinCosetRep n k)
    {W : Submodule ℂ (ExtSpace (PhiU n k))} (hW : IsLSubmodule W)
    (hmem : extBasisVec (phiW w) ∈ W) : cyclicL w ≤ W :=
  sInf_le ⟨hW, hmem⟩

lemma cyclicL_le_ker_laplacianU {n k : ℕ} (w : MinCosetRep n k) :
    cyclicL w ≤ LinearMap.ker (laplacianU n k) :=
  cyclicL_le_of_isLSubmodule w (isLSubmodule_ker_laplacianU n k)
    (LinearMap.mem_ker.mpr (extBasisVec_phiW_isHWVec_and_ker w).2)

lemma cyclicL_le_degSubspace {n k : ℕ} (w : MinCosetRep n k) :
    cyclicL w ≤ degSubspace (phiW w).card :=
  cyclicL_le_of_isLSubmodule w (isLSubmodule_degSubspace n k (phiW w).card) (by
    intro S hS
    have hneq : S ≠ phiW w := fun h => hS (h ▸ rfl)
    simp [extBasisVec, hneq])

/-- Irreducibility of `cyclicL w`: every `l`-submodule `W ≤ cyclicL w` is `⊥` or `cyclicL w`. -/
lemma cyclicL_irreducible {n k : ℕ} (w : MinCosetRep n k)
    {W : Submodule ℂ (ExtSpace (PhiU n k))} (hW : IsLSubmodule W) (hle : W ≤ cyclicL w) :
    W = ⊥ ∨ W = cyclicL w := by
  let U : Submodule ℂ (ExtSpace (PhiU n k)) := cyclicL w ⊓ extOrth W
  have hU : IsLSubmodule U := isLSubmodule_inf (isLSubmodule_cyclicL w) (isLSubmodule_extOrth hW)
  have hinf : W ⊓ U = ⊥ := by
    rw [eq_bot_iff]; intro v hv
    have : v ∈ W ⊓ extOrth W := ⟨hv.1, hv.2.2⟩
    rwa [extOrth_inf_eq_bot] at this
  have hsup : W ⊔ U = cyclicL w := by
    refine le_antisymm (sup_le hle inf_le_left) fun v hv => ?_
    have hv_top : v ∈ W ⊔ extOrth W := by rw [extOrth_sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hv_top with ⟨a, ha, b, hb, rfl⟩
    have hbC : b ∈ cyclicL w := by
      have : b = (a + b) - a := by abel
      rw [this]; exact Submodule.sub_mem _ hv (hle ha)
    exact Submodule.add_mem_sup ha ⟨hbC, hb⟩
  have he_mem : extBasisVec (phiW w) ∈ W ⊔ U := hsup ▸ extBasisVec_phiW_mem_cyclicL w
  rcases Submodule.mem_sup.mp he_mem with ⟨a, ha, b, hb, hab⟩
  have hHW_e := (extBasisVec_phiW_isHWVec_and_ker w).1
  have hHW_a : IsHWVec (signedPermRho w.1 - rhoVec n) a := by
    refine ⟨fun i => ?_, fun β => ?_⟩
    · have h1 := hHW_e.1 i
      rw [← hab, map_add, smul_add] at h1
      have hsub : lRepU (cartanMat i) a - ((signedPermRho w.1 - rhoVec n) i : ℂ) • a =
          -(lRepU (cartanMat i) b - ((signedPermRho w.1 - rhoVec n) i : ℂ) • b) := by
        calc lRepU (cartanMat i) a - ((signedPermRho w.1 - rhoVec n) i : ℂ) • a
            = (lRepU (cartanMat i) a + lRepU (cartanMat i) b) -
              (((signedPermRho w.1 - rhoVec n) i : ℂ) • a + ((signedPermRho w.1 - rhoVec n) i : ℂ) • b) -
              (lRepU (cartanMat i) b - ((signedPermRho w.1 - rhoVec n) i : ℂ) • b) := by abel
          _ = -(lRepU (cartanMat i) b - ((signedPermRho w.1 - rhoVec n) i : ℂ) • b) := by
                rw [h1, sub_self, zero_sub]
      have hmem : lRepU (cartanMat i) a - ((signedPermRho w.1 - rhoVec n) i : ℂ) • a ∈ W ⊓ U :=
        ⟨Submodule.sub_mem _ (hW.1 i a ha) (Submodule.smul_mem _ _ ha),
         hsub ▸ Submodule.neg_mem _ (Submodule.sub_mem _ (hU.1 i b hb) (Submodule.smul_mem _ _ hb))⟩
      rw [hinf, Submodule.mem_bot] at hmem
      exact sub_eq_zero.mp hmem
    · have h1 := hHW_e.2 β
      rw [← hab, map_add] at h1
      have hneg : lRepU (rootMat β.1) a = -lRepU (rootMat β.1) b := eq_neg_of_add_eq_zero_left h1
      have hmem : lRepU (rootMat β.1) a ∈ W ⊓ U :=
        ⟨hW.2.1 β a ha, hneg ▸ Submodule.neg_mem _ (hU.2.1 β b hb)⟩
      rw [hinf, Submodule.mem_bot] at hmem
      exact hmem
  have hHW_b : IsHWVec (signedPermRho w.1 - rhoVec n) b := by
    refine ⟨fun i => ?_, fun β => ?_⟩
    · have h1 := hHW_e.1 i
      rw [← hab, map_add, smul_add, hHW_a.1 i] at h1
      exact add_left_cancel h1
    · have h1 := hHW_e.2 β
      rw [← hab, map_add, hHW_a.2 β, zero_add] at h1
      exact h1
  have hker_a : laplacianU n k a = 0 := LinearMap.mem_ker.mp (cyclicL_le_ker_laplacianU w (hle ha))
  have hker_b : laplacianU n k b = 0 := LinearMap.mem_ker.mp (cyclicL_le_ker_laplacianU w hb.1)
  have ha_smul : a = a (phiW w) • extBasisVec (phiW w) := by
    by_cases ha0 : a = 0
    · simp [ha0]
    · obtain ⟨w', ⟨hμ', hsm⟩, _⟩ := hw_ker_laplacianU_eq_smul hHW_a hker_a ha0
      have hw'eq : w' = w := by
        apply Subtype.ext; apply signedPermRho_injective
        ext i; have := congrFun hμ' i; simp only [Pi.sub_apply] at this; linarith
      subst hw'eq; exact hsm
  have hb_smul : b = b (phiW w) • extBasisVec (phiW w) := by
    by_cases hb0 : b = 0
    · simp [hb0]
    · obtain ⟨w', ⟨hμ', hsm⟩, _⟩ := hw_ker_laplacianU_eq_smul hHW_b hker_b hb0
      have hw'eq : w' = w := by
        apply Subtype.ext; apply signedPermRho_injective
        ext i; have := congrFun hμ' i; simp only [Pi.sub_apply] at this; linarith
      subst hw'eq; exact hsm
  have hsum_c : a (phiW w) + b (phiW w) = 1 := by
    have h := congrFun hab (phiW w)
    simpa [extBasisVec] using h
  have horth_ab : extInner a b = 0 := hb.2 a ha
  rw [ha_smul, hb_smul, extInner_smul_left, extInner_smul_right, extInner_basisVec_left] at horth_ab
  simp only [extBasisVec, Pi.single_eq_same, mul_one] at horth_ab
  rcases mul_eq_zero.mp horth_ab with h1 | h2
  · have ha0 : a (phiW w) = 0 := star_eq_zero.mp h1
    have hb1 : b (phiW w) = 1 := by rw [ha0, zero_add] at hsum_c; exact hsum_c
    have heU : extBasisVec (phiW w) ∈ U := by rw [hb_smul, hb1, one_smul] at hb; exact hb
    have hle_U : cyclicL w ≤ U := cyclicL_le_of_isLSubmodule w hU heU
    left
    rw [eq_bot_iff]
    intro v hv
    have : v ∈ W ⊓ U := ⟨hv, hle_U (hle hv)⟩
    rwa [hinf] at this
  · have ha1 : a (phiW w) = 1 := by rw [h2, add_zero] at hsum_c; exact hsum_c
    have heW : extBasisVec (phiW w) ∈ W := by rw [ha_smul, ha1, one_smul] at ha; exact ha
    right
    exact le_antisymm hle (cyclicL_le_of_isLSubmodule w hW heW)

/-- Lower-weight bounding submodule for `cyclicL w`. -/
def lowerSpan {n k : ℕ} (w : MinCosetRep n k) : Submodule ℂ (ExtSpace (PhiU n k)) where
  carrier := { v | ∀ S : Finset (PhiU n k), v S ≠ 0 →
    S = phiW w ∨ vecDot (-rootSumU S) (rhoVec n) < vecDot (signedPermRho w.1 - rhoVec n) (rhoVec n) }
  zero_mem' := fun _ h => (h rfl).elim
  add_mem' := fun {u v} hu hv S hS => by
    by_cases huS : u S ≠ 0
    · exact hu S huS
    · push Not at huS
      have hvS : v S ≠ 0 := by
        intro h0; simp only [Pi.add_apply, huS, h0, add_zero] at hS; exact hS rfl
      exact hv S hvS
  smul_mem' := fun c {v} hv S hS => by
    have hvS : v S ≠ 0 := fun h0 => hS (by simp [h0])
    exact hv S hvS

/-- Lowering operators `lRepU (rootMat β.1)ᵀ` preserve `lowerSpan w`. -/
lemma lRepU_neg_maps_lowerSpan {n k : ℕ} (w : MinCosetRep n k) (β : PhiJ n k)
    {v : ExtSpace (PhiU n k)} (hv : v ∈ lowerSpan w) :
    lRepU (rootMat β.1)ᵀ v ∈ lowerSpan w := by
  intro T hT
  unfold lRepU at hT
  simp only [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, Pi.neg_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hT
  have hex : ∃ a b : PhiU n k,
      soForm (soBracket (rootMat β.1)ᵀ (rootMat a.1)) (rootMat b.1)ᵀ ≠ 0 ∧
      ((extE a * extI b) v) T ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hT
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hform : soForm (soBracket (rootMat β.1)ᵀ (rootMat a.1)) (rootMat b.1)ᵀ = 0
    · simp [hform]
    · rw [hall a b hform, mul_zero]
  rcases hex with ⟨a, b, hform, hterm⟩
  have hrv := rootVec_eq_of_soForm_bracket_phiJ_neg hform
  have hab : a ≠ b := by
    rintro rfl
    have hβ0 : rootVec β.1 = 0 := by
      ext i; have := congrFun hrv i; simp only [Pi.add_apply, Pi.zero_apply] at this ⊢; linarith
    have hpos := vecDot_rootVec_rhoVec_pos β.1
    rw [hβ0, vecDot] at hpos; simp at hpos
  simp only [Module.End.mul_apply, extE, extI, LinearMap.coe_mk, AddHom.coe_mk] at hterm
  split_ifs at hterm with ha hb
  · exact (hterm (by simp)).elim
  · set S : Finset (PhiU n k) := insert b (T.erase a)
    have hvS : v S ≠ 0 := by
      intro h0
      apply hterm
      have heq : extSign a T * (extSign b (T.erase a) * v S) = 0 := by rw [h0, mul_zero, mul_zero]
      convert heq
    have hS_le : vecDot (-rootSumU S) (rhoVec n) ≤
        vecDot (signedPermRho w.1 - rhoVec n) (rhoVec n) := by
      rcases hv S hvS with hSw | hlt
      · rw [hSw]
        have h := rhoVec_sub_rootSumU_phiW w
        have heq : -rootSumU (phiW w) = signedPermRho w.1 - rhoVec n := by
          ext i; have hi := congrFun h i; simp only [Pi.sub_apply, Pi.neg_apply] at hi ⊢; linarith
        rw [heq]
      · exact le_of_lt hlt
    have hroot : -rootSumU T = -rootSumU S - rootVec β.1 := by
      ext i
      simp only [Pi.neg_apply, Pi.sub_apply, rootSumU, S]
      have hins : ∑ x ∈ insert b (T.erase a), rootVec x.1 i =
          rootVec b.1 i + ∑ x ∈ T.erase a, rootVec x.1 i := by
        convert Finset.sum_insert hb
      have her : ∑ x ∈ T.erase a, rootVec x.1 i =
          (∑ x ∈ T, rootVec x.1 i) - rootVec a.1 i := by
        convert Finset.sum_erase_eq_sub ha
      have hi := congrFun hrv i
      simp only [Pi.add_apply] at hi
      linarith
    right
    rw [hroot, vecDot_sub_left]
    linarith [vecDot_rootVec_rhoVec_pos β.1]
  · exact (hterm rfl).elim

private lemma soBracket_phiJ_pos_neg_expand {n k : ℕ} (α β : PhiJ n k) :
    soBracket (rootMat α.1) (rootMat β.1)ᵀ =
      (∑ i : Fin n, soForm (soBracket (rootMat α.1) (rootMat β.1)ᵀ) (cartanMat i) • cartanMat i) +
      (∑ γ : PhiJ n k, soForm (soBracket (rootMat α.1) (rootMat β.1)ᵀ) (rootMat γ.1)ᵀ • rootMat γ.1) +
      (∑ γ : PhiJ n k, soForm (soBracket (rootMat α.1) (rootMat β.1)ᵀ) (rootMat γ.1) • (rootMat γ.1)ᵀ) := by
  have hX : IsSoMat (soBracket (rootMat α.1) (rootMat β.1)ᵀ) :=
    isSoMat_bracket (isSoMat_rootMat α.1) (isSoMat_transpose (isSoMat_rootMat β.1))
  have hXz : soBracket (zMat n k) (soBracket (rootMat α.1) (rootMat β.1)ᵀ) = 0 := by
    have hj := soBracket_jacobi (zMat n k) (rootMat α.1) (rootMat β.1)ᵀ
    have h1 : soBracket (zMat n k) (rootMat α.1) = 0 := by
      rw [soBracket_zMat_root, α.2, Nat.cast_zero, zero_smul]
    have h2 : soBracket (zMat n k) (rootMat β.1)ᵀ = 0 := by
      rw [soBracket_zMat_rootT, β.2, Nat.cast_zero, neg_zero, zero_smul]
    have h3 : soBracket (rootMat β.1)ᵀ (zMat n k) = 0 := by rw [soBracket_skew, h2, neg_zero]
    rw [h1, h3, soBracket_skew (soBracket (rootMat α.1) (rootMat β.1)ᵀ) (zMat n k)] at hj
    simp only [soBracket, Matrix.zero_mul, Matrix.mul_zero, sub_self, zero_add, add_zero] at hj
    exact neg_eq_zero.mp hj
  have horthU : ∀ a : PhiU n k,
      soForm (soBracket (rootMat α.1) (rootMat β.1)ᵀ) (rootMat a.1)ᵀ = 0 ∧
      soForm (soBracket (rootMat α.1) (rootMat β.1)ᵀ) (rootMat a.1) = 0 := by
    intro a
    have ha : (zWeight n k a.1 : ℝ) ≠ 0 := by
      have : 0 < zWeight n k a.1 := a.2; positivity
    constructor
    · have h1 := soForm_bracket (zMat n k) (soBracket (rootMat α.1) (rootMat β.1)ᵀ) (rootMat a.1)ᵀ
      rw [hXz, soForm_zero_left] at h1
      have h2 : soForm (soBracket (rootMat α.1) (rootMat β.1)ᵀ) (soBracket (zMat n k) (rootMat a.1)ᵀ) = 0 := by
        rw [soForm_symm, soForm_bracket, soBracket_skew (rootMat a.1)ᵀ, soForm_neg_right, neg_eq_zero]
        exact h1.symm
      rw [soBracket_zMat_rootT, soForm_smul_right] at h2
      exact (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr ha)
    · have h1 := soForm_bracket (zMat n k) (soBracket (rootMat α.1) (rootMat β.1)ᵀ) (rootMat a.1)
      rw [hXz, soForm_zero_left] at h1
      have h2 : soForm (soBracket (rootMat α.1) (rootMat β.1)ᵀ) (soBracket (zMat n k) (rootMat a.1)) = 0 := by
        rw [soForm_symm, soForm_bracket, soBracket_skew (rootMat a.1), soForm_neg_right, neg_eq_zero]
        exact h1.symm
      rw [soBracket_zMat_root, soForm_smul_right] at h2
      exact (mul_eq_zero.mp h2).resolve_left ha
  conv_lhs =>
    rw [soMat_eq_sum_basis hX,
      sum_posRoot_split n k (fun γ => soForm (soBracket (rootMat α.1) (rootMat β.1)ᵀ) (rootMat γ)ᵀ • rootMat γ),
      sum_posRoot_split n k (fun γ => soForm (soBracket (rootMat α.1) (rootMat β.1)ᵀ) (rootMat γ) • (rootMat γ)ᵀ)]
  have hU1 : ∑ a : PhiU n k, soForm (soBracket (rootMat α.1) (rootMat β.1)ᵀ) (rootMat a.1)ᵀ • rootMat a.1 = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [(horthU a).1, zero_smul]
  have hU2 : ∑ a : PhiU n k, soForm (soBracket (rootMat α.1) (rootMat β.1)ᵀ) (rootMat a.1) • (rootMat a.1)ᵀ = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [(horthU a).2, zero_smul]
  rw [hU1, hU2, add_zero, add_zero]

private lemma lRepU_soBracket_phiJ_pos_neg {n k : ℕ} (α β : PhiJ n k) :
    lRepU (n := n) (k := k) (soBracket (rootMat α.1) (rootMat β.1)ᵀ) =
      (∑ i : Fin n, ((soForm (soBracket (rootMat α.1) (rootMat β.1)ᵀ) (cartanMat i) : ℝ) : ℂ) •
        lRepU (cartanMat i)) +
      (∑ γ : PhiJ n k, ((soForm (soBracket (rootMat α.1) (rootMat β.1)ᵀ) (rootMat γ.1)ᵀ : ℝ) : ℂ) •
        lRepU (rootMat γ.1)) +
      (∑ γ : PhiJ n k, ((soForm (soBracket (rootMat α.1) (rootMat β.1)ᵀ) (rootMat γ.1) : ℝ) : ℂ) •
        lRepU (rootMat γ.1)ᵀ) := by
  conv_lhs => rw [soBracket_phiJ_pos_neg_expand α β]
  rw [lRepU_add, lRepU_add, lRepU_sum, lRepU_sum, lRepU_sum]
  simp only [lRepU_smul]

private lemma lRepU_cartan_apply_rootT {n k : ℕ} (i : Fin n) (β : PhiJ n k)
    (u : ExtSpace (PhiU n k)) :
    lRepU (cartanMat i) (lRepU (rootMat β.1)ᵀ u) =
      lRepU (rootMat β.1)ᵀ (lRepU (cartanMat i) u) +
      ((-rootVec β.1 i : ℝ) : ℂ) • lRepU (rootMat β.1)ᵀ u := by
  have hbr := lRepU_bracket (n := n) (k := k)
    (isSoMat_cartanMat i) (soBracket_zMat_cartan n k i)
    (isSoMat_transpose (isSoMat_rootMat β.1))
    (by rw [soBracket_zMat_rootT, β.2, Nat.cast_zero, neg_zero, zero_smul])
  have hval := congrArg (fun f : Module.End ℂ (ExtSpace (PhiU n k)) => f u) hbr
  simp only [LinearMap.sub_apply, Module.End.mul_apply, soBracket_cartan_rootT, lRepU_smul,
    LinearMap.smul_apply] at hval
  exact eq_add_of_sub_eq' hval

private noncomputable def lowerTower {n k : ℕ} (w : MinCosetRep n k) :
    ℕ → Submodule ℂ (ExtSpace (PhiU n k))
  | 0 => Submodule.span ℂ {extBasisVec (phiW w)}
  | m + 1 => lowerTower w m ⊔ ⨆ β : PhiJ n k, (lowerTower w m).map (lRepU (rootMat β.1)ᵀ)

private noncomputable def lowerSpanTower {n k : ℕ} (w : MinCosetRep n k) :
    Submodule ℂ (ExtSpace (PhiU n k)) :=
  ⨆ m : ℕ, lowerTower w m

private lemma lowerSpanTower_neg {n k : ℕ} (w : MinCosetRep n k) (β : PhiJ n k)
    {v : ExtSpace (PhiU n k)} (hv : v ∈ lowerSpanTower w) :
    lRepU (rootMat β.1)ᵀ v ∈ lowerSpanTower w := by
  have hmem : lowerSpanTower w ≤ (lowerSpanTower w).comap (lRepU (rootMat β.1)ᵀ) := by
    refine iSup_le fun m u hu => Submodule.mem_comap.mpr ?_
    exact le_iSup (lowerTower w) (m + 1)
      (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem β ⟨u, hu, rfl⟩))
  exact hmem hv

private lemma lowerTower_cartan {n k : ℕ} (w : MinCosetRep n k) (m : ℕ) (i : Fin n) :
    lowerTower w m ≤ (lowerTower w m).comap (lRepU (cartanMat i)) := by
  induction m with
  | zero =>
    refine Submodule.span_le.mpr ?_
    rintro _ rfl
    refine Submodule.mem_comap.mpr ?_
    rw [lowerTower, (extBasisVec_phiW_isHWVec_and_ker w).1.1 i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  | succ m ih =>
    refine sup_le (fun u hu => Submodule.mem_comap.mpr
      (Submodule.mem_sup_left (Submodule.mem_comap.mp (ih hu)))) ?_
    refine iSup_le fun β => ?_
    rintro _ ⟨u, hu, rfl⟩
    refine Submodule.mem_comap.mpr ?_
    rw [lRepU_cartan_apply_rootT]
    refine Submodule.add_mem _
      (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem β
        ⟨lRepU (cartanMat i) u, Submodule.mem_comap.mp (ih hu), rfl⟩))
      (Submodule.smul_mem _ _
        (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem β ⟨u, hu, rfl⟩)))

private lemma lowerTower_pos {n k : ℕ} (w : MinCosetRep n k) (m : ℕ) (α : PhiJ n k)
    {v : ExtSpace (PhiU n k)} (hv : v ∈ lowerTower w m) :
    lRepU (rootMat α.1) v ∈ lowerSpanTower w := by
  induction m generalizing α v with
  | zero =>
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    rw [map_smul, (extBasisVec_phiW_isHWVec_and_ker w).1.2 α, smul_zero]
    exact Submodule.zero_mem _
  | succ m ih =>
    have hle : lowerTower w (m + 1) ≤ (lowerSpanTower w).comap (lRepU (rootMat α.1)) := by
      refine sup_le (fun u hu => Submodule.mem_comap.mpr (ih α hu)) ?_
      refine iSup_le fun β => ?_
      rintro _ ⟨u, hu, rfl⟩
      refine Submodule.mem_comap.mpr ?_
      have hbr := lRepU_bracket (n := n) (k := k)
        (isSoMat_rootMat α.1) (by rw [soBracket_zMat_root, α.2, Nat.cast_zero, zero_smul])
        (isSoMat_transpose (isSoMat_rootMat β.1))
        (by rw [soBracket_zMat_rootT, β.2, Nat.cast_zero, neg_zero, zero_smul])
      have hval := congrArg (fun f : Module.End ℂ (ExtSpace (PhiU n k)) => f u) hbr
      simp only [LinearMap.sub_apply, Module.End.mul_apply] at hval
      have heq : lRepU (rootMat α.1) (lRepU (rootMat β.1)ᵀ u) =
          lRepU (rootMat β.1)ᵀ (lRepU (rootMat α.1) u) +
          lRepU (soBracket (rootMat α.1) (rootMat β.1)ᵀ) u := eq_add_of_sub_eq' hval
      rw [heq, lRepU_soBracket_phiJ_pos_neg α β]
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
      refine Submodule.add_mem _ (lowerSpanTower_neg w β (ih α hu)) ?_
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (le_iSup (lowerTower w) m
            (Submodule.mem_comap.mp (lowerTower_cartan w m i hu)))
      · exact Submodule.sum_mem _ fun γ _ => Submodule.smul_mem _ _ (ih γ hu)
      · exact Submodule.sum_mem _ fun γ _ =>
          Submodule.smul_mem _ _ (lowerSpanTower_neg w γ (le_iSup (lowerTower w) m hu))
    exact hle hv

private lemma lowerTower_le_lowerSpan {n k : ℕ} (w : MinCosetRep n k) (m : ℕ) :
    lowerTower w m ≤ lowerSpan w := by
  induction m with
  | zero =>
    refine Submodule.span_le.mpr ?_
    rintro _ rfl S hS
    left
    simp only [extBasisVec] at hS
    by_contra hne
    simp [hne] at hS
  | succ m ih =>
    refine sup_le ih (iSup_le fun β => ?_)
    rintro _ ⟨u, hu, rfl⟩
    exact lRepU_neg_maps_lowerSpan w β (ih hu)

/-- PBW lower-weight inclusion: `cyclicL w ≤ lowerSpan w`. -/
lemma cyclicL_le_lowerSpan {n k : ℕ} (w : MinCosetRep n k) :
    cyclicL w ≤ lowerSpan w := by
  have hM_isL : IsLSubmodule (lowerSpanTower w) :=
    ⟨fun i v hv => (iSup_le fun m u hu => Submodule.mem_comap.mpr
        (le_iSup (lowerTower w) m (Submodule.mem_comap.mp (lowerTower_cartan w m i hu))) :
        lowerSpanTower w ≤ (lowerSpanTower w).comap (lRepU (cartanMat i))) hv,
     fun α v hv => (iSup_le fun m u hu => Submodule.mem_comap.mpr (lowerTower_pos w m α hu) :
        lowerSpanTower w ≤ (lowerSpanTower w).comap (lRepU (rootMat α.1))) hv,
     fun β _ hv => lowerSpanTower_neg w β hv⟩
  have hM_le_lower : lowerSpanTower w ≤ lowerSpan w := iSup_le (lowerTower_le_lowerSpan w)
  have he_mem : extBasisVec (phiW w) ∈ lowerSpanTower w :=
    le_iSup (lowerTower w) 0 (Submodule.subset_span (Set.mem_singleton _))
  exact (cyclicL_le_of_isLSubmodule w hM_isL he_mem).trans hM_le_lower

/-- Distinct minimal coset representatives produce pairwise orthogonal irreducible `l`-submodules. -/
lemma cyclicL_orth_of_ne {n k : ℕ} {w₁ w₂ : MinCosetRep n k} (hne : w₁ ≠ w₂) :
    cyclicL w₁ ≤ extOrth (cyclicL w₂) := by
  let W : Submodule ℂ (ExtSpace (PhiU n k)) := cyclicL w₁ ⊓ extOrth (cyclicL w₂)
  have hW : IsLSubmodule W :=
    isLSubmodule_inf (isLSubmodule_cyclicL w₁) (isLSubmodule_extOrth (isLSubmodule_cyclicL w₂))
  rcases cyclicL_irreducible w₁ hW inf_le_left with hbot | htop
  · exfalso
    let P := orthProj (cyclicL w₂)
    have hP_comm : ∀ A : SoMat n,
        (∀ v ∈ cyclicL w₂, lRepU A v ∈ cyclicL w₂) →
        (∀ v ∈ extOrth (cyclicL w₂), lRepU A v ∈ extOrth (cyclicL w₂)) →
        lRepU A * P = P * lRepU A :=
      fun A h1 h2 => comm_orthProj_of_preserves (cyclicL w₂) (lRepU A) h1 h2
    have hC2 := isLSubmodule_cyclicL w₂
    have hO2 := isLSubmodule_extOrth hC2
    let v := P (extBasisVec (phiW w₁))
    have hv_C2 : v ∈ cyclicL w₂ := orthProj_mem (cyclicL w₂) _
    have hv_ker : laplacianU n k v = 0 := LinearMap.mem_ker.mp (cyclicL_le_ker_laplacianU w₂ hv_C2)
    have hv_HW : IsHWVec (signedPermRho w₁.1 - rhoVec n) v := by
      have hHW1 := (extBasisVec_phiW_isHWVec_and_ker w₁).1
      refine ⟨fun i => ?_, fun β => ?_⟩
      · have hc := congrArg (fun f : Module.End ℂ (ExtSpace (PhiU n k)) => f (extBasisVec (phiW w₁)))
          (hP_comm (cartanMat i) (hC2.1 i) (hO2.1 i))
        simp only [Module.End.mul_apply, hHW1.1 i, map_smul] at hc
        exact hc
      · have hc := congrArg (fun f : Module.End ℂ (ExtSpace (PhiU n k)) => f (extBasisVec (phiW w₁)))
          (hP_comm (rootMat β.1) (hC2.2.1 β) (hO2.2.1 β))
        simp only [Module.End.mul_apply, hHW1.2 β, map_zero] at hc
        exact hc
    have hv_ne : v ≠ 0 := by
      intro hv0
      have he_orth : extBasisVec (phiW w₁) ∈ extOrth (cyclicL w₂) := by
        have hsub := sub_orthProj_mem_extOrth (cyclicL w₂) (extBasisVec (phiW w₁))
        change extBasisVec (phiW w₁) - v ∈ extOrth (cyclicL w₂) at hsub
        rwa [hv0, sub_zero] at hsub
      have hmem : extBasisVec (phiW w₁) ∈ W := ⟨extBasisVec_phiW_mem_cyclicL w₁, he_orth⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have h1 := congrFun hmem (phiW w₁)
      simp [extBasisVec] at h1
    obtain ⟨w', ⟨hμ', hsm⟩, _⟩ := hw_ker_laplacianU_eq_smul hv_HW hv_ker hv_ne
    have hw'eq : w' = w₁ := by
      apply Subtype.ext; apply signedPermRho_injective
      ext i; have := congrFun hμ' i; simp only [Pi.sub_apply] at this; linarith
    rw [hw'eq] at hsm
    have hc_ne : v (phiW w₁) ≠ 0 := fun h0 => hv_ne (by rw [hsm, h0, zero_smul])
    have he_in_C2 : extBasisVec (phiW w₁) ∈ cyclicL w₂ := by
      set c := v (phiW w₁)
      have : extBasisVec (phiW w₁) = c⁻¹ • v := by
        rw [hsm, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
      rw [this]; exact Submodule.smul_mem _ _ hv_C2
    have hle12 : cyclicL w₁ ≤ cyclicL w₂ := cyclicL_le_of_isLSubmodule w₁ hC2 he_in_C2
    have heq12 : cyclicL w₁ = cyclicL w₂ := by
      rcases cyclicL_irreducible w₂ (isLSubmodule_cyclicL w₁) hle12 with h0 | heq
      · exfalso
        have h1 := congrFun ((Submodule.mem_bot ℂ).mp (h0 ▸ extBasisVec_phiW_mem_cyclicL w₁)) (phiW w₁)
        simp [extBasisVec] at h1
      · exact heq
    have h1_in_2 := cyclicL_le_lowerSpan w₂ (heq12 ▸ extBasisVec_phiW_mem_cyclicL w₁) (phiW w₁)
      (by simp [extBasisVec])
    have h2_in_1 := cyclicL_le_lowerSpan w₁ (heq12.symm ▸ extBasisVec_phiW_mem_cyclicL w₂) (phiW w₂)
      (by simp [extBasisVec])
    have hphi_eq : phiW w₁ = phiW w₂ := by
      rcases h1_in_2 with h | hlt1
      · exact h
      · rcases h2_in_1 with h | hlt2
        · exact h.symm
        · exfalso
          have hr1 : -rootSumU (phiW w₁) = signedPermRho w₁.1 - rhoVec n := by
            ext i; have := congrFun (rhoVec_sub_rootSumU_phiW w₁) i
            simp only [Pi.sub_apply, Pi.neg_apply] at this ⊢; linarith
          have hr2 : -rootSumU (phiW w₂) = signedPermRho w₂.1 - rhoVec n := by
            ext i; have := congrFun (rhoVec_sub_rootSumU_phiW w₂) i
            simp only [Pi.sub_apply, Pi.neg_apply] at this ⊢; linarith
          rw [hr1] at hlt1; rw [hr2] at hlt2
          linarith
    apply hne
    apply Subtype.ext; apply signedPermRho_injective
    rw [← rhoVec_sub_rootSumU_phiW w₁, ← rhoVec_sub_rootSumU_phiW w₂, hphi_eq]
  · intro v hv
    have hv' : v ∈ W := htop.symm ▸ hv
    exact hv'.2

/-- Complete orthogonal decomposition of `ker (laplacianU n k)`:
`ker (laplacianU n k) = ⨆ w : MinCosetRep n k, cyclicL w`. -/
lemma ker_laplacianU_eq_iSup_cyclicL (n k : ℕ) :
    LinearMap.ker (laplacianU n k) = ⨆ w : MinCosetRep n k, cyclicL w := by
  let S : Submodule ℂ (ExtSpace (PhiU n k)) := ⨆ w : MinCosetRep n k, cyclicL w
  have hS_le : S ≤ LinearMap.ker (laplacianU n k) := iSup_le cyclicL_le_ker_laplacianU
  have hS_isL : IsLSubmodule S := by
    refine ⟨fun i v hv => ?_, fun β v hv => ?_, fun β v hv => ?_⟩
    · exact (iSup_le fun w u hu => Submodule.mem_comap.mpr
        (le_iSup cyclicL w ((isLSubmodule_cyclicL w).1 i u hu)) : S ≤ S.comap (lRepU (cartanMat i))) hv
    · exact (iSup_le fun w u hu => Submodule.mem_comap.mpr
        (le_iSup cyclicL w ((isLSubmodule_cyclicL w).2.1 β u hu)) : S ≤ S.comap (lRepU (rootMat β.1))) hv
    · exact (iSup_le fun w u hu => Submodule.mem_comap.mpr
        (le_iSup cyclicL w ((isLSubmodule_cyclicL w).2.2 β u hu)) : S ≤ S.comap (lRepU (rootMat β.1)ᵀ)) hv
  let R : Submodule ℂ (ExtSpace (PhiU n k)) := LinearMap.ker (laplacianU n k) ⊓ extOrth S
  have hR_bot : R = ⊥ := by
    by_contra hne
    have hR_isL := isLSubmodule_inf (isLSubmodule_ker_laplacianU n k) (isLSubmodule_extOrth hS_isL)
    obtain ⟨μ, v, hvR, hvne, hvHW⟩ := exists_nonzero_hwVec_of_isLSubmodule hR_isL hne
    obtain ⟨w, ⟨_, hsm⟩, _⟩ := hw_ker_laplacianU_eq_smul hvHW (LinearMap.mem_ker.mp hvR.1) hvne
    have hc_ne : v (phiW w) ≠ 0 := fun h0 => hvne (by rw [hsm, h0, zero_smul])
    have he_in_R : extBasisVec (phiW w) ∈ R := by
      set c := v (phiW w)
      have : extBasisVec (phiW w) = c⁻¹ • v := by
        rw [hsm, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
      rw [this]; exact Submodule.smul_mem _ _ hvR
    have he_in_S : extBasisVec (phiW w) ∈ S := le_iSup cyclicL w (extBasisVec_phiW_mem_cyclicL w)
    have h0 : extInner (extBasisVec (phiW w)) (extBasisVec (phiW w)) = 0 := he_in_R.2 _ he_in_S
    rw [extInner_basisVec_left] at h0
    simp [extBasisVec] at h0
  refine le_antisymm (fun v hv => ?_) hS_le
  have hv_top : v ∈ S ⊔ extOrth S := by rw [extOrth_sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hv_top with ⟨a, ha, b, hb, rfl⟩
  have hb_ker : b ∈ LinearMap.ker (laplacianU n k) := by
    have : b = (a + b) - a := by abel
    rw [this]; exact Submodule.sub_mem _ hv (hS_le ha)
  have hb0 : b = 0 := (Submodule.mem_bot ℂ).mp (hR_bot ▸ (⟨hb_ker, hb⟩ : b ∈ R))
  rw [hb0, add_zero]; exact ha

lemma extOrth_ker_laplacianU_eq_range (n k : ℕ) :
    extOrth (LinearMap.ker (laplacianU n k)) = LinearMap.range (laplacianU n k) := by
  have hle : LinearMap.range (laplacianU n k) ≤ extOrth (LinearMap.ker (laplacianU n k)) := by
    rintro _ ⟨v, rfl⟩ u hu
    have h := extInner_adjoint (laplacianU n k) u v
    rw [extAdjoint_laplacianU, LinearMap.mem_ker.mp hu, extInner_zero_left] at h
    exact h.symm
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have h1 := finrank_add_finrank_extOrth (LinearMap.ker (laplacianU n k))
  have h2 := LinearMap.finrank_range_add_finrank_ker (laplacianU n k)
  omega

/-- The space of `l`-equivariant harmonic endomorphisms of bidegree `(p, q)` on `ExtSpace (PhiU n k)`. -/
def homLSubspace (n k p q : ℕ) : Submodule ℂ (Module.End ℂ (ExtSpace (PhiU n k))) where
  carrier := { T |
    (∀ i : Fin n, lRepU (cartanMat i) * T = T * lRepU (cartanMat i)) ∧
    (∀ β : PhiJ n k, lRepU (rootMat β.1) * T = T * lRepU (rootMat β.1)) ∧
    (∀ β : PhiJ n k, lRepU (rootMat β.1)ᵀ * T = T * lRepU (rootMat β.1)ᵀ) ∧
    laplacianU n k * T = 0 ∧
    T * laplacianU n k = 0 ∧
    (∀ S T' : Finset (PhiU n k), (T (extBasisVec T')) S ≠ 0 → S.card = p ∧ T'.card = q) }
  zero_mem' := ⟨fun _ => by simp, fun _ => by simp, fun _ => by simp, by simp, by simp,
    fun _ _ h => (h rfl).elim⟩
  add_mem' := fun {T₁ T₂} h₁ h₂ =>
    ⟨fun i => by rw [mul_add, add_mul, h₁.1 i, h₂.1 i],
     fun β => by rw [mul_add, add_mul, h₁.2.1 β, h₂.2.1 β],
     fun β => by rw [mul_add, add_mul, h₁.2.2.1 β, h₂.2.2.1 β],
     by rw [mul_add, h₁.2.2.2.1, h₂.2.2.2.1, add_zero],
     by rw [add_mul, h₁.2.2.2.2.1, h₂.2.2.2.2.1, add_zero],
     fun S T' h => by
       by_cases h1 : (T₁ (extBasisVec T')) S ≠ 0
       · exact h₁.2.2.2.2.2 S T' h1
       · push Not at h1
         have h2 : (T₂ (extBasisVec T')) S ≠ 0 := by
           intro h0; simp only [LinearMap.add_apply, Pi.add_apply, h1, h0, add_zero] at h; exact h rfl
         exact h₂.2.2.2.2.2 S T' h2⟩
  smul_mem' := fun c {T} h =>
    ⟨fun i => by rw [mul_smul_comm, smul_mul_assoc, h.1 i],
     fun β => by rw [mul_smul_comm, smul_mul_assoc, h.2.1 β],
     fun β => by rw [mul_smul_comm, smul_mul_assoc, h.2.2.1 β],
     by rw [mul_smul_comm, h.2.2.2.1, smul_zero],
     by rw [smul_mul_assoc, h.2.2.2.2.1, smul_zero],
     fun S T' hne => h.2.2.2.2.2 S T' (fun h0 => hne (by simp [h0]))⟩

/-- Every `T ∈ homLSubspace n k p q` acts on each `cyclicL w` by a scalar `c_w`, and vanishes on
`extOrth (ker laplacianU)`. -/
private lemma homLSubspace_action {n k p q : ℕ} {T : Module.End ℂ (ExtSpace (PhiU n k))}
    (hT : T ∈ homLSubspace n k p q) :
    (∀ w : MinCosetRep n k, ∀ v ∈ cyclicL w,
      T v = (T (extBasisVec (phiW w)) (phiW w)) • v) ∧
    (∀ v ∈ extOrth (LinearMap.ker (laplacianU n k)), T v = 0) := by
  constructor
  · intro w
    have hHW := (extBasisVec_phiW_isHWVec_and_ker w).1
    let u := T (extBasisVec (phiW w))
    have hu_ker : laplacianU n k u = 0 := by
      have h := congrArg (fun f : Module.End ℂ (ExtSpace (PhiU n k)) => f (extBasisVec (phiW w))) hT.2.2.2.1
      simpa only [Module.End.mul_apply, LinearMap.zero_apply] using h
    have hu_HW : IsHWVec (signedPermRho w.1 - rhoVec n) u := by
      refine ⟨fun i => ?_, fun β => ?_⟩
      · have hc := congrArg (fun f : Module.End ℂ (ExtSpace (PhiU n k)) => f (extBasisVec (phiW w))) (hT.1 i)
        simp only [Module.End.mul_apply, hHW.1 i, map_smul] at hc
        exact hc
      · have hc := congrArg (fun f : Module.End ℂ (ExtSpace (PhiU n k)) => f (extBasisVec (phiW w))) (hT.2.1 β)
        simp only [Module.End.mul_apply, hHW.2 β, map_zero] at hc
        exact hc
    have hu_smul : u = u (phiW w) • extBasisVec (phiW w) := by
      by_cases hu0 : u = 0
      · simp [hu0]
      · obtain ⟨w', ⟨hμ', hsm⟩, _⟩ := hw_ker_laplacianU_eq_smul hu_HW hu_ker hu0
        have hw'eq : w' = w := by
          apply Subtype.ext; apply signedPermRho_injective
          ext i; have := congrFun hμ' i; simp only [Pi.sub_apply] at this; linarith
        subst hw'eq; exact hsm
    let E : Submodule ℂ (ExtSpace (PhiU n k)) := LinearMap.ker (T - u (phiW w) • (1 : Module.End ℂ _))
    have hE_isL : IsLSubmodule E := by
      refine ⟨fun i v hv => ?_, fun β v hv => ?_, fun β v hv => ?_⟩
      · change T (lRepU (cartanMat i) v) - u (phiW w) • lRepU (cartanMat i) v = 0
        have hv' : T v = u (phiW w) • v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
        have hc := congrArg (fun f : Module.End ℂ (ExtSpace (PhiU n k)) => f v) (hT.1 i)
        simp only [Module.End.mul_apply, hv', map_smul] at hc
        rw [← hc, sub_self]
      · change T (lRepU (rootMat β.1) v) - u (phiW w) • lRepU (rootMat β.1) v = 0
        have hv' : T v = u (phiW w) • v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
        have hc := congrArg (fun f : Module.End ℂ (ExtSpace (PhiU n k)) => f v) (hT.2.1 β)
        simp only [Module.End.mul_apply, hv', map_smul] at hc
        rw [← hc, sub_self]
      · change T (lRepU (rootMat β.1)ᵀ v) - u (phiW w) • lRepU (rootMat β.1)ᵀ v = 0
        have hv' : T v = u (phiW w) • v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
        have hc := congrArg (fun f : Module.End ℂ (ExtSpace (PhiU n k)) => f v) (hT.2.2.1 β)
        simp only [Module.End.mul_apply, hv', map_smul] at hc
        rw [← hc, sub_self]
    have he_E : extBasisVec (phiW w) ∈ E := by
      change T (extBasisVec (phiW w)) - u (phiW w) • extBasisVec (phiW w) = 0
      exact sub_eq_zero.mpr hu_smul
    intro v hv
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (cyclicL_le_of_isLSubmodule w hE_isL he_E hv))
  · intro v hv
    rw [extOrth_ker_laplacianU_eq_range] at hv
    rcases hv with ⟨x, rfl⟩
    have h := congrArg (fun f : Module.End ℂ (ExtSpace (PhiU n k)) => f x) hT.2.2.2.2.1
    simpa only [Module.End.mul_apply, LinearMap.zero_apply] using h

/-- Off-diagonal vanishing: `homLSubspace n k p q = ⊥` whenever `p ≠ q`. -/
public theorem homLSubspace_eq_bot_of_ne {n k p q : ℕ} (hne : p ≠ q) :
    homLSubspace n k p q = ⊥ := by
  rw [eq_bot_iff]
  intro T hT
  rw [Submodule.mem_bot]
  obtain ⟨hC, hO⟩ := homLSubspace_action hT
  have hker_zero : ∀ v ∈ LinearMap.ker (laplacianU n k), T v = 0 := by
    rw [ker_laplacianU_eq_iSup_cyclicL]
    have hle : (⨆ w : MinCosetRep n k, cyclicL w) ≤ LinearMap.ker T := by
      refine iSup_le fun w v hv => ?_
      change T v = 0
      rw [hC w v hv]
      have hc0 : T (extBasisVec (phiW w)) (phiW w) = 0 := by
        by_contra hne0
        have hpq := hT.2.2.2.2.2 (phiW w) (phiW w) hne0
        exact hne (hpq.1.symm.trans hpq.2)
      rw [hc0, zero_smul]
    exact fun v hv => LinearMap.mem_ker.mp (hle hv)
  refine LinearMap.ext fun v => ?_
  have hv_top : v ∈ LinearMap.ker (laplacianU n k) ⊔ extOrth (LinearMap.ker (laplacianU n k)) := by
    rw [extOrth_sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hv_top with ⟨a, ha, b, hb, rfl⟩
  rw [map_add, hker_zero a ha, hO b hb, add_zero]; rfl

/-- Orthogonal projection `orthProj (cyclicL w)` lies in `homLSubspace n k p p` when
`(phiW w).card = p`. -/
lemma orthProj_cyclicL_mem_homLSubspace {n k p : ℕ} (w : MinCosetRep n k)
    (hw : (phiW w).card = p) :
    orthProj (cyclicL w) ∈ homLSubspace n k p p := by
  have hC := isLSubmodule_cyclicL w
  have hO := isLSubmodule_extOrth hC
  refine ⟨fun i => comm_orthProj_of_preserves (cyclicL w) (lRepU (cartanMat i)) (hC.1 i) (hO.1 i),
    fun β => comm_orthProj_of_preserves (cyclicL w) (lRepU (rootMat β.1)) (hC.2.1 β) (hO.2.1 β),
    fun β => comm_orthProj_of_preserves (cyclicL w) (lRepU (rootMat β.1)ᵀ) (hC.2.2 β) (hO.2.2 β),
    ?_, ?_, ?_⟩
  · refine LinearMap.ext fun v => ?_
    simp only [Module.End.mul_apply, LinearMap.zero_apply]
    exact LinearMap.mem_ker.mp (cyclicL_le_ker_laplacianU w (orthProj_mem (cyclicL w) v))
  · refine LinearMap.ext fun v => ?_
    simp only [Module.End.mul_apply, LinearMap.zero_apply]
    have hv_orth : laplacianU n k v ∈ extOrth (cyclicL w) := by
      intro u hu
      have h := extInner_adjoint (laplacianU n k) u v
      rw [extAdjoint_laplacianU, LinearMap.mem_ker.mp (cyclicL_le_ker_laplacianU w hu),
        extInner_zero_left] at h
      exact h.symm
    exact orthProj_eq_zero_of_mem_extOrth (cyclicL w) hv_orth
  · intro S T' hne
    have hS : S.card = p := by
      have hdeg := cyclicL_le_degSubspace w (orthProj_mem (cyclicL w) (extBasisVec T'))
      rw [hw] at hdeg
      by_contra hcard
      exact hne (hdeg S hcard)
    have hT' : T'.card = p := by
      by_contra hcard
      have hT'_orth : extBasisVec T' ∈ extOrth (cyclicL w) := by
        intro u hu
        have hdeg := cyclicL_le_degSubspace w hu
        rw [hw] at hdeg
        rw [extInner_basisVec_right, hdeg T' hcard, star_zero]
      rw [orthProj_eq_zero_of_mem_extOrth (cyclicL w) hT'_orth] at hne
      exact hne rfl
    exact ⟨hS, hT'⟩

/-- **Diagonal harmonic multiplicity**:
`Module.finrank ℂ (homLSubspace n k p p) = #{w : MinCosetRep n k | (phiW w).card = p}`. -/
public theorem finrank_homLSubspace_diag (n k p : ℕ) :
    Module.finrank ℂ (homLSubspace n k p p) =
      ((Finset.univ : Finset (MinCosetRep n k)).filter (fun w => (phiW w).card = p)).card := by
  classical
  let Wp := { w : MinCosetRep n k // (phiW w).card = p }
  let Φ : (Wp → ℂ) →ₗ[ℂ] homLSubspace n k p p :=
    { toFun := fun c =>
        ⟨∑ w : Wp, c w • orthProj (cyclicL w.1),
         Submodule.sum_mem _ fun w _ =>
           Submodule.smul_mem _ _ (orthProj_cyclicL_mem_homLSubspace w.1 w.2)⟩
      map_add' := fun c₁ c₂ => Subtype.ext (by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; rfl)
      map_smul' := fun a c => Subtype.ext (by
        simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum]; rfl) }
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · -- Injective: evaluate on `extBasisVec (phiW w.1)`!
      intro c₁ c₂ h
      have hval : (Φ c₁).1 = (Φ c₂).1 := congrArg Subtype.val h
      ext w
      have hw := congrFun (congrArg (fun f : Module.End ℂ (ExtSpace (PhiU n k)) =>
        f (extBasisVec (phiW w.1))) hval) (phiW w.1)
      have heval : ∀ c : Wp → ℂ,
          (∑ w' : Wp, c w' • orthProj (cyclicL w'.1)) (extBasisVec (phiW w.1)) (phiW w.1) = c w := by
        intro c
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single w]
        · rw [orthProj_eq_self_of_mem (cyclicL w.1) (extBasisVec_phiW_mem_cyclicL w.1)]
          simp [extBasisVec]
        · intro w' _ hne
          have hne1 : w.1 ≠ w'.1 := fun he => hne (Subtype.ext he.symm)
          have horth : extBasisVec (phiW w.1) ∈ extOrth (cyclicL w'.1) :=
            cyclicL_orth_of_ne hne1 (extBasisVec_phiW_mem_cyclicL w.1)
          rw [orthProj_eq_zero_of_mem_extOrth (cyclicL w'.1) horth]
          simp
        · intro h'; exact (h' (Finset.mem_univ w)).elim
      simpa only [Φ, LinearMap.coe_mk, AddHom.coe_mk, heval] using hw
    · -- Surjective: every `T ∈ homLSubspace n k p p` equals `∑ w : Wp, c_w • orthProj (cyclicL w)`!
      rintro ⟨T, hT⟩
      let c : Wp → ℂ := fun w => T (extBasisVec (phiW w.1)) (phiW w.1)
      refine ⟨c, Subtype.ext ?_⟩
      obtain ⟨hC, hO⟩ := homLSubspace_action hT
      have hker_eq : ∀ v ∈ LinearMap.ker (laplacianU n k), (Φ c).1 v = T v := by
        rw [ker_laplacianU_eq_iSup_cyclicL]
        let E : Submodule ℂ (ExtSpace (PhiU n k)) := LinearMap.ker ((Φ c).1 - T)
        suffices hle : (⨆ w : MinCosetRep n k, cyclicL w) ≤ E from
          fun v hv => sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hv))
        refine iSup_le fun w v hv => ?_
        change (Φ c).1 v - T v = 0
        rw [sub_eq_zero, hC w v hv]
        change (∑ w' : Wp, c w' • orthProj (cyclicL w'.1)) v = _
        simp only [LinearMap.sum_apply, LinearMap.smul_apply]
        by_cases hwp : (phiW w).card = p
        · rw [Finset.sum_eq_single (⟨w, hwp⟩ : Wp)]
          · rw [orthProj_eq_self_of_mem (cyclicL w) hv]
          · intro w' _ hne
            have hne1 : w ≠ w'.1 := fun he => hne (Subtype.ext he.symm)
            rw [orthProj_eq_zero_of_mem_extOrth (cyclicL w'.1) (cyclicL_orth_of_ne hne1 hv), smul_zero]
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        · have hc0 : T (extBasisVec (phiW w)) (phiW w) = 0 := by
            by_contra hne0
            exact hwp (hT.2.2.2.2.2 (phiW w) (phiW w) hne0).1
          rw [hc0, zero_smul]
          refine Finset.sum_eq_zero fun w' _ => ?_
          have hne1 : w ≠ w'.1 := fun he => hwp (he ▸ w'.2)
          rw [orthProj_eq_zero_of_mem_extOrth (cyclicL w'.1) (cyclicL_orth_of_ne hne1 hv), smul_zero]
      have horth_eq : ∀ v ∈ extOrth (LinearMap.ker (laplacianU n k)), (Φ c).1 v = T v := by
        intro v hv
        rw [hO v hv]
        exact (homLSubspace_action (Φ c).2).2 v hv
      refine LinearMap.ext fun v => ?_
      have hv_top : v ∈ LinearMap.ker (laplacianU n k) ⊔ extOrth (LinearMap.ker (laplacianU n k)) := by
        rw [extOrth_sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hv_top with ⟨a, ha, b, hb, rfl⟩
      rw [map_add, map_add, hker_eq a ha, horth_eq b hb]
  have hequiv : (Wp → ℂ) ≃ₗ[ℂ] homLSubspace n k p p := LinearEquiv.ofBijective Φ hΦ_bij
  rw [← hequiv.finrank_eq, Module.finrank_pi, Fintype.card_subtype]

end RepTheoryAndHarmonicMultiplicity

end FlagMajor
