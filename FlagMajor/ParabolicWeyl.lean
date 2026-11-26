/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Sort
public import FlagMajor.QBinomial
public import FlagMajor.Reductions
public import FlagMajor.SignedPerm
public import FlagMajor.SoLieAlgebra

/-!
# Parabolic Weyl cosets `W^J` in `B_n`, Kostant's Norm Lemma, and the Poincaré polynomial `abrPoly`

This file proves the two combinatorial/Weyl-group pillars connecting Kostant's cohomology theorem
to Adin–Brenti–Roichman's polynomial `abrPoly n k`:

1. **Kostant's Norm Lemma for `so(2n+1)`** (`kostant_norm_le`, `kostant_norm_eq_iff`,
   `kostant_norm_phiU_eq_iff`): via an elementary signed-tournament + Abel-summation argument,
   for every subset `S : Finset (PosRoot n)`,
   `‖ρ - ∑_{α ∈ S} α‖² ≤ ‖ρ‖²`,
   with equality if and only if `S = invRoots w` for a unique `w : SignedPerm n`.
   Restricting to `S ⊆ PhiU n k` selects precisely the minimal coset representatives
   `w : MinCosetRep n k` (`W^J`).
2. **Parabolic Poincaré polynomial identity** (`sum_minCoset_X_pow_eq_abrPoly`):
   `∑ w : MinCosetRep n k, X ^ (phiW w).card = abrPoly n k` for all `k ≤ n`,
   deduced from `W(B_n) = W^J × (S_{n-k} × W(B_k))` and polynomial cancellation in `ℤ[X]`.
-/

@[expose] public section

namespace FlagMajor

open scoped BigOperators
open _root_.Polynomial

section SignedPermAction

/-- Sign `±1` in `ℝ` corresponding to `isNeg : Bool`. -/
def sgnR (b : Bool) : ℝ := if b then -1 else 1

@[simp] lemma sgnR_false : sgnR false = 1 := rfl
@[simp] lemma sgnR_true : sgnR true = -1 := rfl

lemma sgnR_mul_self (b : Bool) : sgnR b * sgnR b = 1 := by
  cases b <;> norm_num [sgnR]

lemma sgnR_xor (a b : Bool) : sgnR (xor a b) = sgnR a * sgnR b := by
  cases a <;> cases b <;> norm_num [sgnR]

lemma abs_sgnR (b : Bool) : |sgnR b| = 1 := by
  cases b <;> norm_num [sgnR]

lemma rhoVec_pos {n : ℕ} (i : Fin n) : 0 < rhoVec n i := by
  unfold rhoVec
  have hi : (i.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.2
  linarith

lemma rhoVec_strictAnti {n : ℕ} {i j : Fin n} (hij : i < j) :
    rhoVec n j < rhoVec n i := by
  unfold rhoVec
  have h : (i.1 : ℝ) < (j.1 : ℝ) := by exact_mod_cast hij
  linarith

lemma rhoVec_injective {n : ℕ} : Function.Injective (rhoVec n) := by
  intro i j h
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd h (ne_of_gt (rhoVec_strictAnti hij))
  · rfl
  · exact absurd h (ne_of_lt (rhoVec_strictAnti hji))

/-- The Weyl-orbit vector `w(ρ) ∈ ℝ^n` for `w : SignedPerm n`. -/
noncomputable def signedPermRho {n : ℕ} (w : SignedPerm n) (i : Fin n) : ℝ :=
  sgnR (w.isNeg i) * rhoVec n (w.absPerm i)

lemma abs_signedPermRho {n : ℕ} (w : SignedPerm n) (i : Fin n) :
    |signedPermRho w i| = rhoVec n (w.absPerm i) := by
  rw [signedPermRho, abs_mul, abs_sgnR, one_mul, abs_of_pos (rhoVec_pos _)]

lemma signedPermRho_ne_zero {n : ℕ} (w : SignedPerm n) (i : Fin n) :
    signedPermRho w i ≠ 0 := by
  intro h
  have ha := abs_signedPermRho w i
  rw [h, abs_zero] at ha
  linarith [rhoVec_pos (w.absPerm i)]

lemma signedPermRho_lt_zero_iff {n : ℕ} (w : SignedPerm n) (i : Fin n) :
    signedPermRho w i < 0 ↔ w.isNeg i = true := by
  unfold signedPermRho
  cases hb : w.isNeg i
  · simp only [sgnR_false, one_mul, Bool.false_eq_true, iff_false, not_lt]
    exact le_of_lt (rhoVec_pos _)
  · simp only [sgnR_true, neg_one_mul, iff_true, Left.neg_neg_iff]
    exact rhoVec_pos _

lemma signedPermRho_pos_iff {n : ℕ} (w : SignedPerm n) (i : Fin n) :
    0 < signedPermRho w i ↔ w.isNeg i = false := by
  unfold signedPermRho
  cases hb : w.isNeg i
  · simp only [sgnR_false, one_mul, iff_true]
    exact rhoVec_pos _
  · simp only [sgnR_true, neg_one_mul, Bool.true_eq_false, iff_false, not_lt]
    linarith [rhoVec_pos (w.absPerm i)]

lemma signedPermRho_injective {n : ℕ} : Function.Injective (signedPermRho (n := n)) := by
  intro w₁ w₂ h
  have habs : w₁.absPerm = w₂.absPerm := by
    ext i
    have hi : |signedPermRho w₁ i| = |signedPermRho w₂ i| := congrArg (fun f => |f i|) h
    rw [abs_signedPermRho, abs_signedPermRho] at hi
    exact congrArg Fin.val (rhoVec_injective hi)
  have hneg : w₁.isNeg = w₂.isNeg := by
    ext i
    have hi := congrFun h i
    simp only [signedPermRho, habs] at hi
    have hpos : rhoVec n (w₂.absPerm i) ≠ 0 := ne_of_gt (rhoVec_pos _)
    have hs : sgnR (w₁.isNeg i) = sgnR (w₂.isNeg i) := mul_right_cancel₀ hpos hi
    cases h1 : w₁.isNeg i <;> cases h2 : w₂.isNeg i <;> simp [h1, h2, sgnR] at hs ⊢ <;> norm_num at hs
  exact SignedPerm.ext habs hneg

lemma signedPermRho_mul {n : ℕ} (w u : SignedPerm n) (i : Fin n) :
    signedPermRho (w * u) i = sgnR (u.isNeg i) * signedPermRho w (u.absPerm i) := by
  change sgnR (xor (w.isNeg (u.absPerm i)) (u.isNeg i)) *
      rhoVec n (w.absPerm (u.absPerm i)) =
    sgnR (u.isNeg i) * (sgnR (w.isNeg (u.absPerm i)) * rhoVec n (w.absPerm (u.absPerm i)))
  rw [sgnR_xor]; ring

lemma vecDot_signedPermRho_self {n : ℕ} (w : SignedPerm n) :
    vecDot (signedPermRho w) (signedPermRho w) = vecDot (rhoVec n) (rhoVec n) := by
  unfold vecDot
  have hterm : ∀ i : Fin n, signedPermRho w i * signedPermRho w i =
      rhoVec n (w.absPerm i) * rhoVec n (w.absPerm i) := by
    intro i
    simp only [signedPermRho]
    have hs := sgnR_mul_self (w.isNeg i)
    calc (sgnR (w.isNeg i) * rhoVec n (w.absPerm i)) *
            (sgnR (w.isNeg i) * rhoVec n (w.absPerm i))
        = (sgnR (w.isNeg i) * sgnR (w.isNeg i)) *
            (rhoVec n (w.absPerm i) * rhoVec n (w.absPerm i)) := by ring
      _ = rhoVec n (w.absPerm i) * rhoVec n (w.absPerm i) := by rw [hs, one_mul]
  simp_rw [hterm]
  exact Equiv.sum_comp w.absPerm (fun j => rhoVec n j * rhoVec n j)

@[simp] lemma vecDot_rootVec_diff {n : ℕ} (i j : Fin n) (hij : i < j) (v : Fin n → ℝ) :
    vecDot (rootVec (PosRoot.diff i j hij)) v = v i - v j := by
  simp [vecDot, rootVec, sub_mul, Finset.sum_sub_distrib]

@[simp] lemma vecDot_rootVec_sum {n : ℕ} (i j : Fin n) (hij : i < j) (v : Fin n → ℝ) :
    vecDot (rootVec (PosRoot.sum i j hij)) v = v i + v j := by
  simp [vecDot, rootVec, add_mul, Finset.sum_add_distrib]

@[simp] lemma vecDot_rootVec_short {n : ℕ} (i : Fin n) (v : Fin n → ℝ) :
    vecDot (rootVec (PosRoot.short i)) v = v i := by
  simp [vecDot, rootVec]

lemma vecDot_rootVec_rhoVec_pos {n : ℕ} (α : PosRoot n) :
    0 < vecDot (rootVec α) (rhoVec n) := by
  cases α with
  | diff i j hij => rw [vecDot_rootVec_diff]; linarith [rhoVec_strictAnti hij]
  | sum i j hij => rw [vecDot_rootVec_sum]; linarith [rhoVec_pos i, rhoVec_pos j]
  | short i => rw [vecDot_rootVec_short]; exact rhoVec_pos i

lemma vecDot_rootVec_signedPermRho_ne_zero {n : ℕ} (α : PosRoot n) (w : SignedPerm n) :
    vecDot (rootVec α) (signedPermRho w) ≠ 0 := by
  cases α with
  | diff i j hij =>
    rw [vecDot_rootVec_diff]
    intro h
    have heq : signedPermRho w i = signedPermRho w j := sub_eq_zero.mp h
    have habs : |signedPermRho w i| = |signedPermRho w j| := congrArg abs heq
    rw [abs_signedPermRho, abs_signedPermRho] at habs
    have := w.absPerm.injective (rhoVec_injective habs)
    exact ne_of_lt hij this
  | sum i j hij =>
    rw [vecDot_rootVec_sum]
    intro h
    have heq : signedPermRho w i = -signedPermRho w j := eq_neg_of_add_eq_zero_left h
    have habs : |signedPermRho w i| = |signedPermRho w j| := by
      rw [heq, abs_neg]
    rw [abs_signedPermRho, abs_signedPermRho] at habs
    have := w.absPerm.injective (rhoVec_injective habs)
    exact ne_of_lt hij this
  | short i =>
    rw [vecDot_rootVec_short]
    exact signedPermRho_ne_zero w i

/-- Inversion root set `Φ_w = {α ∈ PosRoot n | ⟨α, w(ρ)⟩ < 0}`. -/
noncomputable def invRoots {n : ℕ} (w : SignedPerm n) : Finset (PosRoot n) := by
  classical
  exact Finset.univ.filter fun α => vecDot (rootVec α) (signedPermRho w) < 0

lemma mem_invRoots_iff {n : ℕ} {w : SignedPerm n} {α : PosRoot n} :
    α ∈ invRoots w ↔ vecDot (rootVec α) (signedPermRho w) < 0 := by
  classical
  simp [invRoots]

/-- Sum of root vectors in `S : Finset (PosRoot n)`. -/
def rootSum {n : ℕ} (S : Finset (PosRoot n)) : Fin n → ℝ :=
  fun i => ∑ α ∈ S, rootVec α i

/-- Sum of root vectors in `S : Finset (PhiU n k)`. -/
def rootSumU {n k : ℕ} (S : Finset (PhiU n k)) : Fin n → ℝ :=
  fun i => ∑ a ∈ S, rootVec a.1 i

/-- Lift `S : Finset (PhiU n k)` to `Finset (PosRoot n)`. -/
def liftPhiU {n k : ℕ} (S : Finset (PhiU n k)) : Finset (PosRoot n) :=
  S.map ⟨Subtype.val, Subtype.val_injective⟩

lemma rootSum_liftPhiU {n k : ℕ} (S : Finset (PhiU n k)) :
    rootSum (liftPhiU S) = rootSumU S := by
  ext i
  simp [rootSum, rootSumU, liftPhiU]

lemma liftPhiU_injective {n k : ℕ} : Function.Injective (liftPhiU (n := n) (k := k)) := by
  intro S₁ S₂ h
  ext a
  have ha : a.1 ∈ liftPhiU S₁ ↔ a.1 ∈ liftPhiU S₂ := by rw [h]
  simpa [liftPhiU] using ha

end SignedPermAction

section KostantNormLemma

/-! ### Signed-tournament proof of Kostant's Norm Lemma for `B_n` -/

/-- Tournament edge orientation extracted from a root subset `S : Finset (PosRoot n)`:
for `i < j`, `i` beats `j` iff `(diff i j ∈ S) ↔ (sum i j ∈ S)`. -/
def tWins {n : ℕ} (S : Finset (PosRoot n)) (i j : Fin n) : Prop :=
  if h : i < j then (PosRoot.diff i j h ∈ S ↔ PosRoot.sum i j h ∈ S)
  else if h' : j < i then ¬(PosRoot.diff j i h' ∈ S ↔ PosRoot.sum j i h' ∈ S)
  else False

/-- Out-degree of vertex `i` in the tournament `tWins S`. -/
noncomputable def tDeg {n : ℕ} (S : Finset (PosRoot n)) (i : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => tWins S i j).card

/-- Signed edge contribution `±1` of an out-edge `i → j` in `tWins S` (0 if `¬ tWins S i j`). -/
noncomputable def tEdgeSign {n : ℕ} (S : Finset (PosRoot n)) (i j : Fin n) : ℤ := by
  classical
  exact
    if h : i < j then
      if PosRoot.diff i j h ∈ S then (if PosRoot.sum i j h ∈ S then -1 else 0)
      else (if PosRoot.sum i j h ∈ S then 0 else 1)
    else if h' : j < i then
      if PosRoot.diff j i h' ∈ S then (if PosRoot.sum j i h' ∈ S then 0 else 1)
      else (if PosRoot.sum j i h' ∈ S then -1 else 0)
    else 0

/-- Signed short-root contribution `s_short(i) ∈ {±1}`. -/
noncomputable def tShortSign {n : ℕ} (S : Finset (PosRoot n)) (i : Fin n) : ℤ := by
  classical
  exact if PosRoot.short i ∈ S then -1 else 1

/-- Integer value `2 * (ρ - ⟨S⟩)_i`. -/
noncomputable def tVal {n : ℕ} (S : Finset (PosRoot n)) (i : Fin n) : ℤ :=
  tShortSign S i + 2 * ∑ j : Fin n, tEdgeSign S i j

lemma tWins_irrefl {n : ℕ} (S : Finset (PosRoot n)) (i : Fin n) : ¬tWins S i i := by
  simp [tWins]

lemma tWins_asymm {n : ℕ} (S : Finset (PosRoot n)) {i j : Fin n} (hij : tWins S i j) :
    ¬tWins S j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · have hnot : ¬(j < i) := not_lt.mpr (le_of_lt h)
    simp only [tWins, h, hnot, ↓reduceDIte] at hij ⊢
    exact not_not.mpr hij
  · exact tWins_irrefl S i
  · have hnot : ¬(i < j) := not_lt.mpr (le_of_lt h)
    simp only [tWins, h, hnot, ↓reduceDIte] at hij ⊢
    exact hij

lemma tWins_total {n : ℕ} (S : Finset (PosRoot n)) {i j : Fin n} (hne : i ≠ j) :
    tWins S i j ∨ tWins S j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · have hnot : ¬(j < i) := not_lt.mpr (le_of_lt h)
    simp only [tWins, h, hnot, ↓reduceDIte]
    exact em _
  · exact (hne rfl).elim
  · have hnot : ¬(i < j) := not_lt.mpr (le_of_lt h)
    simp only [tWins, h, hnot, ↓reduceDIte]
    exact (em _).symm

open Classical in
lemma tEdgeSign_abs_eq {n : ℕ} (S : Finset (PosRoot n)) (i j : Fin n) :
    |tEdgeSign S i j| = if tWins S i j then 1 else 0 := by
  classical
  unfold tEdgeSign tWins
  by_cases h : i < j
  · simp only [h, ↓reduceDIte]
    by_cases hd : PosRoot.diff i j h ∈ S <;> by_cases hs : PosRoot.sum i j h ∈ S <;>
      simp [hd, hs]
  · by_cases h' : j < i
    · simp only [h, h', ↓reduceDIte]
      by_cases hd : PosRoot.diff j i h' ∈ S <;> by_cases hs : PosRoot.sum j i h' ∈ S <;>
        simp [hd, hs]
    · simp [h, h']

/-- Key coordinate identity: `2 * (ρ_i - (rootSum S)_i) = tVal S i`. -/
lemma two_mul_rho_sub_rootSum_eq_tVal {n : ℕ} (S : Finset (PosRoot n)) (i : Fin n) :
    2 * (rhoVec n i - rootSum S i) = (tVal S i : ℝ) := by
  classical
  have h1 : 2 * (rhoVec n i - rootSum S i) =
      ∑ α : PosRoot n, (if α ∈ S then (-1 : ℝ) else 1) * rootVec α i := by
    rw [rhoVec_eq_half_sum, rootSum]
    have hsplit : ∑ α : PosRoot n, (if α ∈ S then (-1 : ℝ) else 1) * rootVec α i =
        (∑ α : PosRoot n, rootVec α i) - 2 * (∑ α ∈ S, rootVec α i) := by
      have hterm : ∀ α : PosRoot n, (if α ∈ S then (-1 : ℝ) else 1) * rootVec α i =
          rootVec α i - (if α ∈ S then 2 * rootVec α i else 0) := fun α => by
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.mul_sum]
    rw [hsplit]; ring
  rw [h1]
  -- Decompose `∑ α : PosRoot n` into `diff`, `sum`, `short`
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
  have hs3 : ∑ α ∈ s3, (if α ∈ S then (-1 : ℝ) else 1) * rootVec α i = (tShortSign S i : ℝ) := by
    rw [Finset.sum_image (fun a _ b _ h => by injection h)]
    simp only [rootVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      tShortSign]
    split_ifs <;> norm_num
  have hs1 : ∑ α ∈ s1, (if α ∈ S then (-1 : ℝ) else 1) * rootVec α i =
      ∑ p ∈ pairs.attach, (if PosRoot.diff p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2 ∈ S then (-1 : ℝ) else 1) *
        ((if i = p.1.1 then 1 else 0) - (if i = p.1.2 then 1 else 0)) := by
    rw [Finset.sum_image (by rintro ⟨⟨a₁, b₁⟩, _⟩ _ ⟨⟨a₂, b₂⟩, _⟩ _ h; injection h with h1 h2; subst h1; subst h2; rfl)]
    rfl
  have hs2 : ∑ α ∈ s2, (if α ∈ S then (-1 : ℝ) else 1) * rootVec α i =
      ∑ p ∈ pairs.attach, (if PosRoot.sum p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2 ∈ S then (-1 : ℝ) else 1) *
        ((if i = p.1.1 then 1 else 0) + (if i = p.1.2 then 1 else 0)) := by
    rw [Finset.sum_image (by rintro ⟨⟨a₁, b₁⟩, _⟩ _ ⟨⟨a₂, b₂⟩, _⟩ _ h; injection h with h1 h2; subst h1; subst h2; rfl)]
    rfl
  rw [hs1, hs2, hs3, ← add_assoc, ← Finset.sum_add_distrib]
  -- Match the sum over `pairs.attach` with `2 * ∑ j, (tEdgeSign S i j : ℝ)`
  have hpairs :
      ∑ p ∈ pairs.attach,
        ((if PosRoot.diff p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2 ∈ S then (-1 : ℝ) else 1) *
          ((if i = p.1.1 then 1 else 0) - (if i = p.1.2 then 1 else 0)) +
         (if PosRoot.sum p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2 ∈ S then (-1 : ℝ) else 1) *
          ((if i = p.1.1 then 1 else 0) + (if i = p.1.2 then 1 else 0))) =
      2 * ∑ j : Fin n, (tEdgeSign S i j : ℝ) := by
    -- Split `pairs` into `{p | p.1 = i}`, `{p | p.2 = i}`, and the rest (0)
    let pL := pairs.filter (fun p => p.1 = i)
    let pR := pairs.filter (fun p => p.2 = i)
    have hdisj : Disjoint pL pR := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [pL, pR, pairs, Finset.mem_filter] at h1 h2
      have hlt : p.1 < p.2 := h1.1.2
      rw [h1.2, h2.2] at hlt
      exact lt_irrefl _ hlt
    let F : Fin n × Fin n → ℝ := fun p =>
      if h : p.1 < p.2 then
        (if PosRoot.diff p.1 p.2 h ∈ S then (-1 : ℝ) else 1) *
          ((if i = p.1 then 1 else 0) - (if i = p.2 then 1 else 0)) +
        (if PosRoot.sum p.1 p.2 h ∈ S then (-1 : ℝ) else 1) *
          ((if i = p.1 then 1 else 0) + (if i = p.2 then 1 else 0))
      else 0
    have hattach : (∑ p ∈ pairs.attach,
        ((if PosRoot.diff p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2 ∈ S then (-1 : ℝ) else 1) *
          ((if i = p.1.1 then 1 else 0) - (if i = p.1.2 then 1 else 0)) +
         (if PosRoot.sum p.1.1 p.1.2 (Finset.mem_filter.mp p.2).2 ∈ S then (-1 : ℝ) else 1) *
          ((if i = p.1.1 then 1 else 0) + (if i = p.1.2 then 1 else 0)))) =
        ∑ p ∈ pairs, F p := by
      rw [← Finset.sum_attach pairs F]
      refine Finset.sum_congr rfl fun ⟨p, hp⟩ _ => ?_
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      simp [F, hlt]
    rw [hattach]
    have hsub : ∑ p ∈ pairs, F p = ∑ p ∈ pL ∪ pR, F p := by
      refine (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_).symm
      intro p hp hnot
      simp only [Finset.mem_union, Finset.mem_filter, not_or] at hnot
      have h1 : i ≠ p.1 := fun h => hnot.1 ⟨hp, h.symm⟩
      have h2 : i ≠ p.2 := fun h => hnot.2 ⟨hp, h.symm⟩
      simp [F, h1, h2]
    rw [hsub, Finset.sum_union hdisj]
    -- Split `Finset.univ : Finset (Fin n)` into `{j | i < j}`, `{j | j < i}`, `{i}`
    let jGt := (Finset.univ : Finset (Fin n)).filter (fun j => i < j)
    let jLt := (Finset.univ : Finset (Fin n)).filter (fun j => j < i)
    have hL : ∑ p ∈ pL, F p = 2 * ∑ j ∈ jGt, (tEdgeSign S i j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
      · intro p hp; simp only [pL, pairs, jGt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hp.2]; exact hp.1
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [pL, Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
      · intro j hj; simp only [jGt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨(i, j), by simp [pL, pairs, hj], rfl⟩
      · intro p hp
        simp only [pL, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases p with ⟨a, b⟩; dsimp only at hp ⊢; rcases hp with ⟨hab, rfl⟩
        have hne : a ≠ b := ne_of_lt hab
        simp only [F, hab, ↓reduceDIte, ↓reduceIte, hne, sub_zero, add_zero, mul_one, tEdgeSign]
        by_cases hd : PosRoot.diff a b hab ∈ S <;> by_cases hs : PosRoot.sum a b hab ∈ S <;>
          simp [hd, hs] <;> norm_num
    have hR : ∑ p ∈ pR, F p = 2 * ∑ j ∈ jLt, (tEdgeSign S i j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp; simp only [pR, pairs, jLt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hp.2]; exact hp.1
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [pR, Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
      · intro j hj; simp only [jLt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨(j, i), by simp [pR, pairs, hj], rfl⟩
      · intro p hp
        simp only [pR, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases p with ⟨a, b⟩; dsimp only at hp ⊢; rcases hp with ⟨hab, rfl⟩
        have hne : b ≠ a := ne_of_gt hab
        have hnot : ¬(b < a) := not_lt.mpr (le_of_lt hab)
        simp only [F, hab, hnot, ↓reduceDIte, ↓reduceIte, hne, zero_sub, zero_add, tEdgeSign]
        by_cases hd : PosRoot.diff a b hab ∈ S <;> by_cases hs : PosRoot.sum a b hab ∈ S <;>
          simp [hd, hs] <;> norm_num
    have hj_split : ∑ j : Fin n, (tEdgeSign S i j : ℝ) =
        (∑ j ∈ jGt, (tEdgeSign S i j : ℝ)) + (∑ j ∈ jLt, (tEdgeSign S i j : ℝ)) := by
      have hdj : Disjoint jGt jLt := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [jGt, jLt, Finset.mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2
      rw [← Finset.sum_union hdj]
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro j _ hnot
      simp only [jGt, jLt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or] at hnot
      have hjeq : j = i := le_antisymm (not_lt.mp hnot.1) (not_lt.mp hnot.2)
      subst hjeq; simp [tEdgeSign]
    rw [hL, hR, hj_split]; ring
  rw [hpairs, tVal]
  push_cast
  ring

lemma abs_tVal_le {n : ℕ} (S : Finset (PosRoot n)) (i : Fin n) :
    |tVal S i| ≤ 2 * (tDeg S i : ℤ) + 1 := by
  classical
  have h1 : |tShortSign S i| = 1 := by
    unfold tShortSign; split_ifs <;> norm_num
  have h2 : |∑ j : Fin n, tEdgeSign S i j| ≤ (tDeg S i : ℤ) := by
    calc |∑ j : Fin n, tEdgeSign S i j|
        ≤ ∑ j : Fin n, |tEdgeSign S i j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, (if tWins S i j then (1 : ℤ) else 0) :=
            Finset.sum_congr rfl fun j _ => tEdgeSign_abs_eq S i j
      _ = (tDeg S i : ℤ) := by simp [tDeg]
  calc |tVal S i| = |tShortSign S i + 2 * ∑ j : Fin n, tEdgeSign S i j| := rfl
    _ ≤ |tShortSign S i| + |2 * ∑ j : Fin n, tEdgeSign S i j| := abs_add_le _ _
    _ = 1 + 2 * |∑ j : Fin n, tEdgeSign S i j| := by rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
    _ ≤ 2 * (tDeg S i : ℤ) + 1 := by linarith

/-- Equality `|tVal S i| = 2 * tDeg S i + 1` forces every out-edge from `i` to share the sign
`tShortSign S i`. -/
lemma tEdgeSign_eq_of_abs_tVal_eq {n : ℕ} (S : Finset (PosRoot n)) (i : Fin n)
    (heq : |tVal S i| = 2 * (tDeg S i : ℤ) + 1) :
    ∀ j : Fin n, tWins S i j → tEdgeSign S i j = tShortSign S i := by
  classical
  have h1 : |tShortSign S i| = 1 := by unfold tShortSign; split_ifs <;> norm_num
  have hsum_eq : tShortSign S i * (∑ j : Fin n, tEdgeSign S i j) = (tDeg S i : ℤ) := by
    have hsq : tShortSign S i * tShortSign S i = 1 := by unfold tShortSign; split_ifs <;> norm_num
    have hle : |∑ j : Fin n, tEdgeSign S i j| ≤ (tDeg S i : ℤ) := by
      calc |∑ j : Fin n, tEdgeSign S i j|
          ≤ ∑ j : Fin n, |tEdgeSign S i j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, (if tWins S i j then (1 : ℤ) else 0) :=
              Finset.sum_congr rfl fun j _ => tEdgeSign_abs_eq S i j
        _ = (tDeg S i : ℤ) := by simp [tDeg]
    set s := ∑ j : Fin n, tEdgeSign S i j
    unfold tVal at heq
    unfold tShortSign at hsq heq ⊢
    split_ifs at hsq heq ⊢
    · -- tShortSign = -1
      have hcases := eq_or_eq_neg_of_abs_eq heq
      rcases hcases with h | h
      · linarith [(abs_le.mp hle).2]
      · linarith
    · -- tShortSign = 1
      have hcases := eq_or_eq_neg_of_abs_eq heq
      rcases hcases with h | h
      · linarith
      · linarith [(abs_le.mp hle).1]
  have hbound : ∀ j : Fin n, tShortSign S i * tEdgeSign S i j ≤ if tWins S i j then 1 else 0 := by
    intro j
    have ha := tEdgeSign_abs_eq S i j
    have hle1 : tShortSign S i * tEdgeSign S i j ≤ |tShortSign S i * tEdgeSign S i j| := le_abs_self _
    rw [abs_mul, h1, one_mul, ha] at hle1
    exact hle1
  have htot : ∑ j : Fin n, ((if tWins S i j then (1 : ℤ) else 0) - tShortSign S i * tEdgeSign S i j) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_eq]
    have hd : ∑ j : Fin n, (if tWins S i j then (1 : ℤ) else 0) = (tDeg S i : ℤ) := by simp [tDeg]
    rw [hd, sub_self]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hbound j))).mp htot
  intro j hw
  have hj := sub_eq_zero.mp (hzero j (Finset.mem_univ j))
  simp only [hw, ↓reduceIte] at hj
  have hsq : tShortSign S i * tShortSign S i = 1 := by unfold tShortSign; split_ifs <;> norm_num
  calc tEdgeSign S i j = (tShortSign S i * tShortSign S i) * tEdgeSign S i j := by rw [hsq, one_mul]
    _ = tShortSign S i * (tShortSign S i * tEdgeSign S i j) := by ring
    _ = tShortSign S i := by rw [← hj, mul_one]

/-- Tournament score lower bound: on any subset `A : Finset (Fin n)`, the sum of out-degrees
is at least `A.card * (A.card - 1) / 2` (equivalently `2 * ∑_{a ∈ A} tDeg S a ≥ A.card * (A.card - 1)`),
and equals the lower bound on all of `Finset.univ`. -/
lemma tournament_sum_deg_ge {n : ℕ} (S : Finset (PosRoot n)) (A : Finset (Fin n)) :
    A.card * (A.card - 1) ≤ 2 * ∑ a ∈ A, tDeg S a := by
  classical
  have hinternal :
      ∑ a ∈ A, (A.filter (fun b => tWins S a b)).card ≤ ∑ a ∈ A, tDeg S a := by
    refine Finset.sum_le_sum fun a _ => Finset.card_le_card ?_
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact hb.2
  have h2 : 2 * ∑ a ∈ A, (A.filter (fun b => tWins S a b)).card = A.card * (A.card - 1) := by
    have hsum1 : ∑ a ∈ A, (A.filter (fun b => tWins S a b)).card =
        ∑ a ∈ A, ∑ b ∈ A, if tWins S a b then 1 else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Finset.sum_boole]
    rw [hsum1, two_mul]
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    have hpair : ∑ a ∈ A, ((∑ b ∈ A, if tWins S a b then 1 else 0) +
        (∑ b ∈ A, if tWins S b a then 1 else 0)) =
        ∑ a ∈ A, ∑ b ∈ A, if a ≠ b then 1 else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a = b
      · subst hab; simp [tWins_irrefl]
      · rcases tWins_total S hab with h | h
        · simp [hab, h, tWins_asymm S h]
        · simp [hab, h, tWins_asymm S h]
    rw [hpair]
    have hinner : ∀ a ∈ A, ∑ b ∈ A, (if a ≠ b then 1 else 0) = A.card - 1 := by
      intro a ha
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : A.filter (fun b => a ≠ b) = A.erase a := by
        ext b; simp [Finset.mem_erase, ne_comm, and_comm]
      rw [hfilt, Finset.card_erase_of_mem ha]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  omega

lemma tournament_sum_deg_univ {n : ℕ} (S : Finset (PosRoot n)) :
    2 * ∑ a : Fin n, tDeg S a = n * (n - 1) := by
  classical
  have hsum1 : ∑ a : Fin n, tDeg S a =
      ∑ a : Fin n, ∑ b : Fin n, if tWins S a b then 1 else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [tDeg, Finset.sum_boole]
  rw [hsum1, two_mul]
  conv_lhs =>
    arg 2
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  have hpair : ∑ a : Fin n, ((∑ b : Fin n, if tWins S a b then 1 else 0) +
      (∑ b : Fin n, if tWins S b a then 1 else 0)) =
      ∑ a : Fin n, ∑ b : Fin n, if a ≠ b then 1 else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · subst hab; simp [tWins_irrefl]
    · rcases tWins_total S hab with h | h
      · simp [hab, h, tWins_asymm S h]
      · simp [hab, h, tWins_asymm S h]
  rw [hpair]
  have hinner : ∀ a : Fin n, ∑ b : Fin n, (if a ≠ b then 1 else 0) = n - 1 := by
    intro a
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : (Finset.univ : Finset (Fin n)).filter (fun b => a ≠ b) = Finset.univ.erase a := by
      ext b; simp [Finset.mem_erase, ne_comm]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun a _ => hinner a), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Abel summation majorization lemma for sorted tournament degrees:
if `x : Fin n → ℕ` is monotone, `∑_{t < r} t ≤ ∑_{t < r} x t` for all `r ≤ n`,
and `∑ t = ∑ x t`, then `∑ (x t)^2 ≤ ∑ t^2`, with equality iff `∀ t, x t = t`. -/
lemma sum_sq_le_of_majorized {n : ℕ} (x : Fin n → ℕ) (hmono : Monotone x)
    (hpref : ∀ r ≤ n, ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < r), t.1 ≤
      ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < r), x t)
    (htot : ∑ t : Fin n, t.1 = ∑ t : Fin n, x t) :
    (∑ t : Fin n, (x t : ℤ) ^ 2 ≤ ∑ t : Fin n, (t.1 : ℤ) ^ 2) ∧
    (∑ t : Fin n, (x t : ℤ) ^ 2 = ∑ t : Fin n, (t.1 : ℤ) ^ 2 → ∀ t : Fin n, x t = t.1) := by
  let P : ℕ → ℤ := fun r =>
    ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < r), ((x t : ℤ) - (t.1 : ℤ))
  have hP_nonneg : ∀ r ≤ n, 0 ≤ P r := by
    intro r hr
    dsimp only [P]
    rw [Finset.sum_sub_distrib]
    have := hpref r hr
    have hZ : (∑ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < r), (t.1 : ℤ)) ≤
        (∑ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < r), (x t : ℤ)) := by
      exact_mod_cast this
    linarith
  have hP0 : P 0 = 0 := by simp [P]
  have hPn : P n = 0 := by
    dsimp only [P]
    have hfilt : (Finset.univ : Finset (Fin n)).filter (fun t => t.1 < n) = Finset.univ := by
      ext t; simp
    rw [hfilt, Finset.sum_sub_distrib]
    have hZ : (∑ t : Fin n, (t.1 : ℤ)) = (∑ t : Fin n, (x t : ℤ)) := by exact_mod_cast htot
    linarith
  have hP_step : ∀ (t : Fin n), P (t.1 + 1) - P t.1 = (x t : ℤ) - (t.1 : ℤ) := by
    intro t
    dsimp only [P]
    have hfilt : (Finset.univ : Finset (Fin n)).filter (fun s => s.1 < t.1 + 1) =
        insert t ((Finset.univ : Finset (Fin n)).filter (fun s => s.1 < t.1)) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hs
        by_cases h : s.1 = t.1
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (by omega)
      · rintro (rfl | hs) <;> omega
    have hnot : t ∉ (Finset.univ : Finset (Fin n)).filter (fun s => s.1 < t.1) := by simp
    rw [hfilt, Finset.sum_insert hnot]
    ring
  -- Extend `w r := r + x r` to `ℕ` for clean summation by parts
  let w : ℕ → ℤ := fun r => if h : r < n then (r : ℤ) + (x ⟨r, h⟩ : ℤ) else 0
  have habel : ∀ m ≤ n,
      (∑ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < m), ((t.1 : ℤ) ^ 2 - (x t : ℤ) ^ 2)) =
      (∑ r ∈ Finset.Ico 1 m, P r * (w r - w (r - 1))) - P m * w (m - 1) := by
    intro m hm
    induction m with
    | zero => simp [hP0]
    | succ m ih =>
      have hm_lt : m < n := by omega
      have hfilt : (Finset.univ : Finset (Fin n)).filter (fun t => t.1 < m + 1) =
          insert ⟨m, hm_lt⟩ ((Finset.univ : Finset (Fin n)).filter (fun t => t.1 < m)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hs
          by_cases h : s.1 = m
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (by omega)
        · rintro (rfl | hs)
          · dsimp only; omega
          · omega
      have hnot : (⟨m, hm_lt⟩ : Fin n) ∉ (Finset.univ : Finset (Fin n)).filter (fun t => t.1 < m) := by simp
      rw [hfilt, Finset.sum_insert hnot, ih (by omega)]
      have hstep := hP_step ⟨m, hm_lt⟩
      have hwm : w m = (m : ℤ) + (x ⟨m, hm_lt⟩ : ℤ) := by simp [w, hm_lt]
      have hdiff : ((m : ℤ) ^ 2 - (x ⟨m, hm_lt⟩ : ℤ) ^ 2) = (P m - P (m + 1)) * w m := by
        rw [hwm]
        have : P m - P (m + 1) = (m : ℤ) - (x ⟨m, hm_lt⟩ : ℤ) := by linarith
        rw [this]; ring
      cases m with
      | zero =>
        simp only [Nat.reduceAdd, Finset.Ico_self, Finset.sum_empty, Nat.sub_self, hP0, zero_mul,
          sub_zero] at hdiff ⊢
        simpa [hP0] using hdiff
      | succ m' =>
        have hIco : Finset.Ico 1 (m' + 2) = insert (m' + 1) (Finset.Ico 1 (m' + 1)) := by
          ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnotIco : m' + 1 ∉ Finset.Ico 1 (m' + 1) := by simp
        rw [hIco, Finset.sum_insert hnotIco]
        simp only [Nat.add_sub_cancel]
        linarith
  have hfull := habel n le_rfl
  have hfilt_n : (Finset.univ : Finset (Fin n)).filter (fun t => t.1 < n) = Finset.univ := by
    ext t; simp
  rw [hfilt_n, hPn, zero_mul, sub_zero, Finset.sum_sub_distrib] at hfull
  have hterm_nonneg : ∀ r ∈ Finset.Ico 1 n, 0 ≤ P r * (w r - w (r - 1)) := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hr1 : r < n := hr.2
    have hr0 : r - 1 < n := by omega
    have hwr : w r - w (r - 1) ≥ 1 := by
      simp only [w, hr1, hr0, ↓reduceDIte]
      have hle : x ⟨r - 1, hr0⟩ ≤ x ⟨r, hr1⟩ := hmono (by show r - 1 ≤ r; omega)
      have hleZ : (x ⟨r - 1, hr0⟩ : ℤ) ≤ (x ⟨r, hr1⟩ : ℤ) := by exact_mod_cast hle
      have hrZ : ((r - 1 : ℕ) : ℤ) + 1 = (r : ℤ) := by omega
      linarith
    exact mul_nonneg (hP_nonneg r (by omega)) (by linarith)
  constructor
  · have hsum_nn : 0 ≤ ∑ r ∈ Finset.Ico 1 n, P r * (w r - w (r - 1)) :=
      Finset.sum_nonneg hterm_nonneg
    linarith
  · intro heq
    have hsum0 : ∑ r ∈ Finset.Ico 1 n, P r * (w r - w (r - 1)) = 0 := by linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum0
    have hP_all : ∀ r ≤ n, P r = 0 := by
      intro r hr
      by_cases h0 : r = 0
      · rw [h0, hP0]
      · by_cases hn : r = n
        · rw [hn, hPn]
        · have hmem : r ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hz := hzero r hmem
          have hr1 : r < n := by omega
          have hr0 : r - 1 < n := by omega
          have hwr : 0 < w r - w (r - 1) := by
            simp only [w, hr1, hr0, ↓reduceDIte]
            have hle : x ⟨r - 1, hr0⟩ ≤ x ⟨r, hr1⟩ := hmono (by show r - 1 ≤ r; omega)
            have hleZ : (x ⟨r - 1, hr0⟩ : ℤ) ≤ (x ⟨r, hr1⟩ : ℤ) := by exact_mod_cast hle
            have hrZ : ((r - 1 : ℕ) : ℤ) + 1 = (r : ℤ) := by omega
            linarith
          exact (mul_eq_zero.mp hz).resolve_right (ne_of_gt hwr)
    intro t
    have hst := hP_step t
    rw [hP_all (t.1 + 1) t.2, hP_all t.1 (le_of_lt t.2), sub_self] at hst
    have hZ : (x t : ℤ) = (t.1 : ℤ) := by linarith
    exact_mod_cast hZ

lemma four_mul_vecDot_rho_eq (n : ℕ) :
    4 * vecDot (rhoVec n) (rhoVec n) =
      ∑ t : Fin n, ((2 * (t.1 : ℤ) + 1 : ℤ) : ℝ) ^ 2 := by
  unfold vecDot
  rw [Finset.mul_sum]
  let rev : Fin n ≃ Fin n :=
    { toFun := fun i => ⟨n - 1 - i.1, by omega⟩
      invFun := fun i => ⟨n - 1 - i.1, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp only; omega)
      right_inv := fun i => Fin.ext (by dsimp only; omega) }
  rw [Fintype.sum_equiv rev _ (fun t => ((2 * (t.1 : ℤ) + 1 : ℤ) : ℝ) ^ 2)]
  intro i
  unfold rhoVec
  have hcast : ((n - 1 - i.1 : ℕ) : ℝ) = (n : ℝ) - 1 - (i.1 : ℝ) := by
    have hi : i.1 + 1 ≤ n := i.2
    have h1 : n - 1 - i.1 + (i.1 + 1) = n := by omega
    have h1R : ((n - 1 - i.1 : ℕ) : ℝ) + ((i.1 : ℝ) + 1) = (n : ℝ) := by exact_mod_cast h1
    linarith
  simp only [rev, Equiv.coe_fn_mk, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
    Int.cast_one, hcast]
  ring

lemma four_mul_vecDot_rho_sub_rootSum_eq {n : ℕ} (S : Finset (PosRoot n)) :
    4 * vecDot (rhoVec n - rootSum S) (rhoVec n - rootSum S) =
      ∑ i : Fin n, ((tVal S i : ℤ) : ℝ) ^ 2 := by
  unfold vecDot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv := two_mul_rho_sub_rootSum_eq_tVal S i
  simp only [Pi.sub_apply]
  rw [← hv]; ring

/-- Helper: `ρ - ∑_{α ∈ invRoots w} α = signedPermRho w`. -/
lemma rhoVec_sub_rootSum_invRoots {n : ℕ} (w : SignedPerm n) :
    rhoVec n - rootSum (invRoots w) = signedPermRho w := by
  ext i
  have h2 := two_mul_rho_sub_rootSum_eq_tVal (invRoots w) i
  -- Compute `tShortSign` and `tEdgeSign` for `S = invRoots w`
  have hshort : (tShortSign (invRoots w) i : ℝ) = sgnR (w.isNeg i) := by
    classical
    unfold tShortSign
    simp only [mem_invRoots_iff, vecDot_rootVec_short, signedPermRho_lt_zero_iff]
    cases hb : w.isNeg i <;> simp [sgnR]
  have hedge : ∀ j : Fin n, (tEdgeSign (invRoots w) i j : ℝ) =
      if w.absPerm i < w.absPerm j then sgnR (w.isNeg i) else 0 := by
    classical
    intro j
    unfold tEdgeSign
    by_cases hij : i < j
    · simp only [hij, ↓reduceDIte, mem_invRoots_iff, vecDot_rootVec_diff, vecDot_rootVec_sum]
      have habs_i := abs_signedPermRho w i
      have habs_j := abs_signedPermRho w j
      by_cases hord : w.absPerm i < w.absPerm j
      · have hgt : |signedPermRho w j| < |signedPermRho w i| := by
          rw [habs_i, habs_j]; exact rhoVec_strictAnti hord
        simp only [hord, ↓reduceIte]
        cases hi : w.isNeg i
        · have hpi : 0 < signedPermRho w i := (signedPermRho_pos_iff w i).mpr hi
          have h1 : ¬(signedPermRho w i - signedPermRho w j < 0) := by
            linarith [(abs_lt.mp (by rwa [abs_of_pos hpi] at hgt)).2]
          have h2 : ¬(signedPermRho w i + signedPermRho w j < 0) := by
            linarith [(abs_lt.mp (by rwa [abs_of_pos hpi] at hgt)).1]
          simp [h1, h2, sgnR]
        · have hni : signedPermRho w i < 0 := (signedPermRho_lt_zero_iff w i).mpr hi
          have h1 : signedPermRho w i - signedPermRho w j < 0 := by
            linarith [(abs_lt.mp (by rwa [abs_of_neg hni] at hgt)).1]
          have h2 : signedPermRho w i + signedPermRho w j < 0 := by
            linarith [(abs_lt.mp (by rwa [abs_of_neg hni] at hgt)).2]
          simp [h1, h2, sgnR]
      · have hord' : w.absPerm j < w.absPerm i :=
          lt_of_le_of_ne (not_lt.mp hord) (fun h => ne_of_lt hij (w.absPerm.injective h.symm))
        have hgt : |signedPermRho w i| < |signedPermRho w j| := by
          rw [habs_i, habs_j]; exact rhoVec_strictAnti hord'
        simp only [hord, ↓reduceIte]
        cases hj : w.isNeg j
        · have hpj : 0 < signedPermRho w j := (signedPermRho_pos_iff w j).mpr hj
          have h1 : signedPermRho w i - signedPermRho w j < 0 := by
            linarith [(abs_lt.mp (by rwa [abs_of_pos hpj] at hgt)).2]
          have h2 : ¬(signedPermRho w i + signedPermRho w j < 0) := by
            linarith [(abs_lt.mp (by rwa [abs_of_pos hpj] at hgt)).1]
          simp [h1, h2]
        · have hnj : signedPermRho w j < 0 := (signedPermRho_lt_zero_iff w j).mpr hj
          have h1 : ¬(signedPermRho w i - signedPermRho w j < 0) := by
            linarith [(abs_lt.mp (by rwa [abs_of_neg hnj] at hgt)).1]
          have h2 : signedPermRho w i + signedPermRho w j < 0 := by
            linarith [(abs_lt.mp (by rwa [abs_of_neg hnj] at hgt)).2]
          simp [h1, h2]
    · by_cases hji : j < i
      · simp only [hij, hji, ↓reduceDIte, mem_invRoots_iff, vecDot_rootVec_diff, vecDot_rootVec_sum]
        have habs_i := abs_signedPermRho w i
        have habs_j := abs_signedPermRho w j
        by_cases hord : w.absPerm i < w.absPerm j
        · have hgt : |signedPermRho w j| < |signedPermRho w i| := by
            rw [habs_i, habs_j]; exact rhoVec_strictAnti hord
          simp only [hord, ↓reduceIte]
          cases hi : w.isNeg i
          · have hpi : 0 < signedPermRho w i := (signedPermRho_pos_iff w i).mpr hi
            have h1 : signedPermRho w j - signedPermRho w i < 0 := by
              linarith [(abs_lt.mp (by rwa [abs_of_pos hpi] at hgt)).2]
            have h2 : ¬(signedPermRho w j + signedPermRho w i < 0) := by
              linarith [(abs_lt.mp (by rwa [abs_of_pos hpi] at hgt)).1]
            simp [h1, h2, sgnR]
          · have hni : signedPermRho w i < 0 := (signedPermRho_lt_zero_iff w i).mpr hi
            have h1 : ¬(signedPermRho w j - signedPermRho w i < 0) := by
              linarith [(abs_lt.mp (by rwa [abs_of_neg hni] at hgt)).1]
            have h2 : signedPermRho w j + signedPermRho w i < 0 := by
              linarith [(abs_lt.mp (by rwa [abs_of_neg hni] at hgt)).2]
            simp [h1, h2, sgnR]
        · have hord' : w.absPerm j < w.absPerm i :=
            lt_of_le_of_ne (not_lt.mp hord) (fun h => ne_of_lt hji (w.absPerm.injective h))
          have hgt : |signedPermRho w i| < |signedPermRho w j| := by
            rw [habs_i, habs_j]; exact rhoVec_strictAnti hord'
          simp only [hord, ↓reduceIte]
          cases hj : w.isNeg j
          · have hpj : 0 < signedPermRho w j := (signedPermRho_pos_iff w j).mpr hj
            have h1 : ¬(signedPermRho w j - signedPermRho w i < 0) := by
              linarith [(abs_lt.mp (by rwa [abs_of_pos hpj] at hgt)).2]
            have h2 : ¬(signedPermRho w j + signedPermRho w i < 0) := by
              linarith [(abs_lt.mp (by rwa [abs_of_pos hpj] at hgt)).1]
            simp [h1, h2]
          · have hnj : signedPermRho w j < 0 := (signedPermRho_lt_zero_iff w j).mpr hj
            have h1 : signedPermRho w j - signedPermRho w i < 0 := by
              linarith [(abs_lt.mp (by rwa [abs_of_neg hnj] at hgt)).1]
            have h2 : signedPermRho w j + signedPermRho w i < 0 := by
              linarith [(abs_lt.mp (by rwa [abs_of_neg hnj] at hgt)).2]
            simp [h1, h2]
      · have hjeq : j = i := le_antisymm (not_lt.mp hij) (not_lt.mp hji)
        subst hjeq
        simp
  have hsum : ∑ j : Fin n, (tEdgeSign (invRoots w) i j : ℝ) =
      ((n - 1 - (w.absPerm i).1 : ℕ) : ℝ) * sgnR (w.isNeg i) := by
    simp_rw [hedge]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1; norm_cast
    have hbij : ((Finset.univ : Finset (Fin n)).filter (fun j => w.absPerm i < w.absPerm j)).card =
        (Finset.range (n - 1 - (w.absPerm i).1)).card := by
      refine Finset.card_bij (fun j _ => (w.absPerm j).1 - ((w.absPerm i).1 + 1)) ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [Finset.mem_range]; have : (w.absPerm i).1 < (w.absPerm j).1 := hj
        have := (w.absPerm j).2; omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        have : (w.absPerm i).1 < (w.absPerm j₁).1 := hj₁
        have : (w.absPerm i).1 < (w.absPerm j₂).1 := hj₂
        exact w.absPerm.injective (Fin.ext (by omega))
      · intro r hr; rw [Finset.mem_range] at hr
        let k : Fin n := ⟨(w.absPerm i).1 + 1 + r, by omega⟩
        refine ⟨w.absPerm.symm k, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
          show (w.absPerm i).1 < (w.absPerm i).1 + 1 + r; omega
        · simp only [Equiv.apply_symm_apply, k]; omega
    rw [hbij, Finset.card_range]
  have hcast : ((n - 1 - (w.absPerm i).1 : ℕ) : ℝ) = (n : ℝ) - 1 - ((w.absPerm i).1 : ℝ) := by
    have hi : (w.absPerm i).1 + 1 ≤ n := (w.absPerm i).2
    have h1 : n - 1 - (w.absPerm i).1 + ((w.absPerm i).1 + 1) = n := by omega
    have h1R : ((n - 1 - (w.absPerm i).1 : ℕ) : ℝ) + (((w.absPerm i).1 : ℝ) + 1) = (n : ℝ) := by
      exact_mod_cast h1
    linarith
  simp only [Pi.sub_apply]
  have htValR : (tVal (invRoots w) i : ℝ) = 2 * signedPermRho w i := by
    unfold tVal
    push_cast
    rw [hshort, hsum, hcast, signedPermRho, rhoVec]
    ring
  linarith

private lemma two_mul_sum_range (r : ℕ) : 2 * ∑ m ∈ Finset.range r, m = r * (r - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases r with
    | zero => simp
    | succ r => simp only [Nat.add_sub_cancel]; ring

/-- **Kostant's Norm Lemma (inequality)** for `B_n`:
`‖ρ - ∑_{α ∈ S} α‖² ≤ ‖ρ‖²` for every `S : Finset (PosRoot n)`. -/
public theorem kostant_norm_le {n : ℕ} (S : Finset (PosRoot n)) :
    vecDot (rhoVec n - rootSum S) (rhoVec n - rootSum S) ≤
      vecDot (rhoVec n) (rhoVec n) := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort (tDeg S)
  let x : Fin n → ℕ := fun t => tDeg S (σ t)
  have hmono : Monotone x := Tuple.monotone_sort (tDeg S)
  have hpref : ∀ r ≤ n, ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < r), t.1 ≤
      ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < r), x t := by
    intro r hr
    let F := (Finset.univ : Finset (Fin n)).filter (fun t => t.1 < r)
    let A := F.image σ
    have hA_card : A.card = r := by
      rw [Finset.card_image_of_injective _ σ.injective]
      have hF : F.card = (Finset.range r).card := by
        refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
        · intro t ht; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact Finset.mem_range.mpr ht
        · intro t₁ _ t₂ _ h; exact Fin.ext h
        · intro m hm; rw [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, by simp [F, hm], rfl⟩
      rw [hF, Finset.card_range]
    have hsum_A : ∑ a ∈ A, tDeg S a = ∑ t ∈ F, x t := by
      rw [Finset.sum_image (fun _ _ _ _ h => σ.injective h)]
    have hsum_t : 2 * ∑ t ∈ F, t.1 = r * (r - 1) := by
      have hbij : ∑ t ∈ F, t.1 = ∑ m ∈ Finset.range r, m := by
        refine Finset.sum_bij (fun t _ => t.1) ?_ ?_ ?_ ?_
        · intro t ht; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact Finset.mem_range.mpr ht
        · intro t₁ _ t₂ _ h; exact Fin.ext h
        · intro m hm; rw [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, by simp [F, hm], rfl⟩
        · intro _ _; rfl
      rw [hbij, two_mul_sum_range]
    have hge := tournament_sum_deg_ge S A
    rw [hA_card, hsum_A] at hge
    change ∑ t ∈ F, t.1 ≤ ∑ t ∈ F, x t
    omega
  have htot : ∑ t : Fin n, t.1 = ∑ t : Fin n, x t := by
    have hx : ∑ t : Fin n, x t = ∑ a : Fin n, tDeg S a := Equiv.sum_comp σ (tDeg S)
    have ht : 2 * ∑ t : Fin n, t.1 = n * (n - 1) := by
      have hbij : ∑ t : Fin n, t.1 = ∑ m ∈ Finset.range n, m := by
        refine Finset.sum_bij (fun t _ => t.1) ?_ ?_ ?_ ?_
        · intro t _; exact Finset.mem_range.mpr t.2
        · intro t₁ _ t₂ _ h; exact Fin.ext h
        · intro m hm; rw [Finset.mem_range] at hm
          exact ⟨⟨m, hm⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hbij, two_mul_sum_range]
    have hu := tournament_sum_deg_univ S
    omega
  have hsq := (sum_sq_le_of_majorized x hmono hpref htot).1
  have hZ : ∑ i : Fin n, (tVal S i) ^ 2 ≤ ∑ t : Fin n, (2 * (t.1 : ℤ) + 1) ^ 2 := by
    have h1 : ∑ i : Fin n, (tVal S i) ^ 2 ≤ ∑ i : Fin n, (2 * (tDeg S i : ℤ) + 1) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have ha := abs_tVal_le S i
      have hnn : 0 ≤ 2 * (tDeg S i : ℤ) + 1 := by omega
      nlinarith [sq_abs (tVal S i), abs_nonneg (tVal S i)]
    have h2 : ∑ i : Fin n, (2 * (tDeg S i : ℤ) + 1) ^ 2 =
        ∑ t : Fin n, (2 * (x t : ℤ) + 1) ^ 2 :=
      (Equiv.sum_comp σ (fun a => (2 * (tDeg S a : ℤ) + 1) ^ 2)).symm
    have h3 : ∑ t : Fin n, (2 * (x t : ℤ) + 1) ^ 2 ≤ ∑ t : Fin n, (2 * (t.1 : ℤ) + 1) ^ 2 := by
      have hexp : ∀ f : Fin n → ℕ,
          ∑ t : Fin n, (2 * (f t : ℤ) + 1) ^ 2 =
            4 * (∑ t : Fin n, (f t : ℤ) ^ 2) + 4 * (∑ t : Fin n, (f t : ℤ)) +
              (∑ _t : Fin n, (1 : ℤ)) := by
        intro f
        simp_rw [show ∀ a : ℤ, (2 * a + 1) ^ 2 = 4 * a ^ 2 + 4 * a + 1 from fun a => by ring,
          Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp x, hexp Fin.val]
      have htotZ : ∑ t : Fin n, (t.1 : ℤ) = ∑ t : Fin n, (x t : ℤ) := by exact_mod_cast htot
      linarith
    omega
  have hR : ∑ i : Fin n, ((tVal S i : ℤ) : ℝ) ^ 2 ≤
      ∑ t : Fin n, ((2 * (t.1 : ℤ) + 1 : ℤ) : ℝ) ^ 2 := by
    exact_mod_cast hZ
  rw [← four_mul_vecDot_rho_sub_rootSum_eq S, ← four_mul_vecDot_rho_eq n] at hR
  linarith

/-- **Kostant's Norm Lemma (equality characterization)** for `B_n`:
`‖ρ - ∑_{α ∈ S} α‖² = ‖ρ‖²` if and only if `S = invRoots w` for a unique `w : SignedPerm n`. -/
public theorem kostant_norm_eq_iff {n : ℕ} (S : Finset (PosRoot n)) :
    vecDot (rhoVec n - rootSum S) (rhoVec n - rootSum S) = vecDot (rhoVec n) (rhoVec n) ↔
      ∃! w : SignedPerm n, S = invRoots w := by
  classical
  constructor
  · intro heq
    let σ : Equiv.Perm (Fin n) := Tuple.sort (tDeg S)
    let x : Fin n → ℕ := fun t => tDeg S (σ t)
    have hmono : Monotone x := Tuple.monotone_sort (tDeg S)
    have hpref : ∀ r ≤ n, ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < r), t.1 ≤
        ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < r), x t := by
      intro r hr
      let F := (Finset.univ : Finset (Fin n)).filter (fun t => t.1 < r)
      let A := F.image σ
      have hA_card : A.card = r := by
        rw [Finset.card_image_of_injective _ σ.injective]
        have hF : F.card = (Finset.range r).card := by
          refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
          · intro t ht; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at ht
            exact Finset.mem_range.mpr ht
          · intro t₁ _ t₂ _ h; exact Fin.ext h
          · intro m hm; rw [Finset.mem_range] at hm
            exact ⟨⟨m, by omega⟩, by simp [F, hm], rfl⟩
        rw [hF, Finset.card_range]
      have hsum_A : ∑ a ∈ A, tDeg S a = ∑ t ∈ F, x t := by
        rw [Finset.sum_image (fun _ _ _ _ h => σ.injective h)]
      have hsum_t : 2 * ∑ t ∈ F, t.1 = r * (r - 1) := by
        have hbij : ∑ t ∈ F, t.1 = ∑ m ∈ Finset.range r, m := by
          refine Finset.sum_bij (fun t _ => t.1) ?_ ?_ ?_ ?_
          · intro t ht; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at ht
            exact Finset.mem_range.mpr ht
          · intro t₁ _ t₂ _ h; exact Fin.ext h
          · intro m hm; rw [Finset.mem_range] at hm
            exact ⟨⟨m, by omega⟩, by simp [F, hm], rfl⟩
          · intro _ _; rfl
        rw [hbij, two_mul_sum_range]
      have hge := tournament_sum_deg_ge S A
      rw [hA_card, hsum_A] at hge
      change ∑ t ∈ F, t.1 ≤ ∑ t ∈ F, x t
      omega
    have htot : ∑ t : Fin n, t.1 = ∑ t : Fin n, x t := by
      have hx : ∑ t : Fin n, x t = ∑ a : Fin n, tDeg S a := Equiv.sum_comp σ (tDeg S)
      have ht : 2 * ∑ t : Fin n, t.1 = n * (n - 1) := by
        have hbij : ∑ t : Fin n, t.1 = ∑ m ∈ Finset.range n, m := by
          refine Finset.sum_bij (fun t _ => t.1) ?_ ?_ ?_ ?_
          · intro t _; exact Finset.mem_range.mpr t.2
          · intro t₁ _ t₂ _ h; exact Fin.ext h
          · intro m hm; rw [Finset.mem_range] at hm
            exact ⟨⟨m, hm⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        rw [hbij, two_mul_sum_range]
      have hu := tournament_sum_deg_univ S
      omega
    have hR : ∑ i : Fin n, ((tVal S i : ℤ) : ℝ) ^ 2 =
        ∑ t : Fin n, ((2 * (t.1 : ℤ) + 1 : ℤ) : ℝ) ^ 2 := by
      rw [← four_mul_vecDot_rho_sub_rootSum_eq S, ← four_mul_vecDot_rho_eq n, heq]
    have hZ : ∑ i : Fin n, (tVal S i) ^ 2 = ∑ t : Fin n, (2 * (t.1 : ℤ) + 1) ^ 2 := by
      exact_mod_cast hR
    have h1 : ∑ i : Fin n, (tVal S i) ^ 2 ≤ ∑ i : Fin n, (2 * (tDeg S i : ℤ) + 1) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have ha := abs_tVal_le S i
      have hnn : 0 ≤ 2 * (tDeg S i : ℤ) + 1 := by omega
      nlinarith [sq_abs (tVal S i), abs_nonneg (tVal S i)]
    have h2 : ∑ i : Fin n, (2 * (tDeg S i : ℤ) + 1) ^ 2 =
        ∑ t : Fin n, (2 * (x t : ℤ) + 1) ^ 2 :=
      (Equiv.sum_comp σ (fun a => (2 * (tDeg S a : ℤ) + 1) ^ 2)).symm
    have hmaj := sum_sq_le_of_majorized x hmono hpref htot
    have h3 : ∑ t : Fin n, (2 * (x t : ℤ) + 1) ^ 2 ≤ ∑ t : Fin n, (2 * (t.1 : ℤ) + 1) ^ 2 := by
      have hexp : ∀ f : Fin n → ℕ,
          ∑ t : Fin n, (2 * (f t : ℤ) + 1) ^ 2 =
            4 * (∑ t : Fin n, (f t : ℤ) ^ 2) + 4 * (∑ t : Fin n, (f t : ℤ)) +
              (∑ _t : Fin n, (1 : ℤ)) := by
        intro f
        simp_rw [show ∀ a : ℤ, (2 * a + 1) ^ 2 = 4 * a ^ 2 + 4 * a + 1 from fun a => by ring,
          Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp x, hexp Fin.val]
      have htotZ : ∑ t : Fin n, (t.1 : ℤ) = ∑ t : Fin n, (x t : ℤ) := by exact_mod_cast htot
      linarith [hmaj.1]
    -- Step 1: `x t = t.1` for all `t : Fin n`
    have hx_eq : ∀ t : Fin n, x t = t.1 := by
      apply hmaj.2
      have hexp : ∀ f : Fin n → ℕ,
          ∑ t : Fin n, (2 * (f t : ℤ) + 1) ^ 2 =
            4 * (∑ t : Fin n, (f t : ℤ) ^ 2) + 4 * (∑ t : Fin n, (f t : ℤ)) +
              (∑ _t : Fin n, (1 : ℤ)) := by
        intro f
        simp_rw [show ∀ a : ℤ, (2 * a + 1) ^ 2 = 4 * a ^ 2 + 4 * a + 1 from fun a => by ring,
          Finset.sum_add_distrib, ← Finset.mul_sum]
      have heq3 : ∑ t : Fin n, (2 * (x t : ℤ) + 1) ^ 2 = ∑ t : Fin n, (2 * (t.1 : ℤ) + 1) ^ 2 := by
        omega
      rw [hexp x, hexp Fin.val] at heq3
      have htotZ : ∑ t : Fin n, (t.1 : ℤ) = ∑ t : Fin n, (x t : ℤ) := by exact_mod_cast htot
      linarith
    -- Step 2: `|tVal S i| = 2 * tDeg S i + 1` for all `i : Fin n`
    have hval_eq : ∀ i : Fin n, |tVal S i| = 2 * (tDeg S i : ℤ) + 1 := by
      have hdiff0 : ∑ i : Fin n, ((2 * (tDeg S i : ℤ) + 1) ^ 2 - (tVal S i) ^ 2) = 0 := by
        rw [Finset.sum_sub_distrib]; omega
      have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ (2 * (tDeg S i : ℤ) + 1) ^ 2 - (tVal S i) ^ 2 := fun i _ => by
        have ha := abs_tVal_le S i
        have hpos : 0 ≤ 2 * (tDeg S i : ℤ) + 1 := by omega
        nlinarith [sq_abs (tVal S i), abs_nonneg (tVal S i)]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff0
      intro i
      have hi := sub_eq_zero.mp (hzero i (Finset.mem_univ i))
      have ha := abs_tVal_le S i
      have hpos : 0 ≤ 2 * (tDeg S i : ℤ) + 1 := by omega
      nlinarith [sq_abs (tVal S i), abs_nonneg (tVal S i)]
    -- Step 3: Transitive tournament: `tWins S (σ t) (σ s) ↔ s < t`!
    have htrans : ∀ s t : Fin n, s < t → tWins S (σ t) (σ s) := by
      suffices hno : ∀ s t : Fin n, s < t → ¬tWins S (σ s) (σ t) by
        intro s t hst
        rcases tWins_total S (fun h => ne_of_lt hst (σ.injective h)) with h | h
        · exact absurd h (hno s t hst)
        · exact h
      have hno_nat : ∀ m (hm : m < n) (t : Fin n),
          (⟨m, hm⟩ : Fin n) < t → ¬tWins S (σ ⟨m, hm⟩) (σ t) := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro hm t hst
          let s : Fin n := ⟨m, hm⟩
          let below := (Finset.univ : Finset (Fin n)).filter (fun u => u < s)
          have hbelow_sub : below.image σ ⊆ Finset.univ.filter (fun b => tWins S (σ s) b) := by
            intro b hb
            rcases Finset.mem_image.mp hb with ⟨u, hu, rfl⟩
            simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            rcases tWins_total S (fun h => ne_of_lt hu (σ.injective h)) with h | h
            · exact absurd h (ih u.1 hu u.2 s hu)
            · exact h
          have hbelow_card : (below.image σ).card = s.1 := by
            rw [Finset.card_image_of_injective _ σ.injective]
            have hbij : below.card = (Finset.range s.1).card := by
              refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
              · intro u hu; simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hu
                exact Finset.mem_range.mpr hu
              · intro u₁ _ u₂ _ h; exact Fin.ext h
              · intro r hr; rw [Finset.mem_range] at hr
                exact ⟨⟨r, by omega⟩, by simp [below]; exact hr, rfl⟩
            rw [hbij, Finset.card_range]
          have hfilt_card : (Finset.univ.filter (fun b => tWins S (σ s) b)).card = s.1 := hx_eq s
          have heq_set : below.image σ = Finset.univ.filter (fun b => tWins S (σ s) b) :=
            Finset.eq_of_subset_of_card_le hbelow_sub (by rw [hbelow_card, hfilt_card])
          intro hw
          have hmem : σ t ∈ below.image σ := by
            rw [heq_set]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
          rcases Finset.mem_image.mp hmem with ⟨u, hu, hut⟩
          have hueq : u = t := σ.injective hut
          subst hueq
          simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact lt_asymm hst hu
      exact fun s t hst => hno_nat s.1 s.2 t hst
    -- Step 4: Construct `w₀ : SignedPerm n`!
    let revEquiv : Equiv.Perm (Fin n) :=
      { toFun := fun t => ⟨n - 1 - t.1, by omega⟩
        invFun := fun t => ⟨n - 1 - t.1, by omega⟩
        left_inv := fun t => Fin.ext (by dsimp only; omega)
        right_inv := fun t => Fin.ext (by dsimp only; omega) }
    let w₀ : SignedPerm n := ⟨σ.symm.trans revEquiv, fun i => decide (PosRoot.short i ∈ S)⟩
    have hw_rho : ∀ i : Fin n, signedPermRho w₀ i = rhoVec n i - rootSum S i := by
      intro i
      have h2 := two_mul_rho_sub_rootSum_eq_tVal S i
      have hedge := tEdgeSign_eq_of_abs_tVal_eq S i (hval_eq i)
      have hsum_edge : ∑ j : Fin n, tEdgeSign S i j = (tDeg S i : ℤ) * tShortSign S i := by
        have hterm : ∀ j : Fin n, tEdgeSign S i j = if tWins S i j then tShortSign S i else 0 := by
          intro j
          by_cases hw : tWins S i j
          · simp [hw, hedge j hw]
          · have ha := tEdgeSign_abs_eq S i j
            simp only [hw, ↓reduceIte] at ha
            rw [abs_eq_zero] at ha
            simp [hw, ha]
        simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rfl
      have htVal_eq : tVal S i = (2 * (tDeg S i : ℤ) + 1) * tShortSign S i := by
        rw [tVal, hsum_edge]; ring
      have hdeg_i : tDeg S i = (σ.symm i).1 := by
        have := hx_eq (σ.symm i)
        simpa [x] using this
      have hrho_w : rhoVec n (w₀.absPerm i) = ((tDeg S i : ℝ) + 1 / 2) := by
        simp only [w₀, Equiv.trans_apply, revEquiv, Equiv.coe_fn_mk, rhoVec, hdeg_i]
        have hi : (σ.symm i).1 + 1 ≤ n := (σ.symm i).2
        have h1 : n - 1 - (σ.symm i).1 + ((σ.symm i).1 + 1) = n := by omega
        have h1R : ((n - 1 - (σ.symm i).1 : ℕ) : ℝ) + (((σ.symm i).1 : ℝ) + 1) = (n : ℝ) := by
          exact_mod_cast h1
        linarith
      have hsgn_w : sgnR (w₀.isNeg i) = (tShortSign S i : ℝ) := by
        simp only [w₀, tShortSign]
        by_cases h : PosRoot.short i ∈ S <;> simp [h, sgnR]
      rw [signedPermRho, hrho_w, hsgn_w]
      have h2' : 2 * (rhoVec n i - rootSum S i) = (2 * (tDeg S i : ℝ) + 1) * (tShortSign S i : ℝ) := by
        rw [h2, htVal_eq]; push_cast; ring
      linarith
    -- Step 5: Verify `S = invRoots w₀`!
    have hS_eq : S = invRoots w₀ := by
      ext α
      rw [mem_invRoots_iff]
      cases α with
      | short i =>
        rw [vecDot_rootVec_short, signedPermRho_lt_zero_iff]
        simp [w₀]
      | diff i j hij =>
        rw [vecDot_rootVec_diff]
        have hne : σ.symm i ≠ σ.symm j := fun h => ne_of_lt hij (σ.symm.injective h)
        have hedge_i := tEdgeSign_eq_of_abs_tVal_eq S i (hval_eq i)
        have hedge_j := tEdgeSign_eq_of_abs_tVal_eq S j (hval_eq j)
        rcases lt_trichotomy (σ.symm j) (σ.symm i) with hlt | heq' | hlt
        · have hw_ij : tWins S i j := by
            have := htrans (σ.symm j) (σ.symm i) hlt; simpa using this
          have hes := hedge_i j hw_ij
          have hgt : |signedPermRho w₀ j| < |signedPermRho w₀ i| := by
            rw [abs_signedPermRho, abs_signedPermRho]
            apply rhoVec_strictAnti
            show n - 1 - (σ.symm i).1 < n - 1 - (σ.symm j).1
            have : (σ.symm j).1 < (σ.symm i).1 := hlt
            have := (σ.symm i).2; omega
          simp only [tWins, hij, ↓reduceDIte] at hw_ij
          simp only [tEdgeSign, hij, ↓reduceDIte, tShortSign] at hes
          by_cases hd : PosRoot.diff i j hij ∈ S <;>
            by_cases hs : PosRoot.sum i j hij ∈ S <;>
            by_cases hsi : PosRoot.short i ∈ S
          · have hni : signedPermRho w₀ i < 0 := (signedPermRho_lt_zero_iff w₀ i).mpr (by simp [w₀, hsi])
            simp only [hd, true_iff]
            linarith [(abs_lt.mp (by rwa [abs_of_neg hni] at hgt)).1]
          · simp [hd, hs, hsi] at hes
          · simp [hd, hs] at hw_ij
          · simp [hd, hs] at hw_ij
          · simp [hd, hs] at hw_ij
          · simp [hd, hs] at hw_ij
          · simp [hd, hs, hsi] at hes
          · have hpi : 0 < signedPermRho w₀ i := (signedPermRho_pos_iff w₀ i).mpr (by simp [w₀, hsi])
            simp only [hd, false_iff, not_lt]
            linarith [(abs_lt.mp (by rwa [abs_of_pos hpi] at hgt)).2]
        · exact (hne heq'.symm).elim
        · have hw_ji : tWins S j i := by
            have := htrans (σ.symm i) (σ.symm j) hlt; simpa using this
          have hes := hedge_j i hw_ji
          have hgt : |signedPermRho w₀ i| < |signedPermRho w₀ j| := by
            rw [abs_signedPermRho, abs_signedPermRho]
            apply rhoVec_strictAnti
            show n - 1 - (σ.symm j).1 < n - 1 - (σ.symm i).1
            have : (σ.symm i).1 < (σ.symm j).1 := hlt
            have := (σ.symm j).2; omega
          have hnot : ¬(j < i) := not_lt.mpr (le_of_lt hij)
          simp only [tWins, hnot, hij, ↓reduceDIte] at hw_ji
          simp only [tEdgeSign, hnot, hij, ↓reduceDIte, tShortSign] at hes
          by_cases hd : PosRoot.diff i j hij ∈ S <;>
            by_cases hs : PosRoot.sum i j hij ∈ S <;>
            by_cases hsj : PosRoot.short j ∈ S
          · simp [hd, hs] at hw_ji
          · simp [hd, hs] at hw_ji
          · simp [hd, hs, hsj] at hes
          · have hpj : 0 < signedPermRho w₀ j := (signedPermRho_pos_iff w₀ j).mpr (by simp [w₀, hsj])
            simp only [hd, true_iff]
            linarith [(abs_lt.mp (by rwa [abs_of_pos hpj] at hgt)).2]
          · have hnj : signedPermRho w₀ j < 0 := (signedPermRho_lt_zero_iff w₀ j).mpr (by simp [w₀, hsj])
            simp only [hd, false_iff, not_lt]
            linarith [(abs_lt.mp (by rwa [abs_of_neg hnj] at hgt)).1]
          · simp [hd, hs, hsj] at hes
          · simp [hd, hs] at hw_ji
          · simp [hd, hs] at hw_ji
      | sum i j hij =>
        rw [vecDot_rootVec_sum]
        have hne : σ.symm i ≠ σ.symm j := fun h => ne_of_lt hij (σ.symm.injective h)
        have hedge_i := tEdgeSign_eq_of_abs_tVal_eq S i (hval_eq i)
        have hedge_j := tEdgeSign_eq_of_abs_tVal_eq S j (hval_eq j)
        rcases lt_trichotomy (σ.symm j) (σ.symm i) with hlt | heq' | hlt
        · have hw_ij : tWins S i j := by
            have := htrans (σ.symm j) (σ.symm i) hlt; simpa using this
          have hes := hedge_i j hw_ij
          have hgt : |signedPermRho w₀ j| < |signedPermRho w₀ i| := by
            rw [abs_signedPermRho, abs_signedPermRho]
            apply rhoVec_strictAnti
            show n - 1 - (σ.symm i).1 < n - 1 - (σ.symm j).1
            have : (σ.symm j).1 < (σ.symm i).1 := hlt
            have := (σ.symm i).2; omega
          simp only [tWins, hij, ↓reduceDIte] at hw_ij
          simp only [tEdgeSign, hij, ↓reduceDIte, tShortSign] at hes
          by_cases hd : PosRoot.diff i j hij ∈ S <;>
            by_cases hs : PosRoot.sum i j hij ∈ S <;>
            by_cases hsi : PosRoot.short i ∈ S
          · have hni : signedPermRho w₀ i < 0 := (signedPermRho_lt_zero_iff w₀ i).mpr (by simp [w₀, hsi])
            simp only [hs, true_iff]
            linarith [(abs_lt.mp (by rwa [abs_of_neg hni] at hgt)).2]
          · simp [hd, hs, hsi] at hes
          · simp [hd, hs] at hw_ij
          · simp [hd, hs] at hw_ij
          · simp [hd, hs] at hw_ij
          · simp [hd, hs] at hw_ij
          · simp [hd, hs, hsi] at hes
          · have hpi : 0 < signedPermRho w₀ i := (signedPermRho_pos_iff w₀ i).mpr (by simp [w₀, hsi])
            simp only [hs, false_iff, not_lt]
            linarith [(abs_lt.mp (by rwa [abs_of_pos hpi] at hgt)).1]
        · exact (hne heq'.symm).elim
        · have hw_ji : tWins S j i := by
            have := htrans (σ.symm i) (σ.symm j) hlt; simpa using this
          have hes := hedge_j i hw_ji
          have hgt : |signedPermRho w₀ i| < |signedPermRho w₀ j| := by
            rw [abs_signedPermRho, abs_signedPermRho]
            apply rhoVec_strictAnti
            show n - 1 - (σ.symm j).1 < n - 1 - (σ.symm i).1
            have : (σ.symm i).1 < (σ.symm j).1 := hlt
            have := (σ.symm j).2; omega
          have hnot : ¬(j < i) := not_lt.mpr (le_of_lt hij)
          simp only [tWins, hnot, hij, ↓reduceDIte] at hw_ji
          simp only [tEdgeSign, hnot, hij, ↓reduceDIte, tShortSign] at hes
          by_cases hd : PosRoot.diff i j hij ∈ S <;>
            by_cases hs : PosRoot.sum i j hij ∈ S <;>
            by_cases hsj : PosRoot.short j ∈ S
          · simp [hd, hs] at hw_ji
          · simp [hd, hs] at hw_ji
          · simp [hd, hs, hsj] at hes
          · have hpj : 0 < signedPermRho w₀ j := (signedPermRho_pos_iff w₀ j).mpr (by simp [w₀, hsj])
            simp only [hs, false_iff, not_lt]
            linarith [(abs_lt.mp (by rwa [abs_of_pos hpj] at hgt)).1]
          · have hnj : signedPermRho w₀ j < 0 := (signedPermRho_lt_zero_iff w₀ j).mpr (by simp [w₀, hsj])
            simp only [hs, true_iff]
            linarith [(abs_lt.mp (by rwa [abs_of_neg hnj] at hgt)).2]
          · simp [hd, hs, hsj] at hes
          · simp [hd, hs] at hw_ji
          · simp [hd, hs] at hw_ji
    refine ⟨w₀, hS_eq, ?_⟩
    intro w' hw'
    have h1 := rhoVec_sub_rootSum_invRoots w₀
    have h2 := rhoVec_sub_rootSum_invRoots w'
    rw [← hS_eq, hw'] at h1
    exact signedPermRho_injective (h2.symm.trans h1)
  · rintro ⟨w, rfl, -⟩
    rw [rhoVec_sub_rootSum_invRoots, vecDot_signedPermRho_self]

end KostantNormLemma

section MinCosetAndPoincare

/-- Minimal-length coset representatives `W^J ⊆ W(B_n)` for `l = gl(n - k) ⊕ so(2k + 1)`:
elements `w : SignedPerm n` such that `⟨β, w(ρ)⟩ > 0` for all `β ∈ PhiJ n k`. -/
def IsMinimalCosetRep (n k : ℕ) (w : SignedPerm n) : Prop :=
  ∀ β : PhiJ n k, 0 < vecDot (rootVec β.1) (signedPermRho w)

/-- Type of minimal coset representatives `W^J`. -/
abbrev MinCosetRep (n k : ℕ) := { w : SignedPerm n // IsMinimalCosetRep n k w }

noncomputable instance (n k : ℕ) : Fintype (MinCosetRep n k) := by
  classical exact Subtype.fintype _

/-- Inversion root set `Φ_w ⊆ PhiU n k` for `w : MinCosetRep n k`. -/
noncomputable def phiW {n k : ℕ} (w : MinCosetRep n k) : Finset (PhiU n k) := by
  classical
  exact Finset.univ.filter fun a => vecDot (rootVec a.1) (signedPermRho w.1) < 0

lemma mem_phiW_iff {n k : ℕ} {w : MinCosetRep n k} {a : PhiU n k} :
    a ∈ phiW w ↔ vecDot (rootVec a.1) (signedPermRho w.1) < 0 := by
  classical
  simp [phiW]

lemma liftPhiU_phiW {n k : ℕ} (w : MinCosetRep n k) :
    liftPhiU (phiW w) = invRoots w.1 := by
  ext α
  simp only [liftPhiU, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists,
    mem_phiW_iff, mem_invRoots_iff]
  constructor
  · rintro ⟨β, _, hlt, rfl⟩; exact hlt
  · intro hlt
    refine ⟨α, ?_, hlt, rfl⟩
    by_contra hnot
    have hz : zWeight n k α = 0 := by omega
    have hpos := w.2 ⟨α, hz⟩
    linarith

lemma card_phiW_eq_card_invRoots {n k : ℕ} (w : MinCosetRep n k) :
    (phiW w).card = (invRoots w.1).card := by
  rw [← liftPhiU_phiW w, liftPhiU, Finset.card_map]

lemma rhoVec_sub_rootSumU_phiW {n k : ℕ} (w : MinCosetRep n k) :
    rhoVec n - rootSumU (phiW w) = signedPermRho w.1 := by
  rw [← rootSum_liftPhiU, liftPhiU_phiW, rhoVec_sub_rootSum_invRoots]

/-- **Kostant's Norm Lemma restricted to `PhiU n k`**:
for `S : Finset (PhiU n k)`, `‖ρ - ∑_{a ∈ S} α_a‖² = ‖ρ‖²` iff `S = phiW w` for a unique
`w : MinCosetRep n k`. -/
public theorem kostant_norm_phiU_eq_iff {n k : ℕ} (S : Finset (PhiU n k)) :
    vecDot (rhoVec n - rootSumU S) (rhoVec n - rootSumU S) = vecDot (rhoVec n) (rhoVec n) ↔
      ∃! w : MinCosetRep n k, S = phiW w := by
  rw [← rootSum_liftPhiU S, kostant_norm_eq_iff]
  constructor
  · rintro ⟨w, hSw, huniq⟩
    have hmin : IsMinimalCosetRep n k w := by
      intro β
      have hne := vecDot_rootVec_signedPermRho_ne_zero β.1 w
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmem : β.1 ∈ invRoots w := mem_invRoots_iff.mpr hlt
        rw [← hSw] at hmem
        simp only [liftPhiU, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists] at hmem
        rcases hmem with ⟨α, hα, _, hαβ⟩
        have h0 := β.2
        rw [← hαβ] at h0; omega
      · exact hgt
    refine ⟨⟨w, hmin⟩, liftPhiU_injective (by rw [liftPhiU_phiW, hSw]), ?_⟩
    rintro ⟨w', hw'⟩ hS'
    apply Subtype.ext
    exact huniq w' (by dsimp only; rw [← liftPhiU_phiW ⟨w', hw'⟩, ← hS'])
  · rintro ⟨w, rfl, -⟩
    refine ⟨w.1, liftPhiU_phiW w, ?_⟩
    intro w' hw'
    have h1 := rhoVec_sub_rootSum_invRoots w.1
    have h2 := rhoVec_sub_rootSum_invRoots w'
    rw [← liftPhiU_phiW w, hw'] at h1
    exact signedPermRho_injective (h2.symm.trans h1)

/-! ### Explicit characterization of `MinCosetRep n k` and `LeviPerm n k` -/

lemma isMinimalCosetRep_iff {n k : ℕ} (w : SignedPerm n) :
    IsMinimalCosetRep n k w ↔
      (∀ i j : Fin n, i < j → j.1 < n - k → signedPermRho w j < signedPermRho w i) ∧
      (∀ i : Fin n, n - k ≤ i.1 → 0 < signedPermRho w i) ∧
      (∀ i j : Fin n, i < j → n - k ≤ i.1 → signedPermRho w j < signedPermRho w i) := by
  constructor
  · intro hw
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hj
      have hz : zWeight n k (PosRoot.diff i j hij) = 0 := by
        simp only [zWeight]; split_ifs <;> first | rfl | omega
      have hpos := hw ⟨PosRoot.diff i j hij, hz⟩
      rw [vecDot_rootVec_diff] at hpos; linarith
    · intro i hi
      have hz : zWeight n k (PosRoot.short i) = 0 := by
        simp only [zWeight]; split_ifs <;> first | rfl | omega
      have hpos := hw ⟨PosRoot.short i, hz⟩
      rw [vecDot_rootVec_short] at hpos; exact hpos
    · intro i j hij hi
      have hz : zWeight n k (PosRoot.diff i j hij) = 0 := by
        simp only [zWeight]; split_ifs <;> first | rfl | omega
      have hpos := hw ⟨PosRoot.diff i j hij, hz⟩
      rw [vecDot_rootVec_diff] at hpos; linarith
  · rintro ⟨hL, hPos, hR⟩ ⟨α, hα⟩
    cases α with
    | diff i j hij =>
      rw [vecDot_rootVec_diff]
      simp only [zWeight] at hα
      by_cases hi : i.1 < n - k
      · have hj : j.1 < n - k := by
          by_contra hge
          have hge' : n - k ≤ j.1 := by omega
          simp [hi, hge'] at hα
        linarith [hL i j hij hj]
      · linarith [hR i j hij (by omega)]
    | sum i j hij =>
      rw [vecDot_rootVec_sum]
      simp only [zWeight] at hα
      have hi : n - k ≤ i.1 := by
        by_contra h
        have h' : i.1 < n - k := by omega
        simp [h'] at hα
      have hj : n - k ≤ j.1 := by
        by_contra h
        have h' : j.1 < n - k := by omega
        simp [h'] at hα
      linarith [hPos i hi, hPos j hj]
    | short i =>
      rw [vecDot_rootVec_short]
      simp only [zWeight] at hα
      have hi : n - k ≤ i.1 := by
        by_contra h
        have h' : i.1 < n - k := by omega
        simp [h'] at hα
      exact hPos i hi

/-- Levi subgroup `W_J = S_{n-k} × W(B_k) ⊆ W(B_n)`. -/
def IsLeviPerm (n k : ℕ) (u : SignedPerm n) : Prop :=
  (∀ i : Fin n, i.1 < n - k → u.isNeg i = false ∧ (u.absPerm i).1 < n - k) ∧
  (∀ i : Fin n, n - k ≤ i.1 → n - k ≤ (u.absPerm i).1)

abbrev LeviPerm (n k : ℕ) := { u : SignedPerm n // IsLeviPerm n k u }

noncomputable instance (n k : ℕ) : Fintype (LeviPerm n k) := by
  classical exact Subtype.fintype _

/-- Parabolic length additivity: for `w : MinCosetRep n k` and `u : LeviPerm n k`,
`|invRoots (w * u)| = |invRoots w| + |invRoots u|`. -/
lemma card_invRoots_mul_levi {n k : ℕ} (w : MinCosetRep n k) (u : LeviPerm n k) :
    (invRoots (w.1 * u.1)).card = (invRoots w.1).card + (invRoots u.1).card := by
  classical
  have hwu_J : (invRoots (w.1 * u.1)).filter (fun α => zWeight n k α = 0) = invRoots u.1 := by
    have ⟨hL, hPos, hR⟩ := (isMinimalCosetRep_iff w.1).mp w.2
    have ⟨huL, huR⟩ := u.2
    -- Helper: on `[n - k, n)`, `signedPermRho w` is strictly decreasing positive, matching `rhoVec`!
    have hcomp_R : ∀ i j : Fin n, n - k ≤ i.1 → n - k ≤ j.1 →
        (signedPermRho (w.1 * u.1) i < signedPermRho (w.1 * u.1) j ↔
          signedPermRho u.1 i < signedPermRho u.1 j) ∧
        (signedPermRho (w.1 * u.1) i + signedPermRho (w.1 * u.1) j < 0 ↔
          signedPermRho u.1 i + signedPermRho u.1 j < 0) := by
      intro i j hi hj
      rw [signedPermRho_mul, signedPermRho_mul]
      have hui : n - k ≤ (u.1.absPerm i).1 := huR i hi
      have huj : n - k ≤ (u.1.absPerm j).1 := huR j hj
      have hwi : 0 < signedPermRho w.1 (u.1.absPerm i) := hPos _ hui
      have hwj : 0 < signedPermRho w.1 (u.1.absPerm j) := hPos _ huj
      have hri : 0 < rhoVec n (u.1.absPerm i) := rhoVec_pos _
      have hrj : 0 < rhoVec n (u.1.absPerm j) := rhoVec_pos _
      have hord : signedPermRho w.1 (u.1.absPerm j) < signedPermRho w.1 (u.1.absPerm i) ↔
          rhoVec n (u.1.absPerm j) < rhoVec n (u.1.absPerm i) := by
        constructor
        · intro h
          rcases lt_trichotomy (u.1.absPerm i) (u.1.absPerm j) with hlt | heq | hgt
          · exact rhoVec_strictAnti hlt
          · rw [heq] at h; exact absurd h (lt_irrefl _)
          · linarith [hR _ _ hgt huj]
        · intro h
          rcases lt_trichotomy (u.1.absPerm i) (u.1.absPerm j) with hlt | heq | hgt
          · exact hR _ _ hlt hui
          · rw [heq] at h; exact absurd h (lt_irrefl _)
          · linarith [rhoVec_strictAnti hgt]
      have hord' : signedPermRho w.1 (u.1.absPerm i) < signedPermRho w.1 (u.1.absPerm j) ↔
          rhoVec n (u.1.absPerm i) < rhoVec n (u.1.absPerm j) := by
        constructor
        · intro h
          rcases lt_trichotomy (u.1.absPerm j) (u.1.absPerm i) with hlt | heq | hgt
          · exact rhoVec_strictAnti hlt
          · rw [heq] at h; exact absurd h (lt_irrefl _)
          · linarith [hR _ _ hgt hui]
        · intro h
          rcases lt_trichotomy (u.1.absPerm j) (u.1.absPerm i) with hlt | heq | hgt
          · exact hR _ _ hlt huj
          · rw [heq] at h; exact absurd h (lt_irrefl _)
          · linarith [rhoVec_strictAnti hgt]
      have hui' : signedPermRho u.1 i = sgnR (u.1.isNeg i) * rhoVec n (u.1.absPerm i) := rfl
      have huj' : signedPermRho u.1 j = sgnR (u.1.isNeg j) * rhoVec n (u.1.absPerm j) := rfl
      rw [hui', huj']
      cases hni : u.1.isNeg i <;> cases hnj : u.1.isNeg j <;> simp only [sgnR_false, sgnR_true, one_mul, neg_one_mul]
      · exact ⟨hord', ⟨fun h => by linarith, fun h => by linarith⟩⟩
      · exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
          ⟨fun h => by linarith [hord'.mp (by linarith)],
           fun h => by linarith [hord'.mpr (by linarith)]⟩⟩
      · exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
          ⟨fun h => by linarith [hord.mp (by linarith)],
           fun h => by linarith [hord.mpr (by linarith)]⟩⟩
      · exact ⟨⟨fun h => by linarith [hord.mp (by linarith)],
           fun h => by linarith [hord.mpr (by linarith)]⟩,
          ⟨fun h => by linarith, fun h => by linarith⟩⟩
    -- First show `invRoots u.1 ⊆ {α | zWeight n k α = 0}`!
    have hu_sub : ∀ α ∈ invRoots u.1, zWeight n k α = 0 := by
      intro α hα
      rw [mem_invRoots_iff] at hα
      cases α with
      | short i =>
        rw [vecDot_rootVec_short, signedPermRho_lt_zero_iff] at hα
        have hi : n - k ≤ i.1 := by
          by_contra h
          have hfalse := (huL i (by omega)).1
          rw [hα] at hfalse
          exact Bool.noConfusion hfalse
        simp only [zWeight]; split_ifs <;> first | rfl | omega
      | diff i j hij =>
        rw [vecDot_rootVec_diff] at hα
        simp only [zWeight]; split_ifs with h
        · exfalso
          have hui := huL i h.1
          have huj := huR j h.2
          have hri : signedPermRho u.1 i = rhoVec n (u.1.absPerm i) := by
            simp [signedPermRho, hui.1]
          have hgt : rhoVec n (u.1.absPerm j) < rhoVec n (u.1.absPerm i) :=
            rhoVec_strictAnti (show u.1.absPerm i < u.1.absPerm j by
              show (u.1.absPerm i).1 < (u.1.absPerm j).1; omega)
          have hle : signedPermRho u.1 j ≤ rhoVec n (u.1.absPerm j) := by
            rw [← abs_signedPermRho u.1 j]; exact le_abs_self _
          linarith
        · rfl
      | sum i j hij =>
        rw [vecDot_rootVec_sum] at hα
        simp only [zWeight]
        by_cases hi : i.1 < n - k
        · exfalso
          have hui := huL i hi
          have hri : signedPermRho u.1 i = rhoVec n (u.1.absPerm i) := by
            simp [signedPermRho, hui.1]
          by_cases hj : j.1 < n - k
          · have hrj : signedPermRho u.1 j = rhoVec n (u.1.absPerm j) := by
              simp [signedPermRho, (huL j hj).1]
            linarith [rhoVec_pos (u.1.absPerm i), rhoVec_pos (u.1.absPerm j)]
          · have huj := huR j (by omega)
            have hgt : rhoVec n (u.1.absPerm j) < rhoVec n (u.1.absPerm i) :=
              rhoVec_strictAnti (show u.1.absPerm i < u.1.absPerm j by
                show (u.1.absPerm i).1 < (u.1.absPerm j).1; omega)
            have hge : -rhoVec n (u.1.absPerm j) ≤ signedPermRho u.1 j := by
              rw [← abs_signedPermRho u.1 j]; exact neg_abs_le _
            linarith
        · have hj : ¬(j.1 < n - k) := by have : i.1 < j.1 := hij; omega
          simp [hi, hj]
    ext α
    simp only [Finset.mem_filter, mem_invRoots_iff]
    constructor
    · rintro ⟨hlt, hz⟩
      cases α with
      | short i =>
        rw [vecDot_rootVec_short] at hlt ⊢
        have hi : n - k ≤ i.1 := by simp only [zWeight] at hz; split_ifs at hz; omega
        rw [signedPermRho_mul] at hlt
        have hwi : 0 < signedPermRho w.1 (u.1.absPerm i) := hPos _ (huR i hi)
        rw [signedPermRho_lt_zero_iff]
        cases hn : u.1.isNeg i
        · simp [hn, sgnR] at hlt; linarith
        · rfl
      | diff i j hij =>
        rw [vecDot_rootVec_diff] at hlt ⊢
        by_cases hi : i.1 < n - k
        · have hj : j.1 < n - k := by simp only [zWeight] at hz; split_ifs at hz; omega
          rw [signedPermRho_mul, signedPermRho_mul, (huL i hi).1, (huL j hj).1, sgnR_false,
            one_mul, one_mul] at hlt
          have hlt' : u.1.absPerm j < u.1.absPerm i := by
            rcases lt_trichotomy (u.1.absPerm i) (u.1.absPerm j) with h | h | h
            · linarith [hL _ _ h (huL j hj).2]
            · exact absurd (u.1.absPerm.injective h) (ne_of_lt hij)
            · exact h
          simp only [signedPermRho, (huL i hi).1, (huL j hj).1, sgnR_false, one_mul]
          linarith [rhoVec_strictAnti hlt']
        · have hj : n - k ≤ j.1 := by have : i.1 < j.1 := hij; omega
          have := (hcomp_R i j (by omega) hj).1.mp (by linarith)
          linarith
      | sum i j hij =>
        rw [vecDot_rootVec_sum] at hlt ⊢
        have hi : n - k ≤ i.1 := by
          simp only [zWeight] at hz
          by_contra h
          have h' : i.1 < n - k := by omega
          simp [h'] at hz
        have hj : n - k ≤ j.1 := by have : i.1 < j.1 := hij; omega
        exact (hcomp_R i j hi hj).2.mp hlt
    · intro hlt
      have hz := hu_sub α (mem_invRoots_iff.mpr hlt)
      refine ⟨?_, hz⟩
      cases α with
      | short i =>
        rw [vecDot_rootVec_short] at hlt ⊢
        have hi : n - k ≤ i.1 := by simp only [zWeight] at hz; split_ifs at hz; omega
        rw [signedPermRho_lt_zero_iff] at hlt
        rw [signedPermRho_mul, hlt, sgnR_true, neg_one_mul]
        linarith [hPos _ (huR i hi)]
      | diff i j hij =>
        rw [vecDot_rootVec_diff] at hlt ⊢
        by_cases hi : i.1 < n - k
        · have hj : j.1 < n - k := by simp only [zWeight] at hz; split_ifs at hz; omega
          simp only [signedPermRho, (huL i hi).1, (huL j hj).1, sgnR_false, one_mul] at hlt
          have hlt' : u.1.absPerm j < u.1.absPerm i := by
            rcases lt_trichotomy (u.1.absPerm i) (u.1.absPerm j) with h | h | h
            · linarith [rhoVec_strictAnti h]
            · exact absurd (u.1.absPerm.injective h) (ne_of_lt hij)
            · exact h
          rw [signedPermRho_mul, signedPermRho_mul, (huL i hi).1, (huL j hj).1, sgnR_false,
            one_mul, one_mul]
          linarith [hL _ _ hlt' (huL i hi).2]
        · have hj : n - k ≤ j.1 := by have : i.1 < j.1 := hij; omega
          have := (hcomp_R i j (by omega) hj).1.mpr (by linarith)
          linarith
      | sum i j hij =>
        rw [vecDot_rootVec_sum] at hlt ⊢
        have hi : n - k ≤ i.1 := by
          simp only [zWeight] at hz
          by_contra h
          have h' : i.1 < n - k := by omega
          simp [h'] at hz
        have hj : n - k ≤ j.1 := by have : i.1 < j.1 := hij; omega
        exact (hcomp_R i j hi hj).2.mpr hlt
  -- Now prove `((invRoots (w * u)).filter (0 < zWeight)).card = (invRoots w).card` via explicit bijection on `PhiU`!
  have hwu_U : ((invRoots (w.1 * u.1)).filter (fun α => 0 < zWeight n k α)).card =
      (invRoots w.1).card := by
    have ⟨huL, huR⟩ := u.2
    have hdiff_mem : ∀ {i j : Fin n} {hij : i < j},
        0 < zWeight n k (PosRoot.diff i j hij) → i.1 < n - k ∧ n - k ≤ j.1 := by
      intro i j hij hα
      dsimp only [zWeight] at hα
      split_ifs at hα with hc
      · exact hc
      · omega
    let φ : PhiU n k → PhiU n k := fun ⟨α, hα⟩ =>
      match α, hα with
      | .short i, hα =>
        ⟨.short (u.1.absPerm i), by
          have hi : i.1 < n - k := by simp only [zWeight] at hα; split_ifs at hα <;> omega
          simp only [zWeight, (huL i hi).2, ↓reduceIte]; omega⟩
      | .diff i j hij, hα =>
        have hi : i.1 < n - k := (hdiff_mem hα).1
        have hj : n - k ≤ j.1 := (hdiff_mem hα).2
        have hlt : u.1.absPerm i < u.1.absPerm j := by
          show (u.1.absPerm i).1 < (u.1.absPerm j).1; have := (huL i hi).2; have := huR j hj; omega
        if u.1.isNeg j then
          ⟨.sum (u.1.absPerm i) (u.1.absPerm j) hlt, by
            simp only [zWeight, (huL i hi).2, ↓reduceIte]; omega⟩
        else
          ⟨.diff (u.1.absPerm i) (u.1.absPerm j) hlt, by
            simp only [zWeight, (huL i hi).2, huR j hj, and_self, ↓reduceIte]; omega⟩
      | .sum i j hij, hα =>
        have hi : i.1 < n - k := by
          simp only [zWeight] at hα
          by_contra h; have hj : ¬(j.1 < n - k) := by have : i.1 < j.1 := hij; omega
          simp [h, hj] at hα
        if hj : j.1 < n - k then
          if hord : u.1.absPerm i < u.1.absPerm j then
            ⟨.sum (u.1.absPerm i) (u.1.absPerm j) hord, by
              simp only [zWeight, (huL i hi).2, ↓reduceIte]; omega⟩
          else
            have hord' : u.1.absPerm j < u.1.absPerm i :=
              lt_of_le_of_ne (not_lt.mp hord) (fun h => ne_of_lt hij (u.1.absPerm.injective h.symm))
            ⟨.sum (u.1.absPerm j) (u.1.absPerm i) hord', by
              simp only [zWeight, (huL j hj).2, ↓reduceIte]; omega⟩
        else
          have hj' : n - k ≤ j.1 := by omega
          have hlt : u.1.absPerm i < u.1.absPerm j := by
            show (u.1.absPerm i).1 < (u.1.absPerm j).1; have := (huL i hi).2; have := huR j hj'; omega
          if u.1.isNeg j then
            ⟨.diff (u.1.absPerm i) (u.1.absPerm j) hlt, by
              simp only [zWeight, (huL i hi).2, huR j hj', and_self, ↓reduceIte]; omega⟩
          else
            ⟨.sum (u.1.absPerm i) (u.1.absPerm j) hlt, by
              simp only [zWeight, (huL i hi).2, ↓reduceIte]; omega⟩
    have hφ_dot : ∀ a : PhiU n k,
        vecDot (rootVec (φ a).1) (signedPermRho w.1) =
        vecDot (rootVec a.1) (signedPermRho (w.1 * u.1)) := by
      rintro ⟨α, hα⟩
      cases α with
      | short i =>
        have hi : i.1 < n - k := by simp only [zWeight] at hα; split_ifs at hα <;> omega
        simp only [φ, vecDot_rootVec_short, signedPermRho_mul, (huL i hi).1, sgnR_false, one_mul]
      | diff i j hij =>
        have hi : i.1 < n - k := (hdiff_mem hα).1
        simp only [φ]
        cases hnj : u.1.isNeg j
        · simp only [Bool.false_eq_true, ↓reduceIte, vecDot_rootVec_diff, signedPermRho_mul,
            (huL i hi).1, hnj, sgnR_false, one_mul]
        · simp only [↓reduceIte, vecDot_rootVec_sum, vecDot_rootVec_diff, signedPermRho_mul,
            (huL i hi).1, hnj, sgnR_false, sgnR_true, one_mul, neg_one_mul, sub_neg_eq_add]
      | sum i j hij =>
        have hi : i.1 < n - k := by
          simp only [zWeight] at hα
          by_contra h; have hj : ¬(j.1 < n - k) := by have : i.1 < j.1 := hij; omega
          simp [h, hj] at hα
        simp only [φ]
        by_cases hj : j.1 < n - k
        · simp only [hj, ↓reduceDIte]
          by_cases hord : u.1.absPerm i < u.1.absPerm j
          · simp only [hord, ↓reduceDIte, vecDot_rootVec_sum, signedPermRho_mul,
              (huL i hi).1, (huL j hj).1, sgnR_false, one_mul]
          · simp only [hord, ↓reduceDIte, vecDot_rootVec_sum, signedPermRho_mul,
              (huL i hi).1, (huL j hj).1, sgnR_false, one_mul, add_comm]
        · simp only [hj, ↓reduceDIte]
          cases hnj : u.1.isNeg j
          · simp only [Bool.false_eq_true, ↓reduceIte, vecDot_rootVec_sum, signedPermRho_mul,
              (huL i hi).1, hnj, sgnR_false, one_mul]
          · simp only [↓reduceIte, vecDot_rootVec_diff, vecDot_rootVec_sum, signedPermRho_mul,
              (huL i hi).1, hnj, sgnR_false, sgnR_true, one_mul, neg_one_mul, sub_eq_add_neg]
    have hφ_inj : Function.Injective φ := by
      rintro ⟨α₁, hα₁⟩ ⟨α₂, hα₂⟩ h
      have hval := congrArg Subtype.val h
      cases α₁ with
      | short i₁ =>
        cases α₂ with
        | short i₂ =>
          simp only [φ] at hval; injection hval with hi
          exact Subtype.ext (congrArg PosRoot.short (u.1.absPerm.injective hi))
        | diff i₂ j₂ hij₂ =>
          simp only [φ, apply_ite Subtype.val] at hval; split_ifs at hval
        | sum i₂ j₂ hij₂ =>
          simp only [φ, apply_ite Subtype.val, apply_dite Subtype.val] at hval
          split_ifs at hval
      | diff i₁ j₁ hij₁ =>
        have hi₁ : i₁.1 < n - k := (hdiff_mem hα₁).1
        have hj₁ : n - k ≤ j₁.1 := (hdiff_mem hα₁).2
        cases α₂ with
        | short i₂ =>
          simp only [φ, apply_ite Subtype.val] at hval; split_ifs at hval
        | diff i₂ j₂ hij₂ =>
          simp only [φ, apply_ite Subtype.val] at hval
          by_cases hn1 : u.1.isNeg j₁ = true <;> by_cases hn2 : u.1.isNeg j₂ = true
          · simp only [hn1, hn2, ↓reduceIte] at hval
            injection hval with hi hj
            have := u.1.absPerm.injective hi; have := u.1.absPerm.injective hj
            subst this; subst ‹i₁ = i₂›; rfl
          · simp only [hn1, hn2, ↓reduceIte] at hval; exact nomatch hval
          · simp only [hn1, hn2, ↓reduceIte] at hval; exact nomatch hval
          · simp only [hn1, hn2] at hval
            injection hval with hi hj
            have := u.1.absPerm.injective hi; have := u.1.absPerm.injective hj
            subst this; subst ‹i₁ = i₂›; rfl
        | sum i₂ j₂ hij₂ =>
          simp only [φ, apply_ite Subtype.val, apply_dite Subtype.val] at hval
          by_cases hn1 : u.1.isNeg j₁ = true <;> by_cases hj₂ : j₂.1 < n - k
          · simp only [hn1, hj₂, ↓reduceIte, ↓reduceDIte] at hval
            by_cases ho2 : u.1.absPerm i₂ < u.1.absPerm j₂
            · simp only [ho2, ↓reduceDIte] at hval
              injection hval with _ hj
              have h1 := huR j₁ hj₁; have h2 := (huL j₂ hj₂).2; rw [hj] at h1; omega
            · simp only [ho2, ↓reduceDIte] at hval
              injection hval with _ hj
              have hi₂ : i₂.1 < n - k := by have : i₂.1 < j₂.1 := hij₂; omega
              have h1 := huR j₁ hj₁; have h2 := (huL i₂ hi₂).2; rw [hj] at h1; omega
          · simp only [hn1, hj₂, ↓reduceIte, ↓reduceDIte] at hval
            by_cases hn2 : u.1.isNeg j₂ = true
            · simp only [hn2, ↓reduceIte] at hval; exact nomatch hval
            · simp only [hn2] at hval
              injection hval with _ hj
              have hjeq := u.1.absPerm.injective hj
              subst hjeq; exact absurd hn1 hn2
          · simp only [hn1, hj₂, ↓reduceDIte] at hval
            by_cases ho2 : u.1.absPerm i₂ < u.1.absPerm j₂
            · simp only [ho2, ↓reduceDIte] at hval; exact nomatch hval
            · simp only [ho2, ↓reduceDIte] at hval; exact nomatch hval
          · simp only [hn1, hj₂, ↓reduceDIte] at hval
            by_cases hn2 : u.1.isNeg j₂ = true
            · simp only [hn2, ↓reduceIte] at hval
              injection hval with _ hj
              have hjeq := u.1.absPerm.injective hj
              subst hjeq; exact absurd hn2 hn1
            · simp only [hn2] at hval; exact nomatch hval
      | sum i₁ j₁ hij₁ =>
        have hi₁ : i₁.1 < n - k := by
          simp only [zWeight] at hα₁; by_contra h
          have : ¬(j₁.1 < n - k) := by have : i₁.1 < j₁.1 := hij₁; omega
          simp [h, this] at hα₁
        cases α₂ with
        | short i₂ =>
          simp only [φ, apply_ite Subtype.val, apply_dite Subtype.val] at hval
          split_ifs at hval
        | diff i₂ j₂ hij₂ =>
          have hj₂ : n - k ≤ j₂.1 := (hdiff_mem hα₂).2
          simp only [φ, apply_ite Subtype.val, apply_dite Subtype.val] at hval
          by_cases hj₁ : j₁.1 < n - k <;> by_cases hn2 : u.1.isNeg j₂ = true
          · simp only [hj₁, hn2, ↓reduceDIte, ↓reduceIte] at hval
            by_cases ho1 : u.1.absPerm i₁ < u.1.absPerm j₁
            · simp only [ho1, ↓reduceDIte] at hval
              injection hval with _ hj
              have h1 := huR j₂ hj₂; have h2 := (huL j₁ hj₁).2; rw [← hj] at h1; omega
            · simp only [ho1, ↓reduceDIte] at hval
              injection hval with _ hj
              have h1 := huR j₂ hj₂; have h2 := (huL i₁ hi₁).2; rw [← hj] at h1; omega
          · simp only [hj₁, hn2, ↓reduceDIte] at hval
            by_cases ho1 : u.1.absPerm i₁ < u.1.absPerm j₁
            · simp only [ho1, ↓reduceDIte] at hval; exact nomatch hval
            · simp only [ho1, ↓reduceDIte] at hval; exact nomatch hval
          · simp only [hj₁, hn2, ↓reduceDIte, ↓reduceIte] at hval
            by_cases hn1 : u.1.isNeg j₁ = true
            · simp only [hn1, ↓reduceIte] at hval; exact nomatch hval
            · simp only [hn1] at hval
              injection hval with _ hj
              have hjeq := u.1.absPerm.injective hj
              subst hjeq; exact absurd hn2 hn1
          · simp only [hj₁, hn2, ↓reduceDIte] at hval
            by_cases hn1 : u.1.isNeg j₁ = true
            · simp only [hn1, ↓reduceIte] at hval
              injection hval with _ hj
              have hjeq := u.1.absPerm.injective hj
              subst hjeq; exact absurd hn1 hn2
            · simp only [hn1] at hval; exact nomatch hval
        | sum i₂ j₂ hij₂ =>
          have hi₂ : i₂.1 < n - k := by
            simp only [zWeight] at hα₂; by_contra h
            have : ¬(j₂.1 < n - k) := by have : i₂.1 < j₂.1 := hij₂; omega
            simp [h, this] at hα₂
          simp only [φ, apply_ite Subtype.val, apply_dite Subtype.val] at hval
          by_cases hj₁ : j₁.1 < n - k <;> by_cases hj₂ : j₂.1 < n - k
          · simp only [hj₁, hj₂, ↓reduceDIte] at hval
            by_cases ho1 : u.1.absPerm i₁ < u.1.absPerm j₁ <;>
              by_cases ho2 : u.1.absPerm i₂ < u.1.absPerm j₂
            · simp only [ho1, ho2, ↓reduceDIte] at hval
              injection hval with hi hj
              have := u.1.absPerm.injective hi; have := u.1.absPerm.injective hj
              subst this; subst ‹i₁ = i₂›; rfl
            · simp only [ho1, ho2, ↓reduceDIte] at hval
              injection hval with hi hj
              have h1 := u.1.absPerm.injective hi; have h2 := u.1.absPerm.injective hj
              subst h1; subst h2; exact absurd hij₁ (lt_asymm hij₂)
            · simp only [ho1, ho2, ↓reduceDIte] at hval
              injection hval with hi hj
              have h1 := u.1.absPerm.injective hi; have h2 := u.1.absPerm.injective hj
              subst h1; subst h2; exact absurd hij₁ (lt_asymm hij₂)
            · simp only [ho1, ho2, ↓reduceDIte] at hval
              injection hval with hj hi
              have := u.1.absPerm.injective hi; have := u.1.absPerm.injective hj
              subst this; subst ‹i₁ = i₂›; rfl
          · simp only [hj₁, hj₂, ↓reduceDIte] at hval
            by_cases ho1 : u.1.absPerm i₁ < u.1.absPerm j₁ <;> by_cases hn2 : u.1.isNeg j₂ = true
            · simp only [ho1, hn2, ↓reduceDIte, ↓reduceIte] at hval; exact nomatch hval
            · simp only [ho1, hn2, ↓reduceDIte] at hval
              injection hval with _ hj
              have h1 := huR j₂ (by omega); have h2 := (huL j₁ hj₁).2; rw [← hj] at h1; omega
            · simp only [ho1, hn2, ↓reduceDIte, ↓reduceIte] at hval; exact nomatch hval
            · simp only [ho1, hn2, ↓reduceDIte] at hval
              injection hval with _ hj
              have h1 := huR j₂ (by omega); have h2 := (huL i₁ hi₁).2; rw [← hj] at h1; omega
          · simp only [hj₁, hj₂, ↓reduceDIte] at hval
            by_cases hn1 : u.1.isNeg j₁ = true <;> by_cases ho2 : u.1.absPerm i₂ < u.1.absPerm j₂
            · simp only [hn1, ho2, ↓reduceDIte, ↓reduceIte] at hval; exact nomatch hval
            · simp only [hn1, ho2, ↓reduceDIte, ↓reduceIte] at hval; exact nomatch hval
            · simp only [hn1, ho2, ↓reduceDIte] at hval
              injection hval with _ hj
              have h1 := huR j₁ (by omega); have h2 := (huL j₂ hj₂).2; rw [hj] at h1; omega
            · simp only [hn1, ho2, ↓reduceDIte] at hval
              injection hval with _ hj
              have h1 := huR j₁ (by omega); have h2 := (huL i₂ hi₂).2; rw [hj] at h1; omega
          · simp only [hj₁, hj₂, ↓reduceDIte] at hval
            by_cases hn1 : u.1.isNeg j₁ = true <;> by_cases hn2 : u.1.isNeg j₂ = true
            · simp only [hn1, hn2, ↓reduceIte] at hval
              injection hval with hi hj
              have := u.1.absPerm.injective hi; have := u.1.absPerm.injective hj
              subst this; subst ‹i₁ = i₂›; rfl
            · simp only [hn1, hn2, ↓reduceIte] at hval; exact nomatch hval
            · simp only [hn1, hn2, ↓reduceIte] at hval; exact nomatch hval
            · simp only [hn1, hn2] at hval
              injection hval with hi hj
              have := u.1.absPerm.injective hi; have := u.1.absPerm.injective hj
              subst this; subst ‹i₁ = i₂›; rfl
    have hφ_bij : Function.Bijective φ := Finite.injective_iff_bijective.mp hφ_inj
    rw [← card_phiW_eq_card_invRoots w]
    refine Finset.card_bij (fun α hα => φ ⟨α, (Finset.mem_filter.mp hα).2⟩) ?_ ?_ ?_
    · intro α hα
      have hα' := Finset.mem_filter.mp hα
      rw [mem_phiW_iff, hφ_dot ⟨α, hα'.2⟩]
      exact mem_invRoots_iff.mp hα'.1
    · intro α₁ hα₁ α₂ hα₂ h
      exact congrArg Subtype.val (hφ_inj (a₁ := ⟨α₁, (Finset.mem_filter.mp hα₁).2⟩)
        (a₂ := ⟨α₂, (Finset.mem_filter.mp hα₂).2⟩) h)
    · intro b hb
      obtain ⟨a, ha⟩ := hφ_bij.2 b
      refine ⟨a.1, ?_, ha⟩
      simp only [Finset.mem_filter, mem_invRoots_iff]
      refine ⟨?_, a.2⟩
      rw [← hφ_dot a, ha]; exact mem_phiW_iff.mp hb
  -- Combine `PhiU` and `PhiJ` parts of `invRoots (w * u)`!
  have hpart : invRoots (w.1 * u.1) =
      (invRoots (w.1 * u.1)).filter (fun α => 0 < zWeight n k α) ∪
      (invRoots (w.1 * u.1)).filter (fun α => zWeight n k α = 0) := by
    ext α; simp only [Finset.mem_union, Finset.mem_filter]; constructor
    · intro h; by_cases hz : zWeight n k α = 0
      · exact Or.inr ⟨h, hz⟩
      · exact Or.inl ⟨h, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint ((invRoots (w.1 * u.1)).filter (fun α => 0 < zWeight n k α))
      ((invRoots (w.1 * u.1)).filter (fun α => zWeight n k α = 0)) := by
    rw [Finset.disjoint_left]; intro α h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  rw [hpart, Finset.card_union_of_disjoint hdisj, hwu_U, hwu_J]

/-- Parabolic factorization bijection `MinCosetRep n k × LeviPerm n k ≃ SignedPerm n`. -/
noncomputable def parabolicEquiv (n k : ℕ) :
    MinCosetRep n k × LeviPerm n k ≃ SignedPerm n := by
  classical
  have hinj : Function.Injective (fun p : MinCosetRep n k × LeviPerm n k => p.1.1 * p.2.1) := by
    rintro ⟨⟨w₁, hw₁⟩, ⟨u₁, hu₁⟩⟩ ⟨⟨w₂, hw₂⟩, ⟨u₂, hu₂⟩⟩ h
    have hL1 := (isMinimalCosetRep_iff w₁).mp hw₁
    have hL2 := (isMinimalCosetRep_iff w₂).mp hw₂
    -- First show `u₁ = u₂` by comparing sorted values on `[0, m)` and `[m, n)`!
    have hrho : ∀ i : Fin n,
        sgnR (u₁.isNeg i) * signedPermRho w₁ (u₁.absPerm i) =
        sgnR (u₂.isNeg i) * signedPermRho w₂ (u₂.absPerm i) := by
      intro i
      dsimp only at h
      rw [← signedPermRho_mul, ← signedPermRho_mul, h]
    -- On `[m, n)`, signs match immediately because `signedPermRho w₁ > 0` and `signedPermRho w₂ > 0`:
    have hneg : u₁.isNeg = u₂.isNeg := by
      ext i
      by_cases hi : i.1 < n - k
      · rw [(hu₁.1 i hi).1, (hu₂.1 i hi).1]
      · have h1 := hL1.2.1 (u₁.absPerm i) (hu₁.2 i (by omega))
        have h2 := hL2.2.1 (u₂.absPerm i) (hu₂.2 i (by omega))
        have hi' := hrho i
        cases h1b : u₁.isNeg i <;> cases h2b : u₂.isNeg i <;> simp [h1b, h2b, sgnR] at hi' <;>
          try rfl
        all_goals linarith
    -- Show the set of values `{signedPermRho w₁ j | j < m} = {signedPermRho w₂ j | j < m}`
    -- and `{signedPermRho w₁ j | j ≥ m} = {signedPermRho w₂ j | j ≥ m}`:
    have hsetL : ∀ j : Fin n, j.1 < n - k →
        ∃ j' : Fin n, j'.1 < n - k ∧ signedPermRho w₁ j = signedPermRho w₂ j' := by
      intro j hj
      let i := u₁.absPerm.symm j
      have hi : i.1 < n - k := by
        by_contra hge
        have := hu₁.2 i (by omega)
        simp only [i, Equiv.apply_symm_apply] at this; omega
      refine ⟨u₂.absPerm i, (hu₂.1 i hi).2, ?_⟩
      have := hrho i
      simp only [i, Equiv.apply_symm_apply, (hu₁.1 i hi).1, (hu₂.1 i hi).1, sgnR_false,
        one_mul] at this
      exact this
    have hsetR : ∀ j : Fin n, n - k ≤ j.1 →
        ∃ j' : Fin n, n - k ≤ j'.1 ∧ signedPermRho w₁ j = signedPermRho w₂ j' := by
      intro j hj
      let i := u₁.absPerm.symm j
      have hi : n - k ≤ i.1 := by
        by_contra hlt
        have := (hu₁.1 i (by omega)).2
        simp only [i, Equiv.apply_symm_apply] at this; omega
      refine ⟨u₂.absPerm i, hu₂.2 i hi, ?_⟩
      have hi' := hrho i
      rw [hneg] at hi'
      simp only [i, Equiv.apply_symm_apply] at hi'
      have hne : sgnR (u₂.isNeg i) ≠ 0 := by cases u₂.isNeg i <;> norm_num [sgnR]
      exact mul_left_cancel₀ hne hi'
    -- Strictly decreasing sequences with the same set of values are equal!
    have hstrict_eq : ∀ (P : Fin n → Prop) [DecidablePred P] (f g : Fin n → ℝ),
        (∀ a b, P a → P b → a < b → f b < f a) →
        (∀ a b, P a → P b → a < b → g b < g a) →
        (∀ a, P a → ∃ b, P b ∧ f a = g b) →
        ∀ a, P a → f a = g a := by
      intro P _ f g hf hg himg
      have hfinj : Set.InjOn f {a | P a} := fun a ha b hb hab => by
        rcases lt_trichotomy a b with h | h | h
        · exact absurd hab (ne_of_gt (hf a b ha hb h))
        · exact h
        · exact absurd hab (ne_of_lt (hf b a hb ha h))
      have hginj : Set.InjOn g {a | P a} := fun a ha b hb hab => by
        rcases lt_trichotomy a b with h | h | h
        · exact absurd hab (ne_of_gt (hg a b ha hb h))
        · exact h
        · exact absurd hab (ne_of_lt (hg b a hb ha h))
      let s := (Finset.univ : Finset (Fin n)).filter P
      have hsub : s.image f ⊆ s.image g := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rcases himg a ha with ⟨b, hb, hab⟩
        exact Finset.mem_image.mpr ⟨b, by simp [s, hb], hab.symm⟩
      have hcard_eq : (s.image f).card = (s.image g).card := by
        rw [Finset.card_image_of_injOn (s := s) (f := f) (fun a ha b hb h =>
              hfinj (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
                (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2 h),
            Finset.card_image_of_injOn (s := s) (f := g) (fun a ha b hb h =>
              hginj (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
                (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2 h)]
      have hset_eq : s.image f = s.image g := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      -- Both `f` and `g` strictly decrease on `s`, so for any `a ∈ s`, `#{b ∈ s | f a < f b} = #{b ∈ s | b < a} = #{b ∈ s | g a < g b}`!
      intro a ha
      have hcnt : ∀ (hfun : Fin n → ℝ), (∀ x y, P x → P y → x < y → hfun y < hfun x) →
          ∀ x ∈ s, ((s.image hfun).filter (fun y => hfun x < y)).card = (s.filter (fun z => z < x)).card := by
        intro hfun hanti x hx
        refine Finset.card_bij (fun y hy => Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hy).1)) ?_ ?_ ?_
        · intro y hy
          have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hy).1)
          have hgt : hfun x < y := (Finset.mem_filter.mp hy).2
          rw [← hspec.2] at hgt
          simp only [Finset.mem_filter]
          refine ⟨hspec.1, ?_⟩
          rcases lt_trichotomy (Classical.choose _) x with h | h | h
          · exact h
          · rw [h] at hgt; exact absurd hgt (lt_irrefl _)
          · exfalso; linarith [hanti _ _ (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hspec.1).2 h]
        · intro y₁ hy₁ y₂ hy₂ heq
          have hs1 := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hy₁).1)
          have hs2 := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hy₂).1)
          rw [← hs1.2, ← hs2.2, heq]
        · intro z hz
          simp only [Finset.mem_filter] at hz
          have hlt : hfun x < hfun z := hanti z x (Finset.mem_filter.mp hz.1).2 (Finset.mem_filter.mp hx).2 hz.2
          refine ⟨hfun z, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem hfun hz.1, hlt⟩, ?_⟩
          have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem hfun hz.1))
          have hfinj' : Set.InjOn hfun {a | P a} := fun u hu v hv huv => by
            rcases lt_trichotomy u v with h | h | h
            · exact absurd huv (ne_of_gt (hanti u v hu hv h))
            · exact h
            · exact absurd huv (ne_of_lt (hanti v u hv hu h))
          exact hfinj' (Finset.mem_filter.mp hspec.1).2 (Finset.mem_filter.mp hz.1).2 hspec.2
      have ha_s : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
      have h1 := hcnt f hf a ha_s
      have h2 := hcnt g hg a ha_s
      rw [hset_eq] at h1
      have hcard_f : ((s.image g).filter (fun y => f a < y)).card =
          ((s.image g).filter (fun y => g a < y)).card := h1.trans h2.symm
      have hfa_mem : f a ∈ s.image g := hset_eq ▸ Finset.mem_image_of_mem f ha_s
      have hga_mem : g a ∈ s.image g := Finset.mem_image_of_mem g ha_s
      rcases lt_trichotomy (f a) (g a) with hlt | heq | hgt
      · exfalso
        have hss : (s.image g).filter (fun y => g a < y) ⊂ (s.image g).filter (fun y => f a < y) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun y hy => by simp only [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, lt_trans hlt hy.2⟩, ?_⟩
          intro he
          have : g a ∈ (s.image g).filter (fun y => g a < y) := by
            rw [he]; exact Finset.mem_filter.mpr ⟨hga_mem, hlt⟩
          exact lt_irrefl _ (Finset.mem_filter.mp this).2
        have := Finset.card_lt_card hss; omega
      · exact heq
      · exfalso
        have hss : (s.image g).filter (fun y => f a < y) ⊂ (s.image g).filter (fun y => g a < y) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun y hy => by simp only [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, lt_trans hgt hy.2⟩, ?_⟩
          intro he
          have : f a ∈ (s.image g).filter (fun y => f a < y) := by
            rw [he]; exact Finset.mem_filter.mpr ⟨hfa_mem, hgt⟩
          exact lt_irrefl _ (Finset.mem_filter.mp this).2
        have := Finset.card_lt_card hss; omega
    have hw_eq : w₁ = w₂ := by
      apply signedPermRho_injective
      ext a
      by_cases ha : a.1 < n - k
      · exact hstrict_eq (fun x : Fin n => x.1 < n - k) (signedPermRho w₁) (signedPermRho w₂)
          (fun x y _ hy hxy => hL1.1 x y hxy hy) (fun x y _ hy hxy => hL2.1 x y hxy hy) hsetL a ha
      · exact hstrict_eq (fun x : Fin n => n - k ≤ x.1) (signedPermRho w₁) (signedPermRho w₂)
          (fun x y hx _ hxy => hL1.2.2 x y hxy hx) (fun x y hx _ hxy => hL2.2.2 x y hxy hx) hsetR a (by omega)
    subst hw_eq
    have hu_abs : u₁.absPerm = u₂.absPerm := by
      ext i
      have hi := hrho i
      rw [hneg] at hi
      have hne : sgnR (u₂.isNeg i) ≠ 0 := by cases u₂.isNeg i <;> norm_num [sgnR]
      have hw := mul_left_cancel₀ hne hi
      have habs : |signedPermRho w₁ (u₁.absPerm i)| = |signedPermRho w₁ (u₂.absPerm i)| := congrArg abs hw
      rw [abs_signedPermRho, abs_signedPermRho] at habs
      exact congrArg Fin.val (w₁.absPerm.injective (rhoVec_injective habs))
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext (SignedPerm.ext hu_abs hneg))
  -- Also prove surjectivity: every `g : SignedPerm n` factors as `w * u`!
  have hsurj : Function.Surjective (fun p : MinCosetRep n k × LeviPerm n k => p.1.1 * p.2.1) := by
    intro g
    -- Sort the left block `[0, m)` by `-signedPermRho g` (descending) and right block `[m, n)` by `-|signedPermRho g|`!
    -- Build a total permutation `π : Equiv.Perm (Fin n)` preserving `[0, m)` and `[m, n)`!
    let key : Fin n → ℝ := fun i =>
      if i.1 < n - k then -signedPermRho g i else (2 * n : ℝ) - |signedPermRho g i|
    -- Wait: on `[0, m)`, `key i = -signedPermRho g i < n`; on `[m, n)`, `key i = 2n - |signedPermRho g i| > n`!
    -- So `Tuple.sort key` AUTOMATICALLY preserves `[0, m)` and `[m, n)`!!
    let π : Equiv.Perm (Fin n) := Tuple.sort key
    have hkey_lt : ∀ i : Fin n, i.1 < n - k → key i < (n : ℝ) := by
      intro i hi
      simp only [key, hi, ↓reduceIte]
      have h1 := abs_signedPermRho g i
      have h2 : rhoVec n (g.absPerm i) < (n : ℝ) := by
        unfold rhoVec; have : (0 : ℝ) ≤ (g.absPerm i).1 := Nat.cast_nonneg _; linarith
      linarith [neg_abs_le (signedPermRho g i)]
    have hkey_gt : ∀ i : Fin n, n - k ≤ i.1 → (n : ℝ) < key i := by
      intro i hi
      have hnot : ¬(i.1 < n - k) := by omega
      simp only [key, hnot, ↓reduceIte, abs_signedPermRho]
      unfold rhoVec; have : (0 : ℝ) ≤ (g.absPerm i).1 := Nat.cast_nonneg _; linarith
    have hπ_mono : Monotone (key ∘ π) := Tuple.monotone_sort key
    -- Check `π` preserves `[0, n - k)`!
    have hπ_L : ∀ i : Fin n, i.1 < n - k → (π i).1 < n - k := by
      -- Counting: every `j` with `(π j).1 < n - k` has `key (π j) < n < key (π l)` for `(π l).1 ≥ n - k`,
      -- so `j < l` by monotonicity! Thus the `min n (n - k) = n - k` indices with `(π j).1 < n - k` must be `{0, ..., n - k - 1}`!
      have hsep : ∀ a b : Fin n, (π a).1 < n - k → n - k ≤ (π b).1 → a < b := by
        intro a b ha hb
        by_contra hnot
        have hba : b ≤ a := not_lt.mp hnot
        have hle := hπ_mono hba
        simp only [Function.comp_apply] at hle
        linarith [hkey_lt (π a) ha, hkey_gt (π b) hb]
      intro i hi
      by_contra hge
      have hcard_lt : ((Finset.univ : Finset (Fin n)).filter (fun a => (π a).1 < n - k)).card ≤ i.1 := by
        have hsub : (Finset.univ : Finset (Fin n)).filter (fun a => (π a).1 < n - k) ⊆
            (Finset.univ : Finset (Fin n)).filter (fun a => a < i) := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          exact hsep a i ha (by omega)
        calc ((Finset.univ : Finset (Fin n)).filter (fun a => (π a).1 < n - k)).card
            ≤ ((Finset.univ : Finset (Fin n)).filter (fun a => a < i)).card := Finset.card_le_card hsub
          _ = i.1 := by
              have hbij : ((Finset.univ : Finset (Fin n)).filter (fun a => a < i)).card = (Finset.range i.1).card := by
                refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
                · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
                  exact Finset.mem_range.mpr ha
                · intro a₁ _ a₂ _ h; exact Fin.ext h
                · intro m hm; rw [Finset.mem_range] at hm
                  exact ⟨⟨m, by omega⟩, by simp; exact hm, rfl⟩
              rw [hbij, Finset.card_range]
      have hcard_eq : ((Finset.univ : Finset (Fin n)).filter (fun a => (π a).1 < n - k)).card =
          ((Finset.univ : Finset (Fin n)).filter (fun a => a.1 < n - k)).card := by
        refine Finset.card_bij (fun a _ => π a) ?_ ?_ ?_
        · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha
        · intro a₁ _ a₂ _ h; exact π.injective h
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          exact ⟨π.symm b, by simp [hb], by simp⟩
      have hcard_m : ((Finset.univ : Finset (Fin n)).filter (fun a => a.1 < n - k)).card = n - k := by
        have hbij : ((Finset.univ : Finset (Fin n)).filter (fun a => a.1 < n - k)).card =
            (Finset.range (n - k)).card := by
          refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
          · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            exact Finset.mem_range.mpr ha
          · intro a₁ _ a₂ _ h; exact Fin.ext h
          · intro m hm; rw [Finset.mem_range] at hm
            exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
        rw [hbij, Finset.card_range]
      omega
    have hπ_R : ∀ i : Fin n, n - k ≤ i.1 → n - k ≤ (π i).1 := by
      intro i hi
      by_contra hlt
      have hinv := hπ_L (π.symm i) (by
        by_contra hge
        have hsurj_L : ∀ b : Fin n, b.1 < n - k → (π.symm b).1 < n - k := by
          intro b hb
          let S := (Finset.univ : Finset (Fin n)).filter (fun a => a.1 < n - k)
          have himg : S.image π = S := Finset.eq_of_subset_of_card_le
            (fun y hy => by rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
                            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ_L a (Finset.mem_filter.mp ha).2⟩)
            (by rw [Finset.card_image_of_injective _ π.injective])
          have hbS : b ∈ S.image π := himg.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
          rcases Finset.mem_image.mp hbS with ⟨a, ha, hab⟩
          have : π.symm b = a := by rw [← hab, Equiv.symm_apply_apply]
          rw [this]; exact (Finset.mem_filter.mp ha).2
        have := hsurj_L (π i) (by omega)
        rw [Equiv.symm_apply_apply] at this; omega)
      rw [Equiv.apply_symm_apply] at hinv; omega
    -- Construct `u0 : LeviPerm n k` with `u0.absPerm = π.symm` and `u0.isNeg i = if i.1 < n - k then false else g.isNeg i`!
    let u0 : SignedPerm n := ⟨π.symm, fun i => if i.1 < n - k then false else g.isNeg i⟩
    have hu0 : IsLeviPerm n k u0 := by
      refine ⟨fun i hi => ⟨by simp [u0, hi], ?_⟩, fun i hi => ?_⟩
      · simp only [u0]; by_contra hge; have := hπ_R (π.symm i) (by omega); rw [Equiv.apply_symm_apply] at this; omega
      · simp only [u0]; by_contra hlt; have := hπ_L (π.symm i) (by omega); rw [Equiv.apply_symm_apply] at this; omega
    -- Construct `w0 := g * u0.inv`:
    let w0 : SignedPerm n := g * u0.inv
    have hwu_eq : w0 * u0 = g := by
      refine SignedPerm.ext ?_ ?_
      · change (g.absPerm * u0.absPerm⁻¹) * u0.absPerm = g.absPerm; simp [mul_assoc]
      · ext i
        change xor (xor (g.isNeg (u0.absPerm⁻¹ (u0.absPerm i)))
          (u0.isNeg (u0.absPerm⁻¹ (u0.absPerm i)))) (u0.isNeg i) = g.isNeg i
        simp
    have hw0_rho : ∀ j : Fin n, signedPermRho w0 j =
        if j.1 < n - k then signedPermRho g (π j) else |signedPermRho g (π j)| := by
      intro j
      have h1 := signedPermRho_mul w0 u0 (π j)
      rw [hwu_eq] at h1
      simp only [u0, Equiv.symm_apply_apply] at h1
      by_cases hj : j.1 < n - k
      · have hπj := hπ_L j hj
        simp only [hj, hπj, ↓reduceIte, sgnR_false, one_mul] at h1 ⊢
        exact h1.symm
      · have hπj := hπ_R j (by omega)
        have hnot : ¬((π j).1 < n - k) := by omega
        simp only [hj, hnot, ↓reduceIte] at h1 ⊢
        cases hgn : g.isNeg (π j)
        · simp only [hgn, sgnR_false, one_mul] at h1
          rw [← h1, abs_of_pos ((signedPermRho_pos_iff g (π j)).mpr hgn)]
        · simp only [hgn, sgnR_true, neg_one_mul] at h1
          have hneg' := (signedPermRho_lt_zero_iff g (π j)).mpr hgn
          rw [abs_of_neg hneg']; linarith
    have hw0 : IsMinimalCosetRep n k w0 := by
      rw [isMinimalCosetRep_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij hj
        have hi : i.1 < n - k := by have : i.1 < j.1 := hij; omega
        rw [hw0_rho i, hw0_rho j]; simp only [hi, hj, ↓reduceIte]
        have hle := hπ_mono (le_of_lt hij)
        simp only [Function.comp_apply, key, hπ_L i hi, hπ_L j hj, ↓reduceIte] at hle
        have hne : signedPermRho g (π i) ≠ signedPermRho g (π j) := by
          intro h
          have habs : |signedPermRho g (π i)| = |signedPermRho g (π j)| := congrArg abs h
          rw [abs_signedPermRho, abs_signedPermRho] at habs
          exact ne_of_lt hij (π.injective (g.absPerm.injective (rhoVec_injective habs)))
        exact lt_of_le_of_ne (by linarith) (Ne.symm hne)
      · intro i hi
        have hnot : ¬(i.1 < n - k) := by omega
        rw [hw0_rho i]; simp only [hnot, ↓reduceIte, abs_signedPermRho]
        exact rhoVec_pos _
      · intro i j hij hi
        have hj : n - k ≤ j.1 := by have : i.1 < j.1 := hij; omega
        have hni : ¬(i.1 < n - k) := by omega
        have hnj : ¬(j.1 < n - k) := by omega
        rw [hw0_rho i, hw0_rho j]; simp only [hni, hnj, ↓reduceIte]
        have hle := hπ_mono (le_of_lt hij)
        have hπi : ¬((π i).1 < n - k) := by have := hπ_R i hi; omega
        have hπj : ¬((π j).1 < n - k) := by have := hπ_R j hj; omega
        simp only [Function.comp_apply, key, hπi, hπj, ↓reduceIte] at hle
        have hne : |signedPermRho g (π i)| ≠ |signedPermRho g (π j)| := by
          rw [abs_signedPermRho, abs_signedPermRho]
          intro h
          exact ne_of_lt hij (π.injective (g.absPerm.injective (rhoVec_injective h)))
        exact lt_of_le_of_ne (by linarith) (Ne.symm hne)
    exact ⟨(⟨w0, hw0⟩, ⟨u0, hu0⟩), hwu_eq⟩
  exact Equiv.ofBijective _ ⟨hinj, hsurj⟩

/-! ### Poincaré polynomials of `S_m`, `B_n`, `W_J`, and `W^J` -/

/-- Order-preserving decomposition `Perm (Fin (m + 1)) ≃ Fin (m + 1) × Perm (Fin m)`
sending `(i, σ)` to the permutation mapping `0 ↦ i` and `j.succ ↦ i.succAbove (σ j)`. -/
private noncomputable def decomposeFinSuccSymm {m : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (Fin.cases i (fun j => i.succAbove (σ j)))
    (Finite.injective_iff_bijective.mp fun a b h => by
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ b => exact absurd h.symm (Fin.succAbove_ne i (σ b))
      | succ a =>
        cases b using Fin.cases with
        | zero => exact absurd h (Fin.succAbove_ne i (σ a))
        | succ b =>
          exact congrArg Fin.succ (σ.injective (Fin.succAbove_right_injective h)))

private lemma decomposeFinSuccSymm_zero {m : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    decomposeFinSuccSymm i σ 0 = i := rfl

private lemma decomposeFinSuccSymm_succ {m : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin m))
    (j : Fin m) : decomposeFinSuccSymm i σ j.succ = i.succAbove (σ j) := rfl

private noncomputable def decomposeFinSucc {m : ℕ} :
    Equiv.Perm (Fin (m + 1)) ≃ Fin (m + 1) × Equiv.Perm (Fin m) :=
  (Equiv.ofBijective (fun p : Fin (m + 1) × Equiv.Perm (Fin m) => decomposeFinSuccSymm p.1 p.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun ⟨i₁, σ₁⟩ ⟨i₂, σ₂⟩ h => by
        have hi : i₁ = i₂ := by
          have := congrArg (fun f : Equiv.Perm (Fin (m + 1)) => f 0) h
          exact this
        subst hi
        have hσ : σ₁ = σ₂ := by
          ext j
          have := congrArg (fun f : Equiv.Perm (Fin (m + 1)) => f j.succ) h
          exact congrArg Fin.val (Fin.succAbove_right_injective this)
        exact Prod.ext rfl hσ,
       by simp [Fintype.card_perm, Nat.factorial_succ]⟩)).symm

private lemma decomposeFinSucc_fst {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    (decomposeFinSucc π).1 = π 0 := by
  have h := congrArg (fun f : Equiv.Perm (Fin (m + 1)) => f 0)
    (decomposeFinSucc.symm_apply_apply π)
  exact h

private lemma decomposeFinSucc_apply_succ {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (j : Fin m) :
    π j.succ = (π 0).succAbove ((decomposeFinSucc π).2 j) := by
  have h := congrArg (fun f : Equiv.Perm (Fin (m + 1)) => f j.succ)
    (decomposeFinSucc.symm_apply_apply π)
  change (decomposeFinSuccSymm (decomposeFinSucc π).1 (decomposeFinSucc π).2) j.succ = π j.succ at h
  rw [decomposeFinSuccSymm_succ, decomposeFinSucc_fst] at h
  exact h.symm

/-- Inversion count of a permutation `π : Equiv.Perm (Fin m)`. -/
def permInv {m : ℕ} (π : Equiv.Perm (Fin m)) : ℕ :=
  ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2 ∧ π p.2 < π p.1)).card

/-- Poincaré polynomial of `S_m`: `∑_{π ∈ S_m} X^{inv(π)} = [m]!_X`. -/
lemma sum_perm_X_pow_inv (m : ℕ) :
    ∑ π : Equiv.Perm (Fin m), (X : Polynomial ℤ) ^ permInv π = qFactorial m := by
  induction m with
  | zero =>
    simp [qFactorial, permInv]
  | succ m ih =>
    have hinv : ∀ π : Equiv.Perm (Fin (m + 1)),
        permInv π = (π 0).1 + permInv (decomposeFinSucc π).2 := by
      intro π
      set p := decomposeFinSucc π
      have hdecomp : ∀ i : Fin m, π i.succ = (π 0).succAbove (p.2 i) :=
        decomposeFinSucc_apply_succ π
      let S := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter (fun q => q.1 < q.2 ∧ π q.2 < π q.1)
      let S0 := S.filter (fun q => q.1 = 0)
      let S1 := S.filter (fun q => q.1 ≠ 0)
      have hS : S = S0 ∪ S1 := by
        ext q; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]; tauto
      have hd : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro q h1 h2; simp only [S0, S1, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      have hS0 : S0.card = (π 0).1 := by
        have hbij : S0.card = (Finset.range (π 0).1).card := by
          refine Finset.card_bij (fun q _ => (π q.2).1) ?_ ?_ ?_
          · intro q hq
            simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
            rw [Finset.mem_range, ← hq.2]; exact hq.1.2
          · intro q₁ hq₁ q₂ hq₂ h
            simp only [S0, Finset.mem_filter] at hq₁ hq₂
            exact Prod.ext (hq₁.2.trans hq₂.2.symm) (π.injective (Fin.ext h))
          · intro r hr; rw [Finset.mem_range] at hr
            let b : Fin (m + 1) := ⟨r, by omega⟩
            refine ⟨(0, π.symm b), ?_, by simp [b]⟩
            simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply,
              and_true]
            refine ⟨?_, hr⟩
            have hne : π.symm b ≠ 0 := by
              intro h0
              have := congrArg π h0
              simp only [Equiv.apply_symm_apply] at this
              have : r = (π 0).1 := congrArg Fin.val this
              omega
            exact Fin.pos_of_ne_zero hne
        rw [hbij, Finset.card_range]
      have hS1 : S1.card = permInv p.2 := by
        refine Finset.card_bij
          (fun q hq => (q.1.pred (Finset.mem_filter.mp hq).2,
            q.2.pred (by
              have := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
              exact ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) this)))) ?_ ?_ ?_
        · intro q hq
          simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          have hq2 : q.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hq.1.1)
          have h1 : q.1 = (q.1.pred hq.2).succ := (Fin.succ_pred q.1 hq.2).symm
          have h2 : q.2 = (q.2.pred hq2).succ := (Fin.succ_pred q.2 hq2).symm
          constructor
          · have : (q.1.pred hq.2).succ < (q.2.pred hq2).succ := by rw [← h1, ← h2]; exact hq.1.1
            exact Fin.succ_lt_succ_iff.mp this
          · have hlt : π (q.2.pred hq2).succ < π (q.1.pred hq.2).succ := by
              simpa only [Fin.succ_pred] using hq.1.2
            rw [hdecomp, hdecomp] at hlt
            exact (Fin.strictMono_succAbove (π 0)).lt_iff_lt.mp hlt
        · intro q₁ hq₁ q₂ hq₂ h
          simp only [Prod.mk.injEq] at h
          have h1 : q₁.1 = q₂.1 := by
            rw [← Fin.succ_pred q₁.1 (Finset.mem_filter.mp hq₁).2,
                ← Fin.succ_pred q₂.1 (Finset.mem_filter.mp hq₂).2, h.1]
          have h2 : q₁.2 = q₂.2 := by
            have hn1 : q₁.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2.1)
            have hn2 : q₂.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2.1)
            rw [← Fin.succ_pred q₁.2 hn1, ← Fin.succ_pred q₂.2 hn2, h.2]
          exact Prod.ext h1 h2
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨(q.1.succ, q.2.succ), ?_, by simp⟩
          simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
            Fin.succ_ne_zero, not_false_eq_true, and_true]
          refine ⟨Fin.succ_lt_succ_iff.mpr hq.1, ?_⟩
          rw [hdecomp, hdecomp]
          exact (Fin.strictMono_succAbove (π 0)) hq.2
      change S.card = (π 0).1 + permInv p.2
      rw [hS, Finset.card_union_of_disjoint hd, hS0, hS1]
    rw [Fintype.sum_equiv decomposeFinSucc
      (fun π => (X : Polynomial ℤ) ^ permInv π)
      (fun p : Fin (m + 1) × Equiv.Perm (Fin m) => (X : Polynomial ℤ) ^ p.1.1 * (X : Polynomial ℤ) ^ permInv p.2)]
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ih, qFactorial, mul_comm]
      congr 1
      rw [qInteger]
      refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_range.mpr i.2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro r hr; rw [Finset.mem_range] at hr; exact ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    · intro π
      rw [hinv π, pow_add, decomposeFinSucc_fst]

/-- Poincaré polynomial of `W(B_n)`: `∑_{w ∈ B_n} X^{|invRoots w|} = ∏_{j=1}^n ([j]_X (1 + X^j))`. -/
lemma sum_signedPerm_X_pow_invRoots (n : ℕ) :
    ∑ w : SignedPerm n, (X : Polynomial ℤ) ^ (invRoots w).card =
      ∏ j ∈ Finset.Icc 1 n, (qInteger j * (1 + (X : Polynomial ℤ) ^ j)) := by
  induction n with
  | zero =>
    have h1 : (Finset.univ : Finset (SignedPerm 0)) = {1} := by
      ext w; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact SignedPerm.ext (Equiv.ext fun i => i.elim0) (funext fun i => i.elim0)
    have hinv0 : (invRoots (1 : SignedPerm 0)).card = 0 := by
      simp [invRoots]; intro α; cases α with
      | diff i _ _ => exact i.elim0
      | sum i _ _ => exact i.elim0
      | short i => exact i.elim0
    rw [h1, Finset.sum_singleton, hinv0, pow_zero, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1),
      Finset.prod_empty]
  | succ n ih =>
    let decomp : SignedPerm (n + 1) ≃ (Bool × Fin (n + 1)) × SignedPerm n :=
      { toFun := fun w =>
          ((w.isNeg 0, w.absPerm 0),
           ⟨(decomposeFinSucc w.absPerm).2, fun i => w.isNeg i.succ⟩)
        invFun := fun p =>
          ⟨decomposeFinSucc.symm (p.1.2, p.2.absPerm),
           Fin.cases p.1.1 p.2.isNeg⟩
        left_inv := fun w => by
          refine SignedPerm.ext ?_ ?_
          · dsimp only
            rw [← decomposeFinSucc_fst w.absPerm]
            exact decomposeFinSucc.symm_apply_apply w.absPerm
          · ext i; cases i using Fin.cases <;> rfl
        right_inv := fun ⟨⟨b, r⟩, w'⟩ => by
          refine Prod.ext (Prod.ext rfl ?_) (SignedPerm.ext ?_ ?_)
          · dsimp only
            rw [← decomposeFinSucc_fst, decomposeFinSucc.apply_symm_apply]
          · dsimp only
            rw [decomposeFinSucc.apply_symm_apply]
          · ext i; rfl }
    have hcard_decomp : ∀ w : SignedPerm (n + 1),
        (invRoots w).card =
          (if w.isNeg 0 then 2 * n + 1 - (w.absPerm 0).1 else (w.absPerm 0).1) +
          (invRoots (decomp w).2).card := by
      classical
      intro w
      set w' := (decomp w).2
      have habs_succ : ∀ i : Fin n, w.absPerm i.succ = (w.absPerm 0).succAbove (w'.absPerm i) :=
        decomposeFinSucc_apply_succ w.absPerm
      let involves0 : PosRoot (n + 1) → Prop
        | .diff i _ _ => i = 0
        | .sum i _ _ => i = 0
        | .short i => i = 0
      let S0 := (invRoots w).filter involves0
      let S1 := (invRoots w).filter (fun α => ¬involves0 α)
      have hpart : invRoots w = S0 ∪ S1 := by
        ext α; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro α h1 h2; simp only [S0, S1, Finset.mem_filter] at h1 h2
        exact h2.2 h1.2
      -- Part 1: `S1.card = (invRoots w').card`!
      have hS1 : S1.card = (invRoots w').card := by
        let liftR : PosRoot n → PosRoot (n + 1)
          | .diff i j hij => .diff i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
          | .sum i j hij => .sum i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
          | .short i => .short i.succ
        have hlift_inj : Function.Injective liftR := by
          intro α β h
          cases α with
          | diff i₁ j₁ hij₁ =>
            cases β with
            | diff i₂ j₂ hij₂ =>
              simp only [liftR] at h; injection h with h1 h2
              have := Fin.succ_inj.mp h1; have := Fin.succ_inj.mp h2; subst_vars; rfl
            | sum _ _ _ => simp only [liftR] at h; exact nomatch h
            | short _ => simp only [liftR] at h; exact nomatch h
          | sum i₁ j₁ hij₁ =>
            cases β with
            | diff _ _ _ => simp only [liftR] at h; exact nomatch h
            | sum i₂ j₂ hij₂ =>
              simp only [liftR] at h; injection h with h1 h2
              have := Fin.succ_inj.mp h1; have := Fin.succ_inj.mp h2; subst_vars; rfl
            | short _ => simp only [liftR] at h; exact nomatch h
          | short i₁ =>
            cases β with
            | diff _ _ _ => simp only [liftR] at h; exact nomatch h
            | sum _ _ _ => simp only [liftR] at h; exact nomatch h
            | short i₂ =>
              simp only [liftR] at h; injection h with h1
              have := Fin.succ_inj.mp h1; subst_vars; rfl
        have hord_succ : ∀ i j : Fin n,
            (signedPermRho w i.succ < signedPermRho w j.succ ↔ signedPermRho w' i < signedPermRho w' j) ∧
            (signedPermRho w i.succ + signedPermRho w j.succ < 0 ↔ signedPermRho w' i + signedPermRho w' j < 0) := by
          intro i j
          have hri : 0 < rhoVec (n + 1) (w.absPerm i.succ) := rhoVec_pos _
          have hrj : 0 < rhoVec (n + 1) (w.absPerm j.succ) := rhoVec_pos _
          have hri' : 0 < rhoVec n (w'.absPerm i) := rhoVec_pos _
          have hrj' : 0 < rhoVec n (w'.absPerm j) := rhoVec_pos _
          have hlt_ij : rhoVec (n + 1) (w.absPerm i.succ) < rhoVec (n + 1) (w.absPerm j.succ) ↔
              rhoVec n (w'.absPerm i) < rhoVec n (w'.absPerm j) := by
            rw [habs_succ i, habs_succ j]
            constructor <;> intro h
            · rcases lt_trichotomy (w'.absPerm j) (w'.absPerm i) with hlt | heq | hgt
              · exact rhoVec_strictAnti hlt
              · rw [heq] at h; exact absurd h (lt_irrefl _)
              · linarith [rhoVec_strictAnti ((Fin.strictMono_succAbove (w.absPerm 0)) hgt)]
            · rcases lt_trichotomy (w'.absPerm j) (w'.absPerm i) with hlt | heq | hgt
              · exact rhoVec_strictAnti ((Fin.strictMono_succAbove (w.absPerm 0)) hlt)
              · rw [heq] at h; exact absurd h (lt_irrefl _)
              · linarith [rhoVec_strictAnti hgt]
          have hlt_ji : rhoVec (n + 1) (w.absPerm j.succ) < rhoVec (n + 1) (w.absPerm i.succ) ↔
              rhoVec n (w'.absPerm j) < rhoVec n (w'.absPerm i) := by
            rw [habs_succ i, habs_succ j]
            constructor <;> intro h
            · rcases lt_trichotomy (w'.absPerm i) (w'.absPerm j) with hlt | heq | hgt
              · exact rhoVec_strictAnti hlt
              · rw [heq] at h; exact absurd h (lt_irrefl _)
              · linarith [rhoVec_strictAnti ((Fin.strictMono_succAbove (w.absPerm 0)) hgt)]
            · rcases lt_trichotomy (w'.absPerm i) (w'.absPerm j) with hlt | heq | hgt
              · exact rhoVec_strictAnti ((Fin.strictMono_succAbove (w.absPerm 0)) hlt)
              · rw [heq] at h; exact absurd h (lt_irrefl _)
              · linarith [rhoVec_strictAnti hgt]
          have hni : w'.isNeg i = w.isNeg i.succ := rfl
          have hnj : w'.isNeg j = w.isNeg j.succ := rfl
          simp only [signedPermRho, hni, hnj]
          cases w.isNeg i.succ <;> cases w.isNeg j.succ <;> simp only [sgnR_false, sgnR_true, one_mul, neg_one_mul]
          · exact ⟨hlt_ij, ⟨fun h => by linarith, fun h => by linarith⟩⟩
          · exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
              ⟨fun h => by linarith [hlt_ij.mp (by linarith)],
               fun h => by linarith [hlt_ij.mpr (by linarith)]⟩⟩
          · exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
              ⟨fun h => by linarith [hlt_ji.mp (by linarith)],
               fun h => by linarith [hlt_ji.mpr (by linarith)]⟩⟩
          · exact ⟨⟨fun h => by linarith [hlt_ji.mp (by linarith)],
               fun h => by linarith [hlt_ji.mpr (by linarith)]⟩,
              ⟨fun h => by linarith, fun h => by linarith⟩⟩
        refine (Finset.card_bij (fun α _ => liftR α) ?_ ?_ ?_).symm
        · intro α hα
          simp only [S1, Finset.mem_filter, mem_invRoots_iff] at hα ⊢
          cases α with
          | short i =>
            simp only [liftR, involves0, Fin.succ_ne_zero, not_false_eq_true, and_true,
              vecDot_rootVec_short] at hα ⊢
            rw [signedPermRho_lt_zero_iff] at hα ⊢; exact hα
          | diff i j hij =>
            simp only [liftR, involves0, Fin.succ_ne_zero, not_false_eq_true, and_true,
              vecDot_rootVec_diff] at hα ⊢
            have := (hord_succ i j).1.mpr (by linarith); linarith
          | sum i j hij =>
            simp only [liftR, involves0, Fin.succ_ne_zero, not_false_eq_true, and_true,
              vecDot_rootVec_sum] at hα ⊢
            exact (hord_succ i j).2.mpr hα
        · intro α₁ _ α₂ _ h; exact hlift_inj h
        · intro β hβ
          simp only [S1, Finset.mem_filter, mem_invRoots_iff] at hβ
          cases β with
          | short i =>
            simp only [involves0] at hβ
            refine ⟨.short (i.pred hβ.2), ?_, by simp [liftR]⟩
            rw [mem_invRoots_iff, vecDot_rootVec_short, signedPermRho_lt_zero_iff]
            rw [vecDot_rootVec_short, signedPermRho_lt_zero_iff] at hβ
            have h1 : (i.pred hβ.2).succ = i := Fin.succ_pred i hβ.2
            change w.isNeg (i.pred hβ.2).succ = true
            rw [h1]; exact hβ.1
          | diff i j hij =>
            simp only [involves0] at hβ
            have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hij)
            have hlt : i.pred hβ.2 < j.pred hj0 :=
              Fin.succ_lt_succ_iff.mp (by simpa [Fin.succ_pred] using hij)
            refine ⟨.diff (i.pred hβ.2) (j.pred hj0) hlt, ?_, by simp [liftR]⟩
            rw [mem_invRoots_iff, vecDot_rootVec_diff]
            rw [vecDot_rootVec_diff] at hβ
            have h1 : (i.pred hβ.2).succ = i := Fin.succ_pred i hβ.2
            have h2 : (j.pred hj0).succ = j := Fin.succ_pred j hj0
            have := (hord_succ (i.pred hβ.2) (j.pred hj0)).1.mp (by rw [h1, h2]; linarith)
            linarith
          | sum i j hij =>
            simp only [involves0] at hβ
            have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hij)
            have hlt : i.pred hβ.2 < j.pred hj0 :=
              Fin.succ_lt_succ_iff.mp (by simpa [Fin.succ_pred] using hij)
            refine ⟨.sum (i.pred hβ.2) (j.pred hj0) hlt, ?_, by simp [liftR]⟩
            rw [mem_invRoots_iff, vecDot_rootVec_sum]
            rw [vecDot_rootVec_sum] at hβ
            have h1 : (i.pred hβ.2).succ = i := Fin.succ_pred i hβ.2
            have h2 : (j.pred hj0).succ = j := Fin.succ_pred j hj0
            exact (hord_succ (i.pred hβ.2) (j.pred hj0)).2.mp (by rw [h1, h2]; exact hβ.1)
      -- Part 2: `S0.card = if w.isNeg 0 then 2 * n + 1 - (w.absPerm 0).1 else (w.absPerm 0).1`!
      have hS0 : S0.card = if w.isNeg 0 then 2 * n + 1 - (w.absPerm 0).1 else (w.absPerm 0).1 := by
        -- Count each `j : Fin n` (index `j.succ`) contributing `{diff 0 j.succ, sum 0 j.succ}` + `short 0`!
        let fShort : ℕ := if w.isNeg 0 then 1 else 0
        let fPair (j : Fin n) : ℕ :=
          (if signedPermRho w 0 < signedPermRho w j.succ then 1 else 0) +
          (if signedPermRho w 0 + signedPermRho w j.succ < 0 then 1 else 0)
        have hS0_eq : S0.card = fShort + ∑ j : Fin n, fPair j := by
          -- Partition `S0` into `{short 0}`, `{diff 0 j.succ}`, `{sum 0 j.succ}`
          let A0 := S0.filter (fun α => match α with | .short _ => true | _ => false)
          let A1 := S0.filter (fun α => match α with | .diff _ _ _ => true | _ => false)
          let A2 := S0.filter (fun α => match α with | .sum _ _ _ => true | _ => false)
          have hU : S0 = A0 ∪ (A1 ∪ A2) := by
            ext α; simp only [A0, A1, A2, Finset.mem_union, Finset.mem_filter]
            cases α <;> simp
          have hd0 : Disjoint A0 (A1 ∪ A2) := by
            rw [Finset.disjoint_left]; intro α h1 h2
            simp only [A0, A1, A2, Finset.mem_union, Finset.mem_filter] at h1 h2
            cases α <;> simp at h1 h2
          have hd12 : Disjoint A1 A2 := by
            rw [Finset.disjoint_left]; intro α h1 h2
            simp only [A1, A2, Finset.mem_filter] at h1 h2
            cases α <;> simp at h1 h2
          have hA0 : A0.card = fShort := by
            dsimp only [fShort]
            by_cases hneg : w.isNeg 0 = true
            · have heq : A0 = {PosRoot.short 0} := by
                ext α; simp only [A0, S0, Finset.mem_filter, mem_invRoots_iff, Finset.mem_singleton]
                cases α with
                | short i =>
                  simp only [involves0, vecDot_rootVec_short, signedPermRho_lt_zero_iff, and_true]
                  constructor
                  · rintro ⟨_, rfl⟩; rfl
                  · intro h; injection h with hi; subst hi; exact ⟨hneg, rfl⟩
                | diff _ _ _ => simp
                | sum _ _ _ => simp
              rw [heq, Finset.card_singleton]; simp [hneg]
            · have heq : A0 = ∅ := by
                ext α; simp only [A0, S0, Finset.mem_filter, mem_invRoots_iff, Finset.notMem_empty,
                  iff_false]
                cases α with
                | short i =>
                  simp only [involves0, vecDot_rootVec_short, signedPermRho_lt_zero_iff, and_true]
                  rintro ⟨h1, rfl⟩; exact hneg h1
                | diff _ _ _ => simp
                | sum _ _ _ => simp
              rw [heq, Finset.card_empty]; simp [hneg]
          have hA1 : A1.card = ∑ j : Fin n, if signedPermRho w 0 < signedPermRho w j.succ then 1 else 0 := by
            rw [Finset.sum_boole, Nat.cast_id]
            refine Finset.card_bij (fun α hα => (match α with | .diff _ j _ => j | _ => 0).pred (by
              cases α with
              | diff i j hij => exact ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hij)
              | _ => simp [A1] at hα)) ?_ ?_ ?_
            · intro α hα
              cases α with
              | diff i j hij =>
                simp only [A1, S0, Finset.mem_filter, mem_invRoots_iff, involves0, vecDot_rootVec_diff,
                  Finset.mem_univ, true_and, and_true] at hα ⊢
                rcases hα with ⟨hlt, rfl⟩
                have hj : (j.pred (ne_of_gt hij)).succ = j := Fin.succ_pred _ _
                rw [hj]; linarith
              | _ => simp [A1] at hα
            · intro α₁ hα₁ α₂ hα₂ h
              cases α₁ with
              | diff i₁ j₁ hij₁ =>
                cases α₂ with
                | diff i₂ j₂ hij₂ =>
                  simp only [A1, S0, Finset.mem_filter, involves0] at hα₁ hα₂
                  have hi1 : i₁ = 0 := hα₁.1.2; have hi2 : i₂ = 0 := hα₂.1.2
                  have hj : j₁ = j₂ := by
                    rw [← Fin.succ_pred j₁ (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hij₁)),
                        ← Fin.succ_pred j₂ (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hij₂))]
                    exact congrArg Fin.succ h
                  subst hi1; subst hi2; subst hj; rfl
                | _ => simp [A1] at hα₂
              | _ => simp [A1] at hα₁
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              refine ⟨PosRoot.diff 0 j.succ (Fin.succ_pos j), ?_, by simp⟩
              simp only [A1, S0, Finset.mem_filter, mem_invRoots_iff, involves0, vecDot_rootVec_diff,
                and_true]
              linarith
          have hA2 : A2.card = ∑ j : Fin n, if signedPermRho w 0 + signedPermRho w j.succ < 0 then 1 else 0 := by
            rw [Finset.sum_boole, Nat.cast_id]
            refine Finset.card_bij (fun α hα => (match α with | .sum _ j _ => j | _ => 0).pred (by
              cases α with
              | sum i j hij => exact ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hij)
              | _ => simp [A2] at hα)) ?_ ?_ ?_
            · intro α hα
              cases α with
              | sum i j hij =>
                simp only [A2, S0, Finset.mem_filter, mem_invRoots_iff, involves0, vecDot_rootVec_sum,
                  Finset.mem_univ, true_and, and_true] at hα ⊢
                rcases hα with ⟨hlt, rfl⟩
                have hj : (j.pred (ne_of_gt hij)).succ = j := Fin.succ_pred _ _
                rw [hj]; exact hlt
              | _ => simp [A2] at hα
            · intro α₁ hα₁ α₂ hα₂ h
              cases α₁ with
              | sum i₁ j₁ hij₁ =>
                cases α₂ with
                | sum i₂ j₂ hij₂ =>
                  simp only [A2, S0, Finset.mem_filter, involves0] at hα₁ hα₂
                  have hi1 : i₁ = 0 := hα₁.1.2; have hi2 : i₂ = 0 := hα₂.1.2
                  have hj : j₁ = j₂ := by
                    rw [← Fin.succ_pred j₁ (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hij₁)),
                        ← Fin.succ_pred j₂ (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hij₂))]
                    exact congrArg Fin.succ h
                  subst hi1; subst hi2; subst hj; rfl
                | _ => simp [A2] at hα₂
              | _ => simp [A2] at hα₁
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              refine ⟨PosRoot.sum 0 j.succ (Fin.succ_pos j), ?_, by simp⟩
              simp only [A2, S0, Finset.mem_filter, mem_invRoots_iff, involves0, vecDot_rootVec_sum,
                and_true]
              exact hj
          rw [hU, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd12,
            hA0, hA1, hA2, ← Finset.sum_add_distrib]
        -- Evaluate `fPair j` explicitly!
        have hfPair : ∀ j : Fin n, fPair j =
            if w.absPerm j.succ < w.absPerm 0 then 1
            else if w.isNeg 0 then 2 else 0 := by
          intro j
          dsimp only [fPair]
          have hne : w.absPerm j.succ ≠ w.absPerm 0 := fun h => Fin.succ_ne_zero j (w.absPerm.injective h)
          by_cases hlt : w.absPerm j.succ < w.absPerm 0
          · simp only [hlt, ↓reduceIte]
            have hgt : |signedPermRho w 0| < |signedPermRho w j.succ| := by
              rw [abs_signedPermRho, abs_signedPermRho]; exact rhoVec_strictAnti hlt
            cases hnj : w.isNeg j.succ
            · have hpj := (signedPermRho_pos_iff w j.succ).mpr hnj
              have h1 : signedPermRho w 0 < signedPermRho w j.succ := by
                linarith [(abs_lt.mp (by rwa [abs_of_pos hpj] at hgt)).2]
              have h2 : ¬(signedPermRho w 0 + signedPermRho w j.succ < 0) := by
                linarith [(abs_lt.mp (by rwa [abs_of_pos hpj] at hgt)).1]
              simp [h1, h2]
            · have hnj' := (signedPermRho_lt_zero_iff w j.succ).mpr hnj
              have h1 : ¬(signedPermRho w 0 < signedPermRho w j.succ) := by
                linarith [(abs_lt.mp (by rwa [abs_of_neg hnj'] at hgt)).1]
              have h2 : signedPermRho w 0 + signedPermRho w j.succ < 0 := by
                linarith [(abs_lt.mp (by rwa [abs_of_neg hnj'] at hgt)).2]
              simp [h1, h2]
          · simp only [hlt, ↓reduceIte]
            have hgt_ord : w.absPerm 0 < w.absPerm j.succ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
            have hgt : |signedPermRho w j.succ| < |signedPermRho w 0| := by
              rw [abs_signedPermRho, abs_signedPermRho]; exact rhoVec_strictAnti hgt_ord
            cases hn0 : w.isNeg 0
            · have hp0 := (signedPermRho_pos_iff w 0).mpr hn0
              have h1 : ¬(signedPermRho w 0 < signedPermRho w j.succ) := by
                linarith [(abs_lt.mp (by rwa [abs_of_pos hp0] at hgt)).2]
              have h2 : ¬(signedPermRho w 0 + signedPermRho w j.succ < 0) := by
                linarith [(abs_lt.mp (by rwa [abs_of_pos hp0] at hgt)).1]
              simp [h1, h2]
            · have hn0' := (signedPermRho_lt_zero_iff w 0).mpr hn0
              have h1 : signedPermRho w 0 < signedPermRho w j.succ := by
                linarith [(abs_lt.mp (by rwa [abs_of_neg hn0'] at hgt)).1]
              have h2 : signedPermRho w 0 + signedPermRho w j.succ < 0 := by
                linarith [(abs_lt.mp (by rwa [abs_of_neg hn0'] at hgt)).2]
              simp [h1, h2]
        have hlt_cnt : ((Finset.univ : Finset (Fin n)).filter (fun j => w.absPerm j.succ < w.absPerm 0)).card =
            (w.absPerm 0).1 := by
          have hbij : ((Finset.univ : Finset (Fin n)).filter (fun j => w.absPerm j.succ < w.absPerm 0)).card =
              (Finset.range (w.absPerm 0).1).card := by
            refine Finset.card_bij (fun j _ => (w.absPerm j.succ).1) ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact Finset.mem_range.mpr hj
            · intro j₁ _ j₂ _ h; exact Fin.succ_injective _ (w.absPerm.injective (Fin.ext h))
            · intro r hr; rw [Finset.mem_range] at hr
              let b : Fin (n + 1) := ⟨r, by omega⟩
              have hne : w.absPerm.symm b ≠ 0 := by
                intro h0; have := congrArg w.absPerm h0; simp only [Equiv.apply_symm_apply] at this
                have : r = (w.absPerm 0).1 := congrArg Fin.val this; omega
              refine ⟨(w.absPerm.symm b).pred hne, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_pred,
                  Equiv.apply_symm_apply]; exact hr
              · simp [Fin.succ_pred, b]
          rw [hbij, Finset.card_range]
        rw [hS0_eq]
        simp_rw [hfPair]
        cases hn0 : w.isNeg 0
        · simp only [fShort, hn0, Bool.false_eq_true, ↓reduceIte, zero_add]
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hlt_cnt]
        · simp only [fShort, hn0, ↓reduceIte]
          have hsum2 : ∑ j : Fin n, (if w.absPerm j.succ < w.absPerm 0 then 1 else 2) =
              2 * n - (w.absPerm 0).1 := by
            have hadd : (∑ j : Fin n, (if w.absPerm j.succ < w.absPerm 0 then 1 else 2)) +
                (∑ j : Fin n, (if w.absPerm j.succ < w.absPerm 0 then 1 else 0)) =
                ∑ _j : Fin n, 2 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by split_ifs <;> omega
            have hc2 : (∑ j : Fin n, (if w.absPerm j.succ < w.absPerm 0 then 1 else 0)) =
                (w.absPerm 0).1 := by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hlt_cnt]
            have htot2 : ∑ _j : Fin n, 2 = 2 * n := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
            have hle : (w.absPerm 0).1 ≤ n := Nat.le_of_lt_succ (w.absPerm 0).2
            omega
          rw [hsum2]
          have hle : (w.absPerm 0).1 ≤ n := Nat.le_of_lt_succ (w.absPerm 0).2
          omega
      rw [hpart, Finset.card_union_of_disjoint hdisj, hS0, hS1]
    rw [Fintype.sum_equiv decomp
      (fun w => (X : Polynomial ℤ) ^ (invRoots w).card)
      (fun p => (X : Polynomial ℤ) ^ (if p.1.1 then 2 * n + 1 - p.1.2.1 else p.1.2.1) *
        (X : Polynomial ℤ) ^ (invRoots p.2).card)]
    · rw [Fintype.sum_prod_type]
      change (∑ x : Bool × Fin (n + 1), ∑ y : SignedPerm n,
        (X : Polynomial ℤ) ^ (if x.1 then 2 * n + 1 - x.2.1 else x.2.1) *
          (X : Polynomial ℤ) ^ (invRoots y).card) = _
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ih,
        Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), mul_comm]
      congr 1
      rw [qInteger, sum_range_mul_one_add (n + 1)]
      -- Show `∑ p : Bool × Fin (n + 1), X ^ (...) = ∑ t ∈ range (2 * (n + 1)), X ^ t`
      refine Finset.sum_bij (fun p _ => if p.1 then 2 * n + 1 - p.2.1 else p.2.1) ?_ ?_ ?_ ?_
      · intro p _; rw [Finset.mem_range]; cases p.1 <;> simp <;> omega
      · intro p₁ _ p₂ _ h
        rcases p₁ with ⟨b₁, r₁⟩; rcases p₂ with ⟨b₂, r₂⟩
        change (if b₁ then 2 * n + 1 - r₁.1 else r₁.1) = (if b₂ then 2 * n + 1 - r₂.1 else r₂.1) at h
        cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
        · exact Prod.ext rfl (Fin.ext h)
        · omega
        · omega
        · congr 1; exact Fin.ext (by omega)
      · intro t ht; rw [Finset.mem_range] at ht
        by_cases hlt : t < n + 1
        · exact ⟨(false, ⟨t, hlt⟩), Finset.mem_univ _, by simp⟩
        · refine ⟨(true, ⟨2 * n + 1 - t, by omega⟩), Finset.mem_univ _, ?_⟩
          simp; omega
      · intro _ _; rfl
    · intro w
      rw [hcard_decomp w, pow_add]; rfl

/-- Poincaré polynomial of `LeviPerm n k`: `W_J ≃ S_{n-k} × W(B_k)`. -/
lemma sum_leviPerm_X_pow_invRoots {n k : ℕ} (hk : k ≤ n) :
    ∑ u : LeviPerm n k, (X : Polynomial ℤ) ^ (invRoots u.1).card =
      qFactorial (n - k) * ∏ j ∈ Finset.Icc 1 k, (qInteger j * (1 + (X : Polynomial ℤ) ^ j)) := by
  classical
  set m := n - k
  have hmk : m + k = n := Nat.sub_add_cancel hk
  -- Construct bijection `LeviPerm n k ≃ Equiv.Perm (Fin m) × SignedPerm k`!
  let splitFin : Fin n ≃ Fin m ⊕ Fin k :=
    { toFun := fun i => if h : i.1 < m then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - m, by omega⟩
      invFun := fun s => match s with
        | Sum.inl a => ⟨a.1, by omega⟩
        | Sum.inr b => ⟨m + b.1, by omega⟩
      left_inv := fun i => by
        dsimp only; split_ifs with h
        · rfl
        · ext; dsimp only; omega
      right_inv := fun s => by
        cases s with
        | inl a => simp [a.2]
        | inr b =>
          have hnot : ¬(m + b.1 < m) := by omega
          simp [hnot] }
  let e : LeviPerm n k ≃ Equiv.Perm (Fin m) × SignedPerm k :=
    { toFun := fun ⟨u, hu⟩ =>
        let π : Equiv.Perm (Fin m) :=
          Equiv.ofBijective (fun a => ⟨(u.absPerm ⟨a.1, by omega⟩).1, (hu.1 ⟨a.1, by omega⟩ a.2).2⟩)
            (Finite.injective_iff_bijective.mp fun a₁ a₂ h => by
              have hval : (u.absPerm ⟨a₁.1, by omega⟩) = (u.absPerm ⟨a₂.1, by omega⟩) :=
                Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
              exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) (u.absPerm.injective hval)))
        let τ : Equiv.Perm (Fin k) :=
          Equiv.ofBijective (fun b => ⟨(u.absPerm ⟨m + b.1, by omega⟩).1 - m, by
              have hlt := (u.absPerm ⟨m + b.1, by omega⟩).2
              have hge := hu.2 ⟨m + b.1, by omega⟩ (by show m ≤ m + b.1; omega)
              omega⟩)
            (Finite.injective_iff_bijective.mp fun b₁ b₂ h => by
              have h1 := hu.2 ⟨m + b₁.1, by omega⟩ (by show m ≤ m + b₁.1; omega)
              have h2 := hu.2 ⟨m + b₂.1, by omega⟩ (by show m ≤ m + b₂.1; omega)
              have hv : (u.absPerm ⟨m + b₁.1, by omega⟩).1 = (u.absPerm ⟨m + b₂.1, by omega⟩).1 := by
                have := congrArg (Fin.val : Fin k → ℕ) h; dsimp only at this; omega
              have heq := u.absPerm.injective (Fin.ext hv)
              have : m + b₁.1 = m + b₂.1 := congrArg (Fin.val : Fin n → ℕ) heq
              exact Fin.ext (by omega))
        (π, ⟨τ, fun b => u.isNeg ⟨m + b.1, by omega⟩⟩)
      invFun := fun ⟨π, σ⟩ =>
        let absP : Equiv.Perm (Fin n) := splitFin.trans ((Equiv.sumCongr π σ.absPerm).trans splitFin.symm)
        let isN : Fin n → Bool := fun i =>
          if h : i.1 < m then false else σ.isNeg ⟨i.1 - m, by omega⟩
        ⟨⟨absP, isN⟩, ⟨fun i hi => by
            have hi' : i.1 < m := hi
            exact ⟨by simp [isN, hi'], by simp [absP, splitFin, hi', m]⟩,
          fun i hi => by
            have hnot : ¬(i.1 < m) := by omega
            simp only [absP, Equiv.trans_apply, splitFin, hnot, ↓reduceDIte, Equiv.coe_fn_mk,
              Equiv.sumCongr_apply, Sum.map_inr, Equiv.coe_fn_symm_mk]
            omega⟩⟩
      left_inv := fun ⟨u, hu⟩ => by
        apply Subtype.ext; apply SignedPerm.ext
        · ext i
          simp only [Equiv.trans_apply, Equiv.sumCongr_apply]
          by_cases hi : i.1 < m
          · simp [splitFin, hi]
          · have h2 := hu.2 i (by omega)
            simp only [splitFin, hi, ↓reduceDIte, Equiv.coe_fn_mk, Sum.map_inr, Equiv.coe_fn_symm_mk,
              Equiv.ofBijective_apply]
            have heq : (⟨m + (i.1 - m), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
            rw [heq]; omega
        · ext i
          by_cases hi : i.1 < m
          · simp [hi, (hu.1 i hi).1]
          · simp only [hi, ↓reduceDIte]
            have heq : (⟨m + (i.1 - m), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
            rw [heq]
      right_inv := fun ⟨π, σ⟩ => by
        refine Prod.ext ?_ (SignedPerm.ext ?_ ?_)
        · ext a; simp [splitFin]
        · ext b
          simp [splitFin]
        · ext b
          have hnot : ¬(m + b.1 < m) := by omega
          simp [hnot] }
  -- Check `(invRoots u.1).card = permInv (e u).1 + (invRoots (e u).2).card`!
  have hcard : ∀ u : LeviPerm n k,
      (invRoots u.1).card = permInv (e u).1 + (invRoots (e u).2).card := by
    intro ⟨u, hu⟩
    set π := (e ⟨u, hu⟩).1
    set σ := (e ⟨u, hu⟩).2
    -- Partition `invRoots u` into `L` (`diff i j` with `i < j < m`) and `R` (`m ≤ i`)!
    let isL : PosRoot n → Prop
      | .diff _ j _ => j.1 < m
      | _ => false
    let SL := (invRoots u).filter isL
    let SR := (invRoots u).filter (fun α => ¬isL α)
    have hpart : invRoots u = SL ∪ SR := by
      ext α; simp only [SL, SR, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint SL SR := by
      rw [Finset.disjoint_left]; intro α h1 h2; simp only [SL, SR, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    have hSL : SL.card = permInv π := by
      refine Finset.card_bij (fun α hα =>
        match α, hα with
        | .diff i j hij, hα =>
          have hj : j.1 < m := (Finset.mem_filter.mp hα).2
          (⟨i.1, lt_trans hij hj⟩, ⟨j.1, hj⟩)
        | .sum _ _ _, hα => False.elim (by simp [SL, isL] at hα)
        | .short _, hα => False.elim (by simp [SL, isL] at hα)) ?_ ?_ ?_
      · intro α hα
        cases α with
        | diff i j hij =>
          simp only [SL, isL, Finset.mem_filter, mem_invRoots_iff, vecDot_rootVec_diff, Finset.mem_univ,
            true_and] at hα ⊢
          have hi : i.1 < m := lt_trans hij hα.2
          refine ⟨hij, ?_⟩
          have h1 := hα.1
          simp only [signedPermRho, (hu.1 i hi).1, (hu.1 j hα.2).1, sgnR_false, one_mul] at h1
          have hord : u.absPerm j < u.absPerm i := by
            rcases lt_trichotomy (u.absPerm i) (u.absPerm j) with h | h | h
            · linarith [rhoVec_strictAnti h]
            · exact absurd (u.absPerm.injective h) (ne_of_lt hij)
            · exact h
          exact hord
        | sum _ _ _ => simp [SL, isL] at hα
        | short _ => simp [SL, isL] at hα
      · intro α₁ hα₁ α₂ hα₂ h
        cases α₁ with
        | diff i₁ j₁ hij₁ =>
          cases α₂ with
          | diff i₂ j₂ hij₂ =>
            simp only [Prod.mk.injEq, Fin.mk.injEq] at h
            have hi : i₁ = i₂ := Fin.ext h.1; have hj : j₁ = j₂ := Fin.ext h.2
            subst hi; subst hj; rfl
          | _ => simp [SL, isL] at hα₂
        | _ => simp [SL, isL] at hα₁
      · rintro ⟨a, b⟩ hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
        have hlt : (⟨a.1, by omega⟩ : Fin n) < ⟨b.1, by omega⟩ := hab.1
        refine ⟨PosRoot.diff ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hlt, ?_, rfl⟩
        simp only [SL, isL, Finset.mem_filter, mem_invRoots_iff, vecDot_rootVec_diff, b.2, and_true]
        simp only [signedPermRho, (hu.1 ⟨a.1, by omega⟩ a.2).1, (hu.1 ⟨b.1, by omega⟩ b.2).1,
          sgnR_false, one_mul]
        have hord : u.absPerm ⟨b.1, by omega⟩ < u.absPerm ⟨a.1, by omega⟩ := hab.2
        linarith [rhoVec_strictAnti hord]
    have hSR : SR.card = (invRoots σ).card := by
      let liftB : PosRoot k → PosRoot n
        | .diff a b hab => .diff ⟨m + a.1, by omega⟩ ⟨m + b.1, by omega⟩ (by show m + a.1 < m + b.1; omega)
        | .sum a b hab => .sum ⟨m + a.1, by omega⟩ ⟨m + b.1, by omega⟩ (by show m + a.1 < m + b.1; omega)
        | .short a => .short ⟨m + a.1, by omega⟩
      have hrho_shift : ∀ a : Fin k,
          signedPermRho u ⟨m + a.1, by omega⟩ = signedPermRho σ a := by
        intro a
        simp only [signedPermRho, σ, e, Equiv.coe_fn_mk, Equiv.ofBijective_apply, rhoVec]
        congr 1
        have hge := hu.2 ⟨m + a.1, by omega⟩ (by show m ≤ m + a.1; omega)
        have h1 : (n : ℝ) - ((u.absPerm ⟨m + a.1, by omega⟩).1 : ℝ) =
            (k : ℝ) - (((u.absPerm ⟨m + a.1, by omega⟩).1 - m : ℕ) : ℝ) := by
          have hsub : (u.absPerm ⟨m + a.1, by omega⟩).1 - m + m = (u.absPerm ⟨m + a.1, by omega⟩).1 :=
            Nat.sub_add_cancel hge
          have hsubR : (((u.absPerm ⟨m + a.1, by omega⟩).1 - m : ℕ) : ℝ) + (m : ℝ) =
              ((u.absPerm ⟨m + a.1, by omega⟩).1 : ℝ) := by exact_mod_cast hsub
          have hmkR : (m : ℝ) + (k : ℝ) = (n : ℝ) := by exact_mod_cast hmk
          linarith
        linarith
      refine (Finset.card_bij (fun α _ => liftB α) ?_ ?_ ?_).symm
      · intro α hα
        simp only [SR, Finset.mem_filter, mem_invRoots_iff] at hα ⊢
        cases α with
        | short a =>
          simp only [liftB, isL, Bool.false_eq_true, not_false_eq_true, and_true,
            vecDot_rootVec_short, hrho_shift] at hα ⊢
          exact hα
        | diff a b hab =>
          simp only [liftB, isL, vecDot_rootVec_diff, hrho_shift] at hα ⊢
          exact ⟨hα, by omega⟩
        | sum a b hab =>
          simp only [liftB, isL, Bool.false_eq_true, not_false_eq_true, and_true,
            vecDot_rootVec_sum, hrho_shift] at hα ⊢
          exact hα
      · intro α₁ _ α₂ _ h
        cases α₁ with
        | diff a₁ b₁ _ =>
          cases α₂ with
          | diff a₂ b₂ _ =>
            simp only [liftB] at h; injection h with h1 h2
            have ha := congrArg Fin.val h1; have hb := congrArg Fin.val h2
            dsimp only at ha hb
            have : a₁ = a₂ := Fin.ext (by omega); have : b₁ = b₂ := Fin.ext (by omega)
            subst_vars; rfl
          | sum _ _ _ => simp only [liftB] at h; exact nomatch h
          | short _ => simp only [liftB] at h; exact nomatch h
        | sum a₁ b₁ _ =>
          cases α₂ with
          | diff _ _ _ => simp only [liftB] at h; exact nomatch h
          | sum a₂ b₂ _ =>
            simp only [liftB] at h; injection h with h1 h2
            have ha := congrArg Fin.val h1; have hb := congrArg Fin.val h2
            dsimp only at ha hb
            have : a₁ = a₂ := Fin.ext (by omega); have : b₁ = b₂ := Fin.ext (by omega)
            subst_vars; rfl
          | short _ => simp only [liftB] at h; exact nomatch h
        | short a₁ =>
          cases α₂ with
          | diff _ _ _ => simp only [liftB] at h; exact nomatch h
          | sum _ _ _ => simp only [liftB] at h; exact nomatch h
          | short a₂ =>
            simp only [liftB] at h; injection h with h1
            have ha := congrArg Fin.val h1; dsimp only at ha
            have : a₁ = a₂ := Fin.ext (by omega); subst_vars; rfl
      · intro β hβ
        simp only [SR, Finset.mem_filter, mem_invRoots_iff] at hβ
        cases β with
        | short i =>
          rw [vecDot_rootVec_short] at hβ
          have hi : m ≤ i.1 := by
            by_contra hlt
            have h1 := hβ.1; rw [signedPermRho_lt_zero_iff, (hu.1 i (by omega)).1] at h1
            exact Bool.false_ne_true h1
          refine ⟨PosRoot.short ⟨i.1 - m, by omega⟩, ?_, ?_⟩
          · rw [mem_invRoots_iff, vecDot_rootVec_short, ← hrho_shift]
            have heq : (⟨m + (i.1 - m), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
            rw [heq]; exact hβ.1
          · simp only [liftB]; congr 1; exact Fin.ext (by dsimp only; omega)
        | diff i j hij =>
          rw [vecDot_rootVec_diff] at hβ
          simp only [isL] at hβ
          have hj : m ≤ j.1 := by omega
          have hi : m ≤ i.1 := by
            by_contra hlt
            have hri : signedPermRho u i = rhoVec n (u.absPerm i) := by
              simp [signedPermRho, (hu.1 i (by omega)).1]
            have hgt : rhoVec n (u.absPerm j) < rhoVec n (u.absPerm i) :=
              rhoVec_strictAnti (show u.absPerm i < u.absPerm j by
                show (u.absPerm i).1 < (u.absPerm j).1
                have := (hu.1 i (by omega)).2; have := hu.2 j hj; omega)
            have hle : signedPermRho u j ≤ rhoVec n (u.absPerm j) := by
              rw [← abs_signedPermRho u j]; exact le_abs_self _
            linarith
          have hlt' : (⟨i.1 - m, by omega⟩ : Fin k) < ⟨j.1 - m, by omega⟩ := by
            show i.1 - m < j.1 - m; have : i.1 < j.1 := hij; omega
          refine ⟨PosRoot.diff ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩ hlt', ?_, ?_⟩
          · rw [mem_invRoots_iff, vecDot_rootVec_diff, ← hrho_shift, ← hrho_shift]
            have heqi : (⟨m + (i.1 - m), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
            have heqj : (⟨m + (j.1 - m), by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
            rw [heqi, heqj]; exact hβ.1
          · simp only [liftB]
            have heqi : (⟨m + (i.1 - m), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
            have heqj : (⟨m + (j.1 - m), by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
            congr 1
        | sum i j hij =>
          rw [vecDot_rootVec_sum] at hβ
          have hi : m ≤ i.1 := by
            by_contra hlt
            have hri : signedPermRho u i = rhoVec n (u.absPerm i) := by
              simp [signedPermRho, (hu.1 i (by omega)).1]
            by_cases hj : j.1 < m
            · have hrj : signedPermRho u j = rhoVec n (u.absPerm j) := by
                simp [signedPermRho, (hu.1 j hj).1]
              linarith [rhoVec_pos (u.absPerm i), rhoVec_pos (u.absPerm j)]
            · have hgt : rhoVec n (u.absPerm j) < rhoVec n (u.absPerm i) :=
                rhoVec_strictAnti (show u.absPerm i < u.absPerm j by
                  show (u.absPerm i).1 < (u.absPerm j).1
                  have := (hu.1 i (by omega)).2; have := hu.2 j (by omega); omega)
              have hge : -rhoVec n (u.absPerm j) ≤ signedPermRho u j := by
                rw [← abs_signedPermRho u j]; exact neg_abs_le _
              linarith
          have hj : m ≤ j.1 := by have : i.1 < j.1 := hij; omega
          have hlt' : (⟨i.1 - m, by omega⟩ : Fin k) < ⟨j.1 - m, by omega⟩ := by
            show i.1 - m < j.1 - m; have : i.1 < j.1 := hij; omega
          refine ⟨PosRoot.sum ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩ hlt', ?_, ?_⟩
          · rw [mem_invRoots_iff, vecDot_rootVec_sum, ← hrho_shift, ← hrho_shift]
            have heqi : (⟨m + (i.1 - m), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
            have heqj : (⟨m + (j.1 - m), by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
            rw [heqi, heqj]; exact hβ.1
          · simp only [liftB]
            have heqi : (⟨m + (i.1 - m), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
            have heqj : (⟨m + (j.1 - m), by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
            congr 1
    rw [hpart, Finset.card_union_of_disjoint hdisj, hSL, hSR]
  rw [Fintype.sum_equiv e
    (fun u => (X : Polynomial ℤ) ^ (invRoots u.1).card)
    (fun p => (X : Polynomial ℤ) ^ permInv p.1 * (X : Polynomial ℤ) ^ (invRoots p.2).card)]
  · rw [Fintype.sum_prod_type]
    dsimp only
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, sum_perm_X_pow_inv, sum_signedPerm_X_pow_invRoots]
  · intro u; rw [hcard u, pow_add]

lemma qFactorial_eq_prod_qInteger (n : ℕ) :
    qFactorial n = ∏ j ∈ Finset.Icc 1 n, qInteger j := by
  induction n with
  | zero =>
    rw [qFactorial, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.prod_empty]
  | succ n ih =>
    rw [qFactorial, ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]

lemma qInteger_mul_one_sub_X (j : ℕ) :
    qInteger j * (1 - (X : Polynomial ℤ)) = 1 - X ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [qInteger_succ, add_mul, ih]
    ring

lemma qFactorial_ne_zero (n : ℕ) : qFactorial n ≠ 0 := by
  induction n with
  | zero => simp [qFactorial]
  | succ n ih =>
    rw [qFactorial]
    refine mul_ne_zero ih ?_
    intro h
    have h0 := congrArg (fun p : Polynomial ℤ => p.coeff 0) h
    simp [qInteger] at h0

lemma prod_one_add_ne_zero (k : ℕ) :
    (∏ j ∈ Finset.Icc 1 k, (1 + (X : Polynomial ℤ) ^ j)) ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : Polynomial ℤ => p.eval 0) h
  rw [Polynomial.eval_prod, Polynomial.eval_zero] at h0
  have h1 : ∀ j ∈ Finset.Icc 1 k, Polynomial.eval 0 (1 + (X : Polynomial ℤ) ^ j) = 1 := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    simp [zero_pow (by omega : j ≠ 0)]
  rw [Finset.prod_eq_one h1] at h0
  exact one_ne_zero h0

lemma gaussianBinomial_mul_qFactorial (n k : ℕ) (hk : k ≤ n) :
    gaussianBinomial n k * (qFactorial (n - k) * qFactorial k) = qFactorial n := by
  -- Multiply both sides by `(1 - X)^k` and use `gaussianBinomial_mul_prod_one_sub`!
  have h1X_ne : (1 - (X : Polynomial ℤ)) ^ k ≠ 0 := by
    refine pow_ne_zero k ?_
    intro h
    have h0 := congrArg (fun p : Polynomial ℤ => p.coeff 0) h
    simp at h0
  apply mul_right_cancel₀ h1X_ne
  have hprod_k : qFactorial k * (1 - (X : Polynomial ℤ)) ^ k =
      ∏ j ∈ Finset.Icc 1 k, (1 - (X : Polynomial ℤ) ^ j) := by
    rw [qFactorial_eq_prod_qInteger]
    have hpow : (1 - (X : Polynomial ℤ)) ^ k = ∏ _j ∈ Finset.Icc 1 k, (1 - (X : Polynomial ℤ)) := by
      rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    rw [hpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => qInteger_mul_one_sub_X j
  have hprod_top : (∏ j ∈ Finset.Icc (n - k + 1) n, qInteger j) * (1 - (X : Polynomial ℤ)) ^ k =
      ∏ j ∈ Finset.Icc (n - k + 1) n, (1 - (X : Polynomial ℤ) ^ j) := by
    have hpow : (1 - (X : Polynomial ℤ)) ^ k =
        ∏ _j ∈ Finset.Icc (n - k + 1) n, (1 - (X : Polynomial ℤ)) := by
      rw [Finset.prod_const, Nat.card_Icc]
      congr 1; omega
    rw [hpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => qInteger_mul_one_sub_X j
  have hsplit : qFactorial n = qFactorial (n - k) * ∏ j ∈ Finset.Icc (n - k + 1) n, qInteger j := by
    rw [qFactorial_eq_prod_qInteger, qFactorial_eq_prod_qInteger, ← Finset.prod_union]
    · congr 1; ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    · rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
  calc gaussianBinomial n k * (qFactorial (n - k) * qFactorial k) * (1 - X) ^ k
      = qFactorial (n - k) * (gaussianBinomial n k * (qFactorial k * (1 - X) ^ k)) := by ring
    _ = qFactorial (n - k) * (gaussianBinomial n k * ∏ j ∈ Finset.Icc 1 k, (1 - X ^ j)) := by
          rw [hprod_k]
    _ = qFactorial (n - k) * ∏ j ∈ Finset.Icc (n - k + 1) n, (1 - X ^ j) := by
          rw [gaussianBinomial_mul_prod_one_sub n k hk]
    _ = qFactorial (n - k) * ((∏ j ∈ Finset.Icc (n - k + 1) n, qInteger j) * (1 - X) ^ k) := by
          rw [hprod_top]
    _ = qFactorial n * (1 - X) ^ k := by rw [hsplit]; ring

/-- **Parabolic Poincaré polynomial identity**:
`∑ w : MinCosetRep n k, X ^ (phiW w).card = abrPoly n k` for all `k ≤ n`. -/
public theorem sum_minCoset_X_pow_eq_abrPoly (n k : ℕ) (hk : k ≤ n) :
    ∑ w : MinCosetRep n k, (X : Polynomial ℤ) ^ (phiW w).card = abrPoly n k := by
  -- Multiply both sides by `L = ∑ u : LeviPerm n k, X ^ |invRoots u|` (which is nonzero!)
  let L : Polynomial ℤ :=
    qFactorial (n - k) * ∏ j ∈ Finset.Icc 1 k, (qInteger j * (1 + (X : Polynomial ℤ) ^ j))
  have hL_ne : L ≠ 0 := by
    dsimp only [L]
    rw [Finset.prod_mul_distrib, ← qFactorial_eq_prod_qInteger]
    exact mul_ne_zero (qFactorial_ne_zero _) (mul_ne_zero (qFactorial_ne_zero _) (prod_one_add_ne_zero _))
  apply mul_right_cancel₀ hL_ne
  -- LHS * L = ∑_{w, u} X^{|invRoots (w*u)|} = ∑_{g ∈ B_n} X^{|invRoots g|}
  have hLHS : (∑ w : MinCosetRep n k, (X : Polynomial ℤ) ^ (phiW w).card) * L =
      ∏ j ∈ Finset.Icc 1 n, (qInteger j * (1 + (X : Polynomial ℤ) ^ j)) := by
    dsimp only [L]
    rw [← sum_leviPerm_X_pow_invRoots hk, Finset.sum_mul]
    simp_rw [Finset.mul_sum, card_phiW_eq_card_invRoots, ← pow_add]
    rw [← Fintype.sum_prod_type (f := fun p : MinCosetRep n k × LeviPerm n k =>
      (X : Polynomial ℤ) ^ ((invRoots p.1.1).card + (invRoots p.2.1).card))]
    rw [Fintype.sum_equiv (parabolicEquiv n k)
      (fun p => (X : Polynomial ℤ) ^ ((invRoots p.1.1).card + (invRoots p.2.1).card))
      (fun g => (X : Polynomial ℤ) ^ (invRoots g).card)]
    · exact sum_signedPerm_X_pow_invRoots n
    · intro p
      dsimp only [parabolicEquiv]
      rw [← card_invRoots_mul_levi p.1 p.2]
      rfl
  -- RHS * L = abrPoly n k * L = ∏_{j=1}^n (qInteger j * (1 + X^j))
  have hRHS : abrPoly n k * L =
      ∏ j ∈ Finset.Icc 1 n, (qInteger j * (1 + (X : Polynomial ℤ) ^ j)) := by
    dsimp only [L, abrPoly]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← qFactorial_eq_prod_qInteger,
      ← qFactorial_eq_prod_qInteger]
    have hsplit_add : (∏ j ∈ Finset.Icc 1 k, (1 + (X : Polynomial ℤ) ^ j)) *
        (∏ j ∈ Finset.Icc (k + 1) n, (1 + (X : Polynomial ℤ) ^ j)) =
        ∏ j ∈ Finset.Icc 1 n, (1 + (X : Polynomial ℤ) ^ j) := by
      rw [← Finset.prod_union]
      · congr 1; ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      · rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    calc gaussianBinomial n k * (∏ j ∈ Finset.Icc (k + 1) n, (1 + X ^ j)) *
          (qFactorial (n - k) * (qFactorial k * ∏ j ∈ Finset.Icc 1 k, (1 + X ^ j)))
        = (gaussianBinomial n k * (qFactorial (n - k) * qFactorial k)) *
          ((∏ j ∈ Finset.Icc 1 k, (1 + X ^ j)) * ∏ j ∈ Finset.Icc (k + 1) n, (1 + X ^ j)) := by ring
      _ = qFactorial n * ∏ j ∈ Finset.Icc 1 n, (1 + X ^ j) := by
            rw [gaussianBinomial_mul_qFactorial n k hk, hsplit_add]
  rw [hLHS, hRHS]

/-- Coefficient-level Poincaré identity:
`#{w ∈ W^J | |Φ_w| = p} = (abrPoly n k).coeff p`. -/
public theorem card_minCoset_eq_abrPoly_coeff (n k p : ℕ) (hk : k ≤ n) :
    (((Finset.univ : Finset (MinCosetRep n k)).filter (fun w => (phiW w).card = p)).card : ℤ) =
      (abrPoly n k).coeff p := by
  rw [← sum_minCoset_X_pow_eq_abrPoly n k hk, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, Finset.sum_boole, eq_comm]

/-- Degree match: `|PhiU n k| = (abrPoly n k).natDegree` for all `k ≤ n`. -/
public theorem card_phiU_eq_abrPoly_natDegree (n k : ℕ) (hk : k ≤ n) :
    Fintype.card (PhiU n k) = (abrPoly n k).natDegree := by
  have h1 := two_mul_card_phiU hk
  have h2 := abrPoly_natDegree n k hk
  have hle : k * (k + 1) ≤ n * (n + 1) := Nat.mul_le_mul hk (Nat.succ_le_succ hk)
  have heven : 2 ∣ (n * (n + 1) - k * (k + 1)) := by
    have hsum : 2 * ∑ j ∈ Finset.Icc (k + 1) n, j = n * (n + 1) - k * (k + 1) :=
      two_mul_sum_Icc k n hk
    exact ⟨∑ j ∈ Finset.Icc (k + 1) n, j, hsum.symm⟩
  have halg : 2 * (k * (n - k)) + (n * (n + 1) - k * (k + 1)) = (n - k) * (n + 3 * k + 1) := by
    zify [hk, hle]; ring
  omega

end MinCosetAndPoincare

end FlagMajor
