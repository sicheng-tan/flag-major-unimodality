/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Pairwise
public import Mathlib.Tactic.Ring
public import FlagMajor.QBinomial
public import FlagMajor.Reductions
public import FlagMajor.SignedPerm
public import FlagMajor.Unimodal

/-!
# Flag-major generating functions over descent classes (ABR 2006)

This file formalizes Theorems 3.3, 4.2, and 4.3 of
R. M. Adin, F. Brenti, Y. Roichman,
*Equi-distribution over descent classes of the hyperoctahedral group*,
J. Combin. Theory Ser. A 113 (2006) 917–933.

The key results are:
* `fmaj_descentClassWithLast_eq` (Theorem 4.2): for every `n ≥ 1`,
  `M ⊆ Fin n`, and `i : ℤ`,
  `fmajGeneratingPoly (descentClassWithLast M i)` is either `0` (if `i` cannot
  occur as the last letter) or `X ^ (lastShift n i) * abrProd (n - 1) (shrinkM M i)`.
* `fmaj_descentClass_eq` (Theorem 3.3): for every `M ⊆ Fin n`,
  `fmajGeneratingPoly (descentClass M) = abrProd n M`.
-/

@[expose] public section

namespace FlagMajor

open _root_.Polynomial

/-- Generating function `∑_{σ ∈ S} q^{fmaj(σ)}` as a polynomial. -/
public noncomputable def fmajGeneratingPoly {n : ℕ} (S : Finset (SignedPerm n)) : Polynomial ℤ :=
  ∑ σ ∈ S, Polynomial.X ^ (σ.fmaj : ℕ)

/-- Descent-class slice `{σ | DesB(σ⁻¹) ⊆ M}`. -/
public noncomputable def descentClass {n : ℕ} (M : Finset (Fin n)) : Finset (SignedPerm n) := by
  classical
  exact Finset.univ.filter fun σ => σ.inv.desB ⊆ M

/-- Further slice with last letter `σ(n) = i`. -/
public noncomputable def descentClassWithLast {n : ℕ} (M : Finset (Fin n)) (i : ℤ) :
    Finset (SignedPerm n) := by
  classical
  exact (descentClass M).filter fun σ =>
    if hn : 0 < n then
      σ.entry ⟨n - 1, Nat.sub_one_lt_of_lt hn⟩ = i
    else
      False

section AbrProdAlgebra

/-- Product of `abrPoly m_{t+1} m_t` along a sorted list `m₁ < ⋯ < m_r < n` (with `m_{r+1} = n`). -/
noncomputable def abrProdList : ℕ → List ℕ → Polynomial ℤ
  | _, [] => 1
  | n, [m] => abrPoly n m
  | n, m₁ :: m₂ :: rest => abrPoly m₂ m₁ * abrProdList n (m₂ :: rest)

/-- Product of `∏_{u=1}^{m_{t+1} - m_t} (1 - X^u)` along a sorted list `m₁ < ⋯ < m_r < n`. -/
noncomputable def gapProd : ℕ → List ℕ → Polynomial ℤ
  | _, [] => 1
  | n, [m] => ∏ i ∈ Finset.Icc 1 (n - m), (1 - (X : Polynomial ℤ) ^ i)
  | n, m₁ :: m₂ :: rest =>
      (∏ i ∈ Finset.Icc 1 (m₂ - m₁), (1 - (X : Polynomial ℤ) ^ i)) * gapProd n (m₂ :: rest)

/-- Product formula attached to a descent set `M ⊆ Fin n`. -/
public noncomputable def abrProd (n : ℕ) (M : Finset (Fin n)) : Polynomial ℤ :=
  abrProdList n ((M.sort (· ≤ ·)).map Fin.val)

lemma abrProd_empty (n : ℕ) : abrProd n ∅ = 1 := by
  simp [abrProd, abrProdList]

lemma abrProd_singleton {n : ℕ} (k : Fin n) : abrProd n {k} = abrPoly n k.val := by
  simp [abrProd, abrProdList]

lemma abrProdList_coeff_nonneg (n : ℕ) (l : List ℕ) (i : ℕ) :
    0 ≤ (abrProdList n l).coeff i := by
  induction l generalizing i with
  | nil =>
    simp only [abrProdList, coeff_one]
    split_ifs <;> omega
  | cons a rest ih =>
    cases rest with
    | nil =>
      exact abrPoly_coeff_nonneg n a i
    | cons b rest' =>
      change 0 ≤ (abrPoly b a * abrProdList n (b :: rest')).coeff i
      rw [coeff_mul]
      exact Finset.sum_nonneg fun x _ =>
        mul_nonneg (abrPoly_coeff_nonneg b a x.1) (ih x.2)

lemma abrProd_coeff_nonneg (n : ℕ) (M : Finset (Fin n)) (i : ℕ) :
    0 ≤ (abrProd n M).coeff i :=
  abrProdList_coeff_nonneg n _ i

lemma gapProd_ne_zero (n : ℕ) (l : List ℕ) : gapProd n l ≠ 0 := by
  have h0 : (gapProd n l).coeff 0 = 1 := by
    induction l with
    | nil => simp [gapProd]
    | cons a rest ih =>
      cases rest with
      | nil =>
        simp only [gapProd]
        exact prod_one_sub_coeff_zero (n - a)
      | cons b rest' =>
        change ((∏ i ∈ Finset.Icc 1 (b - a), (1 - (X : Polynomial ℤ) ^ i)) *
          gapProd n (b :: rest')).coeff 0 = 1
        rw [mul_coeff_zero, prod_one_sub_coeff_zero (b - a), ih, one_mul]
  intro h
  rw [h, coeff_zero] at h0
  exact zero_ne_one h0

lemma prod_Icc_mul_prod_Icc {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → Polynomial ℤ) :
    (∏ j ∈ Finset.Icc (a + 1) b, f j) * (∏ j ∈ Finset.Icc (b + 1) c, f j) =
      ∏ j ∈ Finset.Icc (a + 1) c, f j := by
  rw [← Finset.prod_union]
  · congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  · rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega

lemma abrProdList_mul_gapProd (n : ℕ) (a : ℕ) (rest : List ℕ)
    (hinc : (a :: rest).Pairwise (· < ·)) (hlt : ∀ x ∈ a :: rest, x < n) :
    abrProdList n (a :: rest) * gapProd n (a :: rest) =
      ∏ j ∈ Finset.Icc (a + 1) n, (1 - (X : Polynomial ℤ) ^ (2 * j)) := by
  induction rest generalizing a with
  | nil =>
    simp only [abrProdList, gapProd]
    exact abrPoly_mul_prod_one_sub n a (Nat.le_of_lt (hlt a (by simp)))
  | cons b rest' ih =>
    have hab : a < b := List.rel_of_pairwise_cons hinc (by simp)
    have hinc' : (b :: rest').Pairwise (· < ·) := (List.pairwise_cons.mp hinc).2
    have hlt' : ∀ x ∈ b :: rest', x < n := fun x hx => hlt x (List.mem_cons_of_mem a hx)
    have hbn : b ≤ n := Nat.le_of_lt (hlt' b (by simp))
    change (abrPoly b a * abrProdList n (b :: rest')) *
      ((∏ i ∈ Finset.Icc 1 (b - a), (1 - (X : Polynomial ℤ) ^ i)) * gapProd n (b :: rest')) = _
    calc
      (abrPoly b a * abrProdList n (b :: rest')) *
          ((∏ i ∈ Finset.Icc 1 (b - a), (1 - (X : Polynomial ℤ) ^ i)) * gapProd n (b :: rest'))
        = (abrPoly b a * ∏ i ∈ Finset.Icc 1 (b - a), (1 - (X : Polynomial ℤ) ^ i)) *
            (abrProdList n (b :: rest') * gapProd n (b :: rest')) := by ring
      _ = (∏ j ∈ Finset.Icc (a + 1) b, (1 - (X : Polynomial ℤ) ^ (2 * j))) *
            (∏ j ∈ Finset.Icc (b + 1) n, (1 - (X : Polynomial ℤ) ^ (2 * j))) := by
          rw [abrPoly_mul_prod_one_sub b a (Nat.le_of_lt hab), ih b hinc' hlt']
      _ = ∏ j ∈ Finset.Icc (a + 1) n, (1 - (X : Polynomial ℤ) ^ (2 * j)) :=
          prod_Icc_mul_prod_Icc (Nat.le_of_lt hab) hbn _

/-- Monomial shift `shift(n, i)` contributed by the last letter `i ∈ {±1,…,±n}`. -/
public def lastShift (n : ℕ) (i : ℤ) : ℕ :=
  if 0 < i then n - i.natAbs else n + i.natAbs - 1

/-- Order-preserving lift of `j ∈ {±1,…,±m}` avoiding `±|i|`. -/
def liftBy (i j : ℤ) : ℤ :=
  let r := i.natAbs
  let aj := j.natAbs
  let val : ℕ := if aj < r then aj else aj + 1
  if 0 < j then (val : ℤ) else -(val : ℤ)

/-- Allowed last letters `σ(m+1)` for `σ ∈ descentClass M` (`M ⊆ Fin (m+1)`). -/
def allowedLast (m : ℕ) (M : Finset (Fin (m + 1))) : Finset ℤ :=
  insert ((m + 1 : ℕ) : ℤ)
    (((M.filter fun r => 0 < r.val).image fun r => (r.val : ℤ)) ∪
     (M.image fun r => -((r.val + 1 : ℕ) : ℤ)))

/-- Induced descent bound `M'_i ⊆ Fin m` after deleting the last letter `σ(m+1) = i`. -/
def shrinkM (m : ℕ) (M : Finset (Fin (m + 1))) (i : ℤ) : Finset (Fin m) :=
  let r := i.natAbs
  if r = m + 1 then
    Finset.univ.filter fun j : Fin m => j.castSucc ∈ M
  else
    Finset.univ.filter fun j : Fin m =>
      (j.val < r - 1 ∧ j.castSucc ∈ M) ∨ j.val = r - 1 ∨ (r ≤ j.val ∧ j.succ ∈ M)

/-- List-level `shrink` matching `shrinkM` on sorted lists `l ⊆ {0,…,m}`. -/
def shrinkListPosTop (m : ℕ) (l : List ℕ) : List ℕ :=
  l.filter (· < m)

def shrinkListPosElem (r : ℕ) (l : List ℕ) : List ℕ :=
  match l with
  | [] => []
  | a :: rest =>
    if a < r - 1 then a :: shrinkListPosElem r rest
    else if a = r - 1 then a :: rest.filter (· > r) |>.map (· - 1)
    else if a = r then (r - 1) :: rest.map (· - 1)
    else (a - 1) :: rest.map (· - 1)

def shrinkListNegElem (m r : ℕ) (l : List ℕ) : List ℕ :=
  if r = m then l.filter (· < m)
  else
    match l with
    | [] => []
    | a :: rest =>
      if a < r then a :: shrinkListNegElem m r rest
      else if a = r then r :: (rest.filter (· > r + 1)).map (· - 1)
      else (a - 1) :: rest.map (· - 1)

lemma prod_Icc_one_succ (k : ℕ) (hk : 1 ≤ k) :
    ∏ i ∈ Finset.Icc 1 k, (1 - (X : Polynomial ℤ) ^ i) =
      (∏ i ∈ Finset.Icc 1 (k - 1), (1 - (X : Polynomial ℤ) ^ i)) *
        (1 - (X : Polynomial ℤ) ^ k) := by
  have hk' : k = (k - 1) + 1 := by omega
  conv_lhs => rw [hk']
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ (k - 1) + 1), ← hk']

lemma gapProd_shift_all (m : ℕ) (l : List ℕ) (hpos : ∀ x ∈ l, 1 ≤ x) :
    gapProd (m - 1) (l.map (· - 1)) = gapProd m l := by
  induction l with
  | nil => simp [gapProd]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, gapProd]
      have ha : 1 ≤ a := hpos a (by simp)
      have hsub : m - 1 - (a - 1) = m - a := by omega
      rw [hsub]
    | cons b rest' =>
      simp only [List.map_cons, gapProd]
      have ha : 1 ≤ a := hpos a (by simp)
      have hb : 1 ≤ b := hpos b (by simp)
      have hsub : b - 1 - (a - 1) = b - a := by omega
      rw [hsub]
      congr 1
      exact ih (fun x hx => hpos x (List.mem_cons_of_mem a hx))

lemma abrProdList_shrinkPosTop (m : ℕ) (l : List ℕ)
    (hinc : l.Pairwise (· < ·)) (hlt : ∀ x ∈ l, x < m + 1) :
    abrProdList m (shrinkListPosTop m l) * (1 - (X : Polynomial ℤ) ^ (2 * (m + 1))) =
      (1 - (X : Polynomial ℤ) ^ (match l.getLast? with | none => 2 * (m + 1) | some last => m + 1 - last)) *
        abrProdList (m + 1) l := by
  induction l with
  | nil =>
    simp [shrinkListPosTop, abrProdList]
  | cons a rest ih =>
    cases rest with
    | nil =>
      have ham : a ≤ m := Nat.le_of_lt_succ (hlt a (by simp))
      by_cases htop : a = m
      · subst htop
        have hf : shrinkListPosTop a [a] = [] := by simp [shrinkListPosTop]
        rw [hf]
        simp only [abrProdList, List.getLast?_singleton, one_mul, show a + 1 - a = 1 by omega,
          pow_one]
        have hmul := abrPoly_mul_prod_one_sub (a + 1) a (by omega)
        have hsub : a + 1 - a = 1 := by omega
        rw [hsub, Finset.Icc_self, Finset.prod_singleton, pow_one,
          Finset.Icc_self, Finset.prod_singleton] at hmul
        rw [mul_comm (1 - X), hmul]
      · have hlt' : a < m := by omega
        have hf : shrinkListPosTop m [a] = [a] := by simp [shrinkListPosTop, hlt']
        rw [hf]
        simp only [abrProdList, List.getLast?_singleton]
        have hd_ne : ∏ i ∈ Finset.Icc 1 (m - a), (1 - (X : Polynomial ℤ) ^ i) ≠ 0 := by
          intro h
          have hc := congrArg (fun p : Polynomial ℤ => p.coeff 0) h
          rw [prod_one_sub_coeff_zero, coeff_zero] at hc
          exact one_ne_zero hc
        apply mul_right_cancel₀ hd_ne
        have h1 := abrPoly_mul_prod_one_sub m a (Nat.le_of_lt hlt')
        have h2 := abrPoly_mul_prod_one_sub (m + 1) a (by omega)
        have hgap : ∏ i ∈ Finset.Icc 1 (m + 1 - a), (1 - (X : Polynomial ℤ) ^ i) =
            (∏ i ∈ Finset.Icc 1 (m - a), (1 - (X : Polynomial ℤ) ^ i)) *
              (1 - (X : Polynomial ℤ) ^ (m + 1 - a)) := by
          have := prod_Icc_one_succ (m + 1 - a) (by omega)
          simpa [show m + 1 - a - 1 = m - a by omega] using this
        have htop_prod :
            ∏ j ∈ Finset.Icc (a + 1) (m + 1), (1 - (X : Polynomial ℤ) ^ (2 * j)) =
              (∏ j ∈ Finset.Icc (a + 1) m, (1 - (X : Polynomial ℤ) ^ (2 * j))) *
                (1 - (X : Polynomial ℤ) ^ (2 * (m + 1))) :=
          Finset.prod_Icc_succ_top (by omega : a + 1 ≤ m + 1) _
        calc
          abrPoly m a * (1 - X ^ (2 * (m + 1))) * ∏ i ∈ Finset.Icc 1 (m - a), (1 - X ^ i)
            = (abrPoly m a * ∏ i ∈ Finset.Icc 1 (m - a), (1 - X ^ i)) * (1 - X ^ (2 * (m + 1))) := by ring
          _ = ∏ j ∈ Finset.Icc (a + 1) (m + 1), (1 - X ^ (2 * j)) := by rw [h1, htop_prod]
          _ = abrPoly (m + 1) a * ∏ i ∈ Finset.Icc 1 (m + 1 - a), (1 - X ^ i) := h2.symm
          _ = (1 - X ^ (m + 1 - a)) * abrPoly (m + 1) a * ∏ i ∈ Finset.Icc 1 (m - a), (1 - X ^ i) := by
              rw [hgap]; ring
    | cons b rest' =>
      have hab : a < b := List.rel_of_pairwise_cons hinc (by simp)
      have hbm : b < m + 1 := hlt b (by simp)
      have ham : a < m := by omega
      have hinc' : (b :: rest').Pairwise (· < ·) := (List.pairwise_cons.mp hinc).2
      have hlt' : ∀ x ∈ b :: rest', x < m + 1 := fun x hx => hlt x (List.mem_cons_of_mem a hx)
      have hih := ih hinc' hlt'
      have hlast : (a :: b :: rest').getLast? = (b :: rest').getLast? := by
        simp [List.getLast?_cons_cons]
      rw [hlast]
      have hsh_cons : shrinkListPosTop m (a :: b :: rest') = a :: shrinkListPosTop m (b :: rest') := by
        simp [shrinkListPosTop, ham]
      rw [hsh_cons]
      cases hsh : shrinkListPosTop m (b :: rest') with
      | nil =>
        have hb_eq : b = m := by
          have hb_not : ¬ b < m := by
            intro hb_lt
            have hmem : b ∈ shrinkListPosTop m (b :: rest') := by simp [shrinkListPosTop, hb_lt]
            rw [hsh] at hmem; simp at hmem
          omega
        have hrest_nil : rest' = [] := by
          cases rest' with
          | nil => rfl
          | cons c rest'' =>
            have hbc : b < c := List.rel_of_pairwise_cons hinc' (by simp)
            have hcm : c < m + 1 := hlt' c (by simp)
            omega
        subst hrest_nil
        rw [hb_eq] at *
        simp only [abrProdList, List.getLast?_singleton, show m + 1 - m = 1 by omega, pow_one]
        have hmul := abrPoly_mul_prod_one_sub (m + 1) m (by omega)
        have hsub : m + 1 - m = 1 := by omega
        rw [hsub, Finset.Icc_self, Finset.prod_singleton, pow_one,
          Finset.Icc_self, Finset.prod_singleton] at hmul
        calc
          abrPoly m a * (1 - X ^ (2 * (m + 1)))
            = abrPoly m a * (abrPoly (m + 1) m * (1 - X)) := by rw [hmul]
          _ = (1 - X) * (abrPoly m a * abrPoly (m + 1) m) := by ring
      | cons c rest'' =>
        have hc_eq : c = b := by
          have hb_lt : b < m := by
            by_contra hb_ge
            have hb_eq : b = m := by omega
            have hrest_nil : rest' = [] := by
              cases rest' with
              | nil => rfl
              | cons d rest''' =>
                have hbd : b < d := List.rel_of_pairwise_cons hinc' (by simp)
                have hdm : d < m + 1 := hlt' d (by simp)
                omega
            subst hrest_nil
            rw [hb_eq] at hsh
            simp [shrinkListPosTop] at hsh
          simp [shrinkListPosTop, hb_lt] at hsh
          exact hsh.1.symm
        rw [hc_eq] at hsh ⊢
        rw [hsh] at hih
        change (abrPoly b a * abrProdList m (b :: rest'')) * (1 - X ^ (2 * (m + 1))) =
          _ * (abrPoly b a * abrProdList (m + 1) (b :: rest'))
        rw [mul_assoc, hih]
        ring

lemma eq_of_pairwise_lt : ∀ {l₁ l₂ : List ℕ},
    l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by have := (h b).mpr (by simp); simp at this
  | a :: _, [], _, _, h => by have := (h a).mp (by simp); simp at this
  | a :: t₁, b :: t₂, h₁, h₂, h => by
    have hab : a = b := by
      have ha : a ∈ b :: t₂ := (h a).mp (by simp)
      have hb : b ∈ a :: t₁ := (h b).mpr (by simp)
      rcases List.mem_cons.mp ha with rfl | ha'
      · rfl
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · have h1 := List.rel_of_pairwise_cons h₂ ha'
          have h2 := List.rel_of_pairwise_cons h₁ hb'
          omega
    subst hab
    congr 1
    refine eq_of_pairwise_lt (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2 fun x => ?_
    constructor
    · intro hx
      have hne : x ≠ a := ne_of_gt (List.rel_of_pairwise_cons h₁ hx)
      have := (h x).mp (List.mem_cons_of_mem a hx)
      exact (List.mem_cons.mp this).resolve_left hne
    · intro hx
      have hne : x ≠ a := ne_of_gt (List.rel_of_pairwise_cons h₂ hx)
      have := (h x).mpr (List.mem_cons_of_mem a hx)
      exact (List.mem_cons.mp this).resolve_left hne

lemma sort_map_val_pairwise {n : ℕ} (M : Finset (Fin n)) :
    ((M.sort (· ≤ ·)).map Fin.val).Pairwise (· < ·) := by
  have hnd : (M.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hle : (M.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hlt : (M.sort (· ≤ ·)).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hle ⊢
    rw [List.nodup_iff_injective_getElem] at hnd
    intro i j hi hj hij
    exact lt_of_le_of_ne (hle i j hi hj hij) fun h =>
      Nat.ne_of_lt hij (congrArg Fin.val (@hnd ⟨i, hi⟩ ⟨j, hj⟩ h))
  rw [List.pairwise_map]
  exact hlt

lemma mem_sort_map_val {n : ℕ} (M : Finset (Fin n)) (x : ℕ) :
    x ∈ (M.sort (· ≤ ·)).map Fin.val ↔ ∃ h : x < n, (⟨x, h⟩ : Fin n) ∈ M := by
  simp only [List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.isLt, ha⟩
  · rintro ⟨h, ha⟩
    exact ⟨⟨x, h⟩, ha, rfl⟩

lemma sort_map_val_eq_of_mem {n : ℕ} (M : Finset (Fin n)) {l : List ℕ}
    (hl : l.Pairwise (· < ·)) (hmem : ∀ x, x ∈ l ↔ ∃ h : x < n, (⟨x, h⟩ : Fin n) ∈ M) :
    (M.sort (· ≤ ·)).map Fin.val = l :=
  eq_of_pairwise_lt (sort_map_val_pairwise M) hl fun x => (mem_sort_map_val M x).trans (hmem x).symm

lemma gapProd_append (n : ℕ) (p : List ℕ) (a : ℕ) (q : List ℕ) :
    gapProd n (p ++ a :: q) = gapProd a (p ++ [a]) * gapProd n (a :: q) := by
  induction p with
  | nil =>
    simp [gapProd]
  | cons x p' ih =>
    cases p' with
    | nil =>
      simp [gapProd]
    | cons y p'' =>
      change (∏ i ∈ Finset.Icc 1 (y - x), (1 - (X : Polynomial ℤ) ^ i)) *
          gapProd n ((y :: p'') ++ a :: q) =
        ((∏ i ∈ Finset.Icc 1 (y - x), (1 - (X : Polynomial ℤ) ^ i)) *
          gapProd a ((y :: p'') ++ [a])) * gapProd n (a :: q)
      rw [ih, mul_assoc]

lemma abrProdList_ratio_of_same_head {m a : ℕ} {l l' : List ℕ} {d : ℕ}
    (hl : (a :: l).Pairwise (· < ·)) (hl_lt : ∀ x ∈ a :: l, x < m + 1)
    (hl' : (a :: l').Pairwise (· < ·)) (hl'_lt : ∀ x ∈ a :: l', x < m)
    (hgap : gapProd (m + 1) (a :: l) = (1 - (X : Polynomial ℤ) ^ d) * gapProd m (a :: l')) :
    abrProdList m (a :: l') * (1 - (X : Polynomial ℤ) ^ (2 * (m + 1))) =
      (1 - (X : Polynomial ℤ) ^ d) * abrProdList (m + 1) (a :: l) := by
  apply mul_right_cancel₀ (gapProd_ne_zero m (a :: l'))
  have h1 := abrProdList_mul_gapProd m a l' hl' hl'_lt
  have h2 := abrProdList_mul_gapProd (m + 1) a l hl hl_lt
  have htop :
      ∏ j ∈ Finset.Icc (a + 1) (m + 1), (1 - (X : Polynomial ℤ) ^ (2 * j)) =
        (∏ j ∈ Finset.Icc (a + 1) m, (1 - (X : Polynomial ℤ) ^ (2 * j))) *
          (1 - (X : Polynomial ℤ) ^ (2 * (m + 1))) :=
    Finset.prod_Icc_succ_top (by have := hl'_lt a (by simp); omega : a + 1 ≤ m + 1) _
  calc
    abrProdList m (a :: l') * (1 - X ^ (2 * (m + 1))) * gapProd m (a :: l')
      = (abrProdList m (a :: l') * gapProd m (a :: l')) * (1 - X ^ (2 * (m + 1))) := by ring
    _ = ∏ j ∈ Finset.Icc (a + 1) (m + 1), (1 - X ^ (2 * j)) := by rw [h1, htop]
    _ = abrProdList (m + 1) (a :: l) * gapProd (m + 1) (a :: l) := h2.symm
    _ = (1 - X ^ d) * abrProdList (m + 1) (a :: l) * gapProd m (a :: l') := by rw [hgap]; ring

lemma abrProdList_ratio_pos_first {m r : ℕ} {q : List ℕ} (hr : 1 ≤ r)
    (hl : (r :: q).Pairwise (· < ·)) (hl_lt : ∀ x ∈ r :: q, x < m + 1) :
    abrProdList m ((r :: q).map (· - 1)) * (1 - (X : Polynomial ℤ) ^ (2 * (m + 1))) =
      (1 - (X : Polynomial ℤ) ^ (2 * r)) * abrProdList (m + 1) (r :: q) := by
  have hpos : ∀ x ∈ r :: q, 1 ≤ x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hr
    · have := List.rel_of_pairwise_cons hl hx'; omega
  have hinc' : ((r - 1) :: q.map (· - 1)).Pairwise (· < ·) := by
    change ((r :: q).map (· - 1)).Pairwise (· < ·)
    rw [List.pairwise_map]
    exact hl.imp_of_mem fun {x y} hx hy hxy => by
      have := hpos x hx; have := hpos y hy; omega
  have hlt' : ∀ x ∈ (r - 1) :: q.map (· - 1), x < m := by
    intro x hx
    change x ∈ (r :: q).map (· - 1) at hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    have := hl_lt y hy; have := hpos y hy; omega
  have hgap : gapProd m ((r - 1) :: q.map (· - 1)) = gapProd (m + 1) (r :: q) := by
    simpa using gapProd_shift_all (m + 1) (r :: q) hpos
  apply mul_right_cancel₀ (gapProd_ne_zero (m + 1) (r :: q))
  have h1 := abrProdList_mul_gapProd m (r - 1) (q.map (· - 1)) hinc' hlt'
  have h2 := abrProdList_mul_gapProd (m + 1) r q hl hl_lt
  have hsub : r - 1 + 1 = r := by omega
  rw [hsub, hgap] at h1
  have hbot :
      ∏ j ∈ Finset.Icc r (m + 1), (1 - (X : Polynomial ℤ) ^ (2 * j)) =
        (1 - (X : Polynomial ℤ) ^ (2 * r)) *
          ∏ j ∈ Finset.Icc (r + 1) (m + 1), (1 - (X : Polynomial ℤ) ^ (2 * j)) := by
    have hr_le : r ≤ m + 1 := Nat.le_of_lt (hl_lt r (by simp))
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hr_le⟩)]
    refine congrArg ((1 - (X : Polynomial ℤ) ^ (2 * r)) * ·) (Finset.prod_congr ?_ fun _ _ => rfl)
    ext j
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  have htop :
      ∏ j ∈ Finset.Icc r (m + 1), (1 - (X : Polynomial ℤ) ^ (2 * j)) =
        (∏ j ∈ Finset.Icc r m, (1 - (X : Polynomial ℤ) ^ (2 * j))) *
          (1 - (X : Polynomial ℤ) ^ (2 * (m + 1))) :=
    Finset.prod_Icc_succ_top (by have := hl_lt r (by simp); omega : r ≤ m + 1) _
  change abrProdList m ((r - 1) :: q.map (· - 1)) * (1 - X ^ (2 * (m + 1))) *
      gapProd (m + 1) (r :: q) = _
  calc
    abrProdList m ((r - 1) :: q.map (· - 1)) * (1 - X ^ (2 * (m + 1))) * gapProd (m + 1) (r :: q)
      = (abrProdList m ((r - 1) :: q.map (· - 1)) * gapProd (m + 1) (r :: q)) *
          (1 - X ^ (2 * (m + 1))) := by ring
    _ = ∏ j ∈ Finset.Icc r (m + 1), (1 - X ^ (2 * j)) := by rw [h1, htop]
    _ = (1 - X ^ (2 * r)) * ∏ j ∈ Finset.Icc (r + 1) (m + 1), (1 - X ^ (2 * j)) := hbot
    _ = (1 - X ^ (2 * r)) * abrProdList (m + 1) (r :: q) * gapProd (m + 1) (r :: q) := by
        rw [← h2]; ring

lemma abrProd_shrinkM_pos_top (m : ℕ) (M : Finset (Fin (m + 1))) :
    abrProd m (shrinkM m M ((m + 1 : ℕ) : ℤ)) * (1 - (X : Polynomial ℤ) ^ (2 * (m + 1))) =
      (1 - (X : Polynomial ℤ) ^
        (match ((M.sort (· ≤ ·)).map Fin.val).getLast? with
         | none => 2 * (m + 1)
         | some last => m + 1 - last)) *
        abrProd (m + 1) M := by
  have hsh : ((shrinkM m M ((m + 1 : ℕ) : ℤ)).sort (· ≤ ·)).map Fin.val =
      shrinkListPosTop m ((M.sort (· ≤ ·)).map Fin.val) := by
    refine sort_map_val_eq_of_mem _ ?_ ?_
    · exact (sort_map_val_pairwise M).filter _
    · intro x
      simp only [shrinkListPosTop, List.mem_filter, decide_eq_true_eq, mem_sort_map_val,
        shrinkM, Int.natAbs_natCast, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hxM⟩, hxm⟩
        exact ⟨hxm, hxM⟩
      · rintro ⟨hxm, hxM⟩
        exact ⟨⟨by omega, hxM⟩, hxm⟩
  unfold abrProd
  rw [hsh]
  refine abrProdList_shrinkPosTop m _ (sort_map_val_pairwise M) ?_
  intro x hx
  exact ((mem_sort_map_val M x).mp hx).1

lemma abrProd_shrinkM_pos_elem {m : ℕ} (M : Finset (Fin (m + 1)))
    {p q : List ℕ} {r : ℕ} (hr : 1 ≤ r)
    (hsplit : (M.sort (· ≤ ·)).map Fin.val = p ++ r :: q) :
    abrProd m (shrinkM m M (r : ℤ)) * (1 - (X : Polynomial ℤ) ^ (2 * (m + 1))) =
      (1 - (X : Polynomial ℤ) ^ (match p.getLast? with | none => 2 * r | some prev => r - prev)) *
        abrProd (m + 1) M := by
  have hinc : (p ++ r :: q).Pairwise (· < ·) := hsplit ▸ sort_map_val_pairwise M
  have hlt : ∀ x ∈ p ++ r :: q, x < m + 1 := fun x hx =>
    ((mem_sort_map_val M x).mp (hsplit ▸ hx)).1
  have hr_lt : r < m + 1 := hlt r (by simp)
  have hp_lt : ∀ x ∈ p, x < r := fun x hx =>
    (List.pairwise_append.mp hinc).2.2 x hx r (by simp)
  have hq_gt : ∀ x ∈ q, r < x := fun x hx =>
    List.rel_of_pairwise_cons (List.pairwise_append.mp hinc).2.1 hx
  have hmem_M : ∀ x : ℕ, (∃ h : x < m + 1, (⟨x, h⟩ : Fin (m + 1)) ∈ M) ↔ x ∈ p ++ r :: q := by
    intro x; rw [← mem_sort_map_val M x, hsplit]
  have hr_ne : r ≠ m + 1 := by omega
  cases p using List.reverseRecOn with
  | nil =>
    simp only [List.nil_append, List.getLast?_nil] at hsplit hinc hlt ⊢
    have hsh : ((shrinkM m M (r : ℤ)).sort (· ≤ ·)).map Fin.val = (r :: q).map (· - 1) := by
      refine sort_map_val_eq_of_mem _ ?_ ?_
      · rw [List.pairwise_map]
        exact hinc.imp_of_mem fun {x y} hx hy hxy => by
          have hx1 : 1 ≤ x := by
            rcases List.mem_cons.mp hx with rfl | hx'; · exact hr
            · have := hq_gt x hx'; omega
          have hy1 : 1 ≤ y := by
            rcases List.mem_cons.mp hy with rfl | hy'; · exact hr
            · have := hq_gt y hy'; omega
          omega
      · intro x
        simp only [shrinkM, Int.natAbs_natCast, hr_ne, ↓reduceIte, Finset.mem_filter,
          Finset.mem_univ, true_and, List.mem_map]
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hy_lt : y < m + 1 := hlt y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨by omega, Or.inr (Or.inl rfl)⟩
          · have hyr : r < y := hq_gt y hy'
            refine ⟨by omega, Or.inr (Or.inr ⟨by omega, ?_⟩)⟩
            have hyM := (hmem_M y).mpr (by simp [hy'])
            obtain ⟨_, hyM⟩ := hyM
            convert hyM using 1
            ext; dsimp; omega
        · rintro ⟨hxm, hcase | hcase | ⟨hge, hM⟩⟩
          · exfalso
            have hxM := (hmem_M x).mp ⟨by omega, hcase.2⟩
            simp only [List.nil_append, List.mem_cons] at hxM
            rcases hxM with rfl | hx'
            · omega
            · have := hq_gt x hx'; omega
          · exact ⟨r, by simp, by omega⟩
          · have hx1 := (hmem_M (x + 1)).mp ⟨by omega, hM⟩
            simp only [List.nil_append] at hx1
            exact ⟨x + 1, hx1, by omega⟩
    unfold abrProd
    rw [hsplit, hsh]
    exact abrProdList_ratio_pos_first hr hinc hlt
  | append_singleton p₀ prev =>
    have hlast_p : (p₀ ++ [prev]).getLast? = some prev := by simp
    rw [hlast_p]
    have hinc_split : ((p₀ ++ [prev]) ++ r :: q).Pairwise (· < ·) := hinc
    simp only [List.append_assoc, List.singleton_append] at hsplit hinc hlt hmem_M
    have hprev_lt : prev < r := hp_lt prev (by simp)
    have hinc_p : (p₀ ++ [prev]).Pairwise (· < ·) := (List.pairwise_append.mp hinc_split).1
    have hp₀_lt : ∀ x ∈ p₀, x < prev := fun x hx =>
      (List.pairwise_append.mp hinc_p).2.2 x hx prev (by simp)
    have hinc_q : q.Pairwise (· < ·) :=
      (List.pairwise_cons.mp (List.pairwise_append.mp hinc_split).2.1).2
    let l' : List ℕ :=
      if prev < r - 1 then p₀ ++ prev :: (r - 1) :: q.map (· - 1)
      else p₀ ++ prev :: q.map (· - 1)
    have hl'_inc : l'.Pairwise (· < ·) := by
      dsimp only [l']
      split_ifs with hlt1
      · rw [List.pairwise_append]
        refine ⟨(List.pairwise_append.mp hinc_p).1, ?_, ?_⟩
        · rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_map]
          refine ⟨?_, ⟨?_, hinc_q.imp_of_mem fun {x y} hx hy hxy => by
            have := hq_gt x hx; have := hq_gt y hy; omega⟩⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hlt1
            · rcases List.mem_map.mp hx' with ⟨y, hy, rfl⟩
              have := hq_gt y hy; omega
          · intro x hx
            rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
            have := hq_gt y hy; omega
        · intro x hx y hy
          have hxp : x < prev := hp₀_lt x hx
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hxp
          · rcases List.mem_cons.mp hy' with rfl | hy''
            · omega
            · rcases List.mem_map.mp hy'' with ⟨z, hz, rfl⟩
              have := hq_gt z hz; omega
      · rw [List.pairwise_append]
        refine ⟨(List.pairwise_append.mp hinc_p).1, ?_, ?_⟩
        · rw [List.pairwise_cons, List.pairwise_map]
          refine ⟨?_, hinc_q.imp_of_mem fun {x y} hx hy hxy => by
            have := hq_gt x hx; have := hq_gt y hy; omega⟩
          intro x hx
          rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
          have := hq_gt y hy; omega
        · intro x hx y hy
          have hxp : x < prev := hp₀_lt x hx
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hxp
          · rcases List.mem_map.mp hy' with ⟨z, hz, rfl⟩
            have := hq_gt z hz; omega
    have hl'_lt : ∀ x ∈ l', x < m := by
      intro x hx
      dsimp only [l'] at hx
      split_ifs at hx with hlt1
      · simp only [List.mem_append, List.mem_cons, List.mem_map] at hx
        rcases hx with hx | rfl | rfl | ⟨y, hy, rfl⟩
        · have := hp₀_lt x hx; omega
        · omega
        · omega
        · have := hlt y (by simp [hy]); have := hq_gt y hy; omega
      · simp only [List.mem_append, List.mem_cons, List.mem_map] at hx
        rcases hx with hx | rfl | ⟨y, hy, rfl⟩
        · have := hp₀_lt x hx; omega
        · omega
        · have := hlt y (by simp [hy]); have := hq_gt y hy; omega
    have hsh : ((shrinkM m M (r : ℤ)).sort (· ≤ ·)).map Fin.val = l' := by
      refine sort_map_val_eq_of_mem _ hl'_inc ?_
      intro x
      simp only [shrinkM, Int.natAbs_natCast, hr_ne, ↓reduceIte, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hx
        refine ⟨hl'_lt x hx, ?_⟩
        dsimp only [l'] at hx
        split_ifs at hx with hlt1
        · simp only [List.mem_append, List.mem_cons, List.mem_map] at hx
          rcases hx with hx | rfl | rfl | ⟨y, hy, rfl⟩
          · left
            refine ⟨by have := hp₀_lt x hx; omega, ?_⟩
            obtain ⟨_, hM⟩ := (hmem_M x).mpr (by simp [hx])
            exact hM
          · left
            refine ⟨hlt1, ?_⟩
            obtain ⟨_, hM⟩ := (hmem_M x).mpr (by simp)
            exact hM
          · exact Or.inr (Or.inl rfl)
          · right; right
            have hyr := hq_gt y hy
            refine ⟨by omega, ?_⟩
            obtain ⟨_, hM⟩ := (hmem_M y).mpr (by simp [hy])
            convert hM using 1; ext; dsimp; omega
        · simp only [List.mem_append, List.mem_cons, List.mem_map] at hx
          rcases hx with hx | rfl | ⟨y, hy, rfl⟩
          · left
            refine ⟨by have := hp₀_lt x hx; omega, ?_⟩
            obtain ⟨_, hM⟩ := (hmem_M x).mpr (by simp [hx])
            exact hM
          · exact Or.inr (Or.inl (by omega))
          · right; right
            have hyr := hq_gt y hy
            refine ⟨by omega, ?_⟩
            obtain ⟨_, hM⟩ := (hmem_M y).mpr (by simp [hy])
            convert hM using 1; ext; dsimp; omega
      · rintro ⟨hxm, hcase | hcase | ⟨hge, hM⟩⟩
        · have hxM := (hmem_M x).mp ⟨by omega, hcase.2⟩
          simp only [List.mem_append, List.mem_cons] at hxM
          dsimp only [l']
          split_ifs with hlt1
          · simp only [List.mem_append, List.mem_cons, List.mem_map]
            rcases hxM with hx | rfl | rfl | hx
            · exact Or.inl hx
            · exact Or.inr (Or.inl rfl)
            · omega
            · have := hq_gt x hx; omega
          · simp only [List.mem_append, List.mem_cons, List.mem_map]
            rcases hxM with hx | rfl | rfl | hx
            · exact Or.inl hx
            · omega
            · omega
            · have := hq_gt x hx; omega
        · dsimp only [l']
          split_ifs with hlt1
          · simp [hcase]
          · simp [show x = prev by omega]
        · have hxM := (hmem_M (x + 1)).mp ⟨by omega, hM⟩
          simp only [List.mem_append, List.mem_cons] at hxM
          have hx_in_q : x + 1 ∈ q := by
            rcases hxM with hx | h1 | h2 | hx
            · have := hp₀_lt (x + 1) hx; omega
            · omega
            · omega
            · exact hx
          dsimp only [l']
          split_ifs
          · simp only [List.mem_append, List.mem_cons, List.mem_map]
            exact Or.inr (Or.inr (Or.inr ⟨x + 1, hx_in_q, by omega⟩))
          · simp only [List.mem_append, List.mem_cons, List.mem_map]
            exact Or.inr (Or.inr ⟨x + 1, hx_in_q, by omega⟩)
    have hgap : gapProd (m + 1) (p₀ ++ prev :: r :: q) =
        (1 - (X : Polynomial ℤ) ^ (r - prev)) * gapProd m l' := by
      have hqpos : ∀ x ∈ r :: q, 1 ≤ x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hr
        · have := hq_gt x hx'; omega
      have hshift : gapProd m ((r - 1) :: q.map (· - 1)) = gapProd (m + 1) (r :: q) := by
        simpa using gapProd_shift_all (m + 1) (r :: q) hqpos
      rw [gapProd_append (m + 1) p₀ prev (r :: q)]
      dsimp only [l']
      split_ifs with hlt1
      · rw [gapProd_append m p₀ prev ((r - 1) :: q.map (· - 1))]
        change gapProd prev (p₀ ++ [prev]) *
            ((∏ i ∈ Finset.Icc 1 (r - prev), (1 - X ^ i)) * gapProd (m + 1) (r :: q)) =
          (1 - X ^ (r - prev)) * (gapProd prev (p₀ ++ [prev]) *
            ((∏ i ∈ Finset.Icc 1 (r - 1 - prev), (1 - X ^ i)) *
              gapProd m ((r - 1) :: q.map (· - 1))))
        rw [hshift, prod_Icc_one_succ (r - prev) (by omega),
          show r - prev - 1 = r - 1 - prev by omega]
        ring
      · have hprev_eq : prev = r - 1 := by omega
        rw [gapProd_append m p₀ prev (q.map (· - 1)), hprev_eq, hshift]
        change gapProd (r - 1) (p₀ ++ [r - 1]) *
            ((∏ i ∈ Finset.Icc 1 (r - (r - 1)), (1 - X ^ i)) * gapProd (m + 1) (r :: q)) = _
        have h1 : r - (r - 1) = 1 := by omega
        rw [h1, Finset.Icc_self, Finset.prod_singleton, pow_one]
        ring
    unfold abrProd
    rw [hsplit, hsh]
    cases p₀ with
    | nil =>
      dsimp only [l'] at hl'_inc hl'_lt hgap ⊢
      simp only [List.nil_append] at hinc hlt hl'_inc hl'_lt hgap ⊢
      split_ifs at hl'_inc hl'_lt hgap ⊢ <;>
        exact abrProdList_ratio_of_same_head hinc hlt hl'_inc hl'_lt hgap
    | cons a p₁ =>
      dsimp only [l'] at hl'_inc hl'_lt hgap ⊢
      simp only [List.cons_append] at hinc hlt hl'_inc hl'_lt hgap ⊢
      split_ifs at hl'_inc hl'_lt hgap ⊢ <;>
        exact abrProdList_ratio_of_same_head hinc hlt hl'_inc hl'_lt hgap

lemma abrProd_shrinkM_neg_elem {m : ℕ} (M : Finset (Fin (m + 1)))
    {p q : List ℕ} {r : ℕ}
    (hsplit : (M.sort (· ≤ ·)).map Fin.val = p ++ r :: q) :
    abrProd m (shrinkM m M (-((r + 1 : ℕ) : ℤ))) * (1 - (X : Polynomial ℤ) ^ (2 * (m + 1))) =
      (1 - (X : Polynomial ℤ) ^ (match q.head? with | none => m + 1 - r | some next => next - r)) *
        abrProd (m + 1) M := by
  have hinc : (p ++ r :: q).Pairwise (· < ·) := hsplit ▸ sort_map_val_pairwise M
  have hlt : ∀ x ∈ p ++ r :: q, x < m + 1 := fun x hx =>
    ((mem_sort_map_val M x).mp (hsplit ▸ hx)).1
  have hr_lt : r < m + 1 := hlt r (by simp)
  have hp_lt : ∀ x ∈ p, x < r := fun x hx =>
    (List.pairwise_append.mp hinc).2.2 x hx r (by simp)
  have hq_gt : ∀ x ∈ q, r < x := fun x hx =>
    List.rel_of_pairwise_cons (List.pairwise_append.mp hinc).2.1 hx
  have hmem_M : ∀ x : ℕ, (∃ h : x < m + 1, (⟨x, h⟩ : Fin (m + 1)) ∈ M) ↔ x ∈ p ++ r :: q := by
    intro x; rw [← mem_sort_map_val M x, hsplit]
  cases q with
  | nil =>
    simp only [List.head?_nil]
    have heq : shrinkM m M (-((r + 1 : ℕ) : ℤ)) = shrinkM m M ((m + 1 : ℕ) : ℤ) := by
      ext j
      simp only [shrinkM, Int.natAbs_neg, Int.natAbs_natCast, ↓reduceIte, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases hrm : r + 1 = m + 1
      · simp [hrm]
      · simp only [hrm, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
          show r + 1 - 1 = r by omega]
        constructor
        · rintro (⟨_, hM⟩ | heq | ⟨hge, hM⟩)
          · exact hM
          · obtain ⟨_, hM⟩ := (hmem_M r).mpr (by simp)
            convert hM using 1; ext; exact heq
          · exfalso
            have hjM := (hmem_M (j.val + 1)).mp ⟨by omega, hM⟩
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hjM
            rcases hjM with hj | hj
            · have := hp_lt (j.val + 1) hj; omega
            · omega
        · intro hM
          have hjM := (hmem_M j.val).mp ⟨by omega, hM⟩
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hjM
          rcases hjM with hj | hj
          · exact Or.inl ⟨hp_lt j.val hj, hM⟩
          · exact Or.inr (Or.inl hj)
    rw [heq]
    have hlast : ((M.sort (· ≤ ·)).map Fin.val).getLast? = some r := by
      rw [hsplit]; simp
    simpa [hlast] using abrProd_shrinkM_pos_top m M
  | cons next q₀ =>
    simp only [List.head?_cons]
    have hnext_gt : r < next := hq_gt next (by simp)
    have hnext_lt : next < m + 1 := hlt next (by simp)
    have hr1_ne : r + 1 ≠ m + 1 := by omega
    have hinc_p : p.Pairwise (· < ·) := (List.pairwise_append.mp hinc).1
    have hinc_q₀ : q₀.Pairwise (· < ·) :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_append.mp hinc).2.1).2).2
    have hq₀_gt : ∀ x ∈ q₀, next < x := fun x hx =>
      List.rel_of_pairwise_cons (List.pairwise_cons.mp (List.pairwise_append.mp hinc).2.1).2 hx
    let l' : List ℕ :=
      if r + 1 < next then p ++ r :: (next - 1) :: q₀.map (· - 1)
      else p ++ r :: q₀.map (· - 1)
    have hl'_inc : l'.Pairwise (· < ·) := by
      dsimp only [l']
      split_ifs with hlt1
      · rw [List.pairwise_append]
        refine ⟨hinc_p, ?_, ?_⟩
        · rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_map]
          refine ⟨?_, ⟨?_, hinc_q₀.imp_of_mem fun {x y} hx hy hxy => by
            have := hq₀_gt x hx; have := hq₀_gt y hy; omega⟩⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · omega
            · rcases List.mem_map.mp hx' with ⟨y, hy, rfl⟩
              have := hq₀_gt y hy; omega
          · intro x hx
            rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
            have := hq₀_gt y hy; omega
        · intro x hx y hy
          have hxr : x < r := hp_lt x hx
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hxr
          · rcases List.mem_cons.mp hy' with rfl | hy''
            · omega
            · rcases List.mem_map.mp hy'' with ⟨z, hz, rfl⟩
              have := hq₀_gt z hz; omega
      · rw [List.pairwise_append]
        refine ⟨hinc_p, ?_, ?_⟩
        · rw [List.pairwise_cons, List.pairwise_map]
          refine ⟨?_, hinc_q₀.imp_of_mem fun {x y} hx hy hxy => by
            have := hq₀_gt x hx; have := hq₀_gt y hy; omega⟩
          intro x hx
          rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
          have := hq₀_gt y hy; omega
        · intro x hx y hy
          have hxr : x < r := hp_lt x hx
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hxr
          · rcases List.mem_map.mp hy' with ⟨z, hz, rfl⟩
            have := hq₀_gt z hz; omega
    have hl'_lt : ∀ x ∈ l', x < m := by
      intro x hx
      dsimp only [l'] at hx
      split_ifs at hx with hlt1
      · simp only [List.mem_append, List.mem_cons, List.mem_map] at hx
        rcases hx with hx | rfl | rfl | ⟨y, hy, rfl⟩
        · have := hp_lt x hx; omega
        · omega
        · omega
        · have := hlt y (by simp [hy]); have := hq₀_gt y hy; omega
      · simp only [List.mem_append, List.mem_cons, List.mem_map] at hx
        rcases hx with hx | rfl | ⟨y, hy, rfl⟩
        · have := hp_lt x hx; omega
        · omega
        · have := hlt y (by simp [hy]); have := hq₀_gt y hy; omega
    have hsh : ((shrinkM m M (-((r + 1 : ℕ) : ℤ))).sort (· ≤ ·)).map Fin.val = l' := by
      refine sort_map_val_eq_of_mem _ hl'_inc ?_
      intro x
      simp only [shrinkM, Int.natAbs_neg, Int.natAbs_natCast, hr1_ne, ↓reduceIte,
        Finset.mem_filter, Finset.mem_univ, true_and, show r + 1 - 1 = r by omega]
      constructor
      · intro hx
        refine ⟨hl'_lt x hx, ?_⟩
        dsimp only [l'] at hx
        split_ifs at hx with hlt1
        · simp only [List.mem_append, List.mem_cons, List.mem_map] at hx
          rcases hx with hx | rfl | rfl | ⟨y, hy, rfl⟩
          · left
            refine ⟨hp_lt x hx, ?_⟩
            obtain ⟨_, hM⟩ := (hmem_M x).mpr (by simp [hx])
            exact hM
          · exact Or.inr (Or.inl rfl)
          · right; right
            refine ⟨by omega, ?_⟩
            obtain ⟨_, hM⟩ := (hmem_M next).mpr (by simp)
            convert hM using 1; ext; dsimp; omega
          · right; right
            have hy_gt := hq₀_gt y hy
            refine ⟨by omega, ?_⟩
            obtain ⟨_, hM⟩ := (hmem_M y).mpr (by simp [hy])
            convert hM using 1; ext; dsimp; omega
        · simp only [List.mem_append, List.mem_cons, List.mem_map] at hx
          rcases hx with hx | rfl | ⟨y, hy, rfl⟩
          · left
            refine ⟨hp_lt x hx, ?_⟩
            obtain ⟨_, hM⟩ := (hmem_M x).mpr (by simp [hx])
            exact hM
          · exact Or.inr (Or.inl rfl)
          · right; right
            have hy_gt := hq₀_gt y hy
            refine ⟨by omega, ?_⟩
            obtain ⟨_, hM⟩ := (hmem_M y).mpr (by simp [hy])
            convert hM using 1; ext; dsimp; omega
      · rintro ⟨hxm, hcase | hcase | ⟨hge, hM⟩⟩
        · have hxM := (hmem_M x).mp ⟨by omega, hcase.2⟩
          simp only [List.mem_append, List.mem_cons] at hxM
          have hx_in_p : x ∈ p := by
            rcases hxM with hx | h1 | h2 | hx
            · exact hx
            · omega
            · omega
            · have := hq₀_gt x hx; omega
          dsimp only [l']
          split_ifs <;> simp [hx_in_p]
        · dsimp only [l']
          split_ifs <;> simp [hcase]
        · have hxM := (hmem_M (x + 1)).mp ⟨by omega, hM⟩
          simp only [List.mem_append, List.mem_cons] at hxM
          dsimp only [l']
          split_ifs with hlt1
          · simp only [List.mem_append, List.mem_cons, List.mem_map]
            rcases hxM with hx | h1 | h2 | hx
            · have := hp_lt (x + 1) hx; omega
            · omega
            · exact Or.inr (Or.inr (Or.inl (by omega)))
            · exact Or.inr (Or.inr (Or.inr ⟨x + 1, hx, by omega⟩))
          · simp only [List.mem_append, List.mem_cons, List.mem_map]
            rcases hxM with hx | h1 | h2 | hx
            · have := hp_lt (x + 1) hx; omega
            · omega
            · omega
            · exact Or.inr (Or.inr ⟨x + 1, hx, by omega⟩)
    have hgap : gapProd (m + 1) (p ++ r :: next :: q₀) =
        (1 - (X : Polynomial ℤ) ^ (next - r)) * gapProd m l' := by
      have hqpos : ∀ x ∈ next :: q₀, 1 ≤ x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · have := hq₀_gt x hx'; omega
      have hshift : gapProd m ((next - 1) :: q₀.map (· - 1)) = gapProd (m + 1) (next :: q₀) := by
        simpa using gapProd_shift_all (m + 1) (next :: q₀) hqpos
      rw [gapProd_append (m + 1) p r (next :: q₀)]
      dsimp only [l']
      split_ifs with hlt1
      · rw [gapProd_append m p r ((next - 1) :: q₀.map (· - 1))]
        change gapProd r (p ++ [r]) *
            ((∏ i ∈ Finset.Icc 1 (next - r), (1 - X ^ i)) * gapProd (m + 1) (next :: q₀)) =
          (1 - X ^ (next - r)) * (gapProd r (p ++ [r]) *
            ((∏ i ∈ Finset.Icc 1 (next - 1 - r), (1 - X ^ i)) *
              gapProd m ((next - 1) :: q₀.map (· - 1))))
        rw [hshift, prod_Icc_one_succ (next - r) (by omega),
          show next - r - 1 = next - 1 - r by omega]
        ring
      · have hnext_eq : next - 1 = r := by omega
        rw [gapProd_append m p r (q₀.map (· - 1)), ← hnext_eq, hshift]
        change gapProd (next - 1) (p ++ [next - 1]) *
            ((∏ i ∈ Finset.Icc 1 (next - (next - 1)), (1 - X ^ i)) * gapProd (m + 1) (next :: q₀)) = _
        have h1 : next - (next - 1) = 1 := by omega
        rw [h1, Finset.Icc_self, Finset.prod_singleton, pow_one]
        ring
    unfold abrProd
    rw [hsplit, hsh]
    cases p with
    | nil =>
      dsimp only [l'] at hl'_inc hl'_lt hgap ⊢
      simp only [List.nil_append] at hinc hlt hl'_inc hl'_lt hgap ⊢
      split_ifs at hl'_inc hl'_lt hgap ⊢ <;>
        exact abrProdList_ratio_of_same_head hinc hlt hl'_inc hl'_lt hgap
    | cons a p₁ =>
      dsimp only [l'] at hl'_inc hl'_lt hgap ⊢
      simp only [List.cons_append] at hinc hlt hl'_inc hl'_lt hgap ⊢
      split_ifs at hl'_inc hl'_lt hgap ⊢ <;>
        exact abrProdList_ratio_of_same_head hinc hlt hl'_inc hl'_lt hgap

lemma telescoping_split {L : ℕ} (e : ℕ → ℕ) (c : ℕ) (hc : c ≤ L) (h0 : e 0 = 0) :
    ∑ t ∈ Finset.range L,
      (X : Polynomial ℤ) ^ (if t < c then e L else 0) *
        ((X : Polynomial ℤ) ^ (e t) - (X : Polynomial ℤ) ^ (e (t + 1))) =
    (X : Polynomial ℤ) ^ (e c) * (1 - (X : Polynomial ℤ) ^ (e L)) := by
  have htel : ∀ a b, a ≤ b →
      ∑ t ∈ Finset.Ico a b, ((X : Polynomial ℤ) ^ (e t) - (X : Polynomial ℤ) ^ (e (t + 1))) =
        (X : Polynomial ℤ) ^ (e a) - (X : Polynomial ℤ) ^ (e b) := by
    intro a b hab
    induction b with
    | zero =>
      obtain rfl : a = 0 := Nat.le_zero.mp hab
      simp
    | succ b ih =>
      by_cases h : a = b + 1
      · subst h; simp
      · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega)]
        ring
  have hpart : Finset.range L = Finset.Ico 0 c ∪ Finset.Ico c L := by
    ext t
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.Ico 0 c) (Finset.Ico c L) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_Ico] at h1 h2
    omega
  rw [hpart, Finset.sum_union hdisj]
  have h1 : ∑ t ∈ Finset.Ico 0 c,
      (X : Polynomial ℤ) ^ (if t < c then e L else 0) *
        ((X : Polynomial ℤ) ^ (e t) - (X : Polynomial ℤ) ^ (e (t + 1))) =
      (X : Polynomial ℤ) ^ (e L) * (1 - (X : Polynomial ℤ) ^ (e c)) := by
    calc
      ∑ t ∈ Finset.Ico 0 c,
          (X : Polynomial ℤ) ^ (if t < c then e L else 0) *
            ((X : Polynomial ℤ) ^ (e t) - (X : Polynomial ℤ) ^ (e (t + 1)))
        = ∑ t ∈ Finset.Ico 0 c,
            (X : Polynomial ℤ) ^ (e L) *
              ((X : Polynomial ℤ) ^ (e t) - (X : Polynomial ℤ) ^ (e (t + 1))) := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have hlt : t < c := (Finset.mem_Ico.mp ht).2
            simp [hlt]
      _ = (X : Polynomial ℤ) ^ (e L) *
            ∑ t ∈ Finset.Ico 0 c, ((X : Polynomial ℤ) ^ (e t) - (X : Polynomial ℤ) ^ (e (t + 1))) := by
            rw [← Finset.mul_sum]
      _ = (X : Polynomial ℤ) ^ (e L) * (1 - (X : Polynomial ℤ) ^ (e c)) := by
            rw [htel 0 c (Nat.zero_le c), h0, pow_zero]
  have h2 : ∑ t ∈ Finset.Ico c L,
      (X : Polynomial ℤ) ^ (if t < c then e L else 0) *
        ((X : Polynomial ℤ) ^ (e t) - (X : Polynomial ℤ) ^ (e (t + 1))) =
      (X : Polynomial ℤ) ^ (e c) - (X : Polynomial ℤ) ^ (e L) := by
    calc
      ∑ t ∈ Finset.Ico c L,
          (X : Polynomial ℤ) ^ (if t < c then e L else 0) *
            ((X : Polynomial ℤ) ^ (e t) - (X : Polynomial ℤ) ^ (e (t + 1)))
        = ∑ t ∈ Finset.Ico c L,
            ((X : Polynomial ℤ) ^ (e t) - (X : Polynomial ℤ) ^ (e (t + 1))) := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have hge : ¬ t < c := by have := (Finset.mem_Ico.mp ht).1; omega
            simp [hge]
      _ = (X : Polynomial ℤ) ^ (e c) - (X : Polynomial ℤ) ^ (e L) := htel c L hc
  rw [h1, h2]
  ring

lemma one_sub_X_pow_ne_zero {d : ℕ} (hd : 0 < d) : (1 - (X : Polynomial ℤ) ^ d) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : Polynomial ℤ => p.coeff 0) h
  rw [coeff_sub, coeff_one_zero, coeff_X_pow, ite_eq_right (by omega), coeff_zero] at hc
  omega

lemma list_split_at {l : List ℕ} {k : ℕ} (hk : k < l.length) :
    l = l.take k ++ l[k] :: l.drop (k + 1) := by
  conv_lhs => rw [← List.take_append_drop k l]
  rw [List.drop_eq_getElem_cons hk]

/-- **Algebraic telescoping core of ABR Theorem 4.2**:
multiplying the `n - 1` generating polynomials by `X^{2(m+1)}` on the descent
prefix `liftBy i j > i` and by `X^{[i < 0]}` shifts the sum to
`X^{lastShift (m + 2) i} * abrProd (m + 1) N`. -/
lemma abrProd_telescoping (m : ℕ) (N : Finset (Fin (m + 1))) (i : ℤ)
    (hi_abs : 1 ≤ i.natAbs ∧ i.natAbs ≤ m + 2)
    (hi_mem : i.natAbs = m + 2 ∨
      ∃ h : i.natAbs - 1 < m + 1, (⟨i.natAbs - 1, h⟩ : Fin (m + 1)) ∈ N) :
    (X : Polynomial ℤ) ^ (if i < 0 then 1 else 0) *
      ∑ j ∈ allowedLast m N,
        (X : Polynomial ℤ) ^ ((if i < liftBy i j then 2 * (m + 1) else 0) + lastShift (m + 1) j) *
          abrProd m (shrinkM m N j) =
    (X : Polynomial ℤ) ^ (lastShift (m + 2) i) * abrProd (m + 1) N := by
  let M : ℕ := m + 1
  let l : List ℕ := (N.sort (· ≤ ·)).map Fin.val
  have hl_inc : l.Pairwise (· < ·) := sort_map_val_pairwise N
  have hl_lt : ∀ x ∈ l, x < M := fun x hx => ((mem_sort_map_val N x).mp hx).1
  have hl_mem : ∀ x, x ∈ l ↔ ∃ h : x < M, (⟨x, h⟩ : Fin M) ∈ N := mem_sort_map_val N
  by_cases hs0 : l.length = 0
  · have hl_nil : l = [] := List.eq_nil_of_length_eq_zero hs0
    have hN_empty : N = ∅ := by
      ext a
      simp only [Finset.notMem_empty, iff_false]
      intro ha
      have : a.val ∈ l := (hl_mem a.val).mpr ⟨a.isLt, ha⟩
      rw [hl_nil] at this; simp at this
    subst hN_empty
    have hi_top : i.natAbs = m + 2 := by
      rcases hi_mem with h | ⟨_, h⟩
      · exact h
      · simp at h
    have hall : allowedLast m ∅ = {((m + 1 : ℕ) : ℤ)} := by
      simp [allowedLast]
    have hsh : shrinkM m ∅ ((m + 1 : ℕ) : ℤ) = ∅ := by
      ext j; simp only [shrinkM, Int.natAbs_natCast, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
        Finset.notMem_empty, true_and]
    rw [hall, Finset.sum_singleton, hsh, abrProd_empty, abrProd_empty, mul_one, mul_one]
    have hls : lastShift (m + 1) ((m + 1 : ℕ) : ℤ) = 0 := by
      simp only [lastShift, Int.natAbs_natCast, show (0 : ℤ) < ((m + 1 : ℕ) : ℤ) by omega,
        ↓reduceIte, Nat.sub_self]
    rw [hls, add_zero]
    by_cases hineg : i < 0
    · have hi_eq : i = -((m + 2 : ℕ) : ℤ) := by omega
      have hlift : liftBy i ((m + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) := by
        simp only [liftBy, Int.natAbs_natCast, hi_top, show m + 1 < m + 2 by omega, ↓reduceIte,
          show (0 : ℤ) < ((m + 1 : ℕ) : ℤ) by omega]
      have hlt_lift : i < liftBy i ((m + 1 : ℕ) : ℤ) := by rw [hlift]; omega
      have hlsi : lastShift (m + 2) i = 2 * m + 3 := by
        simp only [lastShift, show ¬ (0 < i) by omega, ↓reduceIte, hi_top]; omega
      simp only [hineg, ↓reduceIte, hlt_lift, hlsi, ← pow_add]
      congr 1; omega
    · have hi_eq : i = ((m + 2 : ℕ) : ℤ) := by omega
      have hlift : liftBy i ((m + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) := by
        simp only [liftBy, Int.natAbs_natCast, hi_top, show m + 1 < m + 2 by omega, ↓reduceIte,
          show (0 : ℤ) < ((m + 1 : ℕ) : ℤ) by omega]
      have hlt_lift : ¬ i < liftBy i ((m + 1 : ℕ) : ℤ) := by rw [hlift]; omega
      have hlsi : lastShift (m + 2) i = 0 := by
        simp only [lastShift, show 0 < i by omega, ↓reduceIte, hi_top]; omega
      simp only [hineg, ↓reduceIte, hlt_lift, hlsi, pow_zero, mul_one]
  · set s := l.length
    have hs : 1 ≤ s := Nat.pos_of_ne_zero hs0
    have hl_strict : ∀ ⦃a b : ℕ⦄ (ha : a < s) (hb : b < s), a < b → l[a] < l[b] := by
      intro a b ha hb hab
      exact (List.pairwise_iff_getElem.mp hl_inc) a b ha hb hab
    have hl_bound : ∀ ⦃k : ℕ⦄ (hk : k < s), l[k] < M := fun k hk =>
      hl_lt l[k] (List.getElem_mem hk)
    have hget_l : ∀ ⦃k : ℕ⦄ (hk : k < s), l.getD k 0 = l[k] := fun k hk => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    let e : ℕ → ℕ := fun k =>
      if k = 0 then 0
      else if k ≤ s then M - l.getD (s - k) 0
      else if k ≤ 2 * s then M + l.getD (k - s - 1) 0
      else 2 * M
    have he0 : e 0 = 0 := by simp [e]
    have heL : e (2 * s + 1) = 2 * M := by
      simp only [e, show 2 * s + 1 ≠ 0 by omega, show ¬ 2 * s + 1 ≤ s by omega,
        show ¬ 2 * s + 1 ≤ 2 * s by omega, ↓reduceIte]
    -- Choose the cut index `c ≤ 2 * s + 1` matching `i`
    have hc_exists : ∃ c ≤ 2 * s + 1,
        (if i < 0 then 1 else 0) + e c = lastShift (m + 2) i ∧
        ∀ j ∈ allowedLast m N,
          (i < liftBy i j ↔
            if j = (M : ℤ) then 0 < c
            else if 0 < j then
              ∃ k, ∃ hk : k < s, j = (l[k] : ℤ) ∧ s - k < c
            else
              ∃ k, ∃ hk : k < s, j = -((l[k] + 1 : ℕ) : ℤ) ∧ s + 1 + k < c) := by
      by_cases hi_top : i.natAbs = m + 2
      · by_cases hineg : i < 0
        · refine ⟨2 * s + 1, le_rfl, ?_, ?_⟩
          · rw [heL]
            simp only [hineg, ↓reduceIte, lastShift, show ¬ 0 < i by omega, hi_top]
            omega
          · intro j hj
            have hj_abs : 1 ≤ j.natAbs ∧ j.natAbs ≤ M := by
              simp only [allowedLast, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                Finset.mem_filter] at hj
              rcases hj with rfl | ⟨r, ⟨_, hr0⟩, rfl⟩ | ⟨r, _, rfl⟩
              · rw [Int.natAbs_natCast]; omega
              · rw [Int.natAbs_natCast]; have := r.isLt; omega
              · rw [Int.natAbs_neg, Int.natAbs_natCast]; have := r.isLt; omega
            have hlift_gt : i < liftBy i j := by
              dsimp only [liftBy]
              have hlt' : j.natAbs < i.natAbs := by omega
              simp only [hlt', ↓reduceIte]
              split_ifs <;> omega
            simp only [hlift_gt, true_iff]
            split_ifs with h1 h2
            · omega
            · simp only [allowedLast, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                Finset.mem_filter] at hj
              rcases hj with rfl | ⟨r, ⟨hrM, hr0⟩, rfl⟩ | ⟨r, _, rfl⟩
              · exact (h1 rfl).elim
              · have hmem : r.val ∈ l := (hl_mem r.val).mpr ⟨r.isLt, hrM⟩
                obtain ⟨k, hk, hlk⟩ := List.mem_iff_getElem.mp hmem
                exact ⟨k, hk, by omega, by omega⟩
              · omega
            · simp only [allowedLast, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                Finset.mem_filter] at hj
              rcases hj with rfl | ⟨r, _, rfl⟩ | ⟨r, hrM, rfl⟩
              · omega
              · omega
              · have hmem : r.val ∈ l := (hl_mem r.val).mpr ⟨r.isLt, hrM⟩
                obtain ⟨k, hk, hlk⟩ := List.mem_iff_getElem.mp hmem
                exact ⟨k, hk, by omega, by omega⟩
        · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
          · rw [he0]
            simp only [hineg, ↓reduceIte, lastShift, show 0 < i by omega, hi_top]
            omega
          · intro j hj
            have hj_abs : 1 ≤ j.natAbs ∧ j.natAbs ≤ M := by
              simp only [allowedLast, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                Finset.mem_filter] at hj
              rcases hj with rfl | ⟨r, ⟨_, hr0⟩, rfl⟩ | ⟨r, _, rfl⟩
              · rw [Int.natAbs_natCast]; omega
              · rw [Int.natAbs_natCast]; have := r.isLt; omega
              · rw [Int.natAbs_neg, Int.natAbs_natCast]; have := r.isLt; omega
            have hlift_not : ¬ i < liftBy i j := by
              dsimp only [liftBy]
              have hlt' : j.natAbs < i.natAbs := by omega
              simp only [hlt', ↓reduceIte]
              split_ifs <;> omega
            simp only [hlift_not, false_iff]
            split_ifs <;> simp
      · obtain ⟨hi_lt, hiN⟩ := hi_mem.resolve_left hi_top
        have hmem_i : i.natAbs - 1 ∈ l := (hl_mem (i.natAbs - 1)).mpr ⟨hi_lt, hiN⟩
        obtain ⟨p, hp, hlp⟩ := List.mem_iff_getElem.mp hmem_i
        have hip_abs : i.natAbs = l[p] + 1 := by omega
        by_cases hineg : i < 0
        · refine ⟨s + 1 + p, by omega, ?_, ?_⟩
          · have hec : e (s + 1 + p) = M + l[p] := by
              simp only [e, show s + 1 + p ≠ 0 by omega, show ¬ s + 1 + p ≤ s by omega,
                show s + 1 + p ≤ 2 * s by omega, ↓reduceIte,
                show s + 1 + p - s - 1 = p by omega]
              simp [List.getD_eq_getElem?_getD, hp]
            rw [hec]
            simp only [hineg, ↓reduceIte, lastShift, show ¬ 0 < i by omega, hip_abs]
            omega
          · intro j hj
            by_cases hjM : j = (M : ℤ)
            · subst hjM
              have hgt : i < liftBy i (M : ℤ) := by dsimp only [liftBy]; split_ifs <;> omega
              simp [hgt]
            · simp only [hjM, ↓reduceIte]
              by_cases hjpos : 0 < j
              · have hgt : i < liftBy i j := by dsimp only [liftBy]; split_ifs <;> omega
                simp only [hjpos, ↓reduceIte, hgt, true_iff]
                simp only [allowedLast, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                  Finset.mem_filter] at hj
                rcases hj with h | ⟨r, ⟨hrM, hr0⟩, rfl⟩ | ⟨r, _, rfl⟩
                · exact (hjM h).elim
                · have hmem : r.val ∈ l := (hl_mem r.val).mpr ⟨r.isLt, hrM⟩
                  obtain ⟨k, hk, hlk⟩ := List.mem_iff_getElem.mp hmem
                  exact ⟨k, hk, by omega, by omega⟩
                · omega
              · simp only [hjpos, ↓reduceIte]
                simp only [allowedLast, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                  Finset.mem_filter] at hj
                rcases hj with h | ⟨r, _, rfl⟩ | ⟨r, hrM, rfl⟩
                · omega
                · omega
                · have hmem : r.val ∈ l := (hl_mem r.val).mpr ⟨r.isLt, hrM⟩
                  obtain ⟨k, hk, hlk⟩ := List.mem_iff_getElem.mp hmem
                  have hlift_iff : i < liftBy i (-((r.val + 1 : ℕ) : ℤ)) ↔ k < p := by
                    dsimp only [liftBy]
                    have hneg_r : ¬ (0 : ℤ) < -((r.val + 1 : ℕ) : ℤ) := by omega
                    simp only [hneg_r, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast, hip_abs]
                    by_cases hkr : r.val + 1 < l[p] + 1
                    · simp only [hkr, ↓reduceIte]
                      have hkp : k < p := by
                        by_contra hge
                        rcases lt_or_eq_of_le (Nat.le_of_not_lt hge) with hlt | rfl
                        · have := hl_strict hp hk hlt; omega
                        · omega
                      have hlt_i : i < -((r.val + 1 : ℕ) : ℤ) := by omega
                      exact iff_of_true hlt_i hkp
                    · simp only [hkr, ↓reduceIte]
                      have hkp : ¬ k < p := by
                        intro hlt
                        have := hl_strict hk hp hlt; omega
                      have hlt_i : ¬ i < -((r.val + 1 + 1 : ℕ) : ℤ) := by omega
                      exact iff_of_false hlt_i hkp
                  rw [hlift_iff]
                  constructor
                  · intro hkp; exact ⟨k, hk, by omega, by omega⟩
                  · rintro ⟨k', hk', heq, hlt'⟩
                    have hkk' : k' = k := by
                      by_contra hne
                      rcases lt_or_gt_of_ne hne with h1 | h2
                      · have := hl_strict hk' hk h1; omega
                      · have := hl_strict hk hk' h2; omega
                    omega
        · refine ⟨s - p, by omega, ?_, ?_⟩
          · have hec : e (s - p) = M - l[p] := by
              simp only [e, show s - p ≠ 0 by omega, show s - p ≤ s by omega, ↓reduceIte,
                show s - (s - p) = p by omega]
              simp [List.getD_eq_getElem?_getD, hp]
            rw [hec]
            simp only [hineg, ↓reduceIte, lastShift, show 0 < i by omega, hip_abs]
            have := hl_bound hp
            omega
          · intro j hj
            by_cases hjM : j = (M : ℤ)
            · subst hjM
              have hgt : i < liftBy i (M : ℤ) := by
                dsimp only [liftBy]
                have hMlt : ¬ M < l[p] + 1 := by have := hl_bound hp; omega
                simp only [Int.natAbs_natCast, hip_abs, hMlt, ↓reduceIte,
                  show (0 : ℤ) < (M : ℤ) by omega]
                omega
              simp [hgt]; omega
            · simp only [hjM, ↓reduceIte]
              by_cases hjpos : 0 < j
              · simp only [hjpos, ↓reduceIte]
                simp only [allowedLast, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                  Finset.mem_filter] at hj
                rcases hj with h | ⟨r, ⟨hrM, hr0⟩, rfl⟩ | ⟨r, _, rfl⟩
                · exact (hjM h).elim
                · have hmem : r.val ∈ l := (hl_mem r.val).mpr ⟨r.isLt, hrM⟩
                  obtain ⟨k, hk, hlk⟩ := List.mem_iff_getElem.mp hmem
                  have hlift_iff : i < liftBy i (r.val : ℤ) ↔ p < k := by
                    dsimp only [liftBy]
                    simp only [hjpos, ↓reduceIte, Int.natAbs_natCast, hip_abs]
                    by_cases hkr : r.val < l[p] + 1
                    · simp only [hkr, ↓reduceIte]
                      have hpk : ¬ p < k := by
                        intro hlt
                        have := hl_strict hp hk hlt; omega
                      have hlt_i : ¬ i < (r.val : ℤ) := by omega
                      exact iff_of_false hlt_i hpk
                    · simp only [hkr, ↓reduceIte]
                      have hpk : p < k := by
                        by_contra hge
                        rcases lt_or_eq_of_le (Nat.le_of_not_lt hge) with hlt | rfl
                        · have := hl_strict hk hp hlt; omega
                        · omega
                      have hlt_i : i < ((r.val + 1 : ℕ) : ℤ) := by omega
                      exact iff_of_true hlt_i hpk
                  rw [hlift_iff]
                  constructor
                  · intro hpk; exact ⟨k, hk, by omega, by omega⟩
                  · rintro ⟨k', hk', heq, hlt'⟩
                    have hkk' : k' = k := by
                      by_contra hne
                      rcases lt_or_gt_of_ne hne with h1 | h2
                      · have := hl_strict hk' hk h1; omega
                      · have := hl_strict hk hk' h2; omega
                    omega
                · omega
              · simp only [hjpos, ↓reduceIte]
                have hgt : ¬ i < liftBy i j := by dsimp only [liftBy]; split_ifs <;> omega
                simp only [hgt, false_iff]
                rintro ⟨k, hk, _, hlt'⟩
                omega
    obtain ⟨c, hc_le, hc_shift, hc_iff⟩ := hc_exists
    -- Cancel the nonzero factor `1 - X^(2*M)`
    apply mul_right_cancel₀ (one_sub_X_pow_ne_zero (by omega : 0 < 2 * M))
    rw [mul_assoc, Finset.sum_mul]
    -- Show the sum over `allowedLast m N` equals the telescoping sum times `abrProd M N`
    have hsum_eq :
        ∑ j ∈ allowedLast m N,
          (X : Polynomial ℤ) ^ ((if i < liftBy i j then 2 * M else 0) + lastShift M j) *
            abrProd m (shrinkM m N j) * (1 - (X : Polynomial ℤ) ^ (2 * M)) =
        (∑ t ∈ Finset.range (2 * s + 1),
          (X : Polynomial ℤ) ^ (if t < c then e (2 * s + 1) else 0) *
            ((X : Polynomial ℤ) ^ (e t) - (X : Polynomial ℤ) ^ (e (t + 1)))) *
          abrProd M N := by
      rw [Finset.sum_mul]
      -- Define the map `toIdx : allowedLast m N → Finset.range (2 * s + 1)` via `t ↦ j`
      let fromIdx : ℕ → ℤ := fun t =>
        if t = 0 then (M : ℤ)
        else if t ≤ s then (l.getD (s - t) 0 : ℤ)
        else -((l.getD (t - s - 1) 0 + 1 : ℕ) : ℤ)
      have hterm_t : ∀ t ∈ Finset.range (2 * s + 1),
          (if t = s ∧ l[0] = 0 then (0 : Polynomial ℤ)
           else (X : Polynomial ℤ) ^
              ((if i < liftBy i (fromIdx t) then 2 * M else 0) + lastShift M (fromIdx t)) *
              abrProd m (shrinkM m N (fromIdx t)) * (1 - (X : Polynomial ℤ) ^ (2 * M))) =
          (X : Polynomial ℤ) ^ (if t < c then e (2 * s + 1) else 0) *
            ((X : Polynomial ℤ) ^ (e t) - (X : Polynomial ℤ) ^ (e (t + 1))) * abrProd M N := by
        intro t ht
        have ht_lt : t < 2 * s + 1 := Finset.mem_range.mp ht
        rw [heL]
        by_cases ht0 : t = 0
        · subst ht0
          simp only [show ¬ (0 = s ∧ l[0] = 0) by omega, ↓reduceIte, fromIdx, lastShift,
            show (0 : ℤ) < (M : ℤ) by omega, Int.natAbs_natCast, Nat.sub_self, add_zero]
          have hmemM : (M : ℤ) ∈ allowedLast m N := by simp [allowedLast, M]
          have hiff := hc_iff (M : ℤ) hmemM
          simp only [↓reduceIte] at hiff
          simp only [hiff]
          rw [mul_assoc, abrProd_shrinkM_pos_top m N]
          have hlast : l.getLast? = some l[s - 1] := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (show s - 1 < l.length by omega)]
          change _ * (_ * _) = _
          have hlast_eq :
              (match ((N.sort (· ≤ ·)).map Fin.val).getLast? with
               | none => 2 * (m + 1)
               | some last => m + 1 - last) = M - l[s - 1] := by
            change (match l.getLast? with | none => 2 * M | some last => M - last) = _
            rw [hlast]
          rw [hlast_eq]
          have he1 : e 1 = M - l[s - 1] := by
            simp only [e, show (1 : ℕ) ≠ 0 by omega, show 1 ≤ s by omega, ↓reduceIte]
            exact congrArg (M - ·) (hget_l (by omega))
          rw [he0, he1, pow_zero]
          ring
        · by_cases hts : t ≤ s
          · have hidx : s - t < s := by omega
            have hget : l.getD (s - t) 0 = l[s - t] := hget_l hidx
            by_cases hskip : t = s ∧ l[0] = 0
            · rcases hskip with ⟨rfl, hl0⟩
              simp only [hl0, and_self, ↓reduceIte]
              have hes : e s = M := by
                simp only [e, show s ≠ 0 by omega, le_rfl, ↓reduceIte, Nat.sub_self,
                  hget_l (show 0 < s by omega), hl0, Nat.sub_zero]
              have hes1 : e (s + 1) = M := by
                simp only [e, show s + 1 ≠ 0 by omega, show ¬ s + 1 ≤ s by omega,
                  show s + 1 ≤ 2 * s by omega, ↓reduceIte, show s + 1 - s - 1 = 0 by omega,
                  hget_l (show 0 < s by omega), hl0, add_zero]
              rw [hes, hes1, sub_self, mul_zero, zero_mul]
            · simp only [hskip, ↓reduceIte, fromIdx, ht0, hts, hget]
              have hl_pos : 1 ≤ l[s - t] := by
                by_cases hteq : t = s
                · subst hteq
                  have : l[0] ≠ 0 := fun h => hskip ⟨rfl, h⟩
                  simp only [Nat.sub_self]; omega
                · have := hl_strict (show 0 < s by omega) hidx (by omega)
                  omega
              have hmem_j : (l[s - t] : ℤ) ∈ allowedLast m N := by
                simp only [allowedLast, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                  Finset.mem_filter]
                right; left
                obtain ⟨hM_lt, hM_mem⟩ := (hl_mem l[s - t]).mp (List.getElem_mem hidx)
                exact ⟨⟨l[s - t], hM_lt⟩, ⟨hM_mem, hl_pos⟩, rfl⟩
              have hiff := hc_iff (l[s - t] : ℤ) hmem_j
              have hj_neM : (l[s - t] : ℤ) ≠ (M : ℤ) := by have := hl_bound hidx; omega
              have hj_pos : (0 : ℤ) < (l[s - t] : ℤ) := by omega
              simp only [hj_neM, hj_pos, ↓reduceIte] at hiff
              have hiff' : i < liftBy i (l[s - t] : ℤ) ↔ t < c := by
                rw [hiff]
                constructor
                · rintro ⟨k, hk, heq, hlt'⟩
                  have hks : k = s - t := by
                    by_contra hne
                    rcases lt_or_gt_of_ne hne with h1 | h2
                    · have := hl_strict hk hidx h1; omega
                    · have := hl_strict hidx hk h2; omega
                  omega
                · intro htc
                  exact ⟨s - t, hidx, rfl, by omega⟩
              simp only [hiff']
              clear hiff hiff'
              have hsplit := list_split_at hidx
              have hratio := abrProd_shrinkM_pos_elem N hl_pos hsplit
              have hls : lastShift M (l[s - t] : ℤ) = M - l[s - t] := by
                simp only [lastShift, hj_pos, ↓reduceIte, Int.natAbs_natCast]
              rw [hls, mul_assoc, hratio]
              have het : e t = M - l[s - t] := by
                simp only [e, ht0, hts, ↓reduceIte, hget]
              have het1 : (X : Polynomial ℤ) ^ (M - l[s - t]) *
                  (1 - (X : Polynomial ℤ) ^ (match (l.take (s - t)).getLast? with
                    | none => 2 * l[s - t]
                    | some prev => l[s - t] - prev)) =
                  (X : Polynomial ℤ) ^ (e t) - (X : Polynomial ℤ) ^ (e (t + 1)) := by
                rw [het, mul_sub, mul_one, ← pow_add]
                suffices hexp : (M - l[s - t]) + (match (l.take (s - t)).getLast? with
                    | none => 2 * l[s - t]
                    | some prev => l[s - t] - prev) = e (t + 1) by rw [hexp]
                by_cases hteq : t = s
                · subst hteq
                  have htake0 : (l.take (s - s)).getLast? = none := by
                    simp only [Nat.sub_self, List.take_zero, List.getLast?_nil]
                  rw [htake0]
                  dsimp only
                  have hes1 : e (s + 1) = M + l[0] := by
                    simp only [e, show s + 1 ≠ 0 by omega, show ¬ s + 1 ≤ s by omega,
                      show s + 1 ≤ 2 * s by omega, ↓reduceIte, show s + 1 - s - 1 = 0 by omega,
                      hget_l (show 0 < s by omega)]
                  rw [hes1]
                  have hl0_eq : l[s - s] = l[0] := by
                    congr 1; exact Nat.sub_self s
                  rw [hl0_eq]
                  have h0lt : l[0] < M := hl_bound (show 0 < s by omega)
                  have haux : ∀ a b : ℕ, b < a → a - b + 2 * b = a + b := fun a b h => by omega
                  exact haux M l[0] h0lt
                · have hst_pos : 0 < s - t := by omega
                  have hidx_prev : s - t - 1 < s := by omega
                  have htake_last : (l.take (s - t)).getLast? = some l[s - t - 1] := by
                    rw [List.getLast?_eq_getElem?]
                    have hlen : (l.take (s - t)).length = s - t := List.length_take_of_le (by omega)
                    have hlt_len : s - t - 1 < (l.take (s - t)).length := by omega
                    rw [hlen, List.getElem?_eq_getElem (by omega), List.getElem_take]
                  rw [htake_last]
                  dsimp only
                  have hst1 : s - (t + 1) = s - t - 1 := by omega
                  have het1_eq : e (t + 1) = M - l[s - t - 1] := by
                    simp only [e, show t + 1 ≠ 0 by omega, show t + 1 ≤ s by omega, ↓reduceIte,
                      hst1, hget_l hidx_prev]
                  rw [het1_eq]
                  have h1 : l[s - t - 1] < l[s - t] := hl_strict hidx_prev hidx (by omega)
                  have h2 : l[s - t] < M := hl_bound hidx
                  have haux : ∀ a b c : ℕ, c < b → b < a → a - b + (b - c) = a - c :=
                    fun a b c h1 h2 => by omega
                  exact haux M l[s - t] l[s - t - 1] h1 h2
              rw [pow_add, mul_assoc, ← mul_assoc ((X : Polynomial ℤ) ^ (M - l[s - t])), het1]
              ring
          · have hidx : t - s - 1 < s := by omega
            have hget : l.getD (t - s - 1) 0 = l[t - s - 1] := hget_l hidx
            simp only [show ¬ (t = s ∧ l[0] = 0) by omega, ↓reduceIte, fromIdx, ht0, hts, hget]
            have hmem_j : -((l[t - s - 1] + 1 : ℕ) : ℤ) ∈ allowedLast m N := by
              simp only [allowedLast, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                Finset.mem_filter]
              right; right
              obtain ⟨hM_lt, hM_mem⟩ := (hl_mem l[t - s - 1]).mp (List.getElem_mem hidx)
              exact ⟨⟨l[t - s - 1], hM_lt⟩, hM_mem, rfl⟩
            have hiff := hc_iff (-((l[t - s - 1] + 1 : ℕ) : ℤ)) hmem_j
            have hj_neM : -((l[t - s - 1] + 1 : ℕ) : ℤ) ≠ (M : ℤ) := by omega
            have hj_npos : ¬ (0 : ℤ) < -((l[t - s - 1] + 1 : ℕ) : ℤ) := by omega
            simp only [hj_neM, hj_npos, ↓reduceIte] at hiff
            have hiff' : i < liftBy i (-((l[t - s - 1] + 1 : ℕ) : ℤ)) ↔ t < c := by
              rw [hiff]
              constructor
              · rintro ⟨k, hk, heq, hlt'⟩
                have hk_eq : k = t - s - 1 := by
                  by_contra hne
                  rcases lt_or_gt_of_ne hne with h1 | h2
                  · have := hl_strict hk hidx h1; omega
                  · have := hl_strict hidx hk h2; omega
                omega
              · intro htc
                exact ⟨t - s - 1, hidx, rfl, by omega⟩
            simp only [hiff']
            clear hiff hiff'
            have hsplit := list_split_at hidx
            have hratio := abrProd_shrinkM_neg_elem N hsplit
            have hls : lastShift M (-((l[t - s - 1] + 1 : ℕ) : ℤ)) = M + l[t - s - 1] := by
              simp only [lastShift, hj_npos, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]; omega
            rw [hls, mul_assoc, hratio]
            have het : e t = M + l[t - s - 1] := by
              simp only [e, ht0, hts, show t ≤ 2 * s by omega, ↓reduceIte, hget]
            have het1 : (X : Polynomial ℤ) ^ (M + l[t - s - 1]) *
                (1 - (X : Polynomial ℤ) ^ (match (l.drop (t - s - 1 + 1)).head? with
                  | none => M - l[t - s - 1]
                  | some next => next - l[t - s - 1])) =
                (X : Polynomial ℤ) ^ (e t) - (X : Polynomial ℤ) ^ (e (t + 1)) := by
              rw [het, mul_sub, mul_one, ← pow_add]
              suffices hexp : (M + l[t - s - 1]) + (match (l.drop (t - s - 1 + 1)).head? with
                  | none => M - l[t - s - 1]
                  | some next => next - l[t - s - 1]) = e (t + 1) by rw [hexp]
              by_cases hlast_t : t = 2 * s
              · subst hlast_t
                have hdrop : l.drop (2 * s - s - 1 + 1) = [] := by
                  rw [List.drop_eq_nil_iff]; omega
                rw [hdrop, List.head?_nil, heL]
                dsimp only
                have hltM : l[2 * s - s - 1] < M := hl_bound hidx
                have haux : ∀ a b : ℕ, b < a → a + b + (a - b) = 2 * a := fun a b h => by omega
                exact haux M l[2 * s - s - 1] hltM
              · have hidx_next : t - s < s := by omega
                have hts1 : t - s - 1 + 1 = t - s := by omega
                have hdrop_head : (l.drop (t - s - 1 + 1)).head? = some l[t - s] := by
                  rw [List.head?_drop, hts1, List.getElem?_eq_getElem hidx_next]
                rw [hdrop_head]
                dsimp only
                have hts2 : t + 1 - s - 1 = t - s := by omega
                have het1_eq : e (t + 1) = M + l[t - s] := by
                  simp only [e, show t + 1 ≠ 0 by omega, show ¬ t + 1 ≤ s by omega,
                    show t + 1 ≤ 2 * s by omega, ↓reduceIte, hts2, hget_l hidx_next]
                rw [het1_eq]
                have h1 : l[t - s - 1] < l[t - s] := hl_strict hidx hidx_next (by omega)
                have haux : ∀ a b c : ℕ, b < c → a + b + (c - b) = a + c := fun a b c h => by omega
                exact haux M l[t - s - 1] l[t - s] h1
            rw [pow_add, mul_assoc, ← mul_assoc ((X : Polynomial ℤ) ^ (M + l[t - s - 1])), het1]
            ring
      rw [← Finset.sum_congr rfl hterm_t]
      -- Now match the non-skipped terms of `Finset.range (2 * s + 1)` with `allowedLast m N`!
      let active : Finset ℕ := (Finset.range (2 * s + 1)).filter fun t => ¬ (t = s ∧ l[0] = 0)
      have hsum_active :
          ∑ t ∈ Finset.range (2 * s + 1),
            (if t = s ∧ l[0] = 0 then (0 : Polynomial ℤ)
             else (X : Polynomial ℤ) ^
                ((if i < liftBy i (fromIdx t) then 2 * M else 0) + lastShift M (fromIdx t)) *
                abrProd m (shrinkM m N (fromIdx t)) * (1 - (X : Polynomial ℤ) ^ (2 * M))) =
          ∑ t ∈ active,
            (X : Polynomial ℤ) ^
              ((if i < liftBy i (fromIdx t) then 2 * M else 0) + lastShift M (fromIdx t)) *
              abrProd m (shrinkM m N (fromIdx t)) * (1 - (X : Polynomial ℤ) ^ (2 * M)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ => by split_ifs <;> rfl
      rw [hsum_active]
      refine (Finset.sum_bij (fun t _ => fromIdx t) ?_ ?_ ?_ fun _ _ => rfl).symm
      · intro t ht
        simp only [active, Finset.mem_filter, Finset.mem_range] at ht
        rcases ht with ⟨ht_lt, hnot⟩
        dsimp only [fromIdx]
        by_cases ht0 : t = 0
        · simp [ht0, allowedLast, M]
        · by_cases hts : t ≤ s
          · simp only [ht0, hts, ↓reduceIte]
            have hidx : s - t < s := by omega
            rw [hget_l hidx]
            have hl_pos : 0 < l[s - t] := by
              by_cases hteq : t = s
              · subst hteq; simp only [Nat.sub_self]; have : l[0] ≠ 0 := fun h => hnot ⟨rfl, h⟩; omega
              · have := hl_strict (show 0 < s by omega) hidx (by omega); omega
            obtain ⟨hM_lt, hM_mem⟩ := (hl_mem l[s - t]).mp (List.getElem_mem hidx)
            simp only [allowedLast, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
              Finset.mem_filter]
            exact Or.inr (Or.inl ⟨⟨l[s - t], hM_lt⟩, ⟨hM_mem, hl_pos⟩, rfl⟩)
          · simp only [ht0, hts, ↓reduceIte]
            have hidx : t - s - 1 < s := by omega
            rw [hget_l hidx]
            obtain ⟨hM_lt, hM_mem⟩ := (hl_mem l[t - s - 1]).mp (List.getElem_mem hidx)
            simp only [allowedLast, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
              Finset.mem_filter]
            exact Or.inr (Or.inr ⟨⟨l[t - s - 1], hM_lt⟩, hM_mem, rfl⟩)
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [active, Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
        dsimp only [fromIdx] at heq
        by_cases h10 : t₁ = 0 <;> by_cases h20 : t₂ = 0
        · omega
        · simp only [h10, h20, ↓reduceIte] at heq
          split_ifs at heq with h2s
          · have hidx : s - t₂ < s := by omega
            rw [hget_l hidx] at heq; have := hl_bound hidx; omega
          · omega
        · simp only [h10, h20, ↓reduceIte] at heq
          split_ifs at heq with h1s
          · have hidx : s - t₁ < s := by omega
            rw [hget_l hidx] at heq; have := hl_bound hidx; omega
          · omega
        · simp only [h10, h20, ↓reduceIte] at heq
          by_cases h1s : t₁ ≤ s <;> by_cases h2s : t₂ ≤ s
          · simp only [h1s, h2s, ↓reduceIte] at heq
            have hidx1 : s - t₁ < s := by omega
            have hidx2 : s - t₂ < s := by omega
            rw [hget_l hidx1, hget_l hidx2] at heq
            have hnat : l[s - t₁] = l[s - t₂] := by omega
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := hl_strict hidx2 hidx1 (by omega); omega
            · have := hl_strict hidx1 hidx2 (by omega); omega
          · simp only [h1s, h2s, ↓reduceIte] at heq; omega
          · simp only [h1s, h2s, ↓reduceIte] at heq; omega
          · simp only [h1s, h2s, ↓reduceIte] at heq
            have hidx1 : t₁ - s - 1 < s := by omega
            have hidx2 : t₂ - s - 1 < s := by omega
            rw [hget_l hidx1, hget_l hidx2] at heq
            have hnat : l[t₁ - s - 1] = l[t₂ - s - 1] := by omega
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := hl_strict hidx1 hidx2 (by omega); omega
            · have := hl_strict hidx2 hidx1 (by omega); omega
      · intro j hj
        simp only [allowedLast, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_filter] at hj
        rcases hj with rfl | ⟨r, ⟨hrM, hr0⟩, rfl⟩ | ⟨r, hrM, rfl⟩
        · exact ⟨0, by simp [active]; omega, by simp [fromIdx, M]⟩
        · have hmem : r.val ∈ l := (hl_mem r.val).mpr ⟨r.isLt, hrM⟩
          obtain ⟨k, hk, hlk⟩ := List.mem_iff_getElem.mp hmem
          refine ⟨s - k, ?_, ?_⟩
          · simp only [active, Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, ?_⟩
            rintro ⟨hks, hl0⟩
            have hk0 : k = 0 := by omega
            subst hk0; omega
          · simp only [fromIdx, show s - k ≠ 0 by omega, show s - k ≤ s by omega, ↓reduceIte,
              show s - (s - k) = k by omega, hget_l hk, hlk]
        · have hmem : r.val ∈ l := (hl_mem r.val).mpr ⟨r.isLt, hrM⟩
          obtain ⟨k, hk, hlk⟩ := List.mem_iff_getElem.mp hmem
          refine ⟨s + 1 + k, ?_, ?_⟩
          · simp only [active, Finset.mem_filter, Finset.mem_range]; omega
          · simp only [fromIdx, show s + 1 + k ≠ 0 by omega, show ¬ s + 1 + k ≤ s by omega,
              ↓reduceIte, show s + 1 + k - s - 1 = k by omega, hget_l hk, hlk]
    rw [hsum_eq, telescoping_split e c hc_le he0, heL]
    rw [← mul_assoc, ← mul_assoc, ← pow_add, hc_shift]
    ring

end AbrProdAlgebra

/-! ### Inserting the last letter into a signed permutation -/

section InsertLastBijection

/-- Signed integer value corresponding to absolute-value index `r : Fin (m + 1)` and sign bit `neg_i`. -/
def iVal {m : ℕ} (r : Fin (m + 1)) (neg_i : Bool) : ℤ :=
  if neg_i then -((r.val + 1 : ℕ) : ℤ) else ((r.val + 1 : ℕ) : ℤ)

lemma iVal_natAbs {m : ℕ} (r : Fin (m + 1)) (neg_i : Bool) :
    (iVal r neg_i).natAbs = r.val + 1 := by
  unfold iVal
  cases neg_i <;> simp only [↓reduceIte, Bool.false_eq_true, Int.natAbs_neg, Int.natAbs_natCast]

lemma iVal_lt_zero_iff {m : ℕ} (r : Fin (m + 1)) (neg_i : Bool) :
    iVal r neg_i < 0 ↔ neg_i = true := by
  unfold iVal
  cases neg_i <;> simp <;> omega

lemma liftBy_lt_liftBy_iff (i x y : ℤ) :
    liftBy i x < liftBy i y ↔ x < y := by
  unfold liftBy
  dsimp only
  split_ifs <;> omega

/-- Insert `r` as the image of `Fin.last m` and lift a permutation of `Fin m` via `r.succAbove`. -/
noncomputable def insertLastPerm {m : ℕ} (r : Fin (m + 1)) (π : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (Fin.lastCases r (fun j => r.succAbove (π j))) <| by
    rw [← Finite.injective_iff_bijective]
    intro a b hab
    revert hab
    refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;>
      intro hab
    · rfl
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
      exact absurd hab.symm (Fin.succAbove_ne r (π b'))
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
      exact absurd hab (Fin.succAbove_ne r (π a'))
    · simp only [Fin.lastCases_castSucc] at hab
      exact congrArg Fin.castSucc (π.injective (Fin.succAbove_right_injective hab))

@[simp] lemma insertLastPerm_last {m : ℕ} (r : Fin (m + 1)) (π : Equiv.Perm (Fin m)) :
    insertLastPerm r π (Fin.last m) = r := by
  simp [insertLastPerm]

@[simp] lemma insertLastPerm_castSucc {m : ℕ} (r : Fin (m + 1)) (π : Equiv.Perm (Fin m))
    (j : Fin m) : insertLastPerm r π j.castSucc = r.succAbove (π j) := by
  simp [insertLastPerm]

lemma insertLastPerm_inv_self {m : ℕ} (r : Fin (m + 1)) (π : Equiv.Perm (Fin m)) :
    (insertLastPerm r π)⁻¹ r = Fin.last m := by
  change (insertLastPerm r π).symm r = Fin.last m
  rw [Equiv.symm_apply_eq]
  exact (insertLastPerm_last r π).symm

lemma insertLastPerm_inv_succAbove {m : ℕ} (r : Fin (m + 1)) (π : Equiv.Perm (Fin m))
    (a : Fin m) : (insertLastPerm r π)⁻¹ (r.succAbove a) = (π⁻¹ a).castSucc := by
  change (insertLastPerm r π).symm (r.succAbove a) = (π⁻¹ a).castSucc
  rw [Equiv.symm_apply_eq, insertLastPerm_castSucc]
  simp

/-- Insert last letter `iVal r neg_i` at position `Fin.last m` of a signed permutation. -/
noncomputable def insertLast {m : ℕ} (r : Fin (m + 1)) (neg_i : Bool) (τ : SignedPerm m) :
    SignedPerm (m + 1) :=
  ⟨insertLastPerm r τ.absPerm, Fin.lastCases neg_i τ.isNeg⟩

lemma insertLast_entry_last {m : ℕ} (r : Fin (m + 1)) (neg_i : Bool) (τ : SignedPerm m) :
    (insertLast r neg_i τ).entry (Fin.last m) = iVal r neg_i := by
  simp [insertLast, SignedPerm.entry, iVal]

lemma insertLast_entry_castSucc {m : ℕ} (r : Fin (m + 1)) (neg_i : Bool) (τ : SignedPerm m)
    (j : Fin m) :
    (insertLast r neg_i τ).entry j.castSucc = liftBy (iVal r neg_i) (τ.entry j) := by
  unfold insertLast SignedPerm.entry liftBy
  simp only [insertLastPerm_castSucc, Fin.lastCases_castSucc, iVal_natAbs]
  have hnat : (if τ.isNeg j = true then -((↑(τ.absPerm j) + 1 : ℕ) : ℤ)
      else ((↑(τ.absPerm j) + 1 : ℕ) : ℤ)).natAbs = (τ.absPerm j).val + 1 := by
    cases τ.isNeg j <;> simp only [↓reduceIte, Bool.false_eq_true, Int.natAbs_neg, Int.natAbs_natCast]
  rw [hnat]
  by_cases hlt : (τ.absPerm j).val < r.val
  · have hsucc : r.succAbove (τ.absPerm j) = (τ.absPerm j).castSucc :=
      Fin.succAbove_of_castSucc_lt r (τ.absPerm j) (Fin.lt_def.mpr hlt)
    rw [hsucc]
    have hlt' : (τ.absPerm j).val + 1 < r.val + 1 := by omega
    simp only [Fin.val_castSucc, hlt', ↓reduceIte]
    cases τ.isNeg j <;> simp
  · have hsucc : r.succAbove (τ.absPerm j) = (τ.absPerm j).succ :=
      Fin.succAbove_of_le_castSucc r (τ.absPerm j)
        (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega))
    rw [hsucc]
    have hlt' : ¬ (τ.absPerm j).val + 1 < r.val + 1 := by omega
    simp only [Fin.val_succ, hlt', ↓reduceIte]
    cases τ.isNeg j <;> simp

lemma insertLast_injective {m : ℕ} (r : Fin (m + 1)) (neg_i : Bool) :
    Function.Injective (insertLast r neg_i) := by
  intro τ₁ τ₂ h
  refine SignedPerm.ext ?_ ?_
  · ext j
    have h1 := congrArg (fun σ : SignedPerm (m + 1) => σ.absPerm j.castSucc) h
    simp only [insertLast, insertLastPerm_castSucc] at h1
    exact congrArg Fin.val (Fin.succAbove_right_injective h1)
  · funext j
    have h2 := congrArg (fun σ : SignedPerm (m + 1) => σ.isNeg j.castSucc) h
    simp only [insertLast, Fin.lastCases_castSucc] at h2
    exact h2

lemma exists_insertLast_of_entry_last {m : ℕ} (r : Fin (m + 1)) (neg_i : Bool)
    (σ : SignedPerm (m + 1)) (hlast : σ.entry (Fin.last m) = iVal r neg_i) :
    ∃ τ : SignedPerm m, insertLast r neg_i τ = σ := by
  have habs_last : σ.absPerm (Fin.last m) = r := by
    have hna := congrArg Int.natAbs hlast
    rw [SignedPerm.entry_natAbs, iVal_natAbs] at hna
    exact Fin.ext (by omega)
  have hneg_last : σ.isNeg (Fin.last m) = neg_i := by
    unfold SignedPerm.entry iVal at hlast
    dsimp only at hlast
    cases h1 : σ.isNeg (Fin.last m) <;> cases h2 : neg_i <;> simp_all <;> omega
  have hne : ∀ j : Fin m, σ.absPerm j.castSucc ≠ r := by
    intro j heq
    rw [← habs_last] at heq
    exact Fin.castSucc_ne_last j (σ.absPerm.injective heq)
  let f : Fin m → Fin m := fun j => (Fin.exists_succAbove_eq (hne j)).choose
  have hf_spec : ∀ j : Fin m, r.succAbove (f j) = σ.absPerm j.castSucc :=
    fun j => (Fin.exists_succAbove_eq (hne j)).choose_spec
  have hf_bij : Function.Bijective f := by
    rw [← Finite.injective_iff_bijective]
    intro a b hab
    have h1 : σ.absPerm a.castSucc = σ.absPerm b.castSucc := by
      rw [← hf_spec a, ← hf_spec b, hab]
    exact Fin.castSucc_injective m (σ.absPerm.injective h1)
  refine ⟨⟨Equiv.ofBijective f hf_bij, fun j => σ.isNeg j.castSucc⟩, ?_⟩
  refine SignedPerm.ext ?_ ?_
  · ext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [insertLast, insertLastPerm_last, habs_last]
    · simp only [insertLast, insertLastPerm_castSucc, Equiv.ofBijective_apply, hf_spec]
  · funext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [insertLast, Fin.lastCases_last, hneg_last]
    · simp only [insertLast, Fin.lastCases_castSucc]

lemma insertLast_inv_entry_self {m : ℕ} (r : Fin (m + 1)) (neg_i : Bool) (τ : SignedPerm m) :
    (insertLast r neg_i τ).inv.entry r =
      if neg_i then -((m + 1 : ℕ) : ℤ) else ((m + 1 : ℕ) : ℤ) := by
  unfold insertLast SignedPerm.inv SignedPerm.entry
  dsimp only
  simp only [insertLastPerm_inv_self, Fin.lastCases_last, Fin.val_last]

lemma insertLast_inv_entry_succAbove {m : ℕ} (r : Fin (m + 1)) (neg_i : Bool) (τ : SignedPerm m)
    (a : Fin m) :
    (insertLast r neg_i τ).inv.entry (r.succAbove a) = τ.inv.entry a := by
  unfold insertLast SignedPerm.inv SignedPerm.entry
  dsimp only
  simp only [insertLastPerm_inv_succAbove, Fin.lastCases_castSucc, Fin.val_castSucc]

lemma insertLast_inv_entry_lt {m : ℕ} (r : Fin (m + 1)) (neg_i : Bool) (τ : SignedPerm m)
    (k : ℕ) (hk : k < r.val) :
    (insertLast r neg_i τ).inv.entry ⟨k, by omega⟩ = τ.inv.entry ⟨k, by omega⟩ := by
  have hsucc : r.succAbove ⟨k, by omega⟩ = ⟨k, by omega⟩ := by
    rw [Fin.succAbove_of_castSucc_lt r ⟨k, by omega⟩ (Fin.lt_def.mpr hk)]; rfl
  rw [← hsucc, insertLast_inv_entry_succAbove]

lemma insertLast_inv_entry_gt {m : ℕ} (r : Fin (m + 1)) (neg_i : Bool) (τ : SignedPerm m)
    (k : ℕ) (hkr : r.val < k) (hkm : k < m + 1) :
    (insertLast r neg_i τ).inv.entry ⟨k, hkm⟩ = τ.inv.entry ⟨k - 1, by omega⟩ := by
  have hsucc : r.succAbove ⟨k - 1, by omega⟩ = ⟨k, hkm⟩ := by
    rw [Fin.succAbove_of_le_castSucc r ⟨k - 1, by omega⟩
      (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega))]
    exact Fin.ext (by simp; omega)
  rw [← hsucc, insertLast_inv_entry_succAbove]

lemma insertLast_inv_entryExt_le {m : ℕ} (r : Fin (m + 1)) (neg_i : Bool) (τ : SignedPerm m)
    (k : ℕ) (hk : k ≤ r.val) :
    (insertLast r neg_i τ).inv.entryExt k = τ.inv.entryExt k := by
  cases k with
  | zero => rfl
  | succ k' =>
    have hlt1 : k' < m + 1 := by omega
    have hlt2 : k' < m := by omega
    simp only [SignedPerm.entryExt, hlt1, hlt2, ↓reduceDIte]
    exact insertLast_inv_entry_lt r neg_i τ k' (by omega)

lemma insertLast_inv_entryExt_gt {m : ℕ} (r : Fin (m + 1)) (neg_i : Bool) (τ : SignedPerm m)
    (k : ℕ) (hkr : r.val + 1 < k) (hkm : k ≤ m + 1) :
    (insertLast r neg_i τ).inv.entryExt k = τ.inv.entryExt (k - 1) := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero => omega
    | succ k'' =>
      have h1 : k'' + 1 < m + 1 := by omega
      have h2 : k'' < m := by omega
      simp only [SignedPerm.entryExt, Nat.add_sub_cancel, h1, h2, ↓reduceDIte]
      exact insertLast_inv_entry_gt r neg_i τ (k'' + 1) (by omega) h1

lemma insertLast_desB_mem_allowedLast {m : ℕ} (M : Finset (Fin (m + 1)))
    (r : Fin (m + 1)) (neg_i : Bool) (τ : SignedPerm m)
    (hsub : (insertLast r neg_i τ).inv.desB ⊆ M) :
    iVal r neg_i ∈ allowedLast m M := by
  cases neg_i with
  | true =>
    -- `r ∈ (insertLast r true τ).inv.desB`, hence `r ∈ M`.
    have hr_des : r ∈ (insertLast r true τ).inv.desB := by
      simp only [SignedPerm.desB, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : (insertLast r true τ).inv.entryExt (r.val + 1) = -((m + 1 : ℕ) : ℤ) := by
        simp only [SignedPerm.entryExt, r.isLt, ↓reduceDIte, Fin.eta]
        simpa using insertLast_inv_entry_self r true τ
      rw [h1, insertLast_inv_entryExt_le r true τ r.val le_rfl]
      cases hr0 : r.val with
      | zero => simp [SignedPerm.entryExt]; omega
      | succ k =>
        have hk : k < m := by omega
        simp only [SignedPerm.entryExt, hk, ↓reduceDIte]
        have := (SignedPerm.entry_bounds τ.inv ⟨k, hk⟩).1
        omega
    have hrM : r ∈ M := hsub hr_des
    simp only [allowedLast, iVal, ↓reduceIte, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter]
    exact Or.inr (Or.inr ⟨r, hrM, rfl⟩)
  | false =>
    by_cases hrm : r.val = m
    · simp only [allowedLast, iVal, Bool.false_eq_true, ↓reduceIte, hrm, Finset.mem_insert,
        true_or]
    · have hr1 : r.val + 1 < m + 1 := by omega
      have hr1_des : (⟨r.val + 1, hr1⟩ : Fin (m + 1)) ∈ (insertLast r false τ).inv.desB := by
        simp only [SignedPerm.desB, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : (insertLast r false τ).inv.entryExt (r.val + 1) = ((m + 1 : ℕ) : ℤ) := by
          simp only [SignedPerm.entryExt, r.isLt, ↓reduceDIte, Fin.eta]
          simpa using insertLast_inv_entry_self r false τ
        have h2 : (insertLast r false τ).inv.entryExt (r.val + 2) =
            τ.inv.entry ⟨r.val, by omega⟩ := by
          simp only [SignedPerm.entryExt, hr1, ↓reduceDIte]
          exact insertLast_inv_entry_gt r false τ (r.val + 1) (by omega) hr1
        rw [h1, h2]
        have := (SignedPerm.entry_bounds τ.inv ⟨r.val, by omega⟩).2
        omega
      have hr1M : (⟨r.val + 1, hr1⟩ : Fin (m + 1)) ∈ M := hsub hr1_des
      simp only [allowedLast, iVal, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
        Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      exact Or.inr (Or.inl ⟨⟨r.val + 1, hr1⟩, ⟨hr1M, by simp⟩, rfl⟩)

lemma insertLast_desB_subset_iff {m : ℕ} (M : Finset (Fin (m + 1)))
    (r : Fin (m + 1)) (neg_i : Bool) (τ : SignedPerm m)
    (hallow : iVal r neg_i ∈ allowedLast m M) :
    (insertLast r neg_i τ).inv.desB ⊆ M ↔ τ.inv.desB ⊆ shrinkM m M (iVal r neg_i) := by
  have hmem_lt : ∀ j : Fin m, j.val < r.val →
      (j.castSucc ∈ (insertLast r neg_i τ).inv.desB ↔ j ∈ τ.inv.desB) := by
    intro j hj
    simp only [SignedPerm.desB, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
    rw [insertLast_inv_entryExt_le r neg_i τ (j.val + 1) (by omega),
        insertLast_inv_entryExt_le r neg_i τ j.val (by omega)]
  have hmem_gt : ∀ j : Fin m, r.val < j.val →
      (j.succ ∈ (insertLast r neg_i τ).inv.desB ↔ j ∈ τ.inv.desB) := by
    intro j hj
    simp only [SignedPerm.desB, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
    rw [insertLast_inv_entryExt_gt r neg_i τ (j.val + 2) (by omega) (by omega),
        insertLast_inv_entryExt_gt r neg_i τ (j.val + 1) (by omega) (by omega),
        show j.val + 2 - 1 = j.val + 1 by omega, Nat.add_sub_cancel]
  constructor
  · intro hsub j hj
    simp only [shrinkM, iVal_natAbs]
    by_cases hrm : r.val = m
    · simp only [hrm, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hsub ((hmem_lt j (by omega)).mpr hj)
    · have hne : r.val + 1 ≠ m + 1 := by omega
      simp only [hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_sub_cancel]
      rcases lt_trichotomy j.val r.val with hlt | heq | hgt
      · exact Or.inl ⟨hlt, hsub ((hmem_lt j hlt).mpr hj)⟩
      · exact Or.inr (Or.inl heq)
      · exact Or.inr (Or.inr ⟨by omega, hsub ((hmem_gt j hgt).mpr hj)⟩)
  · intro hsub d hd
    by_cases hdr : d.val < r.val
    · have hjm : d.val < m := by omega
      let j : Fin m := ⟨d.val, hjm⟩
      have hd_eq : d = j.castSucc := Fin.ext rfl
      rw [hd_eq] at hd ⊢
      have hj_des : j ∈ τ.inv.desB := (hmem_lt j hdr).mp hd
      have hj_sh := hsub hj_des
      simp only [shrinkM, iVal_natAbs] at hj_sh
      by_cases hrm : r.val = m
      · simp only [hrm, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hj_sh
        exact hj_sh
      · simp only [show r.val + 1 ≠ m + 1 by omega, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
          true_and, Nat.add_sub_cancel] at hj_sh
        rcases hj_sh with ⟨_, hM⟩ | heq | ⟨hge, _⟩
        · exact hM
        · exfalso; exact absurd heq (by change d.val ≠ r.val; omega)
        · exfalso; change r.val + 1 ≤ d.val at hge; omega
    · by_cases hdeq : d.val = r.val
      · have hd_r : d = r := Fin.ext hdeq
        rw [hd_r] at hd ⊢
        cases neg_i with
        | true =>
          simp only [allowedLast, iVal, ↓reduceIte, Finset.mem_insert, Finset.mem_union,
            Finset.mem_image, Finset.mem_filter] at hallow
          rcases hallow with h1 | ⟨a, _, h1⟩ | ⟨a, haM, h1⟩
          · omega
          · omega
          · have : a = r := Fin.ext (by omega)
            rwa [← this]
        | false =>
          -- Impossible: `r ∉ (insertLast r false τ).inv.desB`!
          exfalso
          simp only [SignedPerm.desB, Finset.mem_filter, Finset.mem_univ, true_and] at hd
          have h1 : (insertLast r false τ).inv.entryExt (r.val + 1) = ((m + 1 : ℕ) : ℤ) := by
            simp only [SignedPerm.entryExt, r.isLt, ↓reduceDIte, Fin.eta]
            simpa using insertLast_inv_entry_self r false τ
          have h2 := insertLast_inv_entryExt_le r false τ r.val le_rfl
          rw [h1, h2] at hd
          cases hr0 : r.val with
          | zero =>
            rw [hr0] at hd
            simp only [SignedPerm.entryExt] at hd
            omega
          | succ k =>
            have hk : k < m := by omega
            rw [hr0] at hd
            simp only [SignedPerm.entryExt, hk, ↓reduceDIte] at hd
            have := (SignedPerm.entry_bounds τ.inv ⟨k, hk⟩).2
            omega
      · by_cases hd1 : d.val = r.val + 1
        · cases neg_i with
          | true =>
            -- Impossible: `r + 1 ∉ (insertLast r true τ).inv.desB`!
            exfalso
            simp only [SignedPerm.desB, Finset.mem_filter, Finset.mem_univ, true_and, hd1] at hd
            have h1 : (insertLast r true τ).inv.entryExt (r.val + 1) = -((m + 1 : ℕ) : ℤ) := by
              simp only [SignedPerm.entryExt, r.isLt, ↓reduceDIte, Fin.eta]
              simpa using insertLast_inv_entry_self r true τ
            have hr1 : r.val + 1 < m + 1 := by omega
            have h2 : (insertLast r true τ).inv.entryExt (r.val + 2) =
                τ.inv.entry ⟨r.val, by omega⟩ := by
              simp only [SignedPerm.entryExt, hr1, ↓reduceDIte]
              exact insertLast_inv_entry_gt r true τ (r.val + 1) (by omega) hr1
            rw [h1, h2] at hd
            have := (SignedPerm.entry_bounds τ.inv ⟨r.val, by omega⟩).1
            omega
          | false =>
            simp only [allowedLast, iVal, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
              Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hallow
            rcases hallow with h1 | ⟨a, ⟨haM, _⟩, h1⟩ | ⟨a, _, h1⟩
            · omega
            · have : a = d := Fin.ext (by omega)
              rwa [← this]
            · omega
        · -- `d.val > r.val + 1`, so `d = j.succ` with `j.val > r.val`.
          have hjm : d.val - 1 < m := by omega
          let j : Fin m := ⟨d.val - 1, hjm⟩
          have hd_eq : d = j.succ := Fin.ext (by simp [j]; omega)
          rw [hd_eq] at hd ⊢
          have hj_des : j ∈ τ.inv.desB := (hmem_gt j (by simp [j]; omega)).mp hd
          have hj_sh := hsub hj_des
          have hne : r.val + 1 ≠ m + 1 := by omega
          simp only [shrinkM, iVal_natAbs, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
            true_and, Nat.add_sub_cancel] at hj_sh
          rcases hj_sh with ⟨hlt, _⟩ | heq | ⟨_, hM⟩
          · exfalso; simp [j] at hlt; omega
          · exfalso; simp [j] at heq; omega
          · exact hM

lemma insertLast_neg {m : ℕ} (r : Fin (m + 1)) (neg_i : Bool) (τ : SignedPerm m) :
    (insertLast r neg_i τ).neg = τ.neg + (if neg_i then 1 else 0) := by
  unfold SignedPerm.neg
  have hcard : ∀ {n : ℕ} (p : Fin n → Bool),
      Fintype.card { k : Fin n // p k = true } =
        (Finset.univ.filter fun k : Fin n => p k = true).card := by
    intro n p; exact Fintype.card_subtype _
  rw [hcard, hcard]
  have hsum : ∀ {n : ℕ} (p : Fin n → Bool),
      (Finset.univ.filter fun k : Fin n => p k = true).card =
        ∑ k : Fin n, if p k = true then 1 else 0 := by
    intro n p; simp [Finset.sum_boole]
  rw [hsum, hsum, Fin.sum_univ_castSucc]
  simp [insertLast]

lemma insertLast_majA_zero (r : Fin 1) (neg_i : Bool) (τ : SignedPerm 0) :
    (insertLast r neg_i τ).majA = 0 := by
  unfold SignedPerm.majA
  exact Finset.sum_eq_zero fun i _ => Fin.elim0 i

lemma insertLast_majA_succ {k : ℕ} (r : Fin (k + 2)) (neg_i : Bool) (τ : SignedPerm (k + 1)) :
    (insertLast r neg_i τ).majA =
      τ.majA + if iVal r neg_i < liftBy (iVal r neg_i) (τ.entry (Fin.last k)) then k + 1 else 0 := by
  unfold SignedPerm.majA
  rw [Finset.sum_filter, Finset.sum_filter]
  change (∑ a : Fin (k + 1),
      if (insertLast r neg_i τ).entry ⟨a.val + 1, by omega⟩ <
          (insertLast r neg_i τ).entry ⟨a.val, by omega⟩ then a.val + 1 else 0) =
    (∑ a : Fin k,
      if τ.entry ⟨a.val + 1, by omega⟩ < τ.entry ⟨a.val, by omega⟩ then a.val + 1 else 0) +
      if iVal r neg_i < liftBy (iVal r neg_i) (τ.entry (Fin.last k)) then k + 1 else 0
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    have h1 : (⟨b.val + 1, by omega⟩ : Fin (k + 2)) = (⟨b.val + 1, by omega⟩ : Fin (k + 1)).castSucc :=
      rfl
    have h2 : (⟨b.val, by omega⟩ : Fin (k + 2)) = (⟨b.val, by omega⟩ : Fin (k + 1)).castSucc := rfl
    simp only [Fin.val_castSucc]
    rw [h1, h2, insertLast_entry_castSucc, insertLast_entry_castSucc]
    simp only [liftBy_lt_liftBy_iff]
  · have h1 : (⟨(Fin.last k).val + 1, by simp⟩ : Fin (k + 2)) = Fin.last (k + 1) := by
      ext; simp
    have h2 : (⟨(Fin.last k).val, by simp⟩ : Fin (k + 2)) = (Fin.last k).castSucc := by
      ext; simp
    rw [h1, h2, insertLast_entry_last, insertLast_entry_castSucc]
    simp

lemma insertLast_fmaj_zero (r : Fin 1) (neg_i : Bool) (τ : SignedPerm 0) :
    (insertLast r neg_i τ).fmaj = if neg_i then 1 else 0 := by
  have hτ0 : τ.neg = 0 := by
    unfold SignedPerm.neg
    have : IsEmpty { i : Fin 0 // τ.isNeg i = true } := ⟨fun x => Fin.elim0 x.1⟩
    exact Fintype.card_eq_zero
  simp [SignedPerm.fmaj, insertLast_majA_zero, insertLast_neg, hτ0]

lemma insertLast_fmaj_succ {k : ℕ} (r : Fin (k + 2)) (neg_i : Bool) (τ : SignedPerm (k + 1)) :
    (insertLast r neg_i τ).fmaj =
      τ.fmaj + (if neg_i then 1 else 0) +
        (if iVal r neg_i < liftBy (iVal r neg_i) (τ.entry (Fin.last k)) then 2 * (k + 1) else 0) := by
  unfold SignedPerm.fmaj
  rw [insertLast_majA_succ, insertLast_neg]
  split_ifs <;> omega

end InsertLastBijection

/-! ### ABR Theorems 4.2 and 3.3 -/

section DescentClassTheorems

lemma allowedLast_abs_bounds {m : ℕ} {M : Finset (Fin (m + 1))} {i : ℤ}
    (hi : i ∈ allowedLast m M) : 1 ≤ i.natAbs ∧ i.natAbs ≤ m + 1 := by
  simp only [allowedLast, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter] at hi
  rcases hi with rfl | ⟨r, ⟨_, hr0⟩, rfl⟩ | ⟨r, _, rfl⟩
  · simp only [Int.natAbs_natCast]; omega
  · simp only [Int.natAbs_natCast]; have := r.isLt; omega
  · simp only [Int.natAbs_neg, Int.natAbs_natCast]; have := r.isLt; omega

lemma entry_last_eq_iVal {m : ℕ} (σ : SignedPerm (m + 1)) :
    σ.entry (Fin.last m) = iVal (σ.absPerm (Fin.last m)) (σ.isNeg (Fin.last m)) := rfl

lemma entry_last_mem_allowedLast {m : ℕ} {M : Finset (Fin (m + 1))} {σ : SignedPerm (m + 1)}
    (hσ : σ ∈ descentClass M) : σ.entry (Fin.last m) ∈ allowedLast m M := by
  simp only [descentClass, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  obtain ⟨τ, hτ⟩ := exists_insertLast_of_entry_last (σ.absPerm (Fin.last m)) (σ.isNeg (Fin.last m))
    σ (entry_last_eq_iVal σ)
  rw [entry_last_eq_iVal]
  exact insertLast_desB_mem_allowedLast M _ _ τ (hτ.symm ▸ hσ)

lemma mem_descentClassWithLast_succ_iff {m : ℕ} (M : Finset (Fin (m + 1))) (i : ℤ)
    (σ : SignedPerm (m + 1)) :
    σ ∈ descentClassWithLast M i ↔ σ ∈ descentClass M ∧ σ.entry (Fin.last m) = i := by
  simp only [descentClassWithLast, Finset.mem_filter, Nat.succ_pos, ↓reduceDIte]
  rfl

lemma descentClassWithLast_eq_empty_of_notMem {m : ℕ} (M : Finset (Fin (m + 1))) {i : ℤ}
    (hi : i ∉ allowedLast m M) : descentClassWithLast M i = ∅ := by
  ext σ
  simp only [mem_descentClassWithLast_succ_iff, Finset.notMem_empty, iff_false, not_and]
  intro hσ heq
  exact hi (heq ▸ entry_last_mem_allowedLast hσ)

lemma descentClassWithLast_eq_image_insertLast {m : ℕ} (M : Finset (Fin (m + 1)))
    (r : Fin (m + 1)) (neg_i : Bool) (hallow : iVal r neg_i ∈ allowedLast m M) :
    descentClassWithLast M (iVal r neg_i) =
      (descentClass (shrinkM m M (iVal r neg_i))).image (insertLast r neg_i) := by
  ext σ
  simp only [mem_descentClassWithLast_succ_iff, Finset.mem_image, descentClass, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hsub, hlast⟩
    obtain ⟨τ, rfl⟩ := exists_insertLast_of_entry_last r neg_i σ hlast
    exact ⟨τ, (insertLast_desB_subset_iff M r neg_i τ hallow).mp hsub, rfl⟩
  · rintro ⟨τ, hsub, rfl⟩
    exact ⟨(insertLast_desB_subset_iff M r neg_i τ hallow).mpr hsub, insertLast_entry_last r neg_i τ⟩

lemma fmajGeneratingPoly_descentClass_eq_sum_withLast {m : ℕ} (M : Finset (Fin (m + 1))) :
    fmajGeneratingPoly (descentClass M) =
      ∑ i ∈ allowedLast m M, fmajGeneratingPoly (descentClassWithLast M i) := by
  unfold fmajGeneratingPoly
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : SignedPerm (m + 1) => σ.entry (Fin.last m))
    (fun _ hσ => entry_last_mem_allowedLast hσ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1

/-- **ABR Theorem 4.2**: The flag-major generating polynomial over a descent class with prescribed
last letter `σ(n + 1) = i` equals `X ^ (lastShift (n + 1) i) * abrProd n (shrinkM n M i)` when
`i ∈ allowedLast n M`, and `0` otherwise. -/
public theorem fmaj_descentClassWithLast_eq (n : ℕ) (M : Finset (Fin (n + 1))) (i : ℤ) :
    fmajGeneratingPoly (descentClassWithLast M i) =
      if i ∈ allowedLast n M then X ^ (lastShift (n + 1) i) * abrProd n (shrinkM n M i) else 0 := by
  induction n generalizing i with
  | zero =>
    by_cases hallow : i ∈ allowedLast 0 M
    · simp only [hallow, ↓reduceIte]
      have hi_abs := allowedLast_abs_bounds hallow
      have hna : i.natAbs = 1 := by omega
      let r : Fin 1 := ⟨0, Nat.zero_lt_one⟩
      let neg_i : Bool := decide (i < 0)
      have hi_eq : iVal r neg_i = i := by
        unfold iVal
        simp only [r, neg_i, decide_eq_true_eq]
        split_ifs <;> omega
      rw [← hi_eq] at hallow ⊢
      rw [descentClassWithLast_eq_image_insertLast M r neg_i hallow]
      have hsh_empty : shrinkM 0 M (iVal r neg_i) = ∅ := by
        ext j; exact Fin.elim0 j
      rw [hsh_empty, abrProd_empty, mul_one]
      have hdc0 : descentClass (∅ : Finset (Fin 0)) = {(1 : SignedPerm 0)} := by
        ext τ
        simp only [descentClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _
          refine SignedPerm.ext ?_ ?_
          · ext j; exact Fin.elim0 j
          · funext j; exact Fin.elim0 j
        · intro _ j _; exact Fin.elim0 j
      rw [hdc0, Finset.image_singleton, fmajGeneratingPoly, Finset.sum_singleton,
        insertLast_fmaj_zero]
      have hls : lastShift 1 (iVal r neg_i) = if neg_i then 1 else 0 := by
        unfold lastShift iVal
        cases neg_i <;> simp
      rw [hls]
    · simp only [hallow, ↓reduceIte, descentClassWithLast_eq_empty_of_notMem M hallow,
        fmajGeneratingPoly, Finset.sum_empty]
  | succ m ih =>
    by_cases hallow : i ∈ allowedLast (m + 1) M
    · simp only [hallow, ↓reduceIte]
      have hi_abs : 1 ≤ i.natAbs ∧ i.natAbs ≤ m + 2 := allowedLast_abs_bounds hallow
      let r : Fin (m + 2) := ⟨i.natAbs - 1, by omega⟩
      let neg_i : Bool := decide (i < 0)
      have hi_eq : iVal r neg_i = i := by
        unfold iVal
        simp only [r, neg_i, decide_eq_true_eq]
        split_ifs <;> omega
      have hneg_iff : (neg_i = true) ↔ i < 0 := by simp [neg_i]
      let N : Finset (Fin (m + 1)) := shrinkM (m + 1) M i
      have himg : descentClassWithLast M i = (descentClass N).image (insertLast r neg_i) := by
        have h := descentClassWithLast_eq_image_insertLast M r neg_i (hi_eq.symm ▸ hallow)
        simpa only [hi_eq] using h
      rw [himg, fmajGeneratingPoly, Finset.sum_image (fun _ _ _ _ h => insertLast_injective r neg_i h)]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun τ : SignedPerm (m + 1) => τ.entry (Fin.last m))
        (fun _ hτ => entry_last_mem_allowedLast hτ)]
      have hpiece : ∀ j ∈ allowedLast m N,
          ∑ τ ∈ (descentClass N).filter (fun τ => τ.entry (Fin.last m) = j),
            (X : Polynomial ℤ) ^ (insertLast r neg_i τ).fmaj =
          (X : Polynomial ℤ) ^ (if i < 0 then 1 else 0) *
            ((X : Polynomial ℤ) ^ ((if i < liftBy i j then 2 * (m + 1) else 0) +
              lastShift (m + 1) j) * abrProd m (shrinkM m N j)) := by
        intro j hj
        have hfilter_eq : (descentClass N).filter (fun τ => τ.entry (Fin.last m) = j) =
            descentClassWithLast N j := by
          ext τ; simp only [Finset.mem_filter, mem_descentClassWithLast_succ_iff]
        have hsum_eq :
            ∑ τ ∈ (descentClass N).filter (fun τ => τ.entry (Fin.last m) = j),
              (X : Polynomial ℤ) ^ (insertLast r neg_i τ).fmaj =
            (X : Polynomial ℤ) ^ ((if i < 0 then 1 else 0) +
              (if i < liftBy i j then 2 * (m + 1) else 0)) *
              fmajGeneratingPoly (descentClassWithLast N j) := by
          rw [fmajGeneratingPoly, Finset.mul_sum, hfilter_eq]
          refine Finset.sum_congr rfl fun τ hτ => ?_
          rw [mem_descentClassWithLast_succ_iff] at hτ
          rw [insertLast_fmaj_succ, hi_eq, hτ.2, ← pow_add]
          congr 1
          simp only [hneg_iff]
          omega
        rw [hsum_eq, ih N j]
        simp only [hj, ↓reduceIte]
        rw [pow_add, pow_add]
        ring
      rw [Finset.sum_congr rfl hpiece, ← Finset.mul_sum]
      have hi_mem : i.natAbs = m + 2 ∨ ∃ h : i.natAbs - 1 < m + 1, ⟨i.natAbs - 1, h⟩ ∈ N := by
        by_cases htop : i.natAbs = m + 2
        · exact Or.inl htop
        · right
          refine ⟨by omega, ?_⟩
          simp only [N, shrinkM, htop, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inr (Or.inl trivial)
      exact abrProd_telescoping m N i hi_abs hi_mem
    · simp only [hallow, ↓reduceIte, descentClassWithLast_eq_empty_of_notMem M hallow,
        fmajGeneratingPoly, Finset.sum_empty]

/-- **ABR Theorem 3.3**: The flag-major generating polynomial over the descent class
`{σ ∈ B_n | DesB(σ⁻¹) ⊆ M}` equals the product `abrProd n M`. -/
public theorem fmaj_descentClass_eq (n : ℕ) (M : Finset (Fin n)) :
    fmajGeneratingPoly (descentClass M) = abrProd n M := by
  cases n with
  | zero =>
    have hM : M = ∅ := by ext j; exact Fin.elim0 j
    subst hM
    have hdc0 : descentClass (∅ : Finset (Fin 0)) = {(1 : SignedPerm 0)} := by
      ext τ
      simp only [descentClass, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _
        refine SignedPerm.ext ?_ ?_
        · ext j; exact Fin.elim0 j
        · funext j; exact Fin.elim0 j
      · intro _ j _; exact Fin.elim0 j
    rw [hdc0, fmajGeneratingPoly, Finset.sum_singleton, SignedPerm.fmaj_one, pow_zero, abrProd_empty]
  | succ m =>
    rw [fmajGeneratingPoly_descentClass_eq_sum_withLast]
    have hsum :
        ∑ j ∈ allowedLast m M, fmajGeneratingPoly (descentClassWithLast M j) =
          ∑ j ∈ allowedLast m M,
            (X : Polynomial ℤ) ^ (lastShift (m + 1) j) * abrProd m (shrinkM m M j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [fmaj_descentClassWithLast_eq m M j]
      simp only [hj, ↓reduceIte]
    rw [hsum]
    have htel := abrProd_telescoping m M ((m + 2 : ℕ) : ℤ)
      (by simp only [Int.natAbs_natCast]; omega)
      (Or.inl (Int.natAbs_natCast (m + 2)))
    have hnpos : ¬ (((m + 2 : ℕ) : ℤ) < 0) := by omega
    have hls : lastShift (m + 2) ((m + 2 : ℕ) : ℤ) = 0 := by
      simp only [lastShift, show (0 : ℤ) < ((m + 2 : ℕ) : ℤ) by omega, ↓reduceIte,
        Int.natAbs_natCast, Nat.sub_self]
    simp only [hnpos, ↓reduceIte, pow_zero, one_mul, hls] at htel
    rw [← htel]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_abs := allowedLast_abs_bounds hj
    have hnlift : ¬ (((m + 2 : ℕ) : ℤ) < liftBy ((m + 2 : ℕ) : ℤ) j) := by
      unfold liftBy
      simp only [Int.natAbs_natCast, show j.natAbs < m + 2 by omega, ↓reduceIte]
      split_ifs <;> omega
    simp only [hnlift, ↓reduceIte, zero_add]

lemma symmetricUnimodalPoly_one : SymmetricUnimodalPoly (1 : Polynomial ℤ) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [Polynomial.natDegree_one, Nat.le_zero] at hi
    subst hi; simp
  · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
    · intro i j hij hj0
      have hi0 : i = 0 := by omega
      have hj0' : j = 0 := by omega
      subst hi0 hj0'; exact le_rfl
    · intro i j _ hij hjle
      simp only [Polynomial.natDegree_one, Nat.le_zero] at hjle
      have hi0 : i = 0 := by omega
      subst hi0 hjle; exact le_rfl

lemma abrProdList_symmetricUnimodal {N : ℕ}
    (hLe : ∀ m ≤ N, ∀ k < m, SymmetricUnimodalPoly (abrPoly m k))
    (n : ℕ) (hn : n ≤ N) (l : List ℕ) (hinc : l.Pairwise (· < ·)) (hlt : ∀ x ∈ l, x < n) :
    SymmetricUnimodalPoly (abrProdList n l) := by
  induction l with
  | nil =>
    simpa [abrProdList] using symmetricUnimodalPoly_one
  | cons a rest ih =>
    cases rest with
    | nil =>
      exact hLe n hn a (hlt a (by simp))
    | cons b rest' =>
      change SymmetricUnimodalPoly (abrPoly b a * abrProdList n (b :: rest'))
      have hab : a < b := (List.pairwise_cons.mp hinc).1 b (by simp)
      have hbn : b < n := hlt b (by simp)
      have hinc' : (b :: rest').Pairwise (· < ·) := (List.pairwise_cons.mp hinc).2
      have hlt' : ∀ x ∈ b :: rest', x < n := fun x hx => hlt x (List.mem_cons_of_mem a hx)
      exact symmetricUnimodalPoly_mul
        (hLe b (by omega) a hab)
        (ih hinc' hlt')
        (abrPoly_coeff_nonneg b a)
        (abrProdList_coeff_nonneg n (b :: rest'))

/-- If every `abrPoly m k` (`k < m ≤ N`) is symmetric unimodal, then for every `n ≤ N` and
`M : Finset (Fin n)`, `abrProd n M` is symmetric unimodal. -/
public theorem abrProd_symmetricUnimodal_of_le {N : ℕ}
    (hLe : ∀ m ≤ N, ∀ k < m, SymmetricUnimodalPoly (abrPoly m k))
    (n : ℕ) (hn : n ≤ N) (M : Finset (Fin n)) :
    SymmetricUnimodalPoly (abrProd n M) :=
  abrProdList_symmetricUnimodal hLe n hn _ (sort_map_val_pairwise M) (fun _ hx =>
    let ⟨h, _⟩ := (mem_sort_map_val M _).mp hx; h)

/-- The constant term of `fmajGeneratingPoly (descentClass M)` is positive (the identity `1 ∈ B_n`
belongs to every descent class and has `fmaj 1 = 0`). -/
public lemma fmajGeneratingPoly_descentClass_coeff_zero_ne_zero {n : ℕ} (M : Finset (Fin n)) :
    (fmajGeneratingPoly (descentClass M)).coeff 0 ≠ 0 := by
  have h1 : (1 : SignedPerm n) ∈ descentClass M := by
    simp [descentClass, SignedPerm.inv_one, SignedPerm.desB_one]
  have hge : 1 ≤ (fmajGeneratingPoly (descentClass M)).coeff 0 := by
    rw [fmajGeneratingPoly, Polynomial.finsetSum_coeff]
    calc
      (1 : ℤ) = ((X : Polynomial ℤ) ^ (1 : SignedPerm n).fmaj).coeff 0 := by
        rw [SignedPerm.fmaj_one, pow_zero, Polynomial.coeff_one_zero]
      _ ≤ ∑ σ ∈ descentClass M, ((X : Polynomial ℤ) ^ σ.fmaj).coeff 0 := by
        refine Finset.single_le_sum (f := fun σ : SignedPerm n =>
          ((X : Polynomial ℤ) ^ σ.fmaj).coeff 0) (fun σ _ => ?_) h1
        rw [Polynomial.coeff_X_pow]
        split_ifs <;> omega
  omega

end DescentClassTheorems

end FlagMajor
