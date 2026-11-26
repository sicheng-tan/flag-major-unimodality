/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Basic
public import FlagMajor.QBinomial
public import FlagMajor.Unimodal

/-!
# Computable coefficient lists for `abrPoly`

`abrPoly` and `natDegree` are noncomputable, so `Decidable (SymmetricUnimodalPoly (abrPoly n k))`
does not synthesize. This file gives a computable coefficient list and proves that, for
`k ≤ n`, symmetric unimodality of the polynomial is the same finite statement about that list.
-/

@[expose] public section

namespace FlagMajor

open _root_.Polynomial

def stripTrailingZeros : List ℤ → List ℤ
  | [] => []
  | x :: xs =>
    match stripTrailingZeros xs with
    | [] => if x = 0 then [] else [x]
    | ys => x :: ys

lemma stripTrailingZeros_getD (a : List ℤ) (i : ℕ) :
    (stripTrailingZeros a).getD i 0 = a.getD i 0 := by
  induction a generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases hys : stripTrailingZeros xs with
    | nil =>
      have hxs : ∀ j, xs.getD j 0 = 0 := by
        intro j
        simpa [hys] using (ih j).symm
      by_cases hx : x = 0
      · cases i with
        | zero => simp [stripTrailingZeros, hys, hx]
        | succ i => simpa [stripTrailingZeros, hys, hx] using (hxs i).symm
      · cases i with
        | zero => simp [stripTrailingZeros, hys, hx]
        | succ i => simpa [stripTrailingZeros, hys, hx] using (hxs i).symm
    | cons y ys =>
      cases i with
      | zero => simp [stripTrailingZeros, hys]
      | succ i => simpa [stripTrailingZeros, hys] using ih i

lemma stripTrailingZeros_getElem (a : List ℤ) (i : ℕ) :
    ((stripTrailingZeros a)[i]?).getD 0 = (a[i]?).getD 0 := by
  simpa [List.getD_eq_getElem?_getD] using stripTrailingZeros_getD a i

lemma stripTrailingZeros_idem (a : List ℤ) :
    stripTrailingZeros (stripTrailingZeros a) = stripTrailingZeros a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases hys : stripTrailingZeros xs with
    | nil =>
      by_cases hx : x = 0 <;> simp [stripTrailingZeros, hys, hx]
    | cons y ys =>
      have hrec : stripTrailingZeros (y :: ys) = y :: ys := by simpa [hys] using ih
      rw [stripTrailingZeros, hys, stripTrailingZeros, hrec]

lemma strip_replicate_zero (d : ℕ) : stripTrailingZeros (List.replicate d 0) = [] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.replicate_succ, stripTrailingZeros, ih]
    simp

noncomputable def ofCoeff (a : List ℤ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range a.length, C (a.getD i 0) * X ^ i

lemma getD_eq_zero_of_le {a : List ℤ} {i : ℕ} (h : a.length ≤ i) : a.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr h]
  rfl

lemma getD_ofFn {n i : ℕ} (f : Fin n → ℤ) :
    (List.ofFn f).getD i 0 = if h : i < n then f ⟨i, h⟩ else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split <;> rfl

lemma coeff_ofCoeff (a : List ℤ) (n : ℕ) : (ofCoeff a).coeff n = a.getD n 0 := by
  rw [ofCoeff, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow, eq_comm]
  rw [Finset.sum_ite_eq]
  by_cases hn : n < a.length
  · simp [Finset.mem_range, hn]
  · simp [Finset.mem_range, hn]

def coeffAdd (a b : List ℤ) : List ℤ :=
  if a.isEmpty then stripTrailingZeros b
  else if b.isEmpty then stripTrailingZeros a
  else
    stripTrailingZeros <|
      List.ofFn fun i : Fin (max a.length b.length) => a.getD i.1 0 + b.getD i.1 0

lemma getD_coeffAdd (a b : List ℤ) (i : ℕ) :
    (coeffAdd a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  unfold coeffAdd
  by_cases ha : a.isEmpty
  · have ha0 : a = [] := by simpa [List.isEmpty_iff] using ha
    rw [ha0]
    simpa using stripTrailingZeros_getD b i
  · by_cases hb : b.isEmpty
    · have hb0 : b = [] := by simpa [List.isEmpty_iff] using hb
      rw [show a.isEmpty = false from by simpa using ha, hb0]
      simpa using (stripTrailingZeros_getD a i).trans (by simp)
    · have ha' : a.isEmpty = false := by simpa using ha
      have hb' : b.isEmpty = false := by simpa using hb
      simp [ha', hb', -List.getD_eq_getElem?_getD]
      rw [stripTrailingZeros_getD, getD_ofFn]
      by_cases hi : i < max a.length b.length
      · simp [hi, List.getD_eq_getElem?_getD]
      · have hmax : max a.length b.length ≤ i := Nat.le_of_not_lt hi
        rw [dite_eq_right hi, getD_eq_zero_of_le (le_trans (le_max_left _ _) hmax),
          getD_eq_zero_of_le (le_trans (le_max_right _ _) hmax)]
        simp

lemma ofCoeff_coeffAdd (a b : List ℤ) :
    ofCoeff (coeffAdd a b) = ofCoeff a + ofCoeff b := by
  ext n
  rw [coeff_ofCoeff, coeff_add, coeff_ofCoeff, coeff_ofCoeff, getD_coeffAdd]

def coeffShift (d : ℕ) (a : List ℤ) : List ℤ :=
  if a.isEmpty then []
  else stripTrailingZeros (List.replicate d 0 ++ a)

lemma getD_coeffShift (d : ℕ) (a : List ℤ) (i : ℕ) :
    (coeffShift d a).getD i 0 = if d ≤ i then a.getD (i - d) 0 else 0 := by
  unfold coeffShift
  by_cases ha : a.isEmpty
  · have ha0 : a = [] := by simpa [List.isEmpty_iff] using ha
    rw [ha0]
    by_cases hi : d ≤ i <;> simp [hi]
  · have ha' : a.isEmpty = false := by simpa using ha
    simp [ha']
    rw [stripTrailingZeros_getElem, List.getElem?_append, List.length_replicate,
      List.getElem?_replicate]
    by_cases hi : i < d
    · simp [hi, show ¬ d ≤ i by omega]
    · simp [hi, show d ≤ i by omega]

lemma ofCoeff_coeffShift (d : ℕ) (a : List ℤ) :
    ofCoeff (coeffShift d a) = X ^ d * ofCoeff a := by
  ext n
  rw [coeff_ofCoeff, getD_coeffShift, coeff_X_pow_mul', coeff_ofCoeff]

/-- Kernel-reducible convolution. `Finset.sum` does not reduce under `decide`. -/
def convAtAux (a b : List ℤ) (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => convAtAux a b k i + a.getD i 0 * b.getD (k - i) 0

def convAt (a b : List ℤ) (k : ℕ) : ℤ :=
  convAtAux a b k (k + 1)

lemma convAtAux_eq (a b : List ℤ) (k i : ℕ) :
    convAtAux a b k i = ∑ j ∈ Finset.range i, a.getD j 0 * b.getD (k - j) 0 := by
  induction i with
  | zero => simp [convAtAux]
  | succ i ih =>
    rw [convAtAux, ih, Finset.sum_range_succ]

lemma convAt_eq (a b : List ℤ) (k : ℕ) :
    convAt a b k = ∑ i ∈ Finset.range (k + 1), a.getD i 0 * b.getD (k - i) 0 := by
  rw [convAt, convAtAux_eq]

def coeffMul (a b : List ℤ) : List ℤ :=
  let a := stripTrailingZeros a
  let b := stripTrailingZeros b
  if a.isEmpty || b.isEmpty then []
  else
    stripTrailingZeros <|
      List.ofFn fun i : Fin (a.length + b.length - 1) => convAt a b i.1

lemma getD_coeffMul (a b : List ℤ) (n : ℕ) :
    (coeffMul a b).getD n 0 =
      ∑ i ∈ Finset.range (n + 1), a.getD i 0 * b.getD (n - i) 0 := by
  unfold coeffMul
  set a' := stripTrailingZeros a
  set b' := stripTrailingZeros b
  have ha : ∀ i, a'.getD i 0 = a.getD i 0 := fun i => stripTrailingZeros_getD a i
  have hb : ∀ i, b'.getD i 0 = b.getD i 0 := fun i => stripTrailingZeros_getD b i
  have hconv :
      convAt a' b' n =
        ∑ i ∈ Finset.range (n + 1), a.getD i 0 * b.getD (n - i) 0 := by
    rw [convAt_eq]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [ha i, hb (n - i)]
  rw [← hconv]
  by_cases hab : a'.isEmpty = true ∨ b'.isEmpty = true
  · have hzero : convAt a' b' n = 0 := by
      rw [convAt_eq]
      refine Finset.sum_eq_zero ?_
      intro i _
      cases hab with
      | inl hae =>
        have ha0 : a' = [] := by simpa [List.isEmpty_iff] using hae
        simp [ha0]
      | inr hbe =>
        have hb0 : b' = [] := by simpa [List.isEmpty_iff] using hbe
        simp [hb0]
    have hor : a'.isEmpty || b'.isEmpty := by
      cases hab with
      | inl hae => simp [hae]
      | inr hbe => simp [hbe]
    simp [hor, hzero]
  · have ha' : a'.isEmpty = false := by
      cases h : a'.isEmpty
      · rfl
      · exact False.elim (hab (Or.inl h))
    have hb' : b'.isEmpty = false := by
      cases h : b'.isEmpty
      · rfl
      · exact False.elim (hab (Or.inr h))
    simp [ha', hb', -List.getD_eq_getElem?_getD]
    rw [stripTrailingZeros_getD, getD_ofFn]
    by_cases hn : n < a'.length + b'.length - 1
    · simp [hn]
    · have hge : a'.length + b'.length - 1 ≤ n := Nat.le_of_not_lt hn
      rw [dite_eq_right hn, convAt_eq]
      refine (Finset.sum_eq_zero ?_).symm
      intro i hi
      by_cases hia : i < a'.length
      · have hib : b'.length ≤ n - i := by
          have hla : 0 < a'.length := List.length_pos_iff.mpr
            (by simpa [List.isEmpty_iff] using ha')
          have hlb : 0 < b'.length := List.length_pos_iff.mpr
            (by simpa [List.isEmpty_iff] using hb')
          omega
        rw [getD_eq_zero_of_le hib]
        simp
      · have hia' : a'.length ≤ i := Nat.le_of_not_lt hia
        rw [getD_eq_zero_of_le hia']
        simp

lemma ofCoeff_coeffMul (a b : List ℤ) :
    ofCoeff (coeffMul a b) = ofCoeff a * ofCoeff b := by
  ext n
  rw [coeff_ofCoeff, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (ofCoeff a).coeff i * (ofCoeff b).coeff j),
    getD_coeffMul]
  simp [coeff_ofCoeff]

def gaussianCoeffList : ℕ → ℕ → List ℤ
  | _, 0 => [1]
  | 0, _ + 1 => []
  | n + 1, k + 1 =>
      coeffAdd (coeffShift (k + 1) (gaussianCoeffList n (k + 1))) (gaussianCoeffList n k)

lemma ofCoeff_gaussianCoeffList (n k : ℕ) :
    ofCoeff (gaussianCoeffList n k) = gaussianBinomial n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [gaussianCoeffList, gaussianBinomial, ofCoeff]
    | succ k => simp [gaussianCoeffList, gaussianBinomial, ofCoeff]
  | succ n ih =>
    cases k with
    | zero => simp [gaussianCoeffList, gaussianBinomial, ofCoeff]
    | succ k =>
      rw [gaussianCoeffList,
        show gaussianBinomial (n + 1) (k + 1) =
          X ^ (k + 1) * gaussianBinomial n (k + 1) + gaussianBinomial n k from rfl,
        ofCoeff_coeffAdd, ofCoeff_coeffShift, ih, ih]

def oneAddList (j : ℕ) : List ℤ :=
  if j = 0 then [2]
  else List.ofFn fun i : Fin (j + 1) => if i.1 = 0 ∨ i.1 = j then 1 else 0

lemma getD_oneAddList (j i : ℕ) :
    (oneAddList j).getD i 0 =
      if j = 0 then if i = 0 then 2 else 0
      else if i = 0 ∨ i = j then 1 else 0 := by
  unfold oneAddList
  by_cases hj : j = 0
  · simp [hj]
    cases i <;> simp
  · simp [hj]
    by_cases hi : i < j + 1
    · cases i with
      | zero => simp
      | succ i =>
        have hi' : i < j := by omega
        simp [hi']
    · have hne : ¬ (i = 0 ∨ i = j) := by omega
      simp [hi, hne]

lemma ofCoeff_oneAddList (j : ℕ) : ofCoeff (oneAddList j) = 1 + X ^ j := by
  ext n
  rw [coeff_ofCoeff, getD_oneAddList, coeff_add, coeff_one, coeff_X_pow]
  cases j <;> cases n <;> simp

/-- Structural recursion on the number of factors, so `decide` can reduce it. -/
def prodOneAddList (lo hi : ℕ) : List ℤ :=
  aux lo (hi + 1 - lo)
where
  aux : ℕ → ℕ → List ℤ
  | _, 0 => [1]
  | lo, d + 1 => coeffMul (oneAddList lo) (aux (lo + 1) d)

lemma ofCoeff_prodOneAddList (lo hi : ℕ) :
    ofCoeff (prodOneAddList lo hi) =
      ∏ j ∈ Finset.Icc lo hi, (1 + X ^ j) := by
  suffices ∀ d lo hi, hi + 1 - lo = d →
      ofCoeff (prodOneAddList lo hi) = ∏ j ∈ Finset.Icc lo hi, (1 + X ^ j) by
    exact this (hi + 1 - lo) lo hi rfl
  intro d
  induction d with
  | zero =>
    intro lo hi h
    have hlt : hi < lo := by omega
    have h0 : hi + 1 - lo = 0 := by omega
    rw [prodOneAddList, h0, prodOneAddList.aux,
      Finset.Icc_eq_empty_iff.mpr (Nat.not_le_of_gt hlt), Finset.prod_empty]
    simp [ofCoeff]
  | succ d ih =>
    intro lo hi h
    have hle : lo ≤ hi := by omega
    have hfuel : hi + 1 - lo = (hi - lo) + 1 := by omega
    have hrec : hi - lo = hi + 1 - (lo + 1) := by omega
    rw [prodOneAddList, hfuel, prodOneAddList.aux, hrec, ← prodOneAddList,
      ofCoeff_coeffMul, ofCoeff_oneAddList, ih (lo + 1) hi (by omega),
      ← Finset.insert_Icc_add_one_left_eq_Icc hle, Finset.prod_insert (by simp)]

def abrPolyCoeffList (n k : ℕ) : List ℤ :=
  coeffMul (gaussianCoeffList n k) (prodOneAddList (k + 1) n)

lemma ofCoeff_abrPolyCoeffList (n k : ℕ) :
    ofCoeff (abrPolyCoeffList n k) = abrPoly n k := by
  simp [abrPolyCoeffList, abrPoly, ofCoeff_coeffMul, ofCoeff_gaussianCoeffList,
    ofCoeff_prodOneAddList]

lemma getLast?_eq_getD_last {a : List ℤ} (ha : a ≠ []) :
    a.getLast? = some (a.getD (a.length - 1) 0) := by
  induction a with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hxs : y :: ys ≠ [] := by simp
      simpa [List.getLast?_cons_cons, List.getD_cons_succ, Nat.succ_eq_add_one] using ih hxs

lemma strip_eq_self_of_getLast {a : List ℤ} {c : ℤ} (h : a.getLast? = some c) (hc : c ≠ 0) :
    stripTrailingZeros a = a := by
  induction a with
  | nil => simp at h
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp at h
      simp [stripTrailingZeros, h, hc]
    | cons y ys =>
      have htail : (y :: ys).getLast? = some c := by
        simpa [List.getLast?_cons_cons] using h
      rw [stripTrailingZeros, ih htail]

lemma coeffShift_spec {d : ℕ} {a : List ℤ} (ha : a.getLast? = some 1) :
    (coeffShift d a).getLast? = some 1 ∧ (coeffShift d a).length = d + a.length := by
  have hne : a ≠ [] := by
    intro h
    simp [h] at ha
  have ha' : a.isEmpty = false := by simpa [List.isEmpty_iff] using hne
  unfold coeffShift
  simp [ha']
  have happ : (List.replicate d 0 ++ a).getLast? = some 1 := by
    rw [List.getLast?_append_of_ne_nil _ hne, ha]
  rw [strip_eq_self_of_getLast happ (by decide)]
  exact ⟨by rw [List.getLast?_append_of_ne_nil _ hne, ha],
    by simp [List.length_append, List.length_replicate]⟩

lemma coeffAdd_spec {a b : List ℤ} (ha : a.getLast? = some 1) (hlen : b.length < a.length) :
    (coeffAdd a b).getLast? = some 1 ∧ (coeffAdd a b).length = a.length := by
  have hne : a ≠ [] := by
    intro h
    simp [h] at ha
  have ha' : a.isEmpty = false := by simpa [List.isEmpty_iff] using hne
  by_cases hb : b = []
  · have hcb : coeffAdd a b = a := by
      rw [hb, coeffAdd]
      simp [ha']
      exact strip_eq_self_of_getLast ha (by decide)
    rw [hcb]
    exact ⟨ha, rfl⟩
  · have hb' : b.isEmpty = false := by simpa [List.isEmpty_iff] using hb
    have hmax : max a.length b.length = a.length := max_eq_left (Nat.le_of_lt hlen)
    have hpos : 0 < a.length := List.length_pos_iff.mpr hne
    let f : Fin (max a.length b.length) → ℤ := fun i => a.getD i.1 0 + b.getD i.1 0
    have hidx : a.length - 1 < max a.length b.length := by
      rw [hmax]
      omega
    have hget : (List.ofFn f).getD (a.length - 1) 0 = 1 := by
      rw [getD_ofFn, dite_eq_left hidx]
      have hia : a.getD (a.length - 1) 0 = 1 := by
        simpa [getLast?_eq_getD_last hne] using ha
      have hib : b.getD (a.length - 1) 0 = 0 :=
        getD_eq_zero_of_le (Nat.le_sub_one_of_lt hlen)
      change a.getD (a.length - 1) 0 + b.getD (a.length - 1) 0 = 1
      rw [hia, hib]
      simp
    have hfnne : List.ofFn f ≠ [] := by
      intro h
      have : max a.length b.length = 0 := by
        simpa [List.length_ofFn] using congrArg List.length h
      omega
    have hfn : (List.ofFn f).getLast? = some 1 := by
      rw [getLast?_eq_getD_last hfnne, List.length_ofFn]
      have hsub : max a.length b.length - 1 = a.length - 1 := by rw [hmax]
      rw [hsub, hget]
    have hcb : coeffAdd a b = List.ofFn f := by
      rw [coeffAdd]
      simp [ha', hb']
      exact strip_eq_self_of_getLast hfn (by decide)
    rw [hcb]
    exact ⟨hfn, by simp [List.length_ofFn, hmax]⟩

lemma natDegree_ofCoeff_of_getLast {a : List ℤ} (ha : a.getLast? = some 1) :
    (ofCoeff a).natDegree = a.length - 1 := by
  have hne : a ≠ [] := by
    intro h
    simp [h] at ha
  have hlast : a.getD (a.length - 1) 0 = 1 := by
    simpa [getLast?_eq_getD_last hne] using ha
  have hle : (ofCoeff a).natDegree ≤ a.length - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_ofCoeff]
    exact getD_eq_zero_of_le (by omega)
  exact natDegree_eq_of_le_of_coeff_ne_zero hle <| by
    rw [coeff_ofCoeff, hlast]
    decide

lemma coeffMul_spec {a b : List ℤ} (ha : a.getLast? = some 1) (hb : b.getLast? = some 1) :
    (coeffMul a b).getLast? = some 1 := by
  have hane : a ≠ [] := by
    intro h
    simp [h] at ha
  have hbne : b ≠ [] := by
    intro h
    simp [h] at hb
  have hsa : stripTrailingZeros a = a := strip_eq_self_of_getLast ha (by decide)
  have hsb : stripTrailingZeros b = b := strip_eq_self_of_getLast hb (by decide)
  have ha' : a.isEmpty = false := by simpa [List.isEmpty_iff] using hane
  have hb' : b.isEmpty = false := by simpa [List.isEmpty_iff] using hbne
  have hla : 0 < a.length := List.length_pos_iff.mpr hane
  have hlb : 0 < b.length := List.length_pos_iff.mpr hbne
  let d := a.length + b.length - 2
  have hca : (ofCoeff a).coeff (a.length - 1) = 1 := by
    rw [coeff_ofCoeff]
    simpa [getLast?_eq_getD_last hane] using ha
  have hcb : (ofCoeff b).coeff (b.length - 1) = 1 := by
    rw [coeff_ofCoeff]
    simpa [getLast?_eq_getD_last hbne] using hb
  have hda : (ofCoeff a).natDegree = a.length - 1 := natDegree_ofCoeff_of_getLast ha
  have hdb : (ofCoeff b).natDegree = b.length - 1 := natDegree_ofCoeff_of_getLast hb
  have hlead : ((ofCoeff a) * ofCoeff b).coeff d = 1 := by
    have hd : (ofCoeff a).natDegree + (ofCoeff b).natDegree = d := by
      rw [hda, hdb]
      omega
    rw [← hd, coeff_mul_degree_add_degree]
    simp [Polynomial.leadingCoeff, hda, hdb, hca, hcb]
  let n := a.length + b.length - 1
  have hval : convAt a b (n - 1) = 1 := by
    have hsub : n - 1 = d := by omega
    rw [hsub, convAt_eq, ← getD_coeffMul, ← coeff_ofCoeff, ofCoeff_coeffMul, hlead]
  have hfn :
      (List.ofFn fun i : Fin n => convAt a b i.1).getLast? = some 1 := by
    have hne : (List.ofFn fun i : Fin n => convAt a b i.1) ≠ [] := by
      intro h
      have : n = 0 := by simpa [List.length_ofFn] using congrArg List.length h
      simp [n] at this
      omega
    rw [getLast?_eq_getD_last hne, List.length_ofFn, getD_ofFn,
      dite_eq_left (by omega : n - 1 < n), hval]
  unfold coeffMul
  rw [hsa, hsb]
  simp [ha', hb']
  rw [strip_eq_self_of_getLast hfn (by decide)]
  exact hfn

lemma gaussianCoeffList_spec (n k : ℕ) :
    (k ≤ n → (gaussianCoeffList n k).getLast? = some 1 ∧
      (gaussianCoeffList n k).length = k * (n - k) + 1) ∧
    (n < k → gaussianCoeffList n k = []) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [gaussianCoeffList]
    | succ k => simp [gaussianCoeffList]
  | succ n ih =>
    cases k with
    | zero =>
      constructor
      · intro _
        simp [gaussianCoeffList]
      · intro h
        omega
    | succ k =>
      constructor
      · intro hk
        by_cases hk1 : n < k + 1
        · have hmonic : (gaussianCoeffList n k).getLast? = some 1 :=
            ((ih k).1 (by omega)).1
          have hlen : (gaussianCoeffList n k).length = k * (n - k) + 1 :=
            ((ih k).1 (by omega)).2
          rw [gaussianCoeffList, (ih (k + 1)).2 hk1]
          simp [coeffShift, coeffAdd]
          rw [strip_eq_self_of_getLast hmonic (by decide)]
          refine ⟨hmonic, ?_⟩
          have hk0 : k = n := by omega
          rw [hk0] at hlen ⊢
          rw [hlen]
          simp
        · have hle1 : k + 1 ≤ n := Nat.le_of_not_lt hk1
          obtain ⟨hlast1, hlen1⟩ := (ih (k + 1)).1 hle1
          obtain ⟨_, hlen0⟩ := (ih k).1 (by omega : k ≤ n)
          obtain ⟨hshiftLast, hshiftLen⟩ := coeffShift_spec (d := k + 1) hlast1
          have hlt :
              (gaussianCoeffList n k).length <
                (coeffShift (k + 1) (gaussianCoeffList n (k + 1))).length := by
            rw [hshiftLen, hlen1, hlen0]
            have hm : 0 < n - k := by omega
            have hlt' : k * (n - k) + 1 < (k + 1) * (n - k) + 1 :=
              Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) hm) 1
            have heq : (k + 1) * (n - k) + 1 =
                (k + 1) + ((k + 1) * (n - (k + 1)) + 1) := by
              have h1 : n - k = n - (k + 1) + 1 := by omega
              rw [h1, Nat.mul_succ]
              omega
            rw [← heq]
            exact hlt'
          obtain ⟨haddLast, haddLen⟩ :=
            coeffAdd_spec (a := coeffShift (k + 1) (gaussianCoeffList n (k + 1)))
              (b := gaussianCoeffList n k) hshiftLast hlt
          rw [gaussianCoeffList]
          refine ⟨haddLast, ?_⟩
          rw [haddLen, hshiftLen, hlen1]
          have h1 : (n + 1) - (k + 1) = n - k := by omega
          have h2 : n - k = n - (k + 1) + 1 := by omega
          rw [h1, h2, Nat.mul_add, Nat.mul_one]
          omega
      · intro hk
        rw [gaussianCoeffList, (ih (k + 1)).2 (by omega), (ih k).2 (by omega)]
        simp [coeffShift, coeffAdd, stripTrailingZeros]

lemma oneAddList_getLast {j : ℕ} (hj : 0 < j) : (oneAddList j).getLast? = some 1 := by
  have hj' : j ≠ 0 := by omega
  unfold oneAddList
  rw [ite_eq_right hj']
  have hne :
      (List.ofFn fun i : Fin (j + 1) => if i.1 = 0 ∨ i.1 = j then (1 : ℤ) else 0) ≠ [] := by
    intro h
    have : j + 1 = 0 := by simpa [List.length_ofFn] using congrArg List.length h
    omega
  rw [getLast?_eq_getD_last hne, List.length_ofFn, getD_ofFn,
    dite_eq_left (by omega : j + 1 - 1 < j + 1)]
  simp [show j + 1 - 1 = j by omega]

lemma prodOneAddList_getLast (lo hi : ℕ) (h : 0 < lo ∨ hi < lo) :
    (prodOneAddList lo hi).getLast? = some 1 := by
  suffices ∀ d lo hi, hi + 1 - lo = d → 0 < lo ∨ hi < lo →
      (prodOneAddList lo hi).getLast? = some 1 by
    exact this (hi + 1 - lo) lo hi rfl h
  intro d
  induction d with
  | zero =>
    intro lo hi _ h
    have hlt : hi < lo := by omega
    have h0 : hi + 1 - lo = 0 := by omega
    rw [prodOneAddList, h0, prodOneAddList.aux]
    simp
  | succ d ih =>
    intro lo hi hd h
    have hle : lo ≤ hi := by omega
    have hlo : 0 < lo := by omega
    have hfuel : hi + 1 - lo = (hi - lo) + 1 := by omega
    have hrec : hi - lo = hi + 1 - (lo + 1) := by omega
    rw [prodOneAddList, hfuel, prodOneAddList.aux, hrec, ← prodOneAddList]
    exact coeffMul_spec (oneAddList_getLast hlo)
      (ih (lo + 1) hi (by omega) (Or.inl (by omega)))

/-- The coefficient list is monic when `k ≤ n`, so its last entry is the leading coefficient. -/
lemma abrPolyCoeffList_getLast {n k : ℕ} (hk : k ≤ n) :
    (abrPolyCoeffList n k).getLast? = some 1 := by
  rw [abrPolyCoeffList]
  refine coeffMul_spec ((gaussianCoeffList_spec n k).1 hk).1 ?_
  by_cases h : n < k + 1
  · have hk0 : k = n := by omega
    rw [hk0, prodOneAddList, show n + 1 - (n + 1) = 0 by omega, prodOneAddList.aux]
    simp
  · exact prodOneAddList_getLast (k + 1) n (Or.inl (by omega))

def listPalindromic (a : List ℤ) : Prop :=
  ∀ i : Fin a.length, a.getD i.1 0 = a.getD (a.length - 1 - i.1) 0

def listUnimodal (a : List ℤ) : Prop :=
  ∃ m : Fin a.length,
    (∀ j : Fin (m.1 + 1), ∀ i : Fin (m.1 + 1), i.1 ≤ j.1 →
      a.getD i.1 0 ≤ a.getD j.1 0) ∧
    (∀ j : Fin a.length, ∀ i : Fin a.length, m.1 ≤ i.1 → i.1 ≤ j.1 →
      a.getD j.1 0 ≤ a.getD i.1 0)

instance (a : List ℤ) : Decidable (listPalindromic a) := by
  unfold listPalindromic
  infer_instance

instance (a : List ℤ) : Decidable (listUnimodal a) := by
  unfold listUnimodal
  infer_instance

lemma listPalindromic_iff {a : List ℤ} (ha : a ≠ []) :
    listPalindromic a ↔ NatSeq.Palindromic (fun i => a.getD i 0) (a.length - 1) := by
  have hlen : 0 < a.length := by cases a <;> simp_all
  constructor
  · intro h i hi
    have hlt : i < a.length := by omega
    simpa using h ⟨i, hlt⟩
  · intro h i
    have hi : i.1 ≤ a.length - 1 := by have hlt := i.isLt; omega
    simpa using h i.1 hi

lemma listUnimodal_iff {a : List ℤ} (ha : a ≠ []) :
    listUnimodal a ↔ NatSeq.Unimodal (fun i => a.getD i 0) (a.length - 1) := by
  have hlen : 0 < a.length := by cases a <;> simp_all
  constructor
  · intro ⟨m, hup, hdown⟩
    refine ⟨m.1, by have hmlt := m.isLt; omega, ?_, ?_⟩
    · intro i j hij hjm
      have hj : j < m.1 + 1 := by omega
      have hi : i < m.1 + 1 := by omega
      exact hup ⟨j, hj⟩ ⟨i, hi⟩ hij
    · intro i j hi hij hj
      have hi' : i < a.length := by omega
      have hj' : j < a.length := by omega
      exact hdown ⟨j, hj'⟩ ⟨i, hi'⟩ hi hij
  · intro ⟨m, hm, hup, hdown⟩
    have hlt : m < a.length := by omega
    refine ⟨⟨m, hlt⟩, ?_, ?_⟩
    · intro j i hij
      exact hup hij (Nat.le_of_lt_succ j.isLt)
    · intro j i hi hij
      exact hdown hi hij (Nat.le_sub_one_of_lt j.isLt)

lemma symmetricUnimodalPoly_ofCoeff_iff {a : List ℤ} (ha : a.getLast? = some 1) :
    SymmetricUnimodalPoly (ofCoeff a) ↔ listPalindromic a ∧ listUnimodal a := by
  have hne : a ≠ [] := by
    intro h
    simp [h] at ha
  have hdeg := natDegree_ofCoeff_of_getLast ha
  constructor
  · intro h
    refine ⟨(listPalindromic_iff hne).mpr ?_, (listUnimodal_iff hne).mpr ?_⟩
    · intro i hi
      have hi' : i ≤ (ofCoeff a).natDegree := by simpa [hdeg] using hi
      simpa [coeff_ofCoeff, hdeg] using h.1 i hi'
    · rcases h.2 with ⟨m, hm, hup, hdown⟩
      refine ⟨m, by simpa [hdeg] using hm, ?_, ?_⟩
      · intro i j hij hjm
        simpa [hdeg, coeff_ofCoeff] using hup hij hjm
      · intro i j hi hij hj
        have hj' : j ≤ (ofCoeff a).natDegree := by simpa [hdeg] using hj
        simpa [coeff_ofCoeff] using hdown hi hij hj'
  · intro ⟨hp, hu⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      have hi' : i ≤ a.length - 1 := by simpa [hdeg] using hi
      simpa [hdeg, coeff_ofCoeff] using (listPalindromic_iff hne).mp hp i hi'
    · rcases (listUnimodal_iff hne).mp hu with ⟨m, hm, hup, hdown⟩
      refine ⟨m, by simpa [hdeg] using hm, ?_, ?_⟩
      · intro i j hij hjm
        simpa [hdeg, coeff_ofCoeff] using hup hij hjm
      · intro i j hi hij hj
        have hj' : j ≤ a.length - 1 := by simpa [hdeg] using hj
        simpa [coeff_ofCoeff] using hdown hi hij hj'

public lemma symmetricUnimodalPoly_abrPoly_iff {n k : ℕ} (hk : k ≤ n) :
    SymmetricUnimodalPoly (abrPoly n k) ↔
      listPalindromic (abrPolyCoeffList n k) ∧ listUnimodal (abrPolyCoeffList n k) := by
  rw [← ofCoeff_abrPolyCoeffList, symmetricUnimodalPoly_ofCoeff_iff (abrPolyCoeffList_getLast hk)]

end FlagMajor
