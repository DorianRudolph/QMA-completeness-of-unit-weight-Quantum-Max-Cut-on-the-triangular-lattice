import QMC.QMA.RoutingCompile
import QMC.Routing.FullCompiler

set_option backward.isDefEq.respectTransparency false

/-!
# Pure Executable Coordinate-Compression & Weight-Coalescing Primitives (`Sec8Stage1Params.lean`)
-/

namespace QMC.QMA.Sec8Stage1

open QAlgorithms.Complexity QMC.QMA.PolyRAM QMC.QMA.RoutingRAM QMC.QMA.RoutingCompile
open QMC.Routing QMC.Routing.FullCompiler QMC.Reduction

/-! ## Section 1: Pure Executable Stage S1 Spec & Exact Mathematical Bridge -/

/-- Exact signed-integer comparison on normalized `zEnc` values (`zNormNat a` vs `zNormNat b`).
    Returns `true` iff `zDec a < zDec b`. -/
def zLtNat (a b : ℕ) : Bool :=
  let a0 := if a / 2 = 0 then 0 else a
  let b0 := if b / 2 = 0 then 0 else b
  if a0 % 2 = 1 then
    if b0 % 2 = 1 then decide (b0 / 2 < a0 / 2) else true
  else
    if b0 % 2 = 1 then false else decide (a0 / 2 < b0 / 2)

lemma zLtNat_iff (a b : ℕ) : zLtNat a b = true ↔ zDec a < zDec b := by
  unfold zLtNat zDec
  by_cases ha0 : a / 2 = 0 <;> by_cases hb0 : b / 2 = 0 <;>
    by_cases ha1 : a % 2 = 1 <;> by_cases hb1 : b % 2 = 1 <;>
    simp [ha0, hb0, ha1, hb1] <;> omega

/-- Exact `zEnc (zDec a + 1)` as a pure natural-number operation on `zEnc` values. -/
def zAddOneNat (a : ℕ) : ℕ :=
  let a0 := if a / 2 = 0 then 0 else a
  if a0 % 2 = 1 then
    if a0 / 2 ≤ 1 then 0 else 2 * (a0 / 2 - 1) + 1
  else
    2 * (a0 / 2 + 1)

lemma zDec_zAddOneNat (a : ℕ) : zDec (zAddOneNat a) = zDec a + 1 := by
  unfold zAddOneNat zDec; dsimp only
  by_cases ha0 : a / 2 = 0 <;> by_cases ha1 : a % 2 = 1 <;> simp only [ha0, ha1, ↓reduceIte]
  · simp
  · simp
  · by_cases hle : a / 2 ≤ 1 <;> simp only [hle, ↓reduceIte] <;> omega
  · omega

lemma zEnc_zAddOneNat (z : ℤ) : zAddOneNat (zEnc z) = zEnc (z + 1) := by
  have h := zDec_zAddOneNat (zEnc z)
  rw [zDec_zEnc] at h
  have hnorm : (zAddOneNat (zEnc z) / 2 = 0 → zAddOneNat (zEnc z) = 0) := by
    unfold zAddOneNat; dsimp only; split_ifs <;> omega
  have hnorm2 : ∀ n : ℕ, (n / 2 = 0 → n = 0) → zEnc (zDec n) = n := fun n hn => by
    unfold zEnc zDec; split_ifs <;> omega
  rw [← hnorm2 _ hnorm, h]

/-- Normalized equality on `zEnc`: `zEqNat a b = true ↔ zDec a = zDec b`. -/
def zEqNat (a b : ℕ) : Bool :=
  decide ((if a / 2 = 0 then 0 else a) = (if b / 2 = 0 then 0 else b))

lemma zEqNat_iff (a b : ℕ) : zEqNat a b = true ↔ zDec a = zDec b := by
  unfold zEqNat zDec
  by_cases ha0 : a / 2 = 0 <;> by_cases hb0 : b / 2 = 0 <;>
    by_cases ha1 : a % 2 = 1 <;> by_cases hb1 : b % 2 = 1 <;>
    simp [ha0, hb0, ha1, hb1] <;> omega

/-- Pure sorting-free 1D coordinate compression: for any `xs : List ℤ` and `x ∈ xs`,
    computes `compressLookup (sortedUniqueInts xs) x` by summing `1` or `2` over all
    first-occurrence elements `a < x` depending on whether `a + 1 ∈ xs`! -/
def sec8Compress1DVal (xs : List ℤ) (x : ℤ) : ℕ :=
  ((List.range xs.length).filter fun j =>
    let a := xs.getD j 0
    decide (a < x) && decide (∀ k < j, xs.getD k 0 ≠ a)).foldl
    (fun acc j =>
      let a := xs.getD j 0
      acc + if decide (a + 1 ∈ xs) then 1 else 2) 0

private lemma compressValues_getElem_eq_sum {s : List ℤ} (hinc : s.Pairwise (· < ·))
    {i : ℕ} (hi : i < s.length) :
    (compressValues s)[i]'(by rw [compressValues_length]; exact hi) =
      ∑ j ∈ Finset.range i,
        (if s.getD (j + 1) 0 - s.getD j 0 = 1 then (1 : ℤ) else 2) := by
  induction s generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases rest with
    | nil =>
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp [compressValues]
    | cons b tl =>
      have hinc' : (b :: tl).Pairwise (· < ·) := (List.pairwise_cons.mp hinc).2
      cases i with
      | zero => simp [compressValues]
      | succ k =>
        have hk : k < (b :: tl).length := by simp at hi ⊢; omega
        have hstep : (compressValues (a :: b :: tl))[k + 1]'(by rw [compressValues_length]; exact hi) =
            (compressValues (b :: tl))[k]'(by rw [compressValues_length]; exact hk) +
            (if b - a = 1 then (1 : ℤ) else 2) := by
          simp [compressValues]
        rw [hstep, ih hinc' hk, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ]

private lemma strict_mem_add_one_iff {s : List ℤ} (hinc : s.Pairwise (· < ·))
    {j : ℕ} (hj1 : j + 1 < s.length) :
    s[j]'(by omega) + 1 ∈ s ↔ s[j + 1]'hj1 - s[j]'(by omega) = 1 := by
  have hget : ∀ {p q : ℕ} (hpq : p < q) (hq : q < s.length), s[p]'(by omega) < s[q]'hq :=
    fun hpq hq => List.pairwise_iff_getElem.mp hinc _ _ (by omega) hq hpq
  constructor
  · intro hmem
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
    have hjk : j < k := by
      by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with hlt | rfl
      · have := hget hlt (by omega : j < s.length); omega
      · omega
    have hk_le : k ≤ j + 1 := by
      by_contra hgt; push Not at hgt
      have h1 := hget (by omega : j < j + 1) hj1
      have h2 := hget (by omega : j + 1 < k) hk
      omega
    have hk_eq : k = j + 1 := by omega
    subst hk_eq; omega
  · intro hsub
    have heq : s[j]'(by omega) + 1 = s[j + 1]'hj1 := by omega
    rw [heq]; exact List.getElem_mem hj1

private lemma idxOf_le_of_getElem {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {i : ℕ}
    (hi : i < l.length) {a : α} (ha : l[i] = a) : l.idxOf a ≤ i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at ha
      subst ha; simp [List.idxOf_cons_self]
    | succ k =>
      simp only [List.getElem_cons_succ] at ha
      by_cases h : hd == a
      · simp [List.idxOf_cons, h]
      · simp only [List.idxOf_cons, h, Bool.false_eq_true, ↓reduceIte, cond_false]
        exact Nat.succ_le_succ (ih (by simp at hi; omega) ha)

lemma sec8Compress1DVal_eq_compressLookup (xs : List ℤ) {x : ℤ} (hx : x ∈ xs) :
    (sec8Compress1DVal xs x : ℤ) = compressLookup (sortedUniqueInts xs) x := by
  set s := sortedUniqueInts xs
  have hinc : s.Pairwise (· < ·) := sortedUniqueInts_strict xs
  have hnd : s.Nodup := hinc.imp fun h => ne_of_lt h
  have hxs : x ∈ s := mem_sortedUniqueInts.mpr hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxs
  rw [compressLookup_eq_getElem hinc hi, compressValues_getElem_eq_sum hinc hi]
  -- Convert the `foldl` over filtered indices `j < xs.length` into a `Finset.sum` over `s[0..i-1]`
  have hfold_sum : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
      l.foldl (fun acc j => acc + f j) init = init + (l.map f).sum := by
    intro l f; induction l with
    | nil => intro init; simp
    | cons a tl ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  unfold sec8Compress1DVal
  rw [hfold_sum, zero_add]
  -- Each unique element `a ∈ xs` with `a < s[i]` has a unique first index `j < xs.length`
  let idxs := (List.range xs.length).filter fun j =>
    let a := xs.getD j 0
    decide (a < s[i]) && decide (∀ k < j, xs.getD k 0 ≠ a)
  have hidxs_nd : idxs.Nodup := (List.nodup_range).filter _
  have hidxs_toFin : ((idxs.map fun j => if decide (xs.getD j 0 + 1 ∈ xs) then (1 : ℕ) else 2).sum : ℤ) =
      ∑ j ∈ idxs.toFinset, (if xs.getD j 0 + 1 ∈ xs then (1 : ℤ) else 2) := by
    have h1 : (idxs.map fun j => if decide (xs.getD j 0 + 1 ∈ xs) then (1 : ℕ) else 2).sum =
        ∑ j ∈ idxs.toFinset, (if xs.getD j 0 + 1 ∈ xs then (1 : ℕ) else 2) := by
      rw [← List.sum_toFinset _ hidxs_nd]
      congr 1; funext j; by_cases h : xs.getD j 0 + 1 ∈ xs <;> simp [h]
    rw [h1]; push_cast
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  change ((idxs.map fun j => if decide (xs.getD j 0 + 1 ∈ xs) then (1 : ℕ) else 2).sum : ℤ) = _
  rw [hidxs_toFin]
  -- Bijection between `Finset.range i` and `idxs.toFinset` via `j ↦ xs.idxOf s[j]`
  refine Finset.sum_bij (fun j hj => xs.idxOf (s[j]'(by have := Finset.mem_range.mp hj; omega)))
    ?_ ?_ ?_ ?_ |>.symm
  · intro j hj
    have hj_lt : j < i := Finset.mem_range.mp hj
    have hj_s : j < s.length := by omega
    have hmem_xs : s[j] ∈ xs := mem_sortedUniqueInts.mp (List.getElem_mem hj_s)
    have hidx_lt : xs.idxOf s[j] < xs.length := List.idxOf_lt_length_of_mem hmem_xs
    have hget_eq : xs.getD (xs.idxOf s[j]) 0 = s[j] := by
      rw [List.getD_eq_getElem _ _ hidx_lt, List.getElem_idxOf]
    have hlt_si : s[j] < s[i] := List.pairwise_iff_getElem.mp hinc j i hj_s hi hj_lt
    have hfirst : ∀ k < xs.idxOf s[j], xs.getD k 0 ≠ s[j] := fun k hk => by
      rw [List.getD_eq_getElem _ _ (by omega)]
      intro heq
      have hle := idxOf_le_of_getElem (l := xs) (i := k) (by omega) heq
      omega
    rw [List.mem_toFinset]
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hidx_lt, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [hget_eq]; exact ⟨hlt_si, hfirst⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    have hj1_lt : j₁ < i := Finset.mem_range.mp hj₁
    have hj2_lt : j₂ < i := Finset.mem_range.mp hj₂
    have hj1_s : j₁ < s.length := by omega
    have hj2_s : j₂ < s.length := by omega
    have hm1 : s[j₁]'hj1_s ∈ xs := mem_sortedUniqueInts.mp (List.getElem_mem hj1_s)
    have hm2 : s[j₂]'hj2_s ∈ xs := mem_sortedUniqueInts.mp (List.getElem_mem hj2_s)
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm1)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm2)
    have hs_eq : s[j₁]'hj1_s = s[j₂]'hj2_s := by
      rw [← h1, ← h2]; congr 1
    exact (List.Nodup.getElem_inj_iff hnd).mp hs_eq
  · intro j hj
    rw [List.mem_toFinset] at hj
    obtain ⟨hj_r, hj_p⟩ := List.mem_filter.mp hj
    have hj_lt : j < xs.length := List.mem_range.mp hj_r
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj_p
    have hget : xs.getD j 0 = xs[j] := List.getD_eq_getElem _ _ hj_lt
    rw [hget] at hj_p
    have hmem_s : xs[j] ∈ s := mem_sortedUniqueInts.mpr (List.getElem_mem hj_lt)
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem_s
    have hki : k < i := by
      by_contra hge; push Not at hge
      rcases lt_or_eq_of_le hge with hlt | rfl
      · have := List.pairwise_iff_getElem.mp hinc i k hi hk hlt; omega
      · omega
    refine ⟨k, Finset.mem_range.mpr hki, ?_⟩
    rw [hkeq]
    have hle : xs.idxOf xs[j] ≤ j := idxOf_le_of_getElem hj_lt rfl
    have hlt_not : ¬ xs.idxOf xs[j] < j := fun hlt => by
      have hne := hj_p.2 (xs.idxOf xs[j]) hlt
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_idxOf] at hne
      exact hne rfl
    omega
  · intro j hj
    have hj_lt : j < i := Finset.mem_range.mp hj
    have hj_s : j < s.length := by omega
    have hmem_xs : s[j] ∈ xs := mem_sortedUniqueInts.mp (List.getElem_mem hj_s)
    have hidx_lt : xs.idxOf s[j] < xs.length := List.idxOf_lt_length_of_mem hmem_xs
    have hget_eq : xs.getD (xs.idxOf s[j]) 0 = s[j] := by
      rw [List.getD_eq_getElem _ _ hidx_lt, List.getElem_idxOf]
    rw [hget_eq, List.getD_eq_getElem _ _ (by omega : j + 1 < s.length), List.getD_eq_getElem _ _ hj_s]
    have hiff : s[j] + 1 ∈ xs ↔ s[j + 1]'(by omega) - s[j] = 1 :=
      (mem_sortedUniqueInts (xs := xs) (a := s[j] + 1)).symm.trans (strict_mem_add_one_iff hinc (by omega))
    by_cases h : s[j] + 1 ∈ xs
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]

/-- Pure executable undirected weight coalescing matching `(coalesceInstance y).weights`. -/
def sec8CoalesceWeights (nS : ℕ) (ws : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  (List.range nS).flatMap fun u =>
    ((List.range nS).filter fun v => decide (u < v)).filterMap fun v =>
      let w := (ws.filter fun e => decide ((e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u))).foldl
        (fun acc e => acc + e.2.2) 0
      if 0 < w then some (u, v, w) else none

end QMC.QMA.Sec8Stage1
