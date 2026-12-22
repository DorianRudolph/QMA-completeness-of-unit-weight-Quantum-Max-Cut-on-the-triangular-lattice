import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Matrix.Basic

/-!
# Sound Exact Positive-Semidefinite Matrix Certificates

This module provides kernel-checked, mathematically sound exact certificates for
positive semidefiniteness of Hermitian matrices over `ℂ` coming from integer/rational matrices:

1. **Exact Bareiss square completion** (`checkBareissPSD`): handles rank-deficient PSD
   integer matrices (used for the six-spin boundary comparison in `prop:cap`, dimensions 14 and 36).
2. **Diagonally dominant symmetric matrices** (`posSemidef_of_diagDominant`): handles
   Gram-Cholesky residual checks (`H - bI - LL*` strictly diagonally dominant).
3. **Positive-vector Perron certificate** (`posSemidef_of_posVec_nonposOffDiag`): handles
   symmetric matrices with nonpositive off-diagonal entries (`M v ≥ b v` with `v > 0`).
-/

namespace QMC.LinearAlgebra

open Matrix BigOperators
open scoped ComplexOrder

/-! ### Helper lemmas for complex quadratic forms -/

lemma star_mul_self_nonneg_complex (z : ℂ) : (0 : ℂ) ≤ star z * z := by
  rw [RCLike.star_def, Complex.conj_mul']
  exact_mod_cast sq_nonneg ‖z‖

lemma intCast_mul_star_self_nonneg {p : ℤ} (hp : 0 ≤ p) (z : ℂ) :
    (0 : ℂ) ≤ (p : ℂ) * (star z * z) := by
  have hpC : (0 : ℂ) ≤ (p : ℂ) := by exact_mod_cast hp
  exact mul_nonneg hpC (star_mul_self_nonneg_complex z)

lemma posSemidef_of_pos_int_smul {n : Type*} [Fintype n] [DecidableEq n]
    {c : ℤ} (hc : 0 < c) {M : Matrix n n ℂ}
    (hM : ((c : ℂ) • M).PosSemidef) : M.PosSemidef := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hinv_nonneg : (0 : ℝ) ≤ ((c : ℝ)⁻¹) := inv_nonneg.mpr hc_pos.le
  have hinvC : (0 : ℂ) ≤ ((c : ℝ)⁻¹ : ℂ) := by exact_mod_cast hinv_nonneg
  have hscaled : (((c : ℝ)⁻¹ : ℂ) • ((c : ℂ) • M)).PosSemidef := hM.smul hinvC
  have hcancel : (((c : ℝ)⁻¹ : ℂ) * (c : ℂ)) = 1 := by
    have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    simpa using inv_mul_cancel₀ hc_ne
  rwa [smul_smul, hcancel, one_smul] at hscaled

lemma isHermitian_map_intCast {n : Type*} {A : Matrix n n ℤ} (hA : A.IsSymm) :
    (A.map (Int.cast : ℤ → ℂ)).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, map_apply, RCLike.star_def, map_intCast]
  have h := congr_fun (congr_fun hA i) j
  simp only [transpose_apply] at h
  exact_mod_cast h

/-! ### List-backed integer matrices for fast kernel reduction -/

/-- Entry lookup in a `List (List ℤ)`, defaulting to `0` out of bounds. -/
def listMatGet (rows : List (List ℤ)) (i j : ℕ) : ℤ :=
  (rows.getD i []).getD j 0

/-- Convert a `List (List ℤ)` into an `n × n` integer matrix. -/
def matOfList (n : ℕ) (rows : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => listMatGet rows i.val j.val

/-- Convert a `List (List ℤ)` into an `n × n` complex matrix. -/
def cmatOfList (n : ℕ) (rows : List (List ℤ)) : Matrix (Fin n) (Fin n) ℂ :=
  (matOfList n rows).map (Int.cast : ℤ → ℂ)

/-- Check that `rows` has exact dimensions `n × n`. -/
def isSquareList (n : ℕ) (rows : List (List ℤ)) : Bool :=
  rows.length == n && rows.all (fun r => r.length == n)

/-- Check that `rows` is symmetric as an `n × n` matrix. -/
def isSymList (n : ℕ) (rows : List (List ℤ)) : Bool :=
  isSquareList n rows &&
    (List.range n).all fun i =>
      (List.range n).all fun j =>
        listMatGet rows i j == listMatGet rows j i

lemma matOfList_isSymm_of_isSymList {n : ℕ} {rows : List (List ℤ)}
    (h : isSymList n rows = true) : (matOfList n rows).IsSymm := by
  unfold isSymList at h
  rw [Bool.and_eq_true] at h
  have hsym := h.2
  rw [List.all_eq_true] at hsym
  ext i j
  simp only [transpose_apply, matOfList, of_apply]
  have hi := hsym j.val (List.mem_range.mpr j.isLt)
  rw [List.all_eq_true] at hi
  have hij := hi i.val (List.mem_range.mpr i.isLt)
  exact beq_iff_eq.mp hij

/-- Check that all entries of a list are zero. -/
def allZeroList (xs : List ℤ) : Bool :=
  xs.all (· == 0)

lemma getD_eq_zero_of_allZeroList {xs : List ℤ} (h : allZeroList xs = true) (j : ℕ) :
    xs.getD j 0 = 0 := by
  unfold allZeroList at h
  rw [List.all_eq_true] at h
  rw [List.getD_eq_getElem?_getD]
  cases hget : xs[j]? with
  | none => rfl
  | some v =>
      exact beq_iff_eq.mp (h v (List.mem_of_getElem? hget))

/-- Perform one Bareiss Schur-complement update on the trailing submatrix.
    Returns `some nextRows` iff every entry `p * a_{j,k} - t_j * t_k` is divisible by `prev`. -/
def bareissUpdateRows (p prev : ℤ) (tail0 : List ℤ) (rest : List (List ℤ)) :
    Option (List (List ℤ)) :=
  go tail0 rest
where
  goRow (p prev tj : ℤ) : List ℤ → List ℤ → Option (List ℤ)
  | [], [] => some []
  | tk :: tks, ajk :: ajks =>
      let num := p * ajk - tj * tk
      if num % prev == 0 then
        match goRow p prev tj tks ajks with
        | some rs => some ((num / prev) :: rs)
        | none => none
      else none
  | _, _ => none

  go : List ℤ → List (List ℤ) → Option (List (List ℤ))
  | [], [] => some []
  | tj :: tjs, row :: rows =>
      match row with
      | [] => none
      | _ :: rowTail =>
          match goRow p prev tj tail0 rowTail, go tjs rows with
          | some newRow, some newRows => some (newRow :: newRows)
          | _, _ => none
  | _, _ => none

/-- Exact Bareiss PSD checker returning `some rank` if certified PSD, else `none`. -/
def checkBareissAux : ℕ → ℤ → List (List ℤ) → Option ℕ
  | 0, _, [] => some 0
  | n + 1, prev, r0 :: rest =>
      match r0 with
      | [] => none
      | p :: tail0 =>
          if p == 0 then
            if allZeroList tail0 then
              checkBareissAux n prev (rest.map List.tail)
            else none
          else if 0 < p then
            match bareissUpdateRows p prev tail0 rest with
            | some nextRows =>
                match checkBareissAux n p nextRows with
                | some rank => some (rank + 1)
                | none => none
            | none => none
          else none
  | _, _, _ => none

/-- Top-level exact Bareiss PSD verifier: checks symmetry and runs Bareiss elimination. -/
def checkBareissPSD (n : ℕ) (rows : List (List ℤ)) : Option ℕ :=
  if isSymList n rows then
    checkBareissAux n 1 rows
  else none

/-! ### Correctness lemmas for `bareissUpdateRows` and `checkBareissAux` -/

lemma goRow_spec {p prev tj : ℤ} {tks ajks newRow : List ℤ}
    (h : bareissUpdateRows.goRow p prev tj tks ajks = some newRow) :
    newRow.length = tks.length ∧ ajks.length = tks.length ∧
    ∀ k < tks.length,
      prev * newRow.getD k 0 = p * ajks.getD k 0 - tj * tks.getD k 0 := by
  induction tks generalizing ajks newRow with
  | nil =>
      cases ajks with
      | nil =>
          simp only [bareissUpdateRows.goRow, Option.some.injEq] at h
          subst h
          exact ⟨rfl, rfl, fun k hk => (Nat.not_lt_zero k hk).elim⟩
      | cons _ _ =>
          simp [bareissUpdateRows.goRow] at h
  | cons tk tks ih =>
      cases ajks with
      | nil => simp [bareissUpdateRows.goRow] at h
      | cons ajk ajks =>
          simp only [bareissUpdateRows.goRow] at h
          split at h
          · rename_i hmod
            cases hrec : bareissUpdateRows.goRow p prev tj tks ajks with
            | none => simp [hrec] at h
            | some rs =>
                simp only [hrec, Option.some.injEq] at h
                subst h
                obtain ⟨hlen1, hlen2, hspec⟩ := ih hrec
                refine ⟨by simp [hlen1], by simp [hlen2], fun k hk => ?_⟩
                cases k with
                | zero =>
                    simp only [List.getD_cons_zero]
                    have hmod0 : (p * ajk - tj * tk) % prev = 0 := beq_iff_eq.mp hmod
                    have hdiv := Int.mul_ediv_add_emod (p * ajk - tj * tk) prev
                    omega
                | succ k' =>
                    simp only [List.getD_cons_succ]
                    exact hspec k' (Nat.lt_of_succ_lt_succ hk)
          · simp at h

lemma go_spec {p prev : ℤ} {tail0 tjs : List ℤ} {rest nextRows : List (List ℤ)}
    (h : bareissUpdateRows.go p prev tail0 tjs rest = some nextRows) :
    nextRows.length = tjs.length ∧ rest.length = tjs.length ∧
    (∀ r ∈ nextRows, r.length = tail0.length) ∧
    ∀ j < tjs.length, ∀ k < tail0.length,
      prev * listMatGet nextRows j k =
        p * ((rest.getD j []).tail).getD k 0 - tjs.getD j 0 * tail0.getD k 0 := by
  induction tjs generalizing rest nextRows with
  | nil =>
      cases rest with
      | nil =>
          simp only [bareissUpdateRows.go, Option.some.injEq] at h
          subst h
          exact ⟨rfl, rfl, fun _ hm => by simp at hm, fun j hj => (Nat.not_lt_zero j hj).elim⟩
      | cons _ _ => simp [bareissUpdateRows.go] at h
  | cons tj tjs ih =>
      cases rest with
      | nil => simp [bareissUpdateRows.go] at h
      | cons row rows =>
          cases row with
          | nil => simp [bareissUpdateRows.go] at h
          | cons _ rowTail =>
              simp only [bareissUpdateRows.go] at h
              cases hrow : bareissUpdateRows.goRow p prev tj tail0 rowTail with
              | none => simp [hrow] at h
              | some newRow =>
                  cases hrest : bareissUpdateRows.go p prev tail0 tjs rows with
                  | none => simp [hrow, hrest] at h
                  | some newRows =>
                      simp only [hrow, hrest, Option.some.injEq] at h
                      subst h
                      obtain ⟨hrlen, _, hrspec⟩ := goRow_spec hrow
                      obtain ⟨hnlen, hrstlen, hmem, hspec⟩ := ih hrest
                      refine ⟨by simp [hnlen], by simp [hrstlen], ?_, fun j hj k hk => ?_⟩
                      · intro r hr
                        rcases List.mem_cons.mp hr with rfl | hr'
                        · exact hrlen
                        · exact hmem r hr'
                      · cases j with
                        | zero =>
                            simp only [listMatGet, List.getD_cons_zero, List.tail_cons]
                            exact hrspec k hk
                        | succ j' =>
                            simp only [listMatGet, List.getD_cons_succ]
                            exact hspec j' (Nat.lt_of_succ_lt_succ hj) k hk

lemma listMatGet_cons_succ {r0 : List ℤ} {rest : List (List ℤ)} (j k : ℕ) :
    listMatGet (r0 :: rest) (j + 1) (k + 1) = ((rest.getD j []).tail).getD k 0 := by
  unfold listMatGet
  simp only [List.getD_cons_succ]
  cases rest.getD j [] with
  | nil => simp
  | cons _ _ => simp

lemma listMatGet_map_tail {rest : List (List ℤ)} {j k : ℕ} (hj : j < rest.length) :
    listMatGet (rest.map List.tail) j k = ((rest.getD j []).tail).getD k 0 := by
  unfold listMatGet
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]

/-- Core quadratic-form soundness of `checkBareissAux`:
    for any symmetric `n × n` list matrix `rows`, if `prev > 0` and `checkBareissAux n prev rows = some r`,
    then the complex quadratic form `star x ⬝ᵥ (cmatOfList n rows *ᵥ x)` is nonnegative for all `x`. -/
lemma checkBareissAux_sound :
    ∀ (n : ℕ) (prev : ℤ) (rows : List (List ℤ)) (rank : ℕ),
      0 < prev →
      isSquareList n rows = true →
      (matOfList n rows).IsSymm →
      checkBareissAux n prev rows = some rank →
      (cmatOfList n rows).PosSemidef
  | 0, prev, rows, rank, _, hsq, _, _ => by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
      · ext i; exact Fin.elim0 i
      · simp [dotProduct]
  | n + 1, prev, rows, rank, hprev, hsq, hsym, hchk => by
      have hsq' := hsq
      unfold isSquareList at hsq'
      rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsq'
      obtain ⟨hlen, hrowlens⟩ := hsq'
      cases rows with
      | nil => simp at hlen
      | cons r0 rest =>
          have hrest_len : rest.length = n := by simpa using hlen
          have hr0_len : r0.length = n + 1 :=
            beq_iff_eq.mp (hrowlens r0 (List.mem_cons_self ..))
          cases r0 with
          | nil => simp at hr0_len
          | cons p tail0 =>
              have htail0_len : tail0.length = n := by simpa using hr0_len
              simp only [checkBareissAux] at hchk
              have hA_herm : (cmatOfList (n + 1) ((p :: tail0) :: rest)).IsHermitian :=
                isHermitian_map_intCast hsym
              -- Extract the quadratic form inequality
              refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hA_herm, fun x => ?_⟩
              -- Split `x` into `x0 = x 0` and `y i = x i.succ`
              let y : Fin n → ℂ := fun i => x i.succ
              -- Symmetry facts for entry (j+1, 0) = entry (0, j+1)
              have hsym_col : ∀ j : Fin n,
                  listMatGet ((p :: tail0) :: rest) (j.val + 1) 0 = tail0.getD j.val 0 := by
                intro j
                have h := congr_fun (congr_fun hsym 0) j.succ
                simp only [transpose_apply, matOfList, of_apply, Fin.val_zero, Fin.val_succ] at h
                simpa [listMatGet] using h
              -- Expand quadratic form into (0,0), cross terms, and trailing block
              have hquad :
                  star x ⬝ᵥ (cmatOfList (n + 1) ((p :: tail0) :: rest) *ᵥ x) =
                    (p : ℂ) * (star (x 0) * x 0) +
                    star (x 0) * (∑ k : Fin n, (tail0.getD k.val 0 : ℂ) * y k) +
                    (∑ j : Fin n, star (y j) * (tail0.getD j.val 0 : ℂ)) * x 0 +
                    ∑ j : Fin n, ∑ k : Fin n,
                      star (y j) * (listMatGet ((p :: tail0) :: rest) (j.val + 1) (k.val + 1) : ℂ) * y k := by
                simp only [dotProduct, mulVec, Pi.star_apply, Fin.sum_univ_succ, cmatOfList, matOfList,
                  map_apply, of_apply, Fin.val_zero, Fin.val_succ, y]
                have h00 : listMatGet ((p :: tail0) :: rest) 0 0 = p := rfl
                have h0k : ∀ k : Fin n, listMatGet ((p :: tail0) :: rest) 0 (k.val + 1) = tail0.getD k.val 0 :=
                  fun _ => rfl
                simp only [h00, h0k, hsym_col, mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
                have h1 : star (x 0) * ((p : ℂ) * x 0) = (p : ℂ) * (star (x 0) * x 0) := by ring
                have h2 : (∑ i : Fin n, star (x i.succ) * ((tail0.getD i.val 0 : ℂ) * x 0)) =
                    (∑ j : Fin n, star (x j.succ) * (tail0.getD j.val 0 : ℂ) * x 0) :=
                  Finset.sum_congr rfl fun j _ => by ring
                have h3 : (∑ i : Fin n, ∑ j : Fin n,
                    star (x i.succ) * ((listMatGet ((p :: tail0) :: rest) (i.val + 1) (j.val + 1) : ℂ) * x j.succ)) =
                    ∑ j : Fin n, ∑ k : Fin n,
                      star (x j.succ) * (listMatGet ((p :: tail0) :: rest) (j.val + 1) (k.val + 1) : ℂ) * x k.succ :=
                  Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
                rw [h1, h2, h3]
                ring
              -- Case split on `p == 0` vs `0 < p`
              by_cases hp0 : (p == 0) = true
              · -- Case `p = 0`
                have hp_eq : p = 0 := beq_iff_eq.mp hp0
                simp only [hp0, ↓reduceIte] at hchk
                by_cases hall0 : allZeroList tail0 = true
                · simp only [hall0, ↓reduceIte] at hchk
                  have htail_zero : ∀ k : Fin n, tail0.getD k.val 0 = 0 :=
                    fun k => getD_eq_zero_of_allZeroList hall0 k.val
                  -- Trailing submatrix `rest.map List.tail` is square and symmetric
                  have hsub_sq : isSquareList n (rest.map List.tail) = true := by
                    unfold isSquareList
                    rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
                    refine ⟨by simp [hrest_len], fun r hr => ?_⟩
                    rcases List.mem_map.mp hr with ⟨orig, horig, rfl⟩
                    have horig_len : orig.length = n + 1 :=
                      beq_iff_eq.mp (hrowlens orig (List.mem_cons_of_mem _ horig))
                    cases orig with
                    | nil => simp at horig_len
                    | cons _ tl =>
                        simp only [List.length_cons, Nat.add_right_cancel_iff] at horig_len
                        simp [horig_len]
                  have hsub_sym : (matOfList n (rest.map List.tail)).IsSymm := by
                    ext i j
                    simp only [transpose_apply, matOfList, of_apply]
                    rw [listMatGet_map_tail (by omega), listMatGet_map_tail (by omega),
                        ← listMatGet_cons_succ (r0 := p :: tail0),
                        ← listMatGet_cons_succ (r0 := p :: tail0)]
                    have h := congr_fun (congr_fun hsym i.succ) j.succ
                    simpa [transpose_apply, matOfList, of_apply] using h
                  have hsub_psd := checkBareissAux_sound n prev (rest.map List.tail) rank
                    hprev hsub_sq hsub_sym hchk
                  have hy_nonneg := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hsub_psd).2 y
                  have heq :
                      (∑ j : Fin n, ∑ k : Fin n,
                        star (y j) * (listMatGet ((p :: tail0) :: rest) (j.val + 1) (k.val + 1) : ℂ) * y k) =
                      star y ⬝ᵥ (cmatOfList n (rest.map List.tail) *ᵥ y) := by
                    simp only [dotProduct, mulVec, Pi.star_apply, cmatOfList, matOfList, map_apply,
                      of_apply, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
                    rw [listMatGet_cons_succ, ← listMatGet_map_tail (by omega)]
                    ring
                  rw [hquad, heq]
                  simp only [hp_eq, Int.cast_zero, zero_mul, htail_zero, Finset.sum_const_zero,
                    mul_zero, add_zero, zero_add]
                  exact hy_nonneg
                · simp [hall0] at hchk
              · simp only [hp0, Bool.false_eq_true, ↓reduceIte] at hchk
                by_cases hp_pos : 0 < p
                · -- Case `0 < p`
                  simp only [hp_pos, ↓reduceIte] at hchk
                  cases hupd : bareissUpdateRows p prev tail0 rest with
                  | none => simp [hupd] at hchk
                  | some nextRows =>
                      simp only [hupd] at hchk
                      cases hrec : checkBareissAux n p nextRows with
                      | none => simp [hrec] at hchk
                      | some r' =>
                          obtain ⟨hnlen, _, hmem, hspec⟩ := go_spec hupd
                          have hsub_sq : isSquareList n nextRows = true := by
                            unfold isSquareList
                            rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
                            exact ⟨by omega, fun r hr => beq_iff_eq.mpr (by rw [hmem r hr, htail0_len])⟩
                          have hsub_sym : (matOfList n nextRows).IsSymm := by
                            ext i j
                            simp only [transpose_apply, matOfList, of_apply]
                            have hij := hspec j.val (by omega) i.val (by omega)
                            have hji := hspec i.val (by omega) j.val (by omega)
                            have horig := congr_fun (congr_fun hsym i.succ) j.succ
                            simp only [transpose_apply, matOfList, of_apply, Fin.val_succ,
                              listMatGet_cons_succ] at horig
                            have hmul : prev * listMatGet nextRows j.val i.val =
                                prev * listMatGet nextRows i.val j.val := by
                              rw [hij, hji, horig]; ring
                            exact Int.eq_of_mul_eq_mul_left hprev.ne' hmul
                          have hsub_psd := checkBareissAux_sound n p nextRows r'
                            hp_pos hsub_sq hsub_sym hrec
                          have hy_nonneg := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hsub_psd).2 y
                          -- Complete the square!
                          -- p * (xᴴ A x) = |p * x0 + ∑ t_k y_k|^2 + prev * (yᴴ B y)
                          let s : ℂ := ∑ k : Fin n, (tail0.getD k.val 0 : ℂ) * y k
                          let w : ℂ := (p : ℂ) * x 0 + s
                          have hs_star : star s = ∑ j : Fin n, star (y j) * (tail0.getD j.val 0 : ℂ) := by
                            simp only [s, star_sum, star_mul']
                            refine Finset.sum_congr rfl fun j _ => ?_
                            have : star (tail0.getD j.val 0 : ℂ) = (tail0.getD j.val 0 : ℂ) := by
                              rw [RCLike.star_def, map_intCast]
                            rw [this, mul_comm]
                          have hcomplete :
                              (p : ℂ) * (star x ⬝ᵥ (cmatOfList (n + 1) ((p :: tail0) :: rest) *ᵥ x)) =
                                star w * w + (prev : ℂ) * (star y ⬝ᵥ (cmatOfList n nextRows *ᵥ y)) := by
                            have hblock :
                                (p : ℂ) * (∑ j : Fin n, ∑ k : Fin n,
                                  star (y j) * (listMatGet ((p :: tail0) :: rest) (j.val + 1) (k.val + 1) : ℂ) * y k) =
                                star s * s + (prev : ℂ) * (star y ⬝ᵥ (cmatOfList n nextRows *ᵥ y)) := by
                              have hss : star s * s = ∑ j : Fin n, ∑ k : Fin n,
                                  (star (y j) * (tail0.getD j.val 0 : ℂ)) * ((tail0.getD k.val 0 : ℂ) * y k) := by
                                rw [hs_star]
                                simp only [s, Finset.sum_mul, Finset.mul_sum]
                                rw [Finset.sum_comm]
                              rw [hss]
                              simp only [dotProduct, mulVec, Pi.star_apply, cmatOfList, matOfList,
                                map_apply, of_apply, Finset.mul_sum]
                              rw [← Finset.sum_add_distrib]
                              refine Finset.sum_congr rfl fun j _ => ?_
                              rw [← Finset.sum_add_distrib]
                              refine Finset.sum_congr rfl fun k _ => ?_
                              have hjk := hspec j.val (by omega) k.val (by omega)
                              have hjkC : (prev : ℂ) * (listMatGet nextRows j.val k.val : ℂ) =
                                  (p : ℂ) * (listMatGet ((p :: tail0) :: rest) (j.val + 1) (k.val + 1) : ℂ) -
                                  (tail0.getD j.val 0 : ℂ) * (tail0.getD k.val 0 : ℂ) := by
                                rw [listMatGet_cons_succ]
                                exact_mod_cast hjk
                              linear_combination -star (y j) * y k * hjkC
                            rw [hquad]
                            have hstar_w : star w = (p : ℂ) * star (x 0) + star s := by
                              simp only [w, star_add, star_mul']
                              have hp_star : star (p : ℂ) = (p : ℂ) := by
                                rw [RCLike.star_def, map_intCast]
                              rw [hp_star]
                            have hcross1 :
                                (∑ k : Fin n, (tail0.getD k.val 0 : ℂ) * y k) = s := rfl
                            have hcross2 :
                                (∑ j : Fin n, star (y j) * (tail0.getD j.val 0 : ℂ)) = star s :=
                              hs_star.symm
                            rw [hcross1, hcross2, mul_add, mul_add, mul_add, hblock, hstar_w]
                            ring
                          have hrhs_nonneg :
                              (0 : ℂ) ≤ star w * w + (prev : ℂ) * (star y ⬝ᵥ (cmatOfList n nextRows *ᵥ y)) := by
                            apply add_nonneg (star_mul_self_nonneg_complex w)
                            have hprevC : (0 : ℂ) ≤ (prev : ℂ) := by exact_mod_cast hprev.le
                            exact mul_nonneg hprevC hy_nonneg
                          rw [← hcomplete] at hrhs_nonneg
                          have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
                          have hpinvC : (0 : ℂ) ≤ ((p : ℝ)⁻¹ : ℂ) := by
                            exact_mod_cast (inv_nonneg.mpr hpR.le)
                          have hmul := mul_nonneg hpinvC hrhs_nonneg
                          have hcancel : (((p : ℝ)⁻¹ : ℂ) * (p : ℂ)) = 1 := by
                            have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
                            simpa using inv_mul_cancel₀ hp_ne
                          rwa [← mul_assoc, hcancel, one_mul] at hmul
                · simp [hp_pos] at hchk

/-- Main soundness theorem for the exact Bareiss PSD checker. -/
theorem checkBareissPSD_sound {n : ℕ} {rows : List (List ℤ)} {rank : ℕ}
    (h : checkBareissPSD n rows = some rank) :
    (cmatOfList n rows).PosSemidef := by
  unfold checkBareissPSD at h
  split_ifs at h with hsym
  have hsq : isSquareList n rows = true := (Bool.and_eq_true _ _ |>.mp hsym).1
  exact checkBareissAux_sound n 1 rows rank (by omega) hsq
    (matOfList_isSymm_of_isSymList hsym) h

/-! ### Diagonally dominant and Perron (nonpositive off-diagonal) PSD certificates -/

/-- A real symmetric matrix `D` satisfying diagonal dominance
    `D i i ≥ ∑_{j ≠ i} |D i j|` is positive semidefinite over `ℂ`. -/
theorem posSemidef_of_diagDominant {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n ℝ} (hD : D.IsSymm)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |D i j| ≤ D i i) :
    (D.map (Complex.ofReal : ℝ → ℂ)).PosSemidef := by
  have hHerm : (D.map Complex.ofReal).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, map_apply, RCLike.star_def, Complex.conj_ofReal]
    have h := congr_fun (congr_fun hD i) j
    simpa [transpose_apply] using congrArg Complex.ofReal h
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x => ?_⟩
  let sgn : ℝ → ℝ := fun r => if 0 ≤ r then 1 else -1
  have hsgn_sq : ∀ r : ℝ, sgn r * sgn r = 1 := fun r => by
    unfold sgn; split_ifs <;> norm_num
  have hsgn_mul : ∀ r : ℝ, |r| * sgn r = r := fun r => by
    unfold sgn
    split_ifs with hr
    · rw [abs_of_nonneg hr, mul_one]
    · rw [abs_of_neg (lt_of_not_ge hr)]; ring
  have hD_sym : ∀ i j, D j i = D i j := fun i j => by
    have h := congr_fun (congr_fun hD i) j
    simpa [transpose_apply] using h
  -- Prove `2 * (star x ⬝ᵥ (D *ᵥ x))` equals a manifestly nonnegative sum of squares.
  have hid :
      (2 : ℂ) * (star x ⬝ᵥ (D.map Complex.ofReal *ᵥ x)) =
        ∑ i : n, ((2 * (D i i - ∑ j ∈ Finset.univ.erase i, |D i j|) : ℝ) : ℂ) * (star (x i) * x i) +
        ∑ i : n, ∑ j ∈ Finset.univ.erase i,
          ((|D i j| : ℝ) : ℂ) *
            (star (x i + ((sgn (D i j) : ℝ) : ℂ) * x j) * (x i + ((sgn (D i j) : ℝ) : ℂ) * x j)) := by
    have hexp : ∀ i j : n,
        ((|D i j| : ℝ) : ℂ) *
          (star (x i + ((sgn (D i j) : ℝ) : ℂ) * x j) * (x i + ((sgn (D i j) : ℝ) : ℂ) * x j)) =
        ((|D i j| : ℝ) : ℂ) * (star (x i) * x i) +
        ((|D i j| : ℝ) : ℂ) * (star (x j) * x j) +
        ((D i j : ℝ) : ℂ) * (star (x i) * x j) +
        ((D i j : ℝ) : ℂ) * (star (x j) * x i) := by
      intro i j
      have h1 : (((sgn (D i j) : ℝ) : ℂ) * ((sgn (D i j) : ℝ) : ℂ)) = 1 := by
        exact_mod_cast hsgn_sq (D i j)
      have h2 : (((|D i j| : ℝ) : ℂ) * ((sgn (D i j) : ℝ) : ℂ)) = ((D i j : ℝ) : ℂ) := by
        exact_mod_cast hsgn_mul (D i j)
      have hstar_sgn : star ((sgn (D i j) : ℝ) : ℂ) = ((sgn (D i j) : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.conj_ofReal]
      simp only [star_add, star_mul', hstar_sgn]
      have hterm : ((|D i j| : ℝ) : ℂ) * (((sgn (D i j) : ℝ) : ℂ) * ((sgn (D i j) : ℝ) : ℂ)) = ((|D i j| : ℝ) : ℂ) := by
        rw [h1, mul_one]
      linear_combination (star (x j) * x j) * hterm +
        (star (x i) * x j + star (x j) * x i) * h2
    -- Rewrite the double sum over `j ≠ i`
    have hsum_split :
        (∑ i : n, ∑ j ∈ Finset.univ.erase i,
          ((|D i j| : ℝ) : ℂ) *
            (star (x i + ((sgn (D i j) : ℝ) : ℂ) * x j) * (x i + ((sgn (D i j) : ℝ) : ℂ) * x j))) =
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, ((|D i j| : ℝ) : ℂ) * (star (x i) * x i)) +
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, ((|D i j| : ℝ) : ℂ) * (star (x j) * x j)) +
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, ((D i j : ℝ) : ℂ) * (star (x i) * x j)) +
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, ((D i j : ℝ) : ℂ) * (star (x j) * x i)) := by
      simp_rw [hexp, Finset.sum_add_distrib]
    -- Swap indices in the 2nd and 4th sums using symmetry of `D`
    have hswap1 :
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, ((|D i j| : ℝ) : ℂ) * (star (x j) * x j)) =
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, ((|D i j| : ℝ) : ℂ) * (star (x i) * x i)) := by
      have hrewrite : ∀ f : n → n → ℂ,
          (∑ i : n, ∑ j ∈ Finset.univ.erase i, f i j) =
          ∑ i : n, ∑ j : n, if j = i then 0 else f i j := by
        intro f
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Finset.sum_ite, Finset.filter_ne']
      rw [hrewrite, hrewrite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, hij, hD_sym]
    have hswap2 :
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, ((D i j : ℝ) : ℂ) * (star (x j) * x i)) =
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, ((D i j : ℝ) : ℂ) * (star (x i) * x j)) := by
      have hrewrite : ∀ f : n → n → ℂ,
          (∑ i : n, ∑ j ∈ Finset.univ.erase i, f i j) =
          ∑ i : n, ∑ j : n, if j = i then 0 else f i j := by
        intro f
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Finset.sum_ite, Finset.filter_ne']
      rw [hrewrite, hrewrite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, hij, hD_sym]
    rw [hsum_split, hswap1, hswap2]
    -- Expand LHS `2 * (star x ⬝ᵥ (D *ᵥ x))` into diagonal + off-diagonal
    have hlhs :
        star x ⬝ᵥ (D.map Complex.ofReal *ᵥ x) =
          (∑ i : n, ((D i i : ℝ) : ℂ) * (star (x i) * x i)) +
          (∑ i : n, ∑ j ∈ Finset.univ.erase i, ((D i j : ℝ) : ℂ) * (star (x i) * x j)) := by
      simp only [dotProduct, mulVec, Pi.star_apply, map_apply, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    rw [hlhs]
    -- Simplify the first term on the RHS
    have hfirst :
        (∑ i : n, ((2 * (D i i - ∑ j ∈ Finset.univ.erase i, |D i j|) : ℝ) : ℂ) * (star (x i) * x i)) =
        (2 : ℂ) * (∑ i : n, ((D i i : ℝ) : ℂ) * (star (x i) * x i)) -
        (2 : ℂ) * (∑ i : n, ∑ j ∈ Finset.univ.erase i, ((|D i j| : ℝ) : ℂ) * (star (x i) * x i)) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_sum,
        mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hfirst]
    ring
  have hrhs_nonneg : (0 : ℂ) ≤ (2 : ℂ) * (star x ⬝ᵥ (D.map Complex.ofReal *ᵥ x)) := by
    rw [hid]
    apply add_nonneg
    · refine Finset.sum_nonneg fun i _ => ?_
      have hcoef : (0 : ℂ) ≤ ((2 * (D i i - ∑ j ∈ Finset.univ.erase i, |D i j|) : ℝ) : ℂ) := by
        exact_mod_cast (by linarith [hdom i] : 0 ≤ 2 * (D i i - ∑ j ∈ Finset.univ.erase i, |D i j|))
      exact mul_nonneg hcoef (star_mul_self_nonneg_complex _)
    · refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      have hcoef : (0 : ℂ) ≤ ((|D i j| : ℝ) : ℂ) := by exact_mod_cast abs_nonneg (D i j)
      exact mul_nonneg hcoef (star_mul_self_nonneg_complex _)
  have hhalf : (0 : ℂ) ≤ ((2⁻¹ : ℝ) : ℂ) := by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  have hmul := mul_nonneg hhalf hrhs_nonneg
  have hcancel : (((2⁻¹ : ℝ) : ℂ) * (2 : ℂ)) = 1 := by norm_num
  rwa [← mul_assoc, hcancel, one_mul] at hmul

/-- Positive-vector Perron certificate: if `M` is real symmetric with nonpositive off-diagonal
    entries (`M i j ≤ 0` for `i ≠ j`) and `v > 0` satisfies `(M *ᵥ v) i ≥ b * v i`,
    then `M - b • I` is positive semidefinite over `ℂ`. -/
theorem posSemidef_of_posVec_nonposOffDiag {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsSymm)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    {v : n → ℝ} (hv : ∀ i, 0 < v i)
    {b : ℝ} (hbound : ∀ i, b * v i ≤ (M *ᵥ v) i) :
    ((M - b • (1 : Matrix n n ℝ)).map (Complex.ofReal : ℝ → ℂ)).PosSemidef := by
  have hHerm : ((M - b • (1 : Matrix n n ℝ)).map Complex.ofReal).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, map_apply, RCLike.star_def, Complex.conj_ofReal]
    have h := congr_fun (congr_fun hM i) j
    simp only [transpose_apply] at h
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji, h]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x => ?_⟩
  have hM_sym : ∀ i j, M j i = M i j := fun i j => by
    have h := congr_fun (congr_fun hM i) j
    simpa [transpose_apply] using h
  -- Identity: 2 * xᴴ (M - bI) x = 2 ∑_i ((Mv)_i - b v_i)/v_i |x_i|^2
  --             + ∑_{i ≠ j} (-M_{ij}) v_i v_j |x_i/v_i - x_j/v_j|^2
  have hid :
      (2 : ℂ) * (star x ⬝ᵥ ((M - b • 1).map Complex.ofReal *ᵥ x)) =
        ∑ i : n, ((2 * ((M *ᵥ v) i - b * v i) / v i : ℝ) : ℂ) * (star (x i) * x i) +
        ∑ i : n, ∑ j ∈ Finset.univ.erase i,
          ((-M i j * v i * v j : ℝ) : ℂ) *
            (star (x i / (v i : ℂ) - x j / (v j : ℂ)) * (x i / (v i : ℂ) - x j / (v j : ℂ))) := by
    have hvC : ∀ i : n, (v i : ℂ) ≠ 0 := fun i => by exact_mod_cast (hv i).ne'
    have hexp : ∀ i j : n,
        ((-M i j * v i * v j : ℝ) : ℂ) *
          (star (x i / (v i : ℂ) - x j / (v j : ℂ)) * (x i / (v i : ℂ) - x j / (v j : ℂ))) =
        ((-M i j * v j / v i : ℝ) : ℂ) * (star (x i) * x i) +
        ((-M i j * v i / v j : ℝ) : ℂ) * (star (x j) * x j) +
        ((M i j : ℝ) : ℂ) * (star (x i) * x j) +
        ((M i j : ℝ) : ℂ) * (star (x j) * x i) := by
      intro i j
      simp only [star_sub, star_div₀, RCLike.star_def, Complex.conj_ofReal,
        Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div]
      field_simp [hvC i, hvC j]
      ring
    have hsum_split :
        (∑ i : n, ∑ j ∈ Finset.univ.erase i,
          ((-M i j * v i * v j : ℝ) : ℂ) *
            (star (x i / (v i : ℂ) - x j / (v j : ℂ)) * (x i / (v i : ℂ) - x j / (v j : ℂ)))) =
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, ((-M i j * v j / v i : ℝ) : ℂ) * (star (x i) * x i)) +
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, ((-M i j * v i / v j : ℝ) : ℂ) * (star (x j) * x j)) +
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, ((M i j : ℝ) : ℂ) * (star (x i) * x j)) +
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, ((M i j : ℝ) : ℂ) * (star (x j) * x i)) := by
      simp_rw [hexp, Finset.sum_add_distrib]
    have hrewrite : ∀ f : n → n → ℂ,
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, f i j) =
        ∑ i : n, ∑ j : n, if j = i then 0 else f i j := by
      intro f
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Finset.sum_ite, Finset.filter_ne']
    have hswap1 :
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, ((-M i j * v i / v j : ℝ) : ℂ) * (star (x j) * x j)) =
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, ((-M i j * v j / v i : ℝ) : ℂ) * (star (x i) * x i)) := by
      rw [hrewrite, hrewrite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, hij, hM_sym]
    have hswap2 :
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, ((M i j : ℝ) : ℂ) * (star (x j) * x i)) =
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, ((M i j : ℝ) : ℂ) * (star (x i) * x j)) := by
      rw [hrewrite, hrewrite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, hij, hM_sym]
    rw [hsum_split, hswap1, hswap2]
    have hfirst :
        (∑ i : n, ((2 * ((M *ᵥ v) i - b * v i) / v i : ℝ) : ℂ) * (star (x i) * x i)) =
        (2 : ℂ) * (∑ i : n, (((M i i - b : ℝ) : ℂ)) * (star (x i) * x i)) -
        (2 : ℂ) * (∑ i : n, ∑ j ∈ Finset.univ.erase i,
          ((-M i j * v j / v i : ℝ) : ℂ) * (star (x i) * x i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hMv : (M *ᵥ v) i = M i i * v i + ∑ j ∈ Finset.univ.erase i, M i j * v j := by
        simp only [mulVec, dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      rw [hMv]
      have hcoef :
          ((2 * (M i i * v i + (∑ j ∈ Finset.univ.erase i, M i j * v j) - b * v i) / v i : ℝ) : ℂ) =
          (2 : ℂ) * ((M i i - b : ℝ) : ℂ) -
            (2 : ℂ) * ∑ j ∈ Finset.univ.erase i, ((-M i j * v j / v i : ℝ) : ℂ) := by
        have hvi : (v i : ℂ) ≠ 0 := hvC i
        simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_neg]
        rw [← Finset.sum_div]
        field_simp [hvi]
        simp only [Finset.sum_neg_distrib]
        ring
      rw [hcoef, sub_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    have hlhs :
        star x ⬝ᵥ ((M - b • 1).map Complex.ofReal *ᵥ x) =
          (∑ i : n, (((M i i - b : ℝ) : ℂ)) * (star (x i) * x i)) +
          (∑ i : n, ∑ j ∈ Finset.univ.erase i, ((M i j : ℝ) : ℂ) * (star (x i) * x j)) := by
      simp only [dotProduct, mulVec, Pi.star_apply, map_apply, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · have hdiag : (M - b • (1 : Matrix n n ℝ)) i i = M i i - b := by
          simp [Matrix.sub_apply, Matrix.smul_apply]
        rw [hdiag, Complex.ofReal_sub]
        ring
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        have hoff_ij : (M - b • (1 : Matrix n n ℝ)) i j = M i j := by
          simp [Matrix.sub_apply, Matrix.smul_apply, hij]
        rw [hoff_ij]
        ring
    rw [hfirst, hlhs]
    ring
  have hrhs_nonneg : (0 : ℂ) ≤ (2 : ℂ) * (star x ⬝ᵥ ((M - b • 1).map Complex.ofReal *ᵥ x)) := by
    rw [hid]
    apply add_nonneg
    · refine Finset.sum_nonneg fun i _ => ?_
      have hcoef : (0 : ℂ) ≤ ((2 * ((M *ᵥ v) i - b * v i) / v i : ℝ) : ℂ) := by
        exact_mod_cast div_nonneg (by linarith [hbound i]) (hv i).le
      exact mul_nonneg hcoef (star_mul_self_nonneg_complex _)
    · refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hcoef : (0 : ℂ) ≤ ((-M i j * v i * v j : ℝ) : ℂ) := by
        have h1 : 0 ≤ -M i j := neg_nonneg.mpr (hoff i j hij)
        exact_mod_cast mul_nonneg (mul_nonneg h1 (hv i).le) (hv j).le
      exact mul_nonneg hcoef (star_mul_self_nonneg_complex _)
  have hhalf : (0 : ℂ) ≤ ((2⁻¹ : ℝ) : ℂ) := by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  have hmul := mul_nonneg hhalf hrhs_nonneg
  have hcancel : (((2⁻¹ : ℝ) : ℂ) * (2 : ℂ)) = 1 := by norm_num
  rwa [← mul_assoc, hcancel, one_mul] at hmul

end QMC.LinearAlgebra
