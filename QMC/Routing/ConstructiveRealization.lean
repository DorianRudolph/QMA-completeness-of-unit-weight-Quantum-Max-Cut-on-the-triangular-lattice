import Mathlib.Tactic
import QMC.Routing.InducedLattice

/-!
# Computable Translation of Lattice Points into the Nonnegative Quadrant (`ConstructiveRealization.lean`)
-/

namespace QMC.Routing

/-! ### 2. Computable Translation into the Nonnegative Quadrant `ℕ × ℕ` -/

/-- Minimum `x`-coordinate over a list of points (clamped at `≤ 0`). -/
def minX (pts : List Point) : ℤ := pts.foldl (fun acc p => min acc p.1) 0

/-- Minimum `y`-coordinate over a list of points (clamped at `≤ 0`). -/
def minY (pts : List Point) : ℤ := pts.foldl (fun acc p => min acc p.2) 0

private lemma foldl_min_le_init {α : Type*} (f : α → ℤ) (l : List α) (a : ℤ) :
    l.foldl (fun acc x => min acc (f x)) a ≤ a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons hd tl ih => exact le_trans (ih (min a (f hd))) (min_le_left _ _)

private lemma foldl_min_le_mem {α : Type*} (f : α → ℤ) (l : List α) (a : ℤ) {x : α} (hx : x ∈ l) :
    l.foldl (fun acc y => min acc (f y)) a ≤ f x := by
  induction l generalizing a with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_trans (foldl_min_le_init f tl _) (min_le_right _ _)
    · exact ih (min a (f hd)) htl

lemma minX_le {pts : List Point} {p : Point} (hp : p ∈ pts) : minX pts ≤ p.1 :=
  foldl_min_le_mem Prod.fst pts 0 hp

lemma minY_le {pts : List Point} {p : Point} (hp : p ∈ pts) : minY pts ≤ p.2 :=
  foldl_min_le_mem Prod.snd pts 0 hp

/-- Computably translate a list of `Point`s into the nonnegative quadrant `ℕ × ℕ`. -/
def shiftPointsToNat (pts : List Point) : List (ℕ × ℕ) :=
  let ox := minX pts
  let oy := minY pts
  pts.map fun p => ((p.1 - ox).toNat, (p.2 - oy).toNat)

lemma shiftPointsToNat_length (pts : List Point) : (shiftPointsToNat pts).length = pts.length := by
  simp [shiftPointsToNat]

lemma shiftPointsToNat_toPoints (pts : List Point) :
    (shiftPointsToNat pts).map (fun p => ((p.1 : ℤ), (p.2 : ℤ))) =
      pts.map (fun p => (p.1 - minX pts, p.2 - minY pts)) := by
  simp only [shiftPointsToNat, List.map_map]
  refine List.map_congr_left fun p hp => ?_
  dsimp only [Function.comp_apply]
  have hx : 0 ≤ p.1 - minX pts := sub_nonneg.mpr (minX_le hp)
  have hy : 0 ≤ p.2 - minY pts := sub_nonneg.mpr (minY_le hp)
  exact Prod.ext (Int.toNat_of_nonneg hx) (Int.toNat_of_nonneg hy)

lemma triAdj_translate (ox oy : ℤ) (u v : Point) :
    triAdj (u.1 - ox, u.2 - oy) (v.1 - ox, v.2 - oy) ↔ triAdj u v := by
  unfold triAdj ptSub
  have h : (v.1 - ox - (u.1 - ox), v.2 - oy - (u.2 - oy)) = (v.1 - u.1, v.2 - u.2) := by
    apply Prod.ext <;> ring
  rw [h]

end QMC.Routing
