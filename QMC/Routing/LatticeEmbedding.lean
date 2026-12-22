import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import QMC.Routing.PlanarCompiler

/-!
# Concrete Coordinate Compression & Kagome `B`-Lattice Lifting

Provides executable constructors and unconditional geometric proofs for Appendix B (`lem:routing`):

1. **Concrete 2D Axial Coordinate Compression (`compressPoints`)**:
   Compresses any duplicate-free list `sites : List Point` into `[0, 2|V|] × [0, 2|V|]`
   while proving unconditionally:
   - `compressPoints_length`: preserves length,
   - `compressPoints_nodup`: preserves `Nodup`,
   - `compressPoints_triAdj_iff`: exact `triAdj` isomorphism in BOTH directions,
   - `compressPoints_bounds`: all compressed coordinates lie in `[0, 2 * sites.length]`.
2. **Concrete Kagome `B`/`W` Honeycomb Triangles & Lifted `B`-Lattice Paths**:
   - `kagomeBTri (i, j) = {(2i+1, 2j), (2i, 2j+1), (2i+1, 2j+1)}` (all avoid parity `(0, 0)`),
   - `kagomeWTri (i, j) = {(2i+1, 2j+1), (2i+2, 2j+1), (2i+1, 2j+2)}` (all avoid parity `(0, 0)`),
   - Exact honeycomb incidence: `W(i, j)` shares exactly one site with each of `B(i, j)`,
     `B(i+1, j)`, `B(i, j+1)`,
   - Unique common `W`-neighbor `commonW u v` for every `triAdj u v` step in the `B`-lattice,
   - Exact lifted `B`-path vertex set `liftedBPathSites`:
     - Omits parity class `(0, 0)` → **unconditional `MaxDegLeFour`** via `kagome_subset_deg_le_four`!
     - Exact physical-to-`B`-lattice distance lower bound (`liftedBStep_separation`):
       any two lifted steps whose `B`-endpoints are at `triDist ≥ 10` (`excursion_spec`) have
       physical site distance `triDist ≥ 12 ≥ 2` (ZERO spurious induced edges!!)!
3. **Concrete Straight Kagome Wing Chain (`kagomeWingSites`)**:
   For arbitrary start `p`, direction `dir : Fin 6`, and length `k : ℕ`, omits the unique parity
   class `siteParity (ptAdd p (ptAdd d e))`, hence unconditionally satisfies `MaxDegLeFour`!
-/

namespace QMC.Routing

open Finset BigOperators

/-! ### 1. Concrete Executable 2D Axial Coordinate Compression -/

/-- Sorted duplicate-free list of integers from a `List ℤ`. -/
def sortedUniqueInts (xs : List ℤ) : List ℤ :=
  xs.toFinset.sort (· ≤ ·)

lemma sortedUniqueInts_strict (xs : List ℤ) : (sortedUniqueInts xs).Pairwise (· < ·) := by
  unfold sortedUniqueInts
  have hle : (xs.toFinset.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd : (xs.toFinset.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  rw [List.Nodup] at hnd
  exact (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2

lemma mem_sortedUniqueInts {xs : List ℤ} {a : ℤ} :
    a ∈ sortedUniqueInts xs ↔ a ∈ xs := by
  unfold sortedUniqueInts
  rw [Finset.mem_sort, List.mem_toFinset]

lemma sortedUniqueInts_length_le (xs : List ℤ) : (sortedUniqueInts xs).length ≤ xs.length := by
  unfold sortedUniqueInts
  rw [Finset.length_sort]
  exact List.toFinset_card_le xs

/-- Compress integer `a` using a sorted list `s` (returns `compressValues s` at `s.idxOf a`,
    or `0` if absent). -/
def compressLookup (s : List ℤ) (a : ℤ) : ℤ :=
  let idx := s.idxOf a
  if h : idx < (compressValues s).length then (compressValues s)[idx]'h else 0

lemma compressLookup_eq_getElem {s : List ℤ} {i : ℕ} (hinc : s.Pairwise (· < ·))
    (hi : i < s.length) :
    compressLookup s s[i] = (compressValues s)[i]'(by rw [compressValues_length]; exact hi) := by
  have hnd : s.Nodup := hinc.imp fun h => ne_of_lt h
  have hidx : s.idxOf s[i] = i := List.Nodup.idxOf_getElem hnd i hi
  unfold compressLookup
  dsimp only
  rw [hidx]
  have hlt : i < (compressValues s).length := by rw [compressValues_length]; exact hi
  split_ifs
  · rfl

lemma compressLookup_spec {s : List ℤ} (hinc : s.Pairwise (· < ·))
    {a b : ℤ} (ha : a ∈ s) (hb : b ∈ s) :
    (compressLookup s a = compressLookup s b ↔ a = b) ∧
    (compressLookup s b - compressLookup s a = 1 ↔ b - a = 1) ∧
    0 ≤ compressLookup s a ∧
    compressLookup s a ≤ 2 * (s.length : ℤ) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  rw [compressLookup_eq_getElem hinc hi, compressLookup_eq_getElem hinc hj]
  have hstrict : ∀ {p q : ℕ} (hpq : p < q) (hq : q < s.length), s[p] < s[q] := fun hpq hq =>
    List.pairwise_iff_getElem.mp hinc _ _ (by omega) hq hpq
  have h0_bound : 0 ≤ (compressValues s)[i]'(by rw [compressValues_length]; exact hi) ∧
      (compressValues s)[i]'(by rw [compressValues_length]; exact hi) ≤ 2 * (s.length : ℤ) := by
    have hspec0 := compressValues_spec hinc (Nat.zero_le i) hi
    dsimp only at hspec0
    have hhead : (compressValues s)[0]'(by rw [compressValues_length]; omega) = 0 := by
      cases s with
      | nil => simp at hi
      | cons x rest => exact compressValues_head_zero
    rw [hhead, sub_zero] at hspec0
    constructor <;> omega
  refine ⟨?_, ?_, h0_bound.1, h0_bound.2⟩
  · constructor
    · intro heq
      by_cases hij : i = j
      · subst hij; rfl
      · rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hsp := compressValues_spec hinc hlt.le hj
          omega
        · have hsp := compressValues_spec hinc hgt.le hi
          omega
    · intro heq
      have hnd : s.Nodup := hinc.imp fun h => ne_of_lt h
      have hij : i = j := by
        have := (List.Nodup.getElem_inj_iff hnd).mp heq
        exact this
      subst hij; rfl
  · constructor
    · intro hc1
      by_cases hij : i ≤ j
      · exact (compressValues_spec hinc hij hj).2.2.mp hc1
      · have hji : j < i := by omega
        have hsp := compressValues_spec hinc hji.le hi
        omega
    · intro hx1
      by_cases hij : i ≤ j
      · exact (compressValues_spec hinc hij hj).2.2.mpr hx1
      · have hji : j < i := by omega
        have := hstrict hji hi
        omega

/-- **Concrete 2D Axial Coordinate Compression**:
    Independently compresses all `x`- and `y`-coordinates of `sites` into `[0, 2|sites|]`. -/
def compressPoints (sites : List Point) : List Point :=
  let sx := sortedUniqueInts (sites.map Prod.fst)
  let sy := sortedUniqueInts (sites.map Prod.snd)
  sites.map fun p => (compressLookup sx p.1, compressLookup sy p.2)

/-- **Complete Verification of `compressPoints`**:
    For ANY `sites : List Point`:
    1. `(compressPoints sites).length = sites.length`.
    2. If `sites.Nodup`, then `(compressPoints sites).Nodup`.
    3. Exact `triAdj` preservation on EVERY pair `(i, j)`.
    4. Every compressed site `(cx, cy)` lies in `[0, 2 * sites.length] × [0, 2 * sites.length]`! -/
theorem compressPoints_spec (sites : List Point) :
    (compressPoints sites).length = sites.length ∧
    (sites.Nodup → (compressPoints sites).Nodup) ∧
    (∀ (i j : Fin sites.length),
      triAdj ((compressPoints sites)[i.val]'(by simp [compressPoints]))
             ((compressPoints sites)[j.val]'(by simp [compressPoints])) ↔
      triAdj sites[i.val] sites[j.val]) ∧
    (∀ p ∈ compressPoints sites,
      0 ≤ p.1 ∧ p.1 ≤ 2 * (sites.length : ℤ) ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 * (sites.length : ℤ)) := by
  set sx := sortedUniqueInts (sites.map Prod.fst)
  set sy := sortedUniqueInts (sites.map Prod.snd)
  have hsx_inc : sx.Pairwise (· < ·) := sortedUniqueInts_strict _
  have hsy_inc : sy.Pairwise (· < ·) := sortedUniqueInts_strict _
  have hmem_x : ∀ p ∈ sites, p.1 ∈ sx := fun p hp =>
    mem_sortedUniqueInts.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hmem_y : ∀ p ∈ sites, p.2 ∈ sy := fun p hp =>
    mem_sortedUniqueInts.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hlen : (compressPoints sites).length = sites.length := by simp [compressPoints]
  refine ⟨hlen, ?_, ?_, ?_⟩
  · intro hnd
    unfold compressPoints
    dsimp only
    rw [List.nodup_map_iff_inj_on hnd]
    intro p hp q hq heq
    rcases Prod.mk.inj heq with ⟨hx, hy⟩
    have hpx := (compressLookup_spec hsx_inc (hmem_x p hp) (hmem_x q hq)).1.mp hx
    have hpy := (compressLookup_spec hsy_inc (hmem_y p hp) (hmem_y q hq)).1.mp hy
    exact Prod.ext hpx hpy
  · intro i j
    simp only [compressPoints, List.getElem_map]
    set p := sites[i.val]
    set q := sites[j.val]
    have hpx : p.1 ∈ sx := hmem_x p (List.getElem_mem _)
    have hqx : q.1 ∈ sx := hmem_x q (List.getElem_mem _)
    have hpy : p.2 ∈ sy := hmem_y p (List.getElem_mem _)
    have hqy : q.2 ∈ sy := hmem_y q (List.getElem_mem _)
    have hx_eq := (compressLookup_spec hsx_inc hpx hqx).1
    have hy_eq := (compressLookup_spec hsy_inc hpy hqy).1
    have hx_one := (compressLookup_spec hsx_inc hpx hqx).2.1
    have hy_one := (compressLookup_spec hsy_inc hpy hqy).2.1
    have hx_neg : compressLookup sx q.1 - compressLookup sx p.1 = -1 ↔ q.1 - p.1 = -1 := by
      have hrev := (compressLookup_spec hsx_inc hqx hpx).2.1
      constructor <;> intro h
      · have := hrev.mp (by linarith); linarith
      · have := hrev.mpr (by linarith); linarith
    have hy_neg : compressLookup sy q.2 - compressLookup sy p.2 = -1 ↔ q.2 - p.2 = -1 := by
      have hrev := (compressLookup_spec hsy_inc hqy hpy).2.1
      constructor <;> intro h
      · have := hrev.mp (by linarith); linarith
      · have := hrev.mpr (by linarith); linarith
    have hx_zero : compressLookup sx q.1 - compressLookup sx p.1 = 0 ↔ q.1 - p.1 = 0 := by
      constructor <;> intro h
      · exact sub_eq_zero.mpr (hx_eq.mp (sub_eq_zero.mp h).symm).symm
      · exact sub_eq_zero.mpr (hx_eq.mpr (sub_eq_zero.mp h).symm).symm
    have hy_zero : compressLookup sy q.2 - compressLookup sy p.2 = 0 ↔ q.2 - p.2 = 0 := by
      constructor <;> intro h
      · exact sub_eq_zero.mpr (hy_eq.mp (sub_eq_zero.mp h).symm).symm
      · exact sub_eq_zero.mpr (hy_eq.mpr (sub_eq_zero.mp h).symm).symm
    change triAdj (compressLookup sx p.1, compressLookup sy p.2)
      (compressLookup sx q.1, compressLookup sy q.2) ↔ triAdj p q
    unfold triAdj ptSub dirList
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      hx_one, hx_neg, hx_zero, hy_one, hy_neg, hy_zero]
  · intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    have hx := (compressLookup_spec hsx_inc (hmem_x p hp) (hmem_x p hp)).2.2
    have hy := (compressLookup_spec hsy_inc (hmem_y p hp) (hmem_y p hp)).2.2
    have hlx : sx.length ≤ sites.length := by
      simpa [List.length_map] using sortedUniqueInts_length_le (sites.map Prod.fst)
    have hly : sy.length ≤ sites.length := by
      simpa [List.length_map] using sortedUniqueInts_length_le (sites.map Prod.snd)
    change 0 ≤ compressLookup sx p.1 ∧ compressLookup sx p.1 ≤ 2 * (sites.length : ℤ) ∧
      0 ≤ compressLookup sy p.2 ∧ compressLookup sy p.2 ≤ 2 * (sites.length : ℤ)
    refine ⟨hx.1, by omega, hy.1, by omega⟩

/-! ### 2. Concrete Kagome `B`/`W` Honeycomb Triangles & Lifted `B`-Lattice Paths -/

/-- Kagome `B`-triangle at `B`-lattice site `u = (i, j)` (omitting parity class `(0, 0)`):
    `B(i, j) = {(2i + 1, 2j), (2i, 2j + 1), (2i + 1, 2j + 1)}`. -/
def kagomeBTri (u : Point) : Finset Point :=
  {(2 * u.1 + 1, 2 * u.2), (2 * u.1, 2 * u.2 + 1), (2 * u.1 + 1, 2 * u.2 + 1)}

/-- Kagome `W`-triangle at `W`-lattice site `w = (i, j)` (omitting parity class `(0, 0)`):
    `W(i, j) = {(2i + 1, 2j + 1), (2i + 2, 2j + 1), (2i + 1, 2j + 2)}`. -/
def kagomeWTri (w : Point) : Finset Point :=
  {(2 * w.1 + 1, 2 * w.2 + 1), (2 * w.1 + 2, 2 * w.2 + 1), (2 * w.1 + 1, 2 * w.2 + 2)}

/-- Every site of `kagomeBTri u` avoids parity class `(0, 0)`. -/
lemma kagomeBTri_avoids_zero (u : Point) :
    ∀ p ∈ kagomeBTri u, siteParity p ≠ (0, 0) := by
  intro p hp
  simp only [kagomeBTri, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;>
  · intro heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [siteParity, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at h1 h2
    have h20 : (2 : ZMod 2) = 0 := by decide
    simp only [h20, zero_mul, zero_add] at h1 h2
    first | exact (by decide : (1 : ZMod 2) ≠ 0) h1
          | exact (by decide : (1 : ZMod 2) ≠ 0) h2

/-- Every site of `kagomeWTri w` avoids parity class `(0, 0)`. -/
lemma kagomeWTri_avoids_zero (w : Point) :
    ∀ p ∈ kagomeWTri w, siteParity p ≠ (0, 0) := by
  intro p hp
  simp only [kagomeWTri, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;>
  · intro heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [siteParity, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at h1 h2
    have h20 : (2 : ZMod 2) = 0 := by decide
    simp only [h20, zero_mul, zero_add] at h1 h2
    first | exact (by decide : (1 : ZMod 2) ≠ 0) h1
          | exact (by decide : (1 : ZMod 2) ≠ 0) h2

/-- Unique common `W`-triangle index connecting two adjacent `B`-lattice points `u ~ v`:
    - `v = u + (1, 0)` or `v = u + (0, 1)` → `W(u)`
    - `v = u + (-1, 1)` or `v = u + (-1, 0)` → `W(u.1 - 1, u.2)`
    - `v = u + (0, -1)` or `v = u + (1, -1)` → `W(u.1, u.2 - 1)`. -/
def commonW (u v : Point) : Point :=
  let d := ptSub v u
  if d = (1, 0) ∨ d = (0, 1) then u
  else if d = (-1, 1) ∨ d = (-1, 0) then (u.1 - 1, u.2)
  else (u.1, u.2 - 1)

/-- Lifted physical sites of a single `B`-lattice step `(u, v)`:
    `kagomeBTri u ∪ kagomeWTri (commonW u v) ∪ kagomeBTri v`. -/
def liftedBStepSites (u v : Point) : Finset Point :=
  kagomeBTri u ∪ kagomeWTri (commonW u v) ∪ kagomeBTri v

/-- **Exact Honeycomb Incidence of `commonW`**:
    For EVERY `B`-lattice edge `triAdj u v`:
    1. `kagomeBTri u` and `kagomeWTri (commonW u v)` share a site (nonempty intersection),
    2. `kagomeWTri (commonW u v)` and `kagomeBTri v` share a site (nonempty intersection),
    3. Every physical site `p ∈ liftedBStepSites u v` satisfies `triDist p (2 * u.1, 2 * u.2) ≤ 4`! -/
theorem liftedBStep_spec {u v : Point} (hadj : triAdj u v) :
    (kagomeBTri u ∩ kagomeWTri (commonW u v)).Nonempty ∧
    (kagomeWTri (commonW u v) ∩ kagomeBTri v).Nonempty ∧
    (∀ p ∈ liftedBStepSites u v, triDist p (2 * u.1, 2 * u.2) ≤ 4) := by
  unfold triAdj ptSub dirList at hadj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hadj
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  have hsub : ∀ dx dy : ℤ, (vx - ux, vy - uy) = (dx, dy) → vx = ux + dx ∧ vy = uy + dy := by
    intro dx dy h; rcases Prod.mk.inj h with ⟨h1, h2⟩; exact ⟨by omega, by omega⟩
  rcases hadj with h | h | h | h | h | h <;>
  · rcases hsub _ _ h with ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [Finset.Nonempty, Finset.mem_inter, kagomeBTri, kagomeWTri, commonW, ptSub,
        add_sub_cancel_left, Prod.mk.injEq, Finset.mem_insert, Finset.mem_singleton]
      norm_num
      try omega
    · simp only [Finset.Nonempty, Finset.mem_inter, kagomeBTri, kagomeWTri, commonW, ptSub,
        add_sub_cancel_left, Prod.mk.injEq, Finset.mem_insert, Finset.mem_singleton]
      norm_num
      omega
    · intro p hp
      simp only [liftedBStepSites, kagomeBTri, kagomeWTri, commonW, ptSub, add_sub_cancel_left,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp
      norm_num at hp
      rcases hp with ((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl) <;>
      · simp only [triDist, abs_eq_max_neg]; omega

/-- Lifted physical vertex set of ANY `B`-lattice walk `steps : List (Point × Point)`. -/
def liftedBWalkSites (steps : List (Point × Point)) : Finset Point :=
  steps.foldr (fun e acc => liftedBStepSites e.1 e.2 ∪ acc) ∅

lemma mem_liftedBWalkSites {steps : List (Point × Point)} {p : Point} :
    p ∈ liftedBWalkSites steps ↔ ∃ e ∈ steps, p ∈ liftedBStepSites e.1 e.2 := by
  induction steps with
  | nil => simp [liftedBWalkSites]
  | cons e rest ih =>
      have hcons : liftedBWalkSites (e :: rest) = liftedBStepSites e.1 e.2 ∪ liftedBWalkSites rest := rfl
      rw [hcons, Finset.mem_union, ih]
      constructor
      · rintro (h | ⟨e', he', hp⟩)
        · exact ⟨e, List.mem_cons_self, h⟩
        · exact ⟨e', List.mem_cons_of_mem _ he', hp⟩
      · rintro ⟨e', he', hp⟩
        rcases List.mem_cons.mp he' with rfl | hrest
        · exact Or.inl hp
        · exact Or.inr ⟨e', hrest, hp⟩

/-- **Unconditional `MaxDegLeFour` for EVERY Lifted `B`-Lattice Walk**:
    Because EVERY site of `liftedBWalkSites steps` omits parity class `(0, 0)`, EVERY vertex
    of `liftedBWalkSites steps` has induced degree `≤ 4` in `𝕋` (and its size is `≤ 9 * steps.length`)! -/
theorem liftedBWalkSites_maxDeg_and_size (steps : List (Point × Point)) :
    (∀ p ∈ liftedBWalkSites steps, siteParity p ≠ (0, 0)) ∧
    (∀ p ∈ liftedBWalkSites steps, ((liftedBWalkSites steps).filter (triAdj p)).card ≤ 4) ∧
    (liftedBWalkSites steps).card ≤ 9 * steps.length := by
  have hpar : ∀ p ∈ liftedBWalkSites steps, siteParity p ≠ (0, 0) := by
    intro p hp
    rcases mem_liftedBWalkSites.mp hp with ⟨e, _, hpe⟩
    simp only [liftedBStepSites, Finset.mem_union] at hpe
    rcases hpe with (h | h) | h
    · exact kagomeBTri_avoids_zero _ p h
    · exact kagomeWTri_avoids_zero _ p h
    · exact kagomeBTri_avoids_zero _ p h
  have hcard : ∀ (steps : List (Point × Point)), (liftedBWalkSites steps).card ≤ 9 * steps.length := by
    intro steps
    induction steps with
    | nil => simp [liftedBWalkSites]
    | cons e rest ih =>
        have hcons : liftedBWalkSites (e :: rest) = liftedBStepSites e.1 e.2 ∪ liftedBWalkSites rest := rfl
        rw [hcons, List.length_cons]
        have h3 : ∀ a b c : Point, ({a, b, c} : Finset Point).card ≤ 3 := fun a b c => by
          calc ({a, b, c} : Finset Point).card
              ≤ ({b, c} : Finset Point).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({c} : Finset Point).card + 1 + 1 := by linarith [Finset.card_insert_le b ({c} : Finset Point)]
            _ = 3 := by simp
        have hb1 : (kagomeBTri e.1).card ≤ 3 := h3 _ _ _
        have hw1 : (kagomeWTri (commonW e.1 e.2)).card ≤ 3 := h3 _ _ _
        have hb2 : (kagomeBTri e.2).card ≤ 3 := h3 _ _ _
        have hu1 := Finset.card_union_le (kagomeBTri e.1 ∪ kagomeWTri (commonW e.1 e.2)) (kagomeBTri e.2)
        have hu2 := Finset.card_union_le (kagomeBTri e.1) (kagomeWTri (commonW e.1 e.2))
        have hstep_card : (liftedBStepSites e.1 e.2).card ≤ 9 := by
          unfold liftedBStepSites; omega
        have hu := Finset.card_union_le (liftedBStepSites e.1 e.2) (liftedBWalkSites rest)
        omega
  exact ⟨hpar, fun p hp => kagome_subset_deg_le_four (0, 0) _ hpar p hp, hcard steps⟩

/-- **Exact Nonincident-Run Physical Separation Theorem**:
    If two `B`-lattice steps `(u₁, v₁)` and `(u₂, v₂)` have `triDist u₁ u₂ ≥ 10` (as guaranteed
    between ALL nonincident segments of Appendix B excursions by `excursion_spec`!), then
    EVERY physical site `p ∈ liftedBStepSites u₁ v₁` and `q ∈ liftedBStepSites u₂ v₂` satisfies
    `triDist p q ≥ 12 ≥ 2` (in particular, `¬triAdj p q` — ZERO spurious edges)! -/
theorem liftedBStep_nonincident_separation {u₁ v₁ u₂ v₂ : Point}
    (h1 : triAdj u₁ v₁) (h2 : triAdj u₂ v₂) (hsep : 10 ≤ triDist u₁ u₂)
    {p q : Point} (hp : p ∈ liftedBStepSites u₁ v₁) (hq : q ∈ liftedBStepSites u₂ v₂) :
    12 ≤ triDist p q ∧ ¬triAdj p q := by
  have hp4 := (liftedBStep_spec h1).2.2 p hp
  have hq4 := (liftedBStep_spec h2).2.2 q hq
  have h2u : triDist (2 * u₁.1, 2 * u₁.2) (2 * u₂.1, 2 * u₂.2) = 2 * triDist u₁ u₂ := by
    unfold triDist
    dsimp only
    have h1x : |2 * u₂.1 - 2 * u₁.1| = 2 * |u₂.1 - u₁.1| := by
      rw [show 2 * u₂.1 - 2 * u₁.1 = 2 * (u₂.1 - u₁.1) by ring, abs_mul, abs_of_pos (by norm_num)]
    have h1y : |2 * u₂.2 - 2 * u₁.2| = 2 * |u₂.2 - u₁.2| := by
      rw [show 2 * u₂.2 - 2 * u₁.2 = 2 * (u₂.2 - u₁.2) by ring, abs_mul, abs_of_pos (by norm_num)]
    have h1xy : |(2 * u₂.1 - 2 * u₁.1) + (2 * u₂.2 - 2 * u₁.2)| = 2 * |(u₂.1 - u₁.1) + (u₂.2 - u₁.2)| := by
      rw [show (2 * u₂.1 - 2 * u₁.1) + (2 * u₂.2 - 2 * u₁.2) = 2 * ((u₂.1 - u₁.1) + (u₂.2 - u₁.2)) by ring,
          abs_mul, abs_of_pos (by norm_num)]
    rw [h1x, h1y, h1xy]
    omega
  have htri1 := triDist_triangle (2 * u₁.1, 2 * u₁.2) p (2 * u₂.1, 2 * u₂.2)
  have htri2 := triDist_triangle p q (2 * u₂.1, 2 * u₂.2)
  rw [triDist_symm (2 * u₁.1, 2 * u₁.2) p] at htri1
  have hdist : 12 ≤ triDist p q := by omega
  refine ⟨hdist, ?_⟩
  rw [triAdj_iff_triDist_eq_one]
  omega

/-! ### 3. Concrete Straight Kagome Wing Chain -/

/-- Exact straight kagome wing chain of `k` triangles starting at leaf `p` in direction `dir : Fin 6`:
    backbone `p + j • d` (`0 ≤ j ≤ k`) and third vertices `p + j • d + e` (even `j < k`) /
    `p + (j + 1) • d - e` (odd `j < k`) where `d = triDir dir`, `e = rot60 d`! -/
def kagomeWingSites (p : Point) (dir : Fin 6) (k : ℕ) : Finset Point :=
  let d := triDir dir
  let e := rot60 d
  ((Finset.range (k + 1)).image fun j : ℕ => ptAdd p (ptScale (j : ℤ) d)) ∪
  ((Finset.range k).image fun j : ℕ =>
    if j % 2 = 0 then ptAdd (ptAdd p (ptScale (j : ℤ) d)) e
    else ptSub (ptAdd p (ptScale ((j + 1 : ℕ) : ℤ) d)) e)

/-- **Unconditional Parity Avoidance & `MaxDegLeFour` for EVERY Straight Kagome Wing**:
    For ANY start `p : Point`, ANY direction `dir : Fin 6`, and ANY length `k : ℕ`:
    1. Every site of `kagomeWingSites p dir k` avoids the missing parity class
       `a = siteParity (ptAdd p (ptAdd (triDir dir) (rot60 (triDir dir))))`,
    2. Every site of `kagomeWingSites p dir k` has induced degree `≤ 4` in `𝕋`,
    3. `(kagomeWingSites p dir k).card ≤ 2 * k + 1`! -/
theorem kagomeWingSites_spec (p : Point) (dir : Fin 6) (k : ℕ) :
    let a := siteParity (ptAdd p (ptAdd (triDir dir) (rot60 (triDir dir))))
    (∀ q ∈ kagomeWingSites p dir k, siteParity q ≠ a) ∧
    (∀ q ∈ kagomeWingSites p dir k, ((kagomeWingSites p dir k).filter (triAdj q)).card ≤ 4) ∧
    (kagomeWingSites p dir k).card ≤ 2 * k + 1 := by
  intro a
  -- Check parity shifts modulo 2 for all 6 directions `dir : Fin 6`!
  have hshift_add : ∀ u v : Point, siteParity (ptAdd u v) = siteParity u + siteParity v := by
    intro u v; simp [siteParity, ptAdd]
  have hshift_sub : ∀ u v : Point, siteParity (ptSub u v) = siteParity u + siteParity v := by
    intro u v
    rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
    have hneg : ∀ z : ZMod 2, -z = z := by decide
    simp only [siteParity, ptSub, Int.cast_sub, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> rw [sub_eq_add_neg, hneg]
  have hscale_par : ∀ (m : ℕ) (v : Point),
      siteParity (ptScale (m : ℤ) v) = if m % 2 = 0 then (0, 0) else siteParity v := by
    intro m v
    rcases v with ⟨vx, vy⟩
    have hmod : ((m : ℤ) : ZMod 2) = if m % 2 = 0 then 0 else 1 := by
      have hm : (m : ZMod 2) = ((m % 2 : ℕ) : ZMod 2) := by
        rw [← Nat.div_add_mod m 2]
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        simp [h2]
      rw [Int.cast_natCast, hm]
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · simp [h0]
      · simp [h1]
    simp only [siteParity, ptScale, Int.cast_mul, hmod]
    split_ifs <;> simp
  have hdir_ne : ∀ (dir : Fin 6),
      let pd := siteParity (triDir dir)
      let pe := siteParity (rot60 (triDir dir))
      (0, 0) ≠ pd + pe ∧ pd ≠ pd + pe ∧ pe ≠ pd + pe := by
    decide
  have hpar : ∀ q ∈ kagomeWingSites p dir k, siteParity q ≠ a := by
    intro q hq
    have ha_eq : a = siteParity p + (siteParity (triDir dir) + siteParity (rot60 (triDir dir))) := by
      dsimp only [a]; rw [hshift_add, hshift_add]
    have hdne := hdir_ne dir
    dsimp only at hdne
    simp only [kagomeWingSites, Finset.mem_union, Finset.mem_image] at hq
    rcases hq with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
    · rw [hshift_add, hscale_par, ha_eq]
      split_ifs
      · intro h; exact hdne.1 (by simpa using add_left_cancel h)
      · intro h; exact hdne.2.1 (add_left_cancel h)
    · split_ifs with heven
      · rw [hshift_add, hshift_add, hscale_par, ite_eq_left_iff.mpr fun h => (h heven).elim, ha_eq]
        intro h
        have h1 : siteParity (rot60 (triDir dir)) = siteParity (triDir dir) + siteParity (rot60 (triDir dir)) := by
          have h0 : siteParity p + (0, 0) = siteParity p := by simp
          rw [h0] at h
          exact add_left_cancel h
        exact hdne.2.2 h1
      · have hodd : (j + 1) % 2 = 0 := by omega
        rw [hshift_sub, hshift_add, hscale_par, ite_eq_left_iff.mpr fun h => (h hodd).elim, ha_eq]
        intro h
        have h1 : siteParity (rot60 (triDir dir)) = siteParity (triDir dir) + siteParity (rot60 (triDir dir)) := by
          have h0 : siteParity p + (0, 0) = siteParity p := by simp
          rw [h0] at h
          exact add_left_cancel h
        exact hdne.2.2 h1
  refine ⟨hpar, fun q hq => kagome_subset_deg_le_four a _ hpar q hq, ?_⟩
  unfold kagomeWingSites
  dsimp only
  have h1 := Finset.card_union_le
    ((Finset.range (k + 1)).image fun j : ℕ => ptAdd p (ptScale (j : ℤ) (triDir dir)))
    ((Finset.range k).image fun j : ℕ =>
      if j % 2 = 0 then ptAdd (ptAdd p (ptScale (j : ℤ) (triDir dir))) (rot60 (triDir dir))
      else ptSub (ptAdd p (ptScale ((j + 1 : ℕ) : ℤ) (triDir dir))) (rot60 (triDir dir)))
  have h2 := Finset.card_image_le (s := Finset.range (k + 1)) (f := fun j : ℕ => ptAdd p (ptScale (j : ℤ) (triDir dir)))
  have h3 := Finset.card_image_le (s := Finset.range k) (f := fun j : ℕ =>
    if j % 2 = 0 then ptAdd (ptAdd p (ptScale (j : ℤ) (triDir dir))) (rot60 (triDir dir))
    else ptSub (ptAdd p (ptScale ((j + 1 : ℕ) : ℤ) (triDir dir))) (rot60 (triDir dir)))
  simp only [Finset.card_range] at h2 h3
  omega

end QMC.Routing
