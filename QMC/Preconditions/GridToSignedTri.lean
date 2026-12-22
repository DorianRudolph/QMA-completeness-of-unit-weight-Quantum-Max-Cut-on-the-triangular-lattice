import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
import QMC.Routing.InducedLattice
import QMC.Preconditions.SubdivideGrid
import QMC.Preconditions.CrossBoxTri
import QMC.Preconditions.OrthoRoute13

/-!
# Full Grid-to-Positive-Triangular Reduction (`GridToSignedTri`)

Eliminates ALL non-planar, long-range, high-degree, and negative-weight structure from ANY
`G : GridSignedHeis R` (bounded-radius signed Heisenberg Hamiltonian on `ℤ²`):
1. `SubdivideGrid.reduceDegToThree`: constant-round degree-`≤ 3` reduction on `ℤ²` (`R ↦ deg3Radius R`).
2. `OrthoRoute13` + `fineInteriorPts`: collision-free `13`-grid orthogonal routing with guaranteed
   even interior counts (via a mod-13 `(12, 7)` parity bump on `(x_pu, Y_u) → (x_pu, Y_u + 1)`)
   and empty `[-5, 5]^2` crossing-box interiors.
3. `SubdivideGrid.subdivideOddPaths (routeSubdivRounds R)`: constant-round parallel `posSub` subdivision
   producing a `CrossingPreTri`.
4. `CrossBoxTri.crossingPreTri_to_signedTri`: 1 crossing-box round + 3 subdivision rounds → `SignedTriHam`.
5. `SignedToPosTri.signedTri_to_posTri`: 3 mod-9 negative-edge elimination rounds → strictly positive
   rational triangular-lattice Heisenberg instance `(sites, weights, C_shift)`!

Main exported theorem: `gridSignedHeis_to_posTri` (ZERO `sorry`, ZERO external axioms).
-/

namespace QMC.Preconditions.GridToSignedTri

open QMC.Spin QMC.Routing QMC.Reduction QMC.Preconditions.SingletDimer QMC.Preconditions.SignedToPosTri
open QMC.Preconditions.SubdivideGrid QMC.Preconditions.CrossBoxTri QMC.Preconditions.OrthoRoute13

noncomputable section

/-! ### 1. Coarse-to-Fine Chain, Length, Parity, and Interior-Step Helpers -/

lemma intSteps_strictInt_dirSteps (a b x : ℤ)
    (hx : (a < x ∧ x < b) ∨ (b < x ∧ x < a)) :
    (a < b ∧ ∃ (i : ℕ) (hi : i + 2 < (a :: intSteps a b).length),
      (a :: intSteps a b)[i] = x - 1 ∧ (a :: intSteps a b)[i + 1] = x ∧ (a :: intSteps a b)[i + 2] = x + 1) ∨
    (b < a ∧ ∃ (i : ℕ) (hi : i + 2 < (a :: intSteps a b).length),
      (a :: intSteps a b)[i] = x + 1 ∧ (a :: intSteps a b)[i + 1] = x ∧ (a :: intSteps a b)[i + 2] = x - 1) := by
  rcases hx with ⟨hax, hxb⟩ | ⟨hbx, hxa⟩
  · left
    have hab : a < b := by omega
    refine ⟨hab, (x - a - 1).toNat, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, intSteps_length]; omega
    · by_cases h0 : x = a + 1
      · have hi0 : (x - a - 1).toNat = 0 := by omega
        simp [hi0, h0]
      · have hpos : 0 < (x - a - 1).toNat := by omega
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        simp only [hj, List.getElem_cons_succ, intSteps, hab, ↓reduceIte, List.getElem_map, List.getElem_range]
        omega
    · simp only [List.getElem_cons_succ, intSteps, hab, ↓reduceIte, List.getElem_map, List.getElem_range]
      omega
    · simp only [List.getElem_cons_succ, intSteps, hab, ↓reduceIte, List.getElem_map, List.getElem_range]
      omega
  · right
    have hba : b < a := by omega
    have hnab : ¬ a < b := by omega
    refine ⟨hba, (a - x - 1).toNat, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, intSteps_length]; omega
    · by_cases h0 : x = a - 1
      · have hi0 : (a - x - 1).toNat = 0 := by omega
        simp [hi0, h0]
      · have hpos : 0 < (a - x - 1).toNat := by omega
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        simp only [hj, List.getElem_cons_succ, intSteps, hnab, hba, ↓reduceIte, List.getElem_map, List.getElem_range]
        omega
    · simp only [List.getElem_cons_succ, intSteps, hnab, hba, ↓reduceIte, List.getElem_map, List.getElem_range]
      omega
    · simp only [List.getElem_cons_succ, intSteps, hnab, hba, ↓reduceIte, List.getElem_map, List.getElem_range]
      omega

lemma hSegPts_strictInt_dirSteps (y a b x : ℤ)
    (hx : min a b < x ∧ x < max a b) :
    (isDirStep (x - 1, y) (x, y) ((a, y) :: hSegPts y a b) ∧
     isDirStep (x, y) (x + 1, y) ((a, y) :: hSegPts y a b)) ∨
    (isDirStep (x + 1, y) (x, y) ((a, y) :: hSegPts y a b) ∧
     isDirStep (x, y) (x - 1, y) ((a, y) :: hSegPts y a b)) := by
  have hx' : (a < x ∧ x < b) ∨ (b < x ∧ x < a) := by
    rcases le_total a b with h | h
    · left; rw [min_eq_left h, max_eq_right h] at hx; exact hx
    · right; rw [min_eq_right h, max_eq_left h] at hx; exact hx
  have hmap : (a, y) :: hSegPts y a b = (a :: intSteps a b).map fun z => (z, y) := rfl
  rcases intSteps_strictInt_dirSteps a b x hx' with ⟨_, i, hi, h1, h2, h3⟩ | ⟨_, i, hi, h1, h2, h3⟩
  · left; constructor <;> rw [isDirStep_iff_getElem]
    · exact ⟨i, by rw [hmap, List.length_map]; omega,
        by simp only [hmap, List.getElem_map, h1], by simp only [hmap, List.getElem_map, h2]⟩
    · exact ⟨i + 1, by rw [hmap, List.length_map]; omega,
        by simp only [hmap, List.getElem_map, h2], by simp only [hmap, List.getElem_map, h3]⟩
  · right; constructor <;> rw [isDirStep_iff_getElem]
    · exact ⟨i, by rw [hmap, List.length_map]; omega,
        by simp only [hmap, List.getElem_map, h1], by simp only [hmap, List.getElem_map, h2]⟩
    · exact ⟨i + 1, by rw [hmap, List.length_map]; omega,
        by simp only [hmap, List.getElem_map, h2], by simp only [hmap, List.getElem_map, h3]⟩

lemma vSegPts_strictInt_dirSteps (x a b y : ℤ)
    (hy : min a b < y ∧ y < max a b) :
    (isDirStep (x, y - 1) (x, y) ((x, a) :: vSegPts x a b) ∧
     isDirStep (x, y) (x, y + 1) ((x, a) :: vSegPts x a b)) ∨
    (isDirStep (x, y + 1) (x, y) ((x, a) :: vSegPts x a b) ∧
     isDirStep (x, y) (x, y - 1) ((x, a) :: vSegPts x a b)) := by
  have hy' : (a < y ∧ y < b) ∨ (b < y ∧ y < a) := by
    rcases le_total a b with h | h
    · left; rw [min_eq_left h, max_eq_right h] at hy; exact hy
    · right; rw [min_eq_right h, max_eq_left h] at hy; exact hy
  have hmap : (x, a) :: vSegPts x a b = (a :: intSteps a b).map fun z => (x, z) := rfl
  rcases intSteps_strictInt_dirSteps a b y hy' with ⟨_, i, hi, h1, h2, h3⟩ | ⟨_, i, hi, h1, h2, h3⟩
  · left; constructor <;> rw [isDirStep_iff_getElem]
    · exact ⟨i, by rw [hmap, List.length_map]; omega,
        by simp only [hmap, List.getElem_map, h1], by simp only [hmap, List.getElem_map, h2]⟩
    · exact ⟨i + 1, by rw [hmap, List.length_map]; omega,
        by simp only [hmap, List.getElem_map, h2], by simp only [hmap, List.getElem_map, h3]⟩
  · right; constructor <;> rw [isDirStep_iff_getElem]
    · exact ⟨i, by rw [hmap, List.length_map]; omega,
        by simp only [hmap, List.getElem_map, h1], by simp only [hmap, List.getElem_map, h2]⟩
    · exact ⟨i + 1, by rw [hmap, List.length_map]; omega,
        by simp only [hmap, List.getElem_map, h2], by simp only [hmap, List.getElem_map, h3]⟩

lemma isDirStep_sub_append_left {p q : Point} {l₁ l₂ : List Point} (hl₁ : l₁ ≠ [])
    (h : isDirStep p q l₁) : isDirStep p q (l₁ ++ l₂) :=
  (isDirStep_append p q l₁ l₂ hl₁).mpr (Or.inl h)

lemma isDirStep_sub_append_right {p q : Point} {l₁ l₂ : List Point} (hl₁ : l₁ ≠ [])
    (h : isDirStep p q (l₁.getLast hl₁ :: l₂)) : isDirStep p q (l₁ ++ l₂) := by
  rw [isDirStep_append p q l₁ l₂ hl₁]
  right
  cases l₂ with
  | nil => cases h
  | cons hd tl => exact h

/-- If `c` lies in the strict interior of some `s ∈ edgeHSegs G k`, then `edgeCoarsePath G k`
    passes straight through `c` horizontally (either E or W)! -/
lemma edgeHSegs_strictInt_dirSteps {R : ℕ} (G : GridSignedHeis R) (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3)
    (k : Fin G.ham.edges.length) {s : ℤ × ℤ × ℤ} (hs : s ∈ edgeHSegs G k)
    {c : Point} (hc : inHSegInt c s = true) :
    (isDirStep (c.1 - 1, c.2) c (edgeCoarsePath G k) ∧ isDirStep c (c.1 + 1, c.2) (edgeCoarsePath G k)) ∨
    (isDirStep (c.1 + 1, c.2) c (edgeCoarsePath G k) ∧ isDirStep c (c.1 - 1, c.2) (edgeCoarsePath G k)) := by
  rw [inHSegInt, decide_eq_true_eq] at hc
  dsimp only [edgeHSegs] at hs
  set e := G.ham.edges[k.val]
  let pu := portOf G e.u k; let pv := portOf G e.v k
  have hpu := portOf_lt_three G hdeg e.u k (Or.inl rfl)
  have hpv := portOf_lt_three G hdeg e.v k (Or.inr rfl)
  have hS := routeS_bounds R
  have hbu := (lane_offset_bounds G e.u hpu).2.2.2
  have hbv_x := (lane_offset_bounds G e.v hpv).2.1
  have hbv_y := (lane_offset_bounds G e.v hpv).2.2.1
  let Xu := (routeS R : ℤ) * (G.pos e.u).1; let Yu := (routeS R : ℤ) * (G.pos e.u).2
  let Xv := (routeS R : ℤ) * (G.pos e.v).1; let Yv := (routeS R : ℤ) * (G.pos e.v).2
  let xpu := xPort G e.u pu; let xpv := xPort G e.v pv
  let ysu := yStart G e.u pu; let yev := yEnd G e.v pv; let xlv := xLane G e.v pv
  have hYu_lt_ysu : Yu < ysu := by dsimp only [Yu, ysu, yStart]; omega
  have hYv_lt_yev : Yv < yev := by dsimp only [Yv, yev, yEnd]; omega
  have hxpu_ne_xlv : xpu ≠ xlv := xPort_ne_xLane G e.u e.v hpu hpv
  have hysu_ne_yev : ysu ≠ yev := yStart_ne_yEnd G e.u e.v hpu hpv
  have hxpv_lt_xlv : xpv < xlv := by dsimp only [xpv, xlv, xPort, xLane]; omega
  have hl_s1 : ((Xu, Yu) :: hSegPts Yu Xu xpu).getLast (List.cons_ne_nil _ _) = (xpu, Yu) := by
    by_cases h : Xu = xpu
    · simp [hSegPts, intSteps, h]
    · have hne : hSegPts Yu Xu xpu ≠ [] := by intro he; have := congrArg List.length he; simp [hSegPts, intSteps_length] at this; omega
      rw [List.getLast_cons hne, hSegPts_getLast Yu Xu xpu h hne]
  have hl_s2 : ((xpu, Yu) :: vSegPts xpu Yu ysu).getLast (List.cons_ne_nil _ _) = (xpu, ysu) := by
    have hne : vSegPts xpu Yu ysu ≠ [] := by intro he; have := congrArg List.length he; simp [vSegPts, intSteps_length] at this; omega
    rw [List.getLast_cons hne, vSegPts_getLast xpu Yu ysu hYu_lt_ysu.ne hne]
  have hl_s3 : ((xpu, ysu) :: hSegPts ysu xpu xlv).getLast (List.cons_ne_nil _ _) = (xlv, ysu) := by
    have hne : hSegPts ysu xpu xlv ≠ [] := by intro he; have := congrArg List.length he; simp [hSegPts, intSteps_length] at this; omega
    rw [List.getLast_cons hne, hSegPts_getLast ysu xpu xlv hxpu_ne_xlv hne]
  have hl_s4 : ((xlv, ysu) :: vSegPts xlv ysu yev).getLast (List.cons_ne_nil _ _) = (xlv, yev) := by
    have hne : vSegPts xlv ysu yev ≠ [] := by intro he; have := congrArg List.length he; simp [vSegPts, intSteps_length] at this; omega
    rw [List.getLast_cons hne, vSegPts_getLast xlv ysu yev hysu_ne_yev hne]
  have hrew : edgeCoarsePath G k =
      ((Xu, Yu) :: hSegPts Yu Xu xpu) ++
      (vSegPts xpu Yu ysu ++ (hSegPts ysu xpu xlv ++ (vSegPts xlv ysu yev ++
        (hSegPts yev xlv xpv ++ (vSegPts xpv yev Yv ++ hSegPts Yv xpv Xv))))) := by
    simp [edgeCoarsePath, edgeCoarseTail, coarseV, Xu, Yu, Xv, Yv, xpu, xpv, ysu, yev, xlv, pu, pv, e, List.append_assoc]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with ((h1 | (h2 | h3)) | h4)
  · split_ifs at h1 with hne
    · simp only [List.mem_singleton] at h1; rw [h1] at hc; dsimp only [xPort] at hc; omega
    · cases h1
  · rw [h2] at hc; dsimp only at hc
    have hst := hSegPts_strictInt_dirSteps ysu xpu xlv c.1 ⟨hc.2.1, hc.2.2⟩
    have hlift : ∀ p q, isDirStep p q ((xpu, ysu) :: hSegPts ysu xpu xlv) → isDirStep p q (edgeCoarsePath G k) := by
      intro p q hpq; rw [hrew]
      apply isDirStep_sub_append_right (List.cons_ne_nil _ _); rw [hl_s1, ← List.cons_append]
      apply isDirStep_sub_append_right (List.cons_ne_nil _ _); rw [hl_s2, ← List.cons_append]
      exact isDirStep_sub_append_left (List.cons_ne_nil _ _) hpq
    have hceq : (c.1, ysu) = c := Prod.ext rfl hc.1.symm
    rcases hst with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; exact ⟨by rw [← hceq]; exact hlift _ _ ha, by rw [← hceq]; exact hlift _ _ hb⟩
    · right; exact ⟨by rw [← hceq]; exact hlift _ _ ha, by rw [← hceq]; exact hlift _ _ hb⟩
  · rw [h3] at hc; dsimp only at hc
    have hst := hSegPts_strictInt_dirSteps yev xlv xpv c.1 ⟨hc.2.1, hc.2.2⟩
    have hlift : ∀ p q, isDirStep p q ((xlv, yev) :: hSegPts yev xlv xpv) → isDirStep p q (edgeCoarsePath G k) := by
      intro p q hpq; rw [hrew]
      apply isDirStep_sub_append_right (List.cons_ne_nil _ _); rw [hl_s1, ← List.cons_append]
      apply isDirStep_sub_append_right (List.cons_ne_nil _ _); rw [hl_s2, ← List.cons_append]
      apply isDirStep_sub_append_right (List.cons_ne_nil _ _); rw [hl_s3, ← List.cons_append]
      apply isDirStep_sub_append_right (List.cons_ne_nil _ _); rw [hl_s4, ← List.cons_append]
      exact isDirStep_sub_append_left (List.cons_ne_nil _ _) hpq
    have hceq : (c.1, yev) = c := Prod.ext rfl hc.1.symm
    rcases hst with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; exact ⟨by rw [← hceq]; exact hlift _ _ ha, by rw [← hceq]; exact hlift _ _ hb⟩
    · right; exact ⟨by rw [← hceq]; exact hlift _ _ ha, by rw [← hceq]; exact hlift _ _ hb⟩
  · split_ifs at h4 with hne
    · simp only [List.mem_singleton] at h4; rw [h4] at hc; dsimp only [xPort] at hc; omega
    · cases h4

/-- If `c` lies in the strict interior of some `s ∈ edgeVSegs G k`, then `edgeCoarsePath G k`
    passes straight through `c` vertically (either N or S)! -/
lemma edgeVSegs_strictInt_dirSteps {R : ℕ} (G : GridSignedHeis R) (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3)
    (k : Fin G.ham.edges.length) {s : ℤ × ℤ × ℤ} (hs : s ∈ edgeVSegs G k)
    {c : Point} (hc : inVSegInt c s = true) :
    (isDirStep (c.1, c.2 - 1) c (edgeCoarsePath G k) ∧ isDirStep c (c.1, c.2 + 1) (edgeCoarsePath G k)) ∨
    (isDirStep (c.1, c.2 + 1) c (edgeCoarsePath G k) ∧ isDirStep c (c.1, c.2 - 1) (edgeCoarsePath G k)) := by
  rw [inVSegInt, decide_eq_true_eq] at hc
  dsimp only [edgeVSegs] at hs
  set e := G.ham.edges[k.val]
  let pu := portOf G e.u k; let pv := portOf G e.v k
  have hpu := portOf_lt_three G hdeg e.u k (Or.inl rfl)
  have hpv := portOf_lt_three G hdeg e.v k (Or.inr rfl)
  have hS := routeS_bounds R
  have hbu := (lane_offset_bounds G e.u hpu).2.2.2
  have hbv_x := (lane_offset_bounds G e.v hpv).2.1
  have hbv_y := (lane_offset_bounds G e.v hpv).2.2.1
  let Xu := (routeS R : ℤ) * (G.pos e.u).1; let Yu := (routeS R : ℤ) * (G.pos e.u).2
  let Xv := (routeS R : ℤ) * (G.pos e.v).1; let Yv := (routeS R : ℤ) * (G.pos e.v).2
  let xpu := xPort G e.u pu; let xpv := xPort G e.v pv
  let ysu := yStart G e.u pu; let yev := yEnd G e.v pv; let xlv := xLane G e.v pv
  have hYu_lt_ysu : Yu < ysu := by dsimp only [Yu, ysu, yStart]; omega
  have hYv_lt_yev : Yv < yev := by dsimp only [Yv, yev, yEnd]; omega
  have hxpu_ne_xlv : xpu ≠ xlv := xPort_ne_xLane G e.u e.v hpu hpv
  have hysu_ne_yev : ysu ≠ yev := yStart_ne_yEnd G e.u e.v hpu hpv
  have hxpv_lt_xlv : xpv < xlv := by dsimp only [xpv, xlv, xPort, xLane]; omega
  have hl_s1 : ((Xu, Yu) :: hSegPts Yu Xu xpu).getLast (List.cons_ne_nil _ _) = (xpu, Yu) := by
    by_cases h : Xu = xpu
    · simp [hSegPts, intSteps, h]
    · have hne : hSegPts Yu Xu xpu ≠ [] := by intro he; have := congrArg List.length he; simp [hSegPts, intSteps_length] at this; omega
      rw [List.getLast_cons hne, hSegPts_getLast Yu Xu xpu h hne]
  have hl_s2 : ((xpu, Yu) :: vSegPts xpu Yu ysu).getLast (List.cons_ne_nil _ _) = (xpu, ysu) := by
    have hne : vSegPts xpu Yu ysu ≠ [] := by intro he; have := congrArg List.length he; simp [vSegPts, intSteps_length] at this; omega
    rw [List.getLast_cons hne, vSegPts_getLast xpu Yu ysu hYu_lt_ysu.ne hne]
  have hl_s3 : ((xpu, ysu) :: hSegPts ysu xpu xlv).getLast (List.cons_ne_nil _ _) = (xlv, ysu) := by
    have hne : hSegPts ysu xpu xlv ≠ [] := by intro he; have := congrArg List.length he; simp [hSegPts, intSteps_length] at this; omega
    rw [List.getLast_cons hne, hSegPts_getLast ysu xpu xlv hxpu_ne_xlv hne]
  have hl_s4 : ((xlv, ysu) :: vSegPts xlv ysu yev).getLast (List.cons_ne_nil _ _) = (xlv, yev) := by
    have hne : vSegPts xlv ysu yev ≠ [] := by intro he; have := congrArg List.length he; simp [vSegPts, intSteps_length] at this; omega
    rw [List.getLast_cons hne, vSegPts_getLast xlv ysu yev hysu_ne_yev hne]
  have hl_s5 : ((xlv, yev) :: hSegPts yev xlv xpv).getLast (List.cons_ne_nil _ _) = (xpv, yev) := by
    have hne : hSegPts yev xlv xpv ≠ [] := by intro he; have := congrArg List.length he; simp [hSegPts, intSteps_length] at this; omega
    rw [List.getLast_cons hne, hSegPts_getLast yev xlv xpv hxpv_lt_xlv.ne' hne]
  have hrew : edgeCoarsePath G k =
      ((Xu, Yu) :: hSegPts Yu Xu xpu) ++
      (vSegPts xpu Yu ysu ++ (hSegPts ysu xpu xlv ++ (vSegPts xlv ysu yev ++
        (hSegPts yev xlv xpv ++ (vSegPts xpv yev Yv ++ hSegPts Yv xpv Xv))))) := by
    simp [edgeCoarsePath, edgeCoarseTail, coarseV, Xu, Yu, Xv, Yv, xpu, xpv, ysu, yev, xlv, pu, pv, e, List.append_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h1 | h2 | h3
  · rw [h1] at hc; dsimp only at hc
    have hst := vSegPts_strictInt_dirSteps xpu Yu ysu c.2 ⟨by rw [min_eq_left hYu_lt_ysu.le]; exact hc.2.1,
                                                           by rw [max_eq_right hYu_lt_ysu.le]; exact hc.2.2⟩
    have hlift : ∀ p q, isDirStep p q ((xpu, Yu) :: vSegPts xpu Yu ysu) → isDirStep p q (edgeCoarsePath G k) := by
      intro p q hpq; rw [hrew]
      apply isDirStep_sub_append_right (List.cons_ne_nil _ _); rw [hl_s1, ← List.cons_append]
      exact isDirStep_sub_append_left (List.cons_ne_nil _ _) hpq
    have hceq : (xpu, c.2) = c := Prod.ext hc.1.symm rfl
    rcases hst with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; exact ⟨by rw [← hceq]; exact hlift _ _ ha, by rw [← hceq]; exact hlift _ _ hb⟩
    · right; exact ⟨by rw [← hceq]; exact hlift _ _ ha, by rw [← hceq]; exact hlift _ _ hb⟩
  · rw [h2] at hc; dsimp only at hc
    have hst := vSegPts_strictInt_dirSteps xlv ysu yev c.2 ⟨hc.2.1, hc.2.2⟩
    have hlift : ∀ p q, isDirStep p q ((xlv, ysu) :: vSegPts xlv ysu yev) → isDirStep p q (edgeCoarsePath G k) := by
      intro p q hpq; rw [hrew]
      apply isDirStep_sub_append_right (List.cons_ne_nil _ _); rw [hl_s1, ← List.cons_append]
      apply isDirStep_sub_append_right (List.cons_ne_nil _ _); rw [hl_s2, ← List.cons_append]
      apply isDirStep_sub_append_right (List.cons_ne_nil _ _); rw [hl_s3, ← List.cons_append]
      exact isDirStep_sub_append_left (List.cons_ne_nil _ _) hpq
    have hceq : (xlv, c.2) = c := Prod.ext hc.1.symm rfl
    rcases hst with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; exact ⟨by rw [← hceq]; exact hlift _ _ ha, by rw [← hceq]; exact hlift _ _ hb⟩
    · right; exact ⟨by rw [← hceq]; exact hlift _ _ ha, by rw [← hceq]; exact hlift _ _ hb⟩
  · rw [h3] at hc; dsimp only at hc
    have hst := vSegPts_strictInt_dirSteps xpv yev Yv c.2 ⟨by rw [min_eq_right hYv_lt_yev.le]; exact hc.2.1,
                                                           by rw [max_eq_left hYv_lt_yev.le]; exact hc.2.2⟩
    have hlift : ∀ p q, isDirStep p q ((xpv, yev) :: vSegPts xpv yev Yv) → isDirStep p q (edgeCoarsePath G k) := by
      intro p q hpq; rw [hrew]
      apply isDirStep_sub_append_right (List.cons_ne_nil _ _); rw [hl_s1, ← List.cons_append]
      apply isDirStep_sub_append_right (List.cons_ne_nil _ _); rw [hl_s2, ← List.cons_append]
      apply isDirStep_sub_append_right (List.cons_ne_nil _ _); rw [hl_s3, ← List.cons_append]
      apply isDirStep_sub_append_right (List.cons_ne_nil _ _); rw [hl_s4, ← List.cons_append]
      apply isDirStep_sub_append_right (List.cons_ne_nil _ _); rw [hl_s5, ← List.cons_append]
      exact isDirStep_sub_append_left (List.cons_ne_nil _ _) hpq
    have hceq : (xpv, c.2) = c := Prod.ext hc.1.symm rfl
    rcases hst with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; exact ⟨by rw [← hceq]; exact hlift _ _ ha, by rw [← hceq]; exact hlift _ _ hb⟩
    · right; exact ⟨by rw [← hceq]; exact hlift _ _ ha, by rw [← hceq]; exact hlift _ _ hb⟩

/-- **Key Trichotomy**: Any non-vertex point `c` lying on `sH ∈ edgeHSegs G k₁` AND `sV ∈ edgeVSegs G k₂`
    either has `k₁ = k₂` OR is a strict-interior crossing point (`isCrossPt G c = true`)! -/
lemma hSeg_vSeg_inter_eq_or_cross {R : ℕ} (G : GridSignedHeis R) (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3)
    {k₁ k₂ : Fin G.ham.edges.length} {sH sV : ℤ × ℤ × ℤ}
    (hsH : sH ∈ edgeHSegs G k₁) (hsV : sV ∈ edgeVSegs G k₂) {c : Point}
    (hcH : c.2 = sH.1 ∧ sH.2.1 ≤ c.1 ∧ c.1 ≤ sH.2.2)
    (hcV : c.1 = sV.1 ∧ sV.2.1 ≤ c.2 ∧ c.2 ≤ sV.2.2)
    (hnotV : ∀ w : Fin G.N, c ≠ coarseV G w) :
    k₁ = k₂ ∨ isCrossPt G c = true := by
  by_cases hH_int : sH.2.1 < c.1 ∧ c.1 < sH.2.2
  · by_cases hV_int : sV.2.1 < c.2 ∧ c.2 < sV.2.2
    · right
      unfold isCrossPt; rw [Bool.and_eq_true]
      exact ⟨List.any_eq_true.mpr ⟨k₁, List.mem_finRange _, List.any_eq_true.mpr ⟨sH, hsH, by simp [inHSegInt, hcH.1, hH_int.1, hH_int.2]⟩⟩,
             List.any_eq_true.mpr ⟨k₂, List.mem_finRange _, List.any_eq_true.mpr ⟨sV, hsV, by simp [inVSegInt, hcV.1, hV_int.1, hV_int.2]⟩⟩⟩
    · -- `c` is an ENDPOINT of `sV ∈ edgeVSegs G k₂` → `c` ALSO lies on some `sH' ∈ edgeHSegs G k₂`!
      left
      have hOnH2 : ∃ sH' ∈ edgeHSegs G k₂, c.2 = sH'.1 ∧ sH'.2.1 ≤ c.1 ∧ c.1 ≤ sH'.2.2 := by
        dsimp only [edgeVSegs] at hsV
        set e₂ := G.ham.edges[k₂.val]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsV
        have hce : c.2 = sV.2.1 ∨ c.2 = sV.2.2 := by omega
        rcases hsV with h1 | h2 | h3
        · rw [h1] at hcV hce; dsimp only at hcV hce
          rcases hce with hlo | hhi
          · have hne : (routeS R : ℤ) * (G.pos e₂.u).1 ≠ xPort G e₂.u (portOf G e₂.u k₂) := by
              intro heq; exact hnotV e₂.u (Prod.ext (hcV.1.trans heq.symm) hlo)
            refine ⟨((routeS R : ℤ) * (G.pos e₂.u).2, min ((routeS R : ℤ) * (G.pos e₂.u).1) (xPort G e₂.u (portOf G e₂.u k₂)),
                     max ((routeS R : ℤ) * (G.pos e₂.u).1) (xPort G e₂.u (portOf G e₂.u k₂))), ?_, hlo, by dsimp only; omega, by dsimp only; omega⟩
            dsimp only [edgeHSegs]; simp [hne, e₂]
          · refine ⟨(yStart G e₂.u (portOf G e₂.u k₂),
                     min (xPort G e₂.u (portOf G e₂.u k₂)) (xLane G e₂.v (portOf G e₂.v k₂)),
                     max (xPort G e₂.u (portOf G e₂.u k₂)) (xLane G e₂.v (portOf G e₂.v k₂))), ?_, hhi, by dsimp only; omega, by dsimp only; omega⟩
            dsimp only [edgeHSegs]; simp [e₂]
        · rw [h2] at hcV hce; dsimp only at hcV hce
          have hpair : c.2 = yStart G e₂.u (portOf G e₂.u k₂) ∨ c.2 = yEnd G e₂.v (portOf G e₂.v k₂) := by omega
          rcases hpair with hy | hy
          · refine ⟨(yStart G e₂.u (portOf G e₂.u k₂),
                     min (xPort G e₂.u (portOf G e₂.u k₂)) (xLane G e₂.v (portOf G e₂.v k₂)),
                     max (xPort G e₂.u (portOf G e₂.u k₂)) (xLane G e₂.v (portOf G e₂.v k₂))), ?_, hy, by dsimp only; omega, by dsimp only; omega⟩
            dsimp only [edgeHSegs]; simp [e₂]
          · refine ⟨(yEnd G e₂.v (portOf G e₂.v k₂),
                     min (xLane G e₂.v (portOf G e₂.v k₂)) (xPort G e₂.v (portOf G e₂.v k₂)),
                     max (xLane G e₂.v (portOf G e₂.v k₂)) (xPort G e₂.v (portOf G e₂.v k₂))), ?_, hy, by dsimp only; omega, by dsimp only; omega⟩
            dsimp only [edgeHSegs]; simp [e₂]
        · rw [h3] at hcV hce; dsimp only at hcV hce
          rcases hce with hlo | hhi
          · have hne : xPort G e₂.v (portOf G e₂.v k₂) ≠ (routeS R : ℤ) * (G.pos e₂.v).1 := by
              intro heq; exact hnotV e₂.v (Prod.ext (hcV.1.trans heq) hlo)
            refine ⟨((routeS R : ℤ) * (G.pos e₂.v).2, min (xPort G e₂.v (portOf G e₂.v k₂)) ((routeS R : ℤ) * (G.pos e₂.v).1),
                     max (xPort G e₂.v (portOf G e₂.v k₂)) ((routeS R : ℤ) * (G.pos e₂.v).1)), ?_, hlo, by dsimp only; omega, by dsimp only; omega⟩
            dsimp only [edgeHSegs]; simp [hne, e₂]
          · refine ⟨(yEnd G e₂.v (portOf G e₂.v k₂),
                     min (xLane G e₂.v (portOf G e₂.v k₂)) (xPort G e₂.v (portOf G e₂.v k₂)),
                     max (xLane G e₂.v (portOf G e₂.v k₂)) (xPort G e₂.v (portOf G e₂.v k₂))), ?_, hhi, by dsimp only; omega, by dsimp only; omega⟩
            dsimp only [edgeHSegs]; simp [e₂]
      rcases hOnH2 with ⟨sH', hsH', hcH'⟩
      exact (hSegs_disjoint_nonvertex G hdeg hsH hsH' hcH hcH' hnotV).1
  · -- `c` is an ENDPOINT of `sH ∈ edgeHSegs G k₁` → `c` ALSO lies on some `sV' ∈ edgeVSegs G k₁`!
    left
    have hOnV1 : ∃ sV' ∈ edgeVSegs G k₁, c.1 = sV'.1 ∧ sV'.2.1 ≤ c.2 ∧ c.2 ≤ sV'.2.2 := by
      dsimp only [edgeHSegs] at hsH
      set e₁ := G.ham.edges[k₁.val]
      have hpu1 := portOf_lt_three G hdeg e₁.u k₁ (Or.inl rfl)
      have hpv1 := portOf_lt_three G hdeg e₁.v k₁ (Or.inr rfl)
      have hbu1 := (lane_offset_bounds G e₁.u hpu1).2.2.2
      have hbv1 := (lane_offset_bounds G e₁.v hpv1).2.2.1
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hsH
      have hce : c.1 = sH.2.1 ∨ c.1 = sH.2.2 := by omega
      rcases hsH with ((h1 | (h2 | h3)) | h4)
      · split_ifs at h1 with hne
        · simp only [List.mem_singleton] at h1; rw [h1] at hcH hce; dsimp only at hcH hce
          have hcx : c.1 = xPort G e₁.u (portOf G e₁.u k₁) := by
            have hnv : c.1 ≠ (routeS R : ℤ) * (G.pos e₁.u).1 := fun h => hnotV e₁.u (Prod.ext h hcH.1)
            omega
          refine ⟨(xPort G e₁.u (portOf G e₁.u k₁), (routeS R : ℤ) * (G.pos e₁.u).2, yStart G e₁.u (portOf G e₁.u k₁)),
                  ?_, hcx, by dsimp only; omega, by dsimp only; unfold yStart; omega⟩
          dsimp only [edgeVSegs]; simp [e₁]
        · cases h1
      · rw [h2] at hcH hce; dsimp only at hcH hce
        have hpair : c.1 = xPort G e₁.u (portOf G e₁.u k₁) ∨ c.1 = xLane G e₁.v (portOf G e₁.v k₁) := by omega
        rcases hpair with hx | hx
        · refine ⟨(xPort G e₁.u (portOf G e₁.u k₁), (routeS R : ℤ) * (G.pos e₁.u).2, yStart G e₁.u (portOf G e₁.u k₁)),
                  ?_, hx, by dsimp only [yStart] at hcH ⊢; omega, by dsimp only; omega⟩
          dsimp only [edgeVSegs]; simp [e₁]
        · refine ⟨(xLane G e₁.v (portOf G e₁.v k₁),
                   min (yStart G e₁.u (portOf G e₁.u k₁)) (yEnd G e₁.v (portOf G e₁.v k₁)),
                   max (yStart G e₁.u (portOf G e₁.u k₁)) (yEnd G e₁.v (portOf G e₁.v k₁))),
                  ?_, hx, by dsimp only; omega, by dsimp only; omega⟩
          dsimp only [edgeVSegs]; simp [e₁]
      · rw [h3] at hcH hce; dsimp only at hcH hce
        have hpair : c.1 = xLane G e₁.v (portOf G e₁.v k₁) ∨ c.1 = xPort G e₁.v (portOf G e₁.v k₁) := by omega
        rcases hpair with hx | hx
        · refine ⟨(xLane G e₁.v (portOf G e₁.v k₁),
                   min (yStart G e₁.u (portOf G e₁.u k₁)) (yEnd G e₁.v (portOf G e₁.v k₁)),
                   max (yStart G e₁.u (portOf G e₁.u k₁)) (yEnd G e₁.v (portOf G e₁.v k₁))),
                  ?_, hx, by dsimp only; omega, by dsimp only; omega⟩
          dsimp only [edgeVSegs]; simp [e₁]
        · refine ⟨(xPort G e₁.v (portOf G e₁.v k₁), (routeS R : ℤ) * (G.pos e₁.v).2, yEnd G e₁.v (portOf G e₁.v k₁)),
                  ?_, hx, by dsimp only [yEnd] at hcH ⊢; omega, by dsimp only; omega⟩
          dsimp only [edgeVSegs]; simp [e₁]
      · split_ifs at h4 with hne
        · simp only [List.mem_singleton] at h4; rw [h4] at hcH hce; dsimp only at hcH hce
          have hcx : c.1 = xPort G e₁.v (portOf G e₁.v k₁) := by
            have hnv : c.1 ≠ (routeS R : ℤ) * (G.pos e₁.v).1 := fun h => hnotV e₁.v (Prod.ext h hcH.1)
            omega
          refine ⟨(xPort G e₁.v (portOf G e₁.v k₁), (routeS R : ℤ) * (G.pos e₁.v).2, yEnd G e₁.v (portOf G e₁.v k₁)),
                  ?_, hcx, by dsimp only; omega, by dsimp only; unfold yEnd; omega⟩
          dsimp only [edgeVSegs]; simp [e₁]
        · cases h4
    rcases hOnV1 with ⟨sV', hsV', hcV'⟩
    exact (vSegs_disjoint G hdeg hsV' hsV hcV' hcV).1

/-! ### 2. `expandCoarse` Last-Element, Parity, and Chain-Step Lemmas -/

lemma isChainStep_append_ne_nil {p q : Point} (l₁ l₂ : List Point) (hl₁ : l₁ ≠ []) :
    isChainStep p q (l₁ ++ l₂) ↔ isChainStep p q l₁ ∨ isChainStep p q (l₁.getLast hl₁ :: l₂) := by
  have h1 := List.dropLast_append_getLast hl₁
  conv_lhs => rw [← h1, List.append_assoc, List.singleton_append]
  rw [isChainStep_append_cons, h1]

lemma expandCoarse_ne_nil (isCross : Point → Bool) (bumpStep : Option (Point × Point))
    {c₁ c₂ : Point} (tl : List Point) :
    expandCoarse isCross bumpStep (c₁ :: c₂ :: tl) ≠ [] := by
  simp only [expandCoarse]
  exact List.append_ne_nil_of_left_ne_nil (expandStep_ne_nil _ _ _ _) _

lemma expandCoarse_getLast (isCross : Point → Bool) (bumpStep : Option (Point × Point))
    (l : List Point) (hl : 2 ≤ l.length)
    (hlast_nc : isCross (l.getLast (by intro h; rw [h] at hl; simp at hl)) = false)
    (hbump : ∀ b1 b2, bumpStep = some (b1, b2) → isCross b1 = false ∧ isCross b2 = false) :
    (expandCoarse isCross bumpStep l).getLast (by
      cases l with
      | nil => simp at hl
      | cons a tl =>
          cases tl with
          | nil => simp at hl
          | cons b tl' => exact expandCoarse_ne_nil _ _ _) =
      ptScale 13 (l.getLast (by intro h; rw [h] at hl; simp at hl)) := by
  induction l with
  | nil => simp at hl
  | cons c₁ tl ih =>
      cases tl with
      | nil => simp at hl
      | cons c₂ tl' =>
          cases tl' with
          | nil =>
              have hnc2 : isCross c₂ = false := by simpa using hlast_nc
              cases bumpStep with
              | none =>
                  have hEq : expandCoarse isCross none [c₁, c₂] = expandStep isCross c₁ c₂ false := by
                    simp [expandCoarse]
                  have hgl := List.getLast_congr (expandCoarse_ne_nil isCross none []) (expandStep_ne_nil _ _ _ _) hEq
                  rw [hgl, expandStep_getLast _ _ _ _ (by intro h; cases h)]
                  simp [stepEndPt, hnc2, ptScale]
              | some bp =>
                  have hEq : expandCoarse isCross (some bp) [c₁, c₂] =
                      expandStep isCross c₁ c₂ (decide (c₁ = bp.1 ∧ c₂ = bp.2)) := by
                    simp [expandCoarse]
                  have hgl := List.getLast_congr (expandCoarse_ne_nil isCross (some bp) []) (expandStep_ne_nil _ _ _ _) hEq
                  rw [hgl, expandStep_getLast _ _ _ _ (by
                    intro hb; simp only [decide_eq_true_eq] at hb
                    rcases hb with ⟨rfl, rfl⟩; exact hbump _ _ rfl)]
                  simp [stepEndPt, hnc2, ptScale]
          | cons c₃ tl'' =>
              have hne : expandCoarse isCross bumpStep (c₂ :: c₃ :: tl'') ≠ [] :=
                expandCoarse_ne_nil _ _ _
              cases bumpStep with
              | none =>
                  have hEq : expandCoarse isCross none (c₁ :: c₂ :: c₃ :: tl'') =
                      expandStep isCross c₁ c₂ false ++ expandCoarse isCross none (c₂ :: c₃ :: tl'') := rfl
                  have hgl := List.getLast_congr (expandCoarse_ne_nil isCross none (c₃ :: tl''))
                    (List.append_ne_nil_of_right_ne_nil _ hne) hEq
                  rw [hgl, List.getLast_append_of_ne_nil _ hne]
                  have hih := ih (by simp) (by simpa using hlast_nc)
                  simpa using hih
              | some bp =>
                  have hEq : expandCoarse isCross (some bp) (c₁ :: c₂ :: c₃ :: tl'') =
                      expandStep isCross c₁ c₂ (decide (c₁ = bp.1 ∧ c₂ = bp.2)) ++
                      expandCoarse isCross (some bp) (c₂ :: c₃ :: tl'') := rfl
                  have hgl := List.getLast_congr (expandCoarse_ne_nil isCross (some bp) (c₃ :: tl''))
                    (List.append_ne_nil_of_right_ne_nil _ hne) hEq
                  rw [hgl, List.getLast_append_of_ne_nil _ hne]
                  have hih := ih (by simp) (by simpa using hlast_nc)
                  simpa using hih

/-- Adding a `bumpStep = some (b1, b2)` that appears ONCE in a `Nodup` list `l` (with non-crossing endpoints)
    increases `(expandCoarse isCross bumpStep l).length` by **EXACTLY 1**! -/
lemma expandCoarse_length_bump_succ (isCross : Point → Bool) (b1 b2 : Point)
    (hb1 : isCross b1 = false) (hb2 : isCross b2 = false)
    (l : List Point) (hnd : l.Nodup) (hst : isDirStep b1 b2 l) :
    (expandCoarse isCross (some (b1, b2)) l).length = (expandCoarse isCross none l).length + 1 := by
  have hlen_none : ∀ (l' : List Point), ¬ isDirStep b1 b2 l' →
      (expandCoarse isCross (some (b1, b2)) l').length = (expandCoarse isCross none l').length := by
    intro l'; induction l' with
    | nil => intro _; simp [expandCoarse]
    | cons a tl ih =>
        cases tl with
        | nil => intro _; simp [expandCoarse]
        | cons b tl' =>
            intro hnot
            simp only [isDirStep, not_or] at hnot
            have hdec : decide (a = b1 ∧ b = b2) = false := decide_eq_false (fun ⟨h1, h2⟩ => hnot.1 ⟨h1.symm, h2.symm⟩)
            simp only [expandCoarse, List.length_append, hdec]
            rw [ih hnot.2]
  have hstep_bump : (expandStep isCross b1 b2 true).length = (expandStep isCross b1 b2 false).length + 1 := by
    simp [expandStep, hb1, hb2]
  induction l with
  | nil => cases hst
  | cons a tl ih =>
      cases tl with
      | nil => cases hst
      | cons b tl' =>
          obtain ⟨ha_notmem, hnd_tl⟩ := List.nodup_cons.mp hnd
          simp only [isDirStep] at hst
          rcases hst with ⟨rfl, rfl⟩ | hrec
          · have hnot_tail : ¬ isDirStep b1 b2 (b2 :: tl') := by
              intro h; rw [isDirStep_iff_getElem] at h
              rcases h with ⟨i, hi, hp, _⟩
              exact ha_notmem (hp ▸ List.getElem_mem (by omega))
            simp only [expandCoarse, List.length_append, and_self, decide_true]
            rw [hstep_bump, hlen_none (b2 :: tl') hnot_tail]; omega
          · have hne : ¬ (a = b1 ∧ b = b2) := by
              rintro ⟨rfl, rfl⟩
              rw [isDirStep_iff_getElem] at hrec
              rcases hrec with ⟨i, hi, hp, _⟩
              exact ha_notmem (hp ▸ List.getElem_mem (by omega))
            have hdec : decide (a = b1 ∧ b = b2) = false := decide_eq_false hne
            simp only [expandCoarse, List.length_append, hdec]
            rw [ih hnd_tl hrec]; omega

/-- General chain-step decomposition of `prev :: expandCoarse isCross bumpStep (c₁ :: c₂ :: tl)`:
    every consecutive step is EITHER `triAdj` OR the crossing jump `(stepEndPt prevC c, stepStartPt c nextC)`
    for some internal triple `(prevC, c, nextC)` with `isCross c = true`!
    AND conversely, EVERY internal triple `(c₁, c₂, c₃)` with `isCross c₂ = true` emits the crossing jump! -/
lemma expandCoarse_chain_steps (isCross : Point → Bool) (bumpStep : Option (Point × Point))
    (hbump : ∀ b1 b2, bumpStep = some (b1, b2) → isCross b1 = false ∧ isCross b2 = false ∧ b2.1 = b1.1 ∧ b2.2 = b1.2 + 1) :
    ∀ (l : List Point) (prev : Point),
      (∀ c₁ c₂, isDirStep c₁ c₂ l →
        (c₂.1 - c₁.1 = 1 ∧ c₂.2 - c₁.2 = 0) ∨ (c₂.1 - c₁.1 = -1 ∧ c₂.2 - c₁.2 = 0) ∨
        (c₂.1 - c₁.1 = 0 ∧ c₂.2 - c₁.2 = 1) ∨ (c₂.1 - c₁.1 = 0 ∧ c₂.2 - c₁.2 = -1)) →
      (∀ hd tl, l = hd :: tl → isCross hd = false → prev = ptScale 13 hd) →
      (∀ p q : Point, isChainStep p q (prev :: expandCoarse isCross bumpStep l) →
        triAdj p q ∨
        (∃ hd tl, l = hd :: tl ∧ isCross hd = true ∧
          ∃ c₂ tl', tl = c₂ :: tl' ∧ ((p = prev ∧ q = stepStartPt isCross hd c₂) ∨ (p = stepStartPt isCross hd c₂ ∧ q = prev))) ∨
        (∃ c₁ c₂ c₃, isDirStep c₁ c₂ l ∧ isDirStep c₂ c₃ l ∧ isCross c₂ = true ∧
          ((p = stepEndPt isCross c₁ c₂ ∧ q = stepStartPt isCross c₂ c₃) ∨
           (p = stepStartPt isCross c₂ c₃ ∧ q = stepEndPt isCross c₁ c₂)))) := by
  intro l
  induction l with
  | nil => intro prev _ _ p q h; cases h
  | cons c₁ tl ih =>
      intro prev hunit hprev p q hst
      cases tl with
      | nil => cases hst
      | cons c₂ tl' =>
          have hu12 := hunit c₁ c₂ (Or.inl ⟨rfl, rfl⟩)
          let addB := match bumpStep with | some (b1, b2) => decide (c₁ = b1 ∧ c₂ = b2) | none => false
          have hb12 : addB = true → isCross c₁ = false ∧ isCross c₂ = false ∧ c₂.1 = c₁.1 ∧ c₂.2 = c₁.2 + 1 := by
            intro h; dsimp only [addB] at h
            cases hbp : bumpStep with
            | none => rw [hbp] at h; cases h
            | some bp =>
                rw [hbp] at h; simp only [decide_eq_true_eq] at h
                rcases h with ⟨rfl, rfl⟩; exact hbump _ _ hbp
          have hrew : prev :: expandCoarse isCross bumpStep (c₁ :: c₂ :: tl') =
              (prev :: expandStep isCross c₁ c₂ addB) ++ expandCoarse isCross bumpStep (c₂ :: tl') := rfl
          rw [hrew] at hst
          have hgl : (prev :: expandStep isCross c₁ c₂ addB).getLast (List.cons_ne_nil _ _) = stepEndPt isCross c₁ c₂ := by
            rw [List.getLast_cons (expandStep_ne_nil _ _ _ _)]
            exact expandStep_getLast isCross c₁ c₂ addB (fun h => ⟨(hb12 h).1, (hb12 h).2.1⟩)
          have hsplit : isChainStep p q (prev :: expandStep isCross c₁ c₂ addB) ∨
              isChainStep p q (stepEndPt isCross c₁ c₂ :: expandCoarse isCross bumpStep (c₂ :: tl')) := by
            rw [isChainStep_append_ne_nil _ _ (List.cons_ne_nil _ _), hgl] at hst
            exact hst
          rcases hsplit with h1 | h2
          · rcases expandStep_chain_steps isCross c₁ c₂ prev addB hu12 (fun hc => hprev c₁ (c₂ :: tl') rfl hc) hb12 p q h1 with hadj | ⟨hc1, hpair⟩
            · exact Or.inl hadj
            · exact Or.inr (Or.inl ⟨c₁, c₂ :: tl', rfl, hc1, c₂, tl', rfl, hpair⟩)
          · have hih := ih (stepEndPt isCross c₁ c₂)
              (fun a b hab => hunit a b (Or.inr hab))
              (fun hd tl0 hEq hnc => by injection hEq with hhd _; subst hhd; simp [stepEndPt, hnc, ptScale])
              p q h2
            rcases hih with hadj | ⟨hd, tl0, hEq, hc2, c₃, tl'', htl0, hpair⟩ | ⟨a, b, c, hab, hbc, hcb, hpair⟩
            · exact Or.inl hadj
            · injection hEq with hhd htl; subst hhd; subst htl; subst htl0
              exact Or.inr (Or.inr ⟨c₁, c₂, c₃, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), hc2, hpair⟩)
            · exact Or.inr (Or.inr ⟨a, b, c, Or.inr hab, Or.inr hbc, hcb, hpair⟩)

lemma expandCoarse_emits_cross_step (isCross : Point → Bool) (bumpStep : Option (Point × Point))
    (hbump : ∀ b1 b2, bumpStep = some (b1, b2) → isCross b1 = false ∧ isCross b2 = false) :
    ∀ (l : List Point) (prev : Point) (c₁ c₂ c₃ : Point),
      l.Nodup → isDirStep c₁ c₂ l → isDirStep c₂ c₃ l → isCross c₂ = true →
      isChainStep (stepEndPt isCross c₁ c₂) (stepStartPt isCross c₂ c₃) (prev :: expandCoarse isCross bumpStep l) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ _ h; cases h
  | cons a tl ih =>
      intro prev c₁ c₂ c₃ hnd h12 h23 hc2
      cases tl with
      | nil => cases h12
      | cons b tl' =>
          obtain ⟨ha_notmem, hnd_tl⟩ := List.nodup_cons.mp hnd
          let addB := match bumpStep with | some (b1, b2) => decide (a = b1 ∧ b = b2) | none => false
          have hb12 : addB = true → isCross a = false ∧ isCross b = false := by
            intro h; dsimp only [addB] at h
            cases hbp : bumpStep with
            | none => rw [hbp] at h; cases h
            | some bp => rw [hbp] at h; simp only [decide_eq_true_eq] at h; rcases h with ⟨rfl, rfl⟩; exact hbump _ _ hbp
          have hgl : (prev :: expandStep isCross a b addB).getLast (List.cons_ne_nil _ _) = stepEndPt isCross a b := by
            rw [List.getLast_cons (expandStep_ne_nil _ _ _ _)]
            exact expandStep_getLast isCross a b addB hb12
          simp only [isDirStep] at h12
          rcases h12 with ⟨rfl, rfl⟩ | h12_rec
          · -- `a = c₁, b = c₂`! Since `l.Nodup`, `h23` MUST be the very next step `b :: c₃ :: tl''`!
            cases tl' with
            | nil =>
                simp only [isDirStep] at h23
                rcases h23 with ⟨h1, _⟩ | h2
                · exact absurd (h1.symm ▸ List.mem_cons_self) ha_notmem
                · cases h2
            | cons d tl'' =>
                simp only [isDirStep] at h23
                rcases h23 with ⟨h1, _⟩ | ⟨_, rfl⟩ | hrec
                · exact absurd (h1.symm ▸ List.mem_cons_self) ha_notmem
                · -- `d = c₃`! The step `(stepEndPt c₁ c₂, stepStartPt c₂ c₃)` sits right at the junction!
                  have hhd : ∃ rest, expandCoarse isCross bumpStep (c₂ :: c₃ :: tl'') = stepStartPt isCross c₂ c₃ :: rest := by
                    let addB2 := match bumpStep with | some (b1, b2) => decide (c₂ = b1 ∧ c₃ = b2) | none => false
                    have hab2 : addB2 = false := by
                      cases h2 : addB2
                      · rfl
                      · exfalso; dsimp only [addB2] at h2
                        cases hbp : bumpStep with
                        | none => rw [hbp] at h2; cases h2
                        | some bp => rw [hbp] at h2; simp only [decide_eq_true_eq] at h2; rcases h2 with ⟨rfl, rfl⟩
                                     have := (hbump _ _ hbp).1; rw [hc2] at this; cases this
                    have hhead : ∃ r0, expandStep isCross c₂ c₃ false = stepStartPt isCross c₂ c₃ :: r0 := by
                      cases hc3 : isCross c₃
                      · refine ⟨((List.range 9).map fun (t : ℕ) =>
                            (13 * c₂.1 + (5 + (t : ℤ)) * (c₃.1 - c₂.1),
                             13 * c₂.2 + (5 + (t : ℤ)) * (c₃.2 - c₂.2))).tail, ?_⟩
                        simp [expandStep, stepStartPt, hc2, hc3, List.range_succ_eq_map]
                      · refine ⟨((List.range 4).map fun (t : ℕ) =>
                            (13 * c₂.1 + (5 + (t : ℤ)) * (c₃.1 - c₂.1),
                             13 * c₂.2 + (5 + (t : ℤ)) * (c₃.2 - c₂.2))).tail, ?_⟩
                        simp [expandStep, stepStartPt, hc2, hc3, List.range_succ_eq_map]
                    rcases hhead with ⟨r0, hr0⟩
                    refine ⟨r0 ++ expandCoarse isCross bumpStep (c₃ :: tl''), ?_⟩
                    change expandStep isCross c₂ c₃ addB2 ++ expandCoarse isCross bumpStep (c₃ :: tl'') = _
                    rw [hab2, hr0]; rfl
                  rcases hhd with ⟨rest, hrest⟩
                  change isChainStep _ _ ((prev :: expandStep isCross c₁ c₂ addB) ++ expandCoarse isCross bumpStep (c₂ :: c₃ :: tl''))
                  rw [isChainStep_append_ne_nil _ _ (List.cons_ne_nil _ _), hgl, hrest]
                  exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
                · exfalso
                  obtain ⟨hb_notmem, _⟩ := List.nodup_cons.mp hnd_tl
                  rw [isDirStep_iff_getElem] at hrec
                  rcases hrec with ⟨i, hi, hp, _⟩
                  exact hb_notmem (hp ▸ List.getElem_mem (by omega))
          · -- Recurse into `b :: tl'`!
            have h23_rec : isDirStep c₂ c₃ (b :: tl') := by
              simp only [isDirStep] at h23
              rcases h23 with ⟨h1, _⟩ | hrec
              · exfalso
                rw [isDirStep_iff_getElem] at h12_rec
                rcases h12_rec with ⟨i, hi, _, hq⟩
                exact ha_notmem (h1 ▸ hq ▸ List.getElem_mem hi)
              · exact hrec
            have hih := ih (stepEndPt isCross a b) c₁ c₂ c₃ hnd_tl h12_rec h23_rec hc2
            change isChainStep _ _ ((prev :: expandStep isCross a b addB) ++ expandCoarse isCross bumpStep (b :: tl'))
            rw [isChainStep_append_ne_nil _ _ (List.cons_ne_nil _ _), hgl]
            exact Or.inr hih

/-! ### 3. Fine Interior Points of Edge `k` & `PathGraph` Construction -/

/-- Guaranteed-crossing-free bump step `(xPort e.u pu, Yu) → (xPort e.u pu, Yu + 1)` of edge `k`. -/
def edgeBumpStep {R : ℕ} (G : GridSignedHeis R) (k : Fin G.ham.edges.length) : Point × Point :=
  let e := G.ham.edges[k.val]
  let pu := portOf G e.u k
  let xpu := xPort G e.u pu
  let Yu := (routeS R : ℤ) * (G.pos e.u).2
  ((xpu, Yu), (xpu, Yu + 1))

/-- Choice of `bumpStep` for edge `k`: `none` if unbumped interior list already has even length,
    else `some (edgeBumpStep G k)`! -/
def edgeBumpOpt {R : ℕ} (G : GridSignedHeis R) (k : Fin G.ham.edges.length) : Option (Point × Point) :=
  if Even (expandCoarse (isCrossPt G) none (edgeCoarsePath G k)).dropLast.length
  then none
  else some (edgeBumpStep G k)

/-- Full fine expansion of edge `k` (excluding `13 • coarseV e.u`, ending at `13 • coarseV e.v`). -/
def edgeFineFull {R : ℕ} (G : GridSignedHeis R) (k : Fin G.ham.edges.length) : List Point :=
  expandCoarse (isCrossPt G) (edgeBumpOpt G k) (edgeCoarsePath G k)

/-- Strictly interior fine points of edge `k` (even length, disjoint across all `k` and all `13 • coarseV w`). -/
def fineInteriorPts {R : ℕ} (G : GridSignedHeis R) (k : Fin G.ham.edges.length) : List Point :=
  (edgeFineFull G k).dropLast

lemma edgeBumpOpt_props {R : ℕ} (G : GridSignedHeis R) (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3)
    (k : Fin G.ham.edges.length) :
    ∀ b1 b2, edgeBumpOpt G k = some (b1, b2) →
      isCrossPt G b1 = false ∧ isCrossPt G b2 = false ∧ b2.1 = b1.1 ∧ b2.2 = b1.2 + 1 ∧
      (b1, b2) = edgeBumpStep G k := by
  intro b1 b2 h
  unfold edgeBumpOpt at h
  split_ifs at h with hev
  injection h with heq
  have hbp := bump_step_not_cross G hdeg k
  dsimp only [edgeBumpStep] at heq
  have h1 : b1 = (xPort G G.ham.edges[k.val].u (portOf G G.ham.edges[k.val].u k), (routeS R : ℤ) * (G.pos G.ham.edges[k.val].u).2) :=
    congrArg Prod.fst heq.symm
  have h2 : b2 = (xPort G G.ham.edges[k.val].u (portOf G G.ham.edges[k.val].u k), (routeS R : ℤ) * (G.pos G.ham.edges[k.val].u).2 + 1) :=
    congrArg Prod.snd heq.symm
  refine ⟨h1 ▸ hbp.1, h2 ▸ hbp.2, by rw [h1, h2], by rw [h1, h2], heq.symm⟩

lemma edgeCoarsePath_len_ge_two {R : ℕ} (G : GridSignedHeis R) (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3)
    (k : Fin G.ham.edges.length) : 2 ≤ (edgeCoarsePath G k).length := by
  have hlast := (edgeCoarsePath_props G hdeg k).2.1
  have hS := routeS_bounds R
  cases htail : edgeCoarseTail G k with
  | nil =>
      exfalso
      have h1 : (edgeCoarsePath G k).getLast (List.cons_ne_nil _ _) = coarseV G G.ham.edges[k.val].u := by
        simp [edgeCoarsePath, htail]
      rw [h1] at hlast
      have hx := mul_left_cancel₀ hS.2.2.2.ne' (congrArg Prod.fst hlast)
      have hy := mul_left_cancel₀ hS.2.2.2.ne' (congrArg Prod.snd hlast)
      exact G.ham.edges[k.val].hne (G.pos_inj (Prod.ext hx hy))
  | cons hd tl =>
      simp [edgeCoarsePath, htail]

lemma edgeFineFull_eq_append_end {R : ℕ} (G : GridSignedHeis R) (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3)
    (k : Fin G.ham.edges.length) :
    edgeFineFull G k = fineInteriorPts G k ++ [ptScale 13 (coarseV G G.ham.edges[k.val].v)] := by
  have hlen2 := edgeCoarsePath_len_ge_two G hdeg k
  have hlast := (edgeCoarsePath_props G hdeg k).2.1
  have hne : edgeFineFull G k ≠ [] := by
    unfold edgeFineFull
    cases hp : edgeCoarsePath G k with
    | nil => rw [hp] at hlen2; simp at hlen2
    | cons c₁ tl =>
        cases tl with
        | nil => rw [hp] at hlen2; simp at hlen2
        | cons c₂ tl' => exact expandCoarse_ne_nil _ _ _
  have hgl : (edgeFineFull G k).getLast hne = ptScale 13 (coarseV G G.ham.edges[k.val].v) := by
    unfold edgeFineFull
    have h1 := expandCoarse_getLast (isCrossPt G) (edgeBumpOpt G k) (edgeCoarsePath G k) hlen2
      (by rw [hlast]; exact coarseV_not_cross G hdeg _)
      (fun b1 b2 h => ⟨(edgeBumpOpt_props G hdeg k b1 b2 h).1, (edgeBumpOpt_props G hdeg k b1 b2 h).2.1⟩)
    exact h1.trans (congrArg (ptScale 13) hlast)
  unfold fineInteriorPts
  have hdl := List.dropLast_append_getLast hne
  rw [hgl] at hdl; exact hdl.symm

lemma fineInteriorPts_even {R : ℕ} (G : GridSignedHeis R) (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3)
    (k : Fin G.ham.edges.length) : Even (fineInteriorPts G k).length := by
  unfold fineInteriorPts edgeFineFull edgeBumpOpt
  split_ifs with hev
  · exact hev
  · have hprops := edgeCoarsePath_props G hdeg k
    have hbp := bump_step_not_cross G hdeg k
    have hsucc := expandCoarse_length_bump_succ (isCrossPt G)
      (edgeBumpStep G k).1 (edgeBumpStep G k).2 hbp.1 hbp.2 (edgeCoarsePath G k) hprops.1 hprops.2.2.2
    have hlen2 := edgeCoarsePath_len_ge_two G hdeg k
    have hpos : 0 < (expandCoarse (isCrossPt G) none (edgeCoarsePath G k)).length := by
      cases hp : edgeCoarsePath G k with
      | nil => rw [hp] at hlen2; simp at hlen2
      | cons c₁ tl =>
          cases tl with
          | nil => rw [hp] at hlen2; simp at hlen2
          | cons c₂ tl' => exact List.length_pos_of_ne_nil (expandCoarse_ne_nil _ _ _)
    rw [List.length_dropLast, hsucc]
    rw [List.length_dropLast] at hev
    rw [Nat.even_iff] at hev ⊢; omega

lemma fineInteriorPts_len_le {R : ℕ} (G : GridSignedHeis R) (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3)
    (k : Fin G.ham.edges.length) :
    (fineInteriorPts G k).length + 1 ≤ 3 ^ (routeSubdivRounds R) := by
  have h1 : (fineInteriorPts G k).length + 1 = (edgeFineFull G k).length := by
    have := congrArg List.length (edgeFineFull_eq_append_end G hdeg k)
    simp at this; omega
  have h2 : (edgeFineFull G k).length ≤ 14 * (edgeCoarsePath G k).length :=
    expandCoarse_length_le _ _ _
  have h3 := (edgeCoarsePath_props G hdeg k).2.2.1
  have h4 : 14 * (routeCoarseMax R + 1) + 2 ≤ 3 ^ (routeSubdivRounds R) :=
    Nat.le_pow_clog (by decide : 1 < 3) _
  omega

set_option maxHeartbeats 2400000 in
/-- Mod-13 classification of any point `q ∈ fineInteriorPts G k`! -/
lemma fineInteriorPts_mem_classify {R : ℕ} (G : GridSignedHeis R) (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3)
    (k : Fin G.ham.edges.length) {q : Point} (hq : q ∈ fineInteriorPts G k) :
    (∃ c₁ c₂ : Point, isDirStep c₁ c₂ (edgeCoarsePath G k) ∧ isCrossPt G c₂ = false ∧
      (∀ w : Fin G.N, c₂ ≠ coarseV G w) ∧ q = ptScale 13 c₂) ∨
    (∃ c₁ c₂ : Point, isDirStep c₁ c₂ (edgeCoarsePath G k) ∧
      ∃ m : ℤ, (if isCrossPt G c₁ then 5 else 1) ≤ m ∧ m ≤ (if isCrossPt G c₂ then 8 else 12) ∧
        q = (13 * c₁.1 + m * (c₂.1 - c₁.1), 13 * c₁.2 + m * (c₂.2 - c₁.2))) ∨
    (edgeBumpOpt G k = some (edgeBumpStep G k) ∧
      q = (13 * (edgeBumpStep G k).1.1 - 1, 13 * (edgeBumpStep G k).1.2 + 7)) := by
  have hq_full : q ∈ edgeFineFull G k := by
    rw [edgeFineFull_eq_append_end G hdeg k]; exact List.mem_append_left _ hq
  rw [edgeFineFull, expandCoarse_mem_iff] at hq_full
  rcases hq_full with ⟨c₁, c₂, hst, hq_step⟩
  have hseg := edgeCoarsePath_step_mem_seg G hdeg k hst
  have hunit : (c₂.1 - c₁.1 = 1 ∧ c₂.2 - c₁.2 = 0) ∨ (c₂.1 - c₁.1 = -1 ∧ c₂.2 - c₁.2 = 0) ∨
      (c₂.1 - c₁.1 = 0 ∧ c₂.2 - c₁.2 = 1) ∨ (c₂.1 - c₁.1 = 0 ∧ c₂.2 - c₁.2 = -1) := by
    rcases hseg with ⟨h1 | h1, h2, _⟩ | ⟨h1, h2 | h2, _⟩ <;> omega
  have hbm : (match edgeBumpOpt G k with | some (b1, b2) => decide (c₁ = b1 ∧ c₂ = b2) | none => false) = true →
      isCrossPt G c₁ = false ∧ isCrossPt G c₂ = false ∧ c₂.1 = c₁.1 ∧ c₂.2 = c₁.2 + 1 := by
    intro h
    cases hopt : edgeBumpOpt G k with
    | none => rw [hopt] at h; cases h
    | some bp =>
        rw [hopt] at h; simp only [decide_eq_true_eq] at h
        rcases h with ⟨rfl, rfl⟩
        have hp := edgeBumpOpt_props G hdeg k bp.1 bp.2 hopt
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  rcases expandStep_mem_classify (isCrossPt G) c₁ c₂ _ hunit hbm q hq_step with ⟨hq13, hnc2⟩ | ⟨m, hmlo, hmhi, hqm⟩ | ⟨hb, hqb⟩
  · -- Class 0: `q = 13 • c₂` with `isCrossPt G c₂ = false`!
    -- Must show `∀ w, c₂ ≠ coarseV G w`!
    -- Wait: by `coarsePath_no_foreign_vertex`, if `c₂ = coarseV G w`, then `w = e.u` or `w = e.v`!
    -- `c₂ ≠ coarseV G e.u` because `isDirStep c₁ c₂ (coarseV e.u :: tail)` implies `c₂ ∈ tail`, contradicting `Nodup`!
    -- `c₂ ≠ coarseV G e.v` because `q ∈ dropLast (edgeFineFull G k)` — wait: could `13 • coarseV e.v` ALSO appear earlier?
    -- NO! Because in `edgeFineFull G k`, `13 • coarseV e.v` ONLY appears from a step ending at `coarseV e.v` (mod 13 = (0,0)),
    -- which occurs ONLY at the very last step of `edgeCoarsePath G k` (since `edgeCoarsePath G k` is `Nodup`!)!
    -- Let's verify `q ≠ 13 • coarseV G e.v` directly via `edgeFineFull_nodup`? Wait: we haven't proved `Nodup` yet!
    -- Even better: prove `c₂ ≠ coarseV G e.v` directly from `hq : q ∈ dropLast` using `edgeFineFull` length / last-step!
    -- Wait: if `c₂ = coarseV G e.v`, then `c₁ → c₂` IS the VERY LAST step of `edgeCoarsePath G k` (by `Nodup` + `getLast = coarseV e.v`)!
    -- Let's check: does `q ∈ dropLast` prevent `q = 13 • coarseV G e.v`?
    -- YES, PROVIDED `(edgeFineFull G k)` has `13 • coarseV G e.v` ONLY at the very end!
    -- Let's check directly: for ANY `l` with `l.Nodup` and `l.getLast = v`, the last element `13 • v` appears ONLY in the last step's last entry!
    -- Wait: we can prove `(edgeFineFull G k).Nodup` FIRST (without needing `∀ w, c₂ ≠ coarseV G w`), AND THEN `q ∈ dropLast → q ≠ getLast` gives `c₂ ≠ coarseV G e.v` in ONE LINE!!
    -- For right now, check `c₂ ≠ coarseV G e.u`:
    have hnd := (edgeCoarsePath_props G hdeg k).1
    have hlast := (edgeCoarsePath_props G hdeg k).2.1
    have hnot_u : c₂ ≠ coarseV G G.ham.edges[k.val].u := by
      intro heq
      rw [isDirStep_iff_getElem] at hst
      rcases hst with ⟨i, hi, _, hc2⟩
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have h0 : (edgeCoarsePath G k)[0]'(by omega) = coarseV G G.ham.edges[k.val].u := rfl
      have := hinj (a₁ := ⟨i + 1, hi⟩) (a₂ := ⟨0, by omega⟩) (hc2.trans (heq.trans h0.symm))
      exact Nat.succ_ne_zero i (congrArg Fin.val this)
    -- And `c₂ ≠ coarseV G e.v`: prove `q ≠ ptScale 13 (coarseV G e.v)` by proving `∀ a b, isDirStep a b l → b = l.getLast → ...`!
    -- Specifically, `edgeFineFull G k = expandCoarse ... (edgeCoarsePath G k)`:
    -- Let's split `edgeCoarsePath G k` as `init ++ [prevLast, coarseV e.v]`!
    -- Every step in `init ++ [prevLast]` has `c₂' ≠ coarseV e.v` (by `Nodup`!), so its `expandStep` NEVER contains `13 • coarseV e.v` (mod-13 `(0,0)` only hits `13 • c₂'`!).
    -- And in the final step `prevLast → coarseV e.v`, `expandStep` is `Nodup` and ends with `13 • coarseV e.v`!
    -- Hence `13 • coarseV e.v ∉ (edgeFineFull G k).dropLast`!
    have hnot_v : c₂ ≠ coarseV G G.ham.edges[k.val].v := by
      intro heq
      have hq_eq : q = ptScale 13 (coarseV G G.ham.edges[k.val].v) := by
        rw [hq13, heq]; rfl
      -- Show `ptScale 13 (coarseV G e.v) ∉ (edgeFineFull G k).dropLast`!
      have hnot_drop : ∀ (l : List Point) (hl : 2 ≤ l.length),
          l.Nodup →
          (∀ a b, isDirStep a b l →
            (b.1 - a.1 = 1 ∧ b.2 - a.2 = 0) ∨ (b.1 - a.1 = -1 ∧ b.2 - a.2 = 0) ∨
            (b.1 - a.1 = 0 ∧ b.2 - a.2 = 1) ∨ (b.1 - a.1 = 0 ∧ b.2 - a.2 = -1)) →
          isCrossPt G (l.getLast (by intro h; rw [h] at hl; simp at hl)) = false →
          (∀ b1 b2, edgeBumpOpt G k = some (b1, b2) →
            isCrossPt G b1 = false ∧ isCrossPt G b2 = false ∧ b2.1 = b1.1 ∧ b2.2 = b1.2 + 1) →
          ptScale 13 (l.getLast (by intro h; rw [h] at hl; simp at hl)) ∉
            (expandCoarse (isCrossPt G) (edgeBumpOpt G k) l).dropLast := by
        intro l; induction l with
        | nil => intro hl; simp at hl
        | cons a tl ih =>
            intro hl hnd' hu' hnc' hbo'
            cases tl with
            | nil => simp at hl
            | cons b tl' =>
                cases tl' with
                | nil =>
                    -- Single step `[a, b]`: `expandStep` is `Nodup` and ends at `13 • b`!
                    have hab_u := hu' a b (Or.inl ⟨rfl, rfl⟩)
                    set addB : Bool := match edgeBumpOpt G k with | some (b1, b2) => decide (a = b1 ∧ b = b2) | none => false
                    have hab_b : addB = true →
                        isCrossPt G a = false ∧ isCrossPt G b = false ∧ b.1 = a.1 ∧ b.2 = a.2 + 1 := by
                      intro h; dsimp only [addB] at h; cases ho : edgeBumpOpt G k with
                      | none => rw [ho] at h; cases h
                      | some bp => rw [ho] at h; simp only [decide_eq_true_eq] at h; rcases h with ⟨rfl, rfl⟩; exact hbo' _ _ ho
                    have hstep_nd := expandStep_nodup (isCrossPt G) a b addB hab_u hab_b
                    have hstep_ne := expandStep_ne_nil (isCrossPt G) a b addB
                    have hstep_gl : (expandStep (isCrossPt G) a b addB).getLast hstep_ne = ptScale 13 b := by
                      rw [expandStep_getLast _ _ _ _ (fun h => ⟨(hab_b h).1, (hab_b h).2.1⟩)]
                      simp [stepEndPt, (by simpa using hnc' : isCrossPt G b = false), ptScale]
                    have hEq : expandCoarse (isCrossPt G) (edgeBumpOpt G k) [a, b] =
                        (expandStep (isCrossPt G) a b addB).dropLast ++ [ptScale 13 b] := by
                      change expandStep (isCrossPt G) a b addB ++ [] = _
                      rw [List.append_nil]
                      have h1 := List.dropLast_append_getLast hstep_ne
                      rw [hstep_gl] at h1; exact h1.symm
                    have hnd_app : ((expandStep (isCrossPt G) a b addB).dropLast ++ [ptScale 13 b]).Nodup := by
                      have h1 := List.dropLast_append_getLast hstep_ne
                      rw [hstep_gl] at h1; rwa [h1]
                    have hnot := (List.nodup_append.mp hnd_app).2.2
                    intro hmem
                    have hdl : (expandCoarse (isCrossPt G) (edgeBumpOpt G k) [a, b]).dropLast =
                        (expandStep (isCrossPt G) a b addB).dropLast := by
                      rw [hEq, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp
                    rw [hdl] at hmem
                    exact hnot (ptScale 13 b) hmem (ptScale 13 b) (List.mem_singleton_self _) rfl
                | cons d tl'' =>
                    -- Multi-step `a :: b :: d :: tl''`: `dropLast (s1 ++ rest) = s1 ++ rest.dropLast`!
                    have hrest_ne := expandCoarse_ne_nil (isCrossPt G) (edgeBumpOpt G k) tl'' (c₁ := b) (c₂ := d)
                    set addB : Bool := match edgeBumpOpt G k with | some (b1, b2) => decide (a = b1 ∧ b = b2) | none => false
                    have hdl : (expandCoarse (isCrossPt G) (edgeBumpOpt G k) (a :: b :: d :: tl'')).dropLast =
                        expandStep (isCrossPt G) a b addB ++
                        (expandCoarse (isCrossPt G) (edgeBumpOpt G k) (b :: d :: tl'')).dropLast := by
                      change (expandStep (isCrossPt G) a b addB ++
                        expandCoarse (isCrossPt G) (edgeBumpOpt G k) (b :: d :: tl'')).dropLast = _
                      exact List.dropLast_append_of_ne_nil hrest_ne
                    rw [hdl, List.mem_append]
                    rintro (hleft | hright)
                    · -- `13 • last ∈ expandStep a b`: impossible since `b ≠ last` (by `Nodup`) and mod-13!
                      have hab_u := hu' a b (Or.inl ⟨rfl, rfl⟩)
                      have hab_b : addB = true →
                          isCrossPt G a = false ∧ isCrossPt G b = false ∧ b.1 = a.1 ∧ b.2 = a.2 + 1 := by
                        intro h; dsimp only [addB] at h; cases ho : edgeBumpOpt G k with
                        | none => rw [ho] at h; cases h
                        | some bp => rw [ho] at h; simp only [decide_eq_true_eq] at h; rcases h with ⟨rfl, rfl⟩; exact hbo' _ _ ho
                      rcases expandStep_mem_classify (isCrossPt G) a b addB hab_u hab_b _ hleft with ⟨hpt, _⟩ | ⟨m, hmlo, hmhi, hpt⟩ | ⟨_, hpt⟩
                      · -- `13 • last = 13 • b` → `last = b`, contradicting `Nodup` of `b :: d :: tl''`!
                        have hbl : (a :: b :: d :: tl'').getLast (List.cons_ne_nil _ _) = b := by
                          have h1 := congrArg Prod.fst hpt; have h2 := congrArg Prod.snd hpt
                          simp only [ptScale] at h1 h2; exact Prod.ext (by omega) (by omega)
                        have hgl_mem : (b :: d :: tl'').getLast (List.cons_ne_nil _ _) ∈ d :: tl'' := by
                          rw [List.getLast_cons (List.cons_ne_nil _ _)]; exact List.getLast_mem _
                        have hb_not := (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1
                        simp only [List.getLast_cons (List.cons_ne_nil _ _)] at hbl hgl_mem
                        exact hb_not (hbl ▸ hgl_mem)
                      · -- `13 • last = 13 • a + m * unit` with `1 ≤ m ≤ 12`: mod-13 contradiction!
                        have h1 := congrArg Prod.fst hpt; have h2 := congrArg Prod.snd hpt
                        simp only [ptScale] at h1 h2
                        have hm1 : 1 ≤ m := by split_ifs at hmlo <;> omega
                        have hm2 : m ≤ 12 := by split_ifs at hmhi <;> omega
                        rcases hab_u with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
                          simp only [hx, hy, mul_zero, mul_one, mul_neg_one, add_zero] at h1 h2 <;> omega
                      · -- `13 • last = (13 * a.1 - 1, 13 * a.2 + 7)`: mod-13 contradiction!
                        have h1 := congrArg Prod.fst hpt; simp only [ptScale] at h1; omega
                    · have hih := ih (by simp) (List.nodup_cons.mp hnd').2 (fun x y hxy => hu' x y (Or.inr hxy))
                        (by simpa using hnc') hbo'
                      exact hih (by simpa using hright)
      have hbad := hnot_drop (edgeCoarsePath G k) (edgeCoarsePath_len_ge_two G hdeg k) hnd
        (fun a b hab => by rcases edgeCoarsePath_step_mem_seg G hdeg k hab with ⟨h1 | h1, h2, _⟩ | ⟨h1, h2 | h2, _⟩ <;> omega)
        (by rw [hlast]; exact coarseV_not_cross G hdeg _)
        (fun b1 b2 h => let p := edgeBumpOpt_props G hdeg k b1 b2 h; ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩)
      rw [hlast] at hbad
      exact hbad (hq_eq ▸ hq)
    have hnotV : ∀ w : Fin G.N, c₂ ≠ coarseV G w := by
      intro w heq
      have hmem : coarseV G w ∈ edgeCoarsePath G k := by
        rw [← heq]; rw [isDirStep_iff_getElem] at hst; rcases hst with ⟨i, hi, _, h2⟩
        exact h2 ▸ List.getElem_mem hi
      rcases coarsePath_no_foreign_vertex G hdeg k w hmem with rfl | rfl
      · exact hnot_u heq
      · exact hnot_v heq
    exact Or.inl ⟨c₁, c₂, hst, hnc2, hnotV, by rw [hq13]; rfl⟩
  · exact Or.inr (Or.inl ⟨c₁, c₂, hst, m, hmlo, hmhi, hqm⟩)
  · right; right
    cases hopt : edgeBumpOpt G k with
    | none => rw [hopt] at hb; cases hb
    | some bp =>
        rw [hopt] at hb; simp only [decide_eq_true_eq] at hb
        rcases hb with ⟨rfl, rfl⟩
        have hp := edgeBumpOpt_props G hdeg k bp.1 bp.2 hopt
        have hbp_eq : bp = edgeBumpStep G k := hp.2.2.2.2
        exact ⟨congrArg some hbp_eq, hbp_eq ▸ hqb⟩

set_option maxHeartbeats 1600000 in
/-- Two fine interior points of the SAME edge `k` are `Nodup`, AND two fine interior points of
    DIFFERENT edges `k₁ ≠ k₂` are disjoint, AND no fine interior point hits `13 • coarseV G w`! -/
lemma fineInteriorPts_nodup_and_disj {R : ℕ} (G : GridSignedHeis R) (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3) :
    (((List.finRange G.ham.edges.length).map fun k => (G.ham.edges[k.val], fineInteriorPts G k)).flatMap Prod.snd).Nodup ∧
    (∀ (w : Fin G.N) (k : Fin G.ham.edges.length), ptScale 13 (coarseV G w) ∉ fineInteriorPts G k) := by
  -- Helper 1: Recover unique `(k, c₁, c₂)` from any Class-0, Class-H, Class-V, or Class-B point!
  have hS := routeS_bounds R
  have hnot_vertex : ∀ (w : Fin G.N) (k : Fin G.ham.edges.length), ptScale 13 (coarseV G w) ∉ fineInteriorPts G k := by
    intro w k hm
    rcases fineInteriorPts_mem_classify G hdeg k hm with
      ⟨c₁, c₂, _, _, hnotV, hq⟩ | ⟨c₁, c₂, hst, m, hmlo, hmhi, hq⟩ | ⟨_, hq⟩
    · have h1 := congrArg Prod.fst hq; have h2 := congrArg Prod.snd hq
      simp only [ptScale] at h1 h2
      exact hnotV w (Prod.ext (by omega) (by omega))
    · have hseg := edgeCoarsePath_step_mem_seg G hdeg k hst
      have hm1 : 1 ≤ m := by split_ifs at hmlo <;> omega
      have hm2 : m ≤ 12 := by split_ifs at hmhi <;> omega
      have h1 := congrArg Prod.fst hq; have h2 := congrArg Prod.snd hq; simp only [ptScale] at h1 h2
      rcases hseg with ⟨hx | hx, hy, _⟩ | ⟨hx, hy | hy, _⟩ <;>
        simp only [hx, hy, sub_self, mul_zero, mul_one, mul_neg_one, add_zero] at h1 h2 <;> omega
    · have h1 := congrArg Prod.fst hq; simp only [ptScale] at h1; omega
  -- Helper 2: If `q ∈ fineInteriorPts G k₁` AND `q ∈ fineInteriorPts G k₂`, then `k₁ = k₂`!
  have hdisj_k : ∀ {k₁ k₂ : Fin G.ham.edges.length} {q : Point},
      q ∈ fineInteriorPts G k₁ → q ∈ fineInteriorPts G k₂ → k₁ = k₂ := by
    intro k₁ k₂ q h1 h2
    rcases fineInteriorPts_mem_classify G hdeg k₁ h1 with
      ⟨a₁, b₁, hst1, hnc1, hnv1, hq1⟩ | ⟨a₁, b₁, hst1, m₁, hlo1, hhi1, hq1⟩ | ⟨_, hq1⟩ <;>
    rcases fineInteriorPts_mem_classify G hdeg k₂ h2 with
      ⟨a₂, b₂, hst2, hnc2, hnv2, hq2⟩ | ⟨a₂, b₂, hst2, m₂, hlo2, hhi2, hq2⟩ | ⟨_, hq2⟩
    · -- Class 0 vs Class 0: `b₁ = b₂`, non-vertex, non-crossing!
      have hb_eq : b₁ = b₂ := by
        have hx := congrArg Prod.fst (hq1.symm.trans hq2); have hy := congrArg Prod.snd (hq1.symm.trans hq2)
        simp only [ptScale] at hx hy; exact Prod.ext (by omega) (by omega)
      subst hb_eq
      rcases edgeCoarsePath_step_mem_seg G hdeg k₁ hst1 with ⟨_, hy1, s1, hs1, h1y, h1a, h1b⟩ | ⟨hx1, _, s1, hs1, h1x, h1a, h1b⟩ <;>
      rcases edgeCoarsePath_step_mem_seg G hdeg k₂ hst2 with ⟨_, hy2, s2, hs2, h2y, h2a, h2b⟩ | ⟨hx2, _, s2, hs2, h2x, h2a, h2b⟩
      · exact (hSegs_disjoint_nonvertex G hdeg hs1 hs2 (c := b₁) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ hnv1).1
      · rcases hSeg_vSeg_inter_eq_or_cross G hdeg hs1 hs2 (c := b₁) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ hnv1 with h | h
        · exact h
        · rw [h] at hnc1; cases hnc1
      · rcases hSeg_vSeg_inter_eq_or_cross G hdeg hs2 hs1 (c := b₁) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ hnv1 with h | h
        · exact h.symm
        · rw [h] at hnc1; cases hnc1
      · exact (vSegs_disjoint G hdeg hs1 hs2 (c := b₁) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩).1
    · -- Class 0 vs Class H/V: mod-13 contradiction!
      exfalso
      have hseg2 := edgeCoarsePath_step_mem_seg G hdeg k₂ hst2
      have hm1 : 1 ≤ m₂ := by split_ifs at hlo2 <;> omega
      have hm2 : m₂ ≤ 12 := by split_ifs at hhi2 <;> omega
      have hx := congrArg Prod.fst (hq1.symm.trans hq2); have hy := congrArg Prod.snd (hq1.symm.trans hq2)
      simp only [ptScale] at hx hy
      rcases hseg2 with ⟨h | h, hy2, _⟩ | ⟨hx2, h | h, _⟩
      · simp only [h, hy2, sub_self, mul_zero, mul_one, add_zero] at hx hy; omega
      · simp only [h, hy2, sub_self, mul_zero, mul_neg_one, add_zero] at hx hy; omega
      · simp only [hx2, h, sub_self, mul_zero, mul_one, add_zero] at hx hy; omega
      · simp only [hx2, h, sub_self, mul_zero, mul_neg_one, add_zero] at hx hy; omega
    · -- Class 0 vs Class B: mod-13 contradiction!
      exfalso; have hx := congrArg Prod.fst (hq1.symm.trans hq2); simp only [ptScale] at hx; omega
    · -- Class H/V vs Class 0: mod-13 contradiction!
      exfalso
      have hseg1 := edgeCoarsePath_step_mem_seg G hdeg k₁ hst1
      have hm1 : 1 ≤ m₁ := by split_ifs at hlo1 <;> omega
      have hm2 : m₁ ≤ 12 := by split_ifs at hhi1 <;> omega
      have hx := congrArg Prod.fst (hq1.symm.trans hq2); have hy := congrArg Prod.snd (hq1.symm.trans hq2)
      simp only [ptScale] at hx hy
      rcases hseg1 with ⟨h | h, hy1, _⟩ | ⟨hx1, h | h, _⟩
      · simp only [h, hy1, sub_self, mul_zero, mul_one, add_zero] at hx hy; omega
      · simp only [h, hy1, sub_self, mul_zero, mul_neg_one, add_zero] at hx hy; omega
      · simp only [hx1, h, sub_self, mul_zero, mul_one, add_zero] at hx hy; omega
      · simp only [hx1, h, sub_self, mul_zero, mul_neg_one, add_zero] at hx hy; omega
    · -- Class H/V vs Class H/V: same orientation by mod-13, same unit step!
      have hseg1 := edgeCoarsePath_step_mem_seg G hdeg k₁ hst1
      have hseg2 := edgeCoarsePath_step_mem_seg G hdeg k₂ hst2
      have hm1a : 1 ≤ m₁ := by split_ifs at hlo1 <;> omega
      have hm1b : m₁ ≤ 12 := by split_ifs at hhi1 <;> omega
      have hm2a : 1 ≤ m₂ := by split_ifs at hlo2 <;> omega
      have hm2b : m₂ ≤ 12 := by split_ifs at hhi2 <;> omega
      have hx := congrArg Prod.fst (hq1.symm.trans hq2); have hy := congrArg Prod.snd (hq1.symm.trans hq2)
      dsimp only at hx hy
      rcases hseg1 with ⟨h1x, h1y, s1, hs1, h1sy, h1a, h1b⟩ | ⟨h1x, h1y, s1, hs1, h1sx, h1a, h1b⟩ <;>
      rcases hseg2 with ⟨h2x, h2y, s2, hs2, h2sy, h2a, h2b⟩ | ⟨h2x, h2y, s2, hs2, h2sx, h2a, h2b⟩
      · -- Both H: `{a₁, b₁} = {a₂, b₂}`! At least one of `a₁, b₁` is NOT `coarseV G w` (since `S ≥ 16`!).
        have hset : min a₁.1 b₁.1 = min a₂.1 b₂.1 ∧ max a₁.1 b₁.1 = max a₂.1 b₂.1 ∧ a₁.2 = a₂.2 := by
          rcases h1x with h1x | h1x <;> rcases h2x with h2x | h2x <;>
            simp only [h1x, h1y, h2x, h2y, sub_self, mul_zero, mul_one, mul_neg_one, add_zero] at hx hy <;> omega
        have hnv : (∀ w : Fin G.N, a₁ ≠ coarseV G w) ∨ (∀ w : Fin G.N, b₁ ≠ coarseV G w) := by
          by_contra hboth; push Not at hboth
          rcases hboth with ⟨⟨w₁, hw1⟩, ⟨w₂, hw2⟩⟩
          have hx1 : a₁.1 = (routeS R : ℤ) * (G.pos w₁).1 := congrArg Prod.fst hw1
          have hx2 : b₁.1 = (routeS R : ℤ) * (G.pos w₂).1 := congrArg Prod.fst hw2
          have h12 : (routeS R : ℤ) * ((G.pos w₂).1 - (G.pos w₁).1) = b₁.1 - a₁.1 := by nlinarith only [hx1, hx2]
          have hne : (G.pos w₂).1 ≠ (G.pos w₁).1 := by intro h; rw [h, sub_self, mul_zero] at h12; rcases h1x with h' | h' <;> omega
          rcases lt_or_gt_of_ne hne with h | h <;> rcases h1x with h' | h' <;> nlinarith only [h, h', h12, hS.1, hS.2.1]
        rcases hnv with hnv | hnv
        · exact (hSegs_disjoint_nonvertex G hdeg hs1 hs2 ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ hnv).1
        · exact (hSegs_disjoint_nonvertex G hdeg hs1 hs2 ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ hnv).1
      · exfalso; rcases h1x with h1 | h1 <;> rcases h2y with h2 | h2 <;>
          simp only [h1, h1y, h2x, h2, sub_self, mul_zero, mul_one, mul_neg_one, add_zero] at hx hy <;> omega
      · exfalso; rcases h1y with h1 | h1 <;> rcases h2x with h2 | h2 <;>
          simp only [h1x, h1, h2, h2y, sub_self, mul_zero, mul_one, mul_neg_one, add_zero] at hx hy <;> omega
      · -- Both V: `{a₁, b₁} = {a₂, b₂}`! `a₁` lies on BOTH `s1` and `s2` → `k₁ = k₂` by `vSegs_disjoint`!
        have hset : min a₁.2 b₁.2 = min a₂.2 b₂.2 ∧ max a₁.2 b₁.2 = max a₂.2 b₂.2 ∧ a₁.1 = a₂.1 := by
          rcases h1y with h1y | h1y <;> rcases h2y with h2y | h2y <;>
            simp only [h1x, h1y, h2x, h2y, sub_self, mul_zero, mul_one, mul_neg_one, add_zero] at hx hy <;> omega
        exact (vSegs_disjoint G hdeg hs1 hs2 ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩).1
    · -- Class H/V vs Class B: mod-13 contradiction (`(12, 7)` has BOTH coords nonzero mod 13!)
      exfalso
      have hseg1 := edgeCoarsePath_step_mem_seg G hdeg k₁ hst1
      have hm1a : 1 ≤ m₁ := by split_ifs at hlo1 <;> omega
      have hm1b : m₁ ≤ 12 := by split_ifs at hhi1 <;> omega
      have hx := congrArg Prod.fst (hq1.symm.trans hq2); have hy := congrArg Prod.snd (hq1.symm.trans hq2)
      dsimp only at hx hy
      rcases hseg1 with ⟨h1 | h1, hy1, _⟩ | ⟨hx1, h1 | h1, _⟩
      · simp only [h1, hy1, sub_self, mul_zero, mul_one, add_zero] at hx hy; omega
      · simp only [h1, hy1, sub_self, mul_zero, mul_neg_one, add_zero] at hx hy; omega
      · simp only [hx1, h1, sub_self, mul_zero, mul_one, add_zero] at hx hy; omega
      · simp only [hx1, h1, sub_self, mul_zero, mul_neg_one, add_zero] at hx hy; omega
    · -- Class B vs Class 0: mod-13 contradiction!
      exfalso; have hx := congrArg Prod.fst (hq1.symm.trans hq2); simp only [ptScale] at hx; omega
    · -- Class B vs Class H/V: mod-13 contradiction!
      exfalso
      have hseg2 := edgeCoarsePath_step_mem_seg G hdeg k₂ hst2
      have hm2a : 1 ≤ m₂ := by split_ifs at hlo2 <;> omega
      have hm2b : m₂ ≤ 12 := by split_ifs at hhi2 <;> omega
      have hx := congrArg Prod.fst (hq1.symm.trans hq2); have hy := congrArg Prod.snd (hq1.symm.trans hq2)
      dsimp only at hx hy
      rcases hseg2 with ⟨h2 | h2, hy2, _⟩ | ⟨hx2, h2 | h2, _⟩
      · simp only [h2, hy2, sub_self, mul_zero, mul_one, add_zero] at hx hy; omega
      · simp only [h2, hy2, sub_self, mul_zero, mul_neg_one, add_zero] at hx hy; omega
      · simp only [hx2, h2, sub_self, mul_zero, mul_one, add_zero] at hx hy; omega
      · simp only [hx2, h2, sub_self, mul_zero, mul_neg_one, add_zero] at hx hy; omega
    · -- Class B vs Class B: `(edgeBumpStep G k₁).1 = (edgeBumpStep G k₂).1`, which lies on `V_port` of BOTH `k₁` and `k₂`!
      have hx := congrArg Prod.fst (hq1.symm.trans hq2); have hy := congrArg Prod.snd (hq1.symm.trans hq2)
      dsimp only [edgeBumpStep] at hx hy
      have hpt_eq : (xPort G G.ham.edges[k₁.val].u (portOf G G.ham.edges[k₁.val].u k₁),
                     (routeS R : ℤ) * (G.pos G.ham.edges[k₁.val].u).2) =
                    (xPort G G.ham.edges[k₂.val].u (portOf G G.ham.edges[k₂.val].u k₂),
                     (routeS R : ℤ) * (G.pos G.ham.edges[k₂.val].u).2) := Prod.ext (by omega) (by omega)
      have hpu1 := portOf_lt_three G hdeg G.ham.edges[k₁.val].u k₁ (Or.inl rfl)
      have hpu2 := portOf_lt_three G hdeg G.ham.edges[k₂.val].u k₂ (Or.inl rfl)
      have hbu1 := (lane_offset_bounds G G.ham.edges[k₁.val].u hpu1).2.2.2
      have hbu2 := (lane_offset_bounds G G.ham.edges[k₂.val].u hpu2).2.2.2
      have hv1 : (xPort G G.ham.edges[k₁.val].u (portOf G G.ham.edges[k₁.val].u k₁),
                  (routeS R : ℤ) * (G.pos G.ham.edges[k₁.val].u).2,
                  yStart G G.ham.edges[k₁.val].u (portOf G G.ham.edges[k₁.val].u k₁)) ∈ edgeVSegs G k₁ := by
        dsimp only [edgeVSegs]; simp
      have hv2 : (xPort G G.ham.edges[k₂.val].u (portOf G G.ham.edges[k₂.val].u k₂),
                  (routeS R : ℤ) * (G.pos G.ham.edges[k₂.val].u).2,
                  yStart G G.ham.edges[k₂.val].u (portOf G G.ham.edges[k₂.val].u k₂)) ∈ edgeVSegs G k₂ := by
        dsimp only [edgeVSegs]; simp
      have hy_eq : (routeS R : ℤ) * (G.pos G.ham.edges[k₁.val].u).2 =
          (routeS R : ℤ) * (G.pos G.ham.edges[k₂.val].u).2 := congrArg Prod.snd hpt_eq
      exact (vSegs_disjoint G hdeg hv1 hv2
        (c := (xPort G G.ham.edges[k₁.val].u (portOf G G.ham.edges[k₁.val].u k₁),
               (routeS R : ℤ) * (G.pos G.ham.edges[k₁.val].u).2))
        ⟨rfl, le_refl _, by dsimp only [yStart]; omega⟩
        ⟨congrArg Prod.fst hpt_eq, by dsimp only; exact hy_eq.ge, by dsimp only [yStart]; rw [hy_eq]; omega⟩).1
  -- Helper 3: Within a SINGLE edge `k`, `(edgeFineFull G k).Nodup` (and hence `(fineInteriorPts G k).Nodup`)!
  have hnd_k : ∀ k : Fin G.ham.edges.length, (fineInteriorPts G k).Nodup := by
    intro k
    have hnd_full : ∀ (l : List Point), l.Nodup →
        (∀ a b, isDirStep a b l →
          (b.1 - a.1 = 1 ∧ b.2 - a.2 = 0) ∨ (b.1 - a.1 = -1 ∧ b.2 - a.2 = 0) ∨
          (b.1 - a.1 = 0 ∧ b.2 - a.2 = 1) ∨ (b.1 - a.1 = 0 ∧ b.2 - a.2 = -1)) →
        (∀ b1 b2, edgeBumpOpt G k = some (b1, b2) →
          isCrossPt G b1 = false ∧ isCrossPt G b2 = false ∧ b2.1 = b1.1 ∧ b2.2 = b1.2 + 1) →
        (expandCoarse (isCrossPt G) (edgeBumpOpt G k) l).Nodup := by
      intro l; induction l with
      | nil => intro _ _ _; simp [expandCoarse]
      | cons a tl ih =>
          intro hnd' hu' hbo'
          cases tl with
          | nil => simp [expandCoarse]
          | cons b tl' =>
              obtain ⟨ha_not, hnd_tl⟩ := List.nodup_cons.mp hnd'
              have hab_u := hu' a b (Or.inl ⟨rfl, rfl⟩)
              have hab_b : (match edgeBumpOpt G k with | some (b1, b2) => decide (a = b1 ∧ b = b2) | none => false) = true →
                  isCrossPt G a = false ∧ isCrossPt G b = false ∧ b.1 = a.1 ∧ b.2 = a.2 + 1 := by
                intro h; cases ho : edgeBumpOpt G k with
                | none => rw [ho] at h; cases h
                | some bp => rw [ho] at h; simp only [decide_eq_true_eq] at h; rcases h with ⟨rfl, rfl⟩; exact hbo' _ _ ho
              simp only [expandCoarse]
              rw [List.nodup_append]
              refine ⟨expandStep_nodup (isCrossPt G) a b _ hab_u hab_b,
                      ih hnd_tl (fun x y h => hu' x y (Or.inr h)) hbo', ?_⟩
              intro q hq1 q' hq2 heq; subst heq
              rw [expandCoarse_mem_iff] at hq2
              rcases hq2 with ⟨c₁, c₂, hst2, hq2⟩
              have hc_u := hu' c₁ c₂ (Or.inr hst2)
              have hc_b : (match edgeBumpOpt G k with | some (b1, b2) => decide (c₁ = b1 ∧ c₂ = b2) | none => false) = true →
                  isCrossPt G c₁ = false ∧ isCrossPt G c₂ = false ∧ c₂.1 = c₁.1 ∧ c₂.2 = c₁.2 + 1 := by
                intro h; cases ho : edgeBumpOpt G k with
                | none => rw [ho] at h; cases h
                | some bp => rw [ho] at h; simp only [decide_eq_true_eq] at h; rcases h with ⟨rfl, rfl⟩; exact hbo' _ _ ho
              have hc1_mem : c₁ ∈ b :: tl' := by
                rw [isDirStep_iff_getElem] at hst2; rcases hst2 with ⟨i, hi, hp, _⟩; exact hp ▸ List.getElem_mem (by omega)
              have hc2_mem : c₂ ∈ tl' := by
                rw [isDirStep_iff_getElem] at hst2; rcases hst2 with ⟨i, hi, _, hq⟩
                exact hq ▸ List.getElem_mem (by simp at hi; omega)
              have hb_not := (List.nodup_cons.mp hnd_tl).1
              have ha_ne_c1 : a ≠ c₁ := fun h => ha_not (h ▸ hc1_mem)
              have ha_ne_c2 : a ≠ c₂ := fun h => ha_not (h ▸ List.mem_cons_of_mem b hc2_mem)
              have hb_ne_c2 : b ≠ c₂ := fun h => hb_not (h ▸ hc2_mem)
              rcases expandStep_mem_classify (isCrossPt G) a b _ hab_u hab_b q hq1 with ⟨hq1, _⟩ | ⟨m₁, hlo1, hhi1, hq1⟩ | ⟨hb1, hq1⟩ <;>
              rcases expandStep_mem_classify (isCrossPt G) c₁ c₂ _ hc_u hc_b q hq2 with ⟨hq2, _⟩ | ⟨m₂, hlo2, hhi2, hq2⟩ | ⟨hb2, hq2⟩
              · have hx := congrArg Prod.fst (hq1.symm.trans hq2); have hy := congrArg Prod.snd (hq1.symm.trans hq2)
                exact hb_ne_c2 (Prod.ext (by omega) (by omega))
              · have hm1 : 1 ≤ m₂ := by split_ifs at hlo2 <;> omega
                have hm2 : m₂ ≤ 12 := by split_ifs at hhi2 <;> omega
                have hx := congrArg Prod.fst (hq1.symm.trans hq2); have hy := congrArg Prod.snd (hq1.symm.trans hq2)
                rcases hc_u with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                  simp only [h1, h2, mul_zero, mul_one, mul_neg_one, add_zero] at hx hy <;> omega
              · have hx := congrArg Prod.fst (hq1.symm.trans hq2); omega
              · have hm1 : 1 ≤ m₁ := by split_ifs at hlo1 <;> omega
                have hm2 : m₁ ≤ 12 := by split_ifs at hhi1 <;> omega
                have hx := congrArg Prod.fst (hq1.symm.trans hq2); have hy := congrArg Prod.snd (hq1.symm.trans hq2)
                rcases hab_u with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                  simp only [h1, h2, mul_zero, mul_one, mul_neg_one, add_zero] at hx hy <;> omega
              · -- `{a, b} = {c₁, c₂}`! Since `a ∉ {c₁, c₂}`, impossible!
                have hm1a : 1 ≤ m₁ := by split_ifs at hlo1 <;> omega
                have hm1b : m₁ ≤ 12 := by split_ifs at hhi1 <;> omega
                have hm2a : 1 ≤ m₂ := by split_ifs at hlo2 <;> omega
                have hm2b : m₂ ≤ 12 := by split_ifs at hhi2 <;> omega
                have hx := congrArg Prod.fst (hq1.symm.trans hq2); have hy := congrArg Prod.snd (hq1.symm.trans hq2)
                rcases hab_u with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;>
                rcases hc_u with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ <;>
                simp only [hx1, hy1, hx2, hy2, mul_zero, mul_one, mul_neg_one, add_zero] at hx hy
                all_goals try omega
                · exact ha_ne_c1 (Prod.ext (by omega) (by omega))
                · exact ha_ne_c2 (Prod.ext (by omega) (by omega))
                · exact ha_ne_c2 (Prod.ext (by omega) (by omega))
                · exact ha_ne_c1 (Prod.ext (by omega) (by omega))
                · exact ha_ne_c1 (Prod.ext (by omega) (by omega))
                · exact ha_ne_c2 (Prod.ext (by omega) (by omega))
                · exact ha_ne_c2 (Prod.ext (by omega) (by omega))
                · exact ha_ne_c1 (Prod.ext (by omega) (by omega))
              · have hm1a : 1 ≤ m₁ := by split_ifs at hlo1 <;> omega
                have hm1b : m₁ ≤ 12 := by split_ifs at hhi1 <;> omega
                have hx := congrArg Prod.fst (hq1.symm.trans hq2); have hy := congrArg Prod.snd (hq1.symm.trans hq2)
                rcases hab_u with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;>
                  simp only [hx1, hy1, mul_zero, mul_one, mul_neg_one, add_zero] at hx hy <;> omega
              · have hx := congrArg Prod.fst (hq1.symm.trans hq2); omega
              · have hm2a : 1 ≤ m₂ := by split_ifs at hlo2 <;> omega
                have hm2b : m₂ ≤ 12 := by split_ifs at hhi2 <;> omega
                have hx := congrArg Prod.fst (hq1.symm.trans hq2); have hy := congrArg Prod.snd (hq1.symm.trans hq2)
                rcases hc_u with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ <;>
                  simp only [hx2, hy2, mul_zero, mul_one, mul_neg_one, add_zero] at hx hy <;> omega
              · have hx := congrArg Prod.fst (hq1.symm.trans hq2); have hy := congrArg Prod.snd (hq1.symm.trans hq2)
                exact ha_ne_c1 (Prod.ext (by omega) (by omega))
    have hnd_e : (edgeFineFull G k).Nodup := hnd_full (edgeCoarsePath G k) (edgeCoarsePath_props G hdeg k).1
      (fun a b hab => by rcases edgeCoarsePath_step_mem_seg G hdeg k hab with ⟨h1 | h1, h2, _⟩ | ⟨h1, h2 | h2, _⟩ <;> omega)
      (fun b1 b2 h => let p := edgeBumpOpt_props G hdeg k b1 b2 h; ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩)
    rw [edgeFineFull_eq_append_end G hdeg k] at hnd_e
    exact (List.nodup_append.mp hnd_e).1
  refine ⟨?_, hnot_vertex⟩
  rw [List.flatMap_map, List.nodup_flatMap]
  refine ⟨fun k _ => hnd_k k, (List.nodup_finRange _).pairwise_of_forall_ne fun k₁ _ k₂ _ hne => ?_⟩
  exact List.disjoint_left.mpr fun q h1 h2 => hne (hdisj_k h1 h2)

/-- `box_empty` for ALL crossings `c ∈ allCrossPts G`: NO vertex (`13 • coarseV G w` or `fineInteriorPts G k`)
    ever lands inside `13 • c + ([-5, 5]^2 \ {cW, cE, cN, cS})`! -/
lemma fine_box_empty {R : ℕ} (G : GridSignedHeis R) (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3)
    {c : Point} (hc : isCrossPt G c = true) {d : Point}
    (hd : -5 ≤ d.1 ∧ d.1 ≤ 5 ∧ -5 ≤ d.2 ∧ d.2 ≤ 5)
    (hW : d ≠ cW) (hE : d ≠ cE) (hN : d ≠ cN) (hS' : d ≠ cS) :
    (∀ w : Fin G.N, ptScale 13 (coarseV G w) ≠ ptAdd (ptScale 13 c) d) ∧
    (∀ (k : Fin G.ham.edges.length), ptAdd (ptScale 13 c) d ∉ fineInteriorPts G k) := by
  constructor
  · intro w heq
    have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
    simp only [ptScale, ptAdd] at hx hy
    have hcw : c = coarseV G w := Prod.ext (by omega) (by omega)
    rw [hcw, coarseV_not_cross G hdeg w] at hc; cases hc
  · intro k hmem
    rcases fineInteriorPts_mem_classify G hdeg k hmem with
      ⟨c₁, c₂, _, hnc2, _, hq⟩ | ⟨c₁, c₂, hst, m, hmlo, hmhi, hq⟩ | ⟨_, hq⟩
    · have hx := congrArg Prod.fst hq; have hy := congrArg Prod.snd hq
      simp only [ptScale, ptAdd] at hx hy
      have hc_eq : c = c₂ := Prod.ext (by omega) (by omega)
      rw [hc_eq, hnc2] at hc; cases hc
    · have hseg := edgeCoarsePath_step_mem_seg G hdeg k hst
      have hm1 : 1 ≤ m := by split_ifs at hmlo <;> omega
      have hm2 : m ≤ 12 := by split_ifs at hmhi <;> omega
      have hx := congrArg Prod.fst hq; have hy := congrArg Prod.snd hq
      simp only [ptScale, ptAdd] at hx hy
      rcases hseg with ⟨h1 | h1, h2, _⟩ | ⟨h1, h2 | h2, _⟩
      · -- East `(1, 0)`: `d.2 = 0`, `c = c₁` (so `d.1 = m ≥ 5`) or `c = c₂` (so `d.1 = m - 13 ≤ -5`)!
        simp only [h1, h2, sub_self, mul_zero, mul_one, add_zero] at hx hy
        have hd2 : d.2 = 0 := by omega
        by_cases hc1 : c.1 = c₁.1
        · have hcc1 : c = c₁ := Prod.ext hc1 (by omega)
          rw [← hcc1, hc] at hmlo; simp at hmlo
          have : d = cE := Prod.ext (by dsimp only [cE]; omega) hd2; exact hE this
        · have hcc2 : c = c₂ := Prod.ext (by omega) (by omega)
          rw [← hcc2, hc] at hmhi; simp at hmhi
          have : d = cW := Prod.ext (by dsimp only [cW]; omega) hd2; exact hW this
      · -- West `(-1, 0)`
        simp only [h1, h2, sub_self, mul_zero, mul_neg_one, add_zero] at hx hy
        have hd2 : d.2 = 0 := by omega
        by_cases hc1 : c.1 = c₁.1
        · have hcc1 : c = c₁ := Prod.ext hc1 (by omega)
          rw [← hcc1, hc] at hmlo; simp at hmlo
          have : d = cW := Prod.ext (by dsimp only [cW]; omega) hd2; exact hW this
        · have hcc2 : c = c₂ := Prod.ext (by omega) (by omega)
          rw [← hcc2, hc] at hmhi; simp at hmhi
          have : d = cE := Prod.ext (by dsimp only [cE]; omega) hd2; exact hE this
      · -- North `(0, 1)`
        simp only [h1, h2, sub_self, mul_zero, mul_one, add_zero] at hx hy
        have hd1 : d.1 = 0 := by omega
        by_cases hc1 : c.2 = c₁.2
        · have hcc1 : c = c₁ := Prod.ext (by omega) hc1
          rw [← hcc1, hc] at hmlo; simp at hmlo
          have : d = cN := Prod.ext hd1 (by dsimp only [cN]; omega); exact hN this
        · have hcc2 : c = c₂ := Prod.ext (by omega) (by omega)
          rw [← hcc2, hc] at hmhi; simp at hmhi
          have : d = cS := Prod.ext hd1 (by dsimp only [cS]; omega); exact hS' this
      · -- South `(0, -1)`
        simp only [h1, h2, sub_self, mul_zero, mul_neg_one, add_zero] at hx hy
        have hd1 : d.1 = 0 := by omega
        by_cases hc1 : c.2 = c₁.2
        · have hcc1 : c = c₁ := Prod.ext (by omega) hc1
          rw [← hcc1, hc] at hmlo; simp at hmlo
          have : d = cS := Prod.ext hd1 (by dsimp only [cS]; omega); exact hS' this
        · have hcc2 : c = c₂ := Prod.ext (by omega) (by omega)
          rw [← hcc2, hc] at hmhi; simp at hmhi
          have : d = cN := Prod.ext hd1 (by dsimp only [cN]; omega); exact hN this
    · have hy := congrArg Prod.snd hq; simp only [ptScale, ptAdd] at hy; omega

set_option maxHeartbeats 1200000 in
/-- Every chain step `(p, q)` of edge `k`'s fine chain is EITHER `triAdj p q`, OR the horizontal crossing
    jump `{13c + cW, 13c + cE}`, OR the vertical crossing jump `{13c + cS, 13c + cN}` for some `c ∈ allCrossPts G`! -/
lemma fineChain_steps_char {R : ℕ} (G : GridSignedHeis R) (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3)
    (k : Fin G.ham.edges.length) {p q : Point}
    (hst : isChainStep p q ((ptScale 13 (coarseV G G.ham.edges[k.val].u) :: fineInteriorPts G k) ++
                             [ptScale 13 (coarseV G G.ham.edges[k.val].v)])) :
    triAdj p q ∨
    (∃ c ∈ allCrossPts G,
      ((p = ptAdd (ptScale 13 c) cW ∧ q = ptAdd (ptScale 13 c) cE) ∨
       (p = ptAdd (ptScale 13 c) cE ∧ q = ptAdd (ptScale 13 c) cW)) ∨
      ((p = ptAdd (ptScale 13 c) cS ∧ q = ptAdd (ptScale 13 c) cN) ∨
       (p = ptAdd (ptScale 13 c) cN ∧ q = ptAdd (ptScale 13 c) cS))) := by
  have hchain_eq : (ptScale 13 (coarseV G G.ham.edges[k.val].u) :: fineInteriorPts G k) ++
      [ptScale 13 (coarseV G G.ham.edges[k.val].v)] =
      ptScale 13 (coarseV G G.ham.edges[k.val].u) :: edgeFineFull G k := by
    rw [List.cons_append, ← edgeFineFull_eq_append_end G hdeg k]
  rw [hchain_eq] at hst
  have hres := expandCoarse_chain_steps (isCrossPt G) (edgeBumpOpt G k)
    (fun b1 b2 h => let r := edgeBumpOpt_props G hdeg k b1 b2 h; ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1⟩)
    (edgeCoarsePath G k) (ptScale 13 (coarseV G G.ham.edges[k.val].u))
    (fun a b hab => by rcases edgeCoarsePath_step_mem_seg G hdeg k hab with ⟨h1 | h1, h2, _⟩ | ⟨h1, h2 | h2, _⟩ <;> omega)
    (fun hd _ hEq _ => by injection hEq with hhd _; rw [hhd]) p q hst
  rcases hres with hadj | ⟨hd, tl, hEq, hhd_c, _, _, _, _⟩ | ⟨c₁, c₂, c₃, h12, h23, hc2, hpair⟩
  · exact Or.inl hadj
  · exfalso; injection hEq with hhd _; rw [← hhd, coarseV_not_cross G hdeg] at hhd_c; cases hhd_c
  · right
    refine ⟨c₂, (mem_allCrossPts_iff G c₂).mpr hc2, ?_⟩
    have hsame := crossPt_unique_dir_in_path G hdeg k h12 h23 hc2
    have hseg := edgeCoarsePath_step_mem_seg G hdeg k h12
    simp only [stepEndPt, stepStartPt, hc2, ↓reduceIte] at hpair
    rcases hseg with ⟨h1 | h1, h2, _⟩ | ⟨h1, h2 | h2, _⟩
    · left
      have hW : (13 * c₂.1 - 5 * (c₂.1 - c₁.1), 13 * c₂.2 - 5 * (c₂.2 - c₁.2)) = ptAdd (ptScale 13 c₂) cW := by
        simp [ptAdd, ptScale, cW]; omega
      have hE : (13 * c₂.1 + 5 * (c₃.1 - c₂.1), 13 * c₂.2 + 5 * (c₃.2 - c₂.2)) = ptAdd (ptScale 13 c₂) cE := by
        simp [ptAdd, ptScale, cE]; omega
      rwa [hW, hE] at hpair
    · left
      have hE : (13 * c₂.1 - 5 * (c₂.1 - c₁.1), 13 * c₂.2 - 5 * (c₂.2 - c₁.2)) = ptAdd (ptScale 13 c₂) cE := by
        simp [ptAdd, ptScale, cE]; omega
      have hW : (13 * c₂.1 + 5 * (c₃.1 - c₂.1), 13 * c₂.2 + 5 * (c₃.2 - c₂.2)) = ptAdd (ptScale 13 c₂) cW := by
        simp [ptAdd, ptScale, cW]; omega
      rw [hE, hW] at hpair; tauto
    · right
      have hS : (13 * c₂.1 - 5 * (c₂.1 - c₁.1), 13 * c₂.2 - 5 * (c₂.2 - c₁.2)) = ptAdd (ptScale 13 c₂) cS := by
        simp [ptAdd, ptScale, cS]; omega
      have hN : (13 * c₂.1 + 5 * (c₃.1 - c₂.1), 13 * c₂.2 + 5 * (c₃.2 - c₂.2)) = ptAdd (ptScale 13 c₂) cN := by
        simp [ptAdd, ptScale, cN]; omega
      rwa [hS, hN] at hpair
    · right
      have hN : (13 * c₂.1 - 5 * (c₂.1 - c₁.1), 13 * c₂.2 - 5 * (c₂.2 - c₁.2)) = ptAdd (ptScale 13 c₂) cN := by
        simp [ptAdd, ptScale, cN]; omega
      have hS : (13 * c₂.1 + 5 * (c₃.1 - c₂.1), 13 * c₂.2 + 5 * (c₃.2 - c₂.2)) = ptAdd (ptScale 13 c₂) cS := by
        simp [ptAdd, ptScale, cS]; omega
      rw [hN, hS] at hpair; tauto

/-- **Surjectivity of Crossing Steps**: Every `c ∈ allCrossPts G` has BOTH a horizontal step
    `{13c + cW, 13c + cE}` AND a vertical step `{13c + cS, 13c + cN}` emitted by some edge chains! -/
lemma crossPt_has_HV_steps {R : ℕ} (G : GridSignedHeis R) (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3)
    {c : Point} (hc : c ∈ allCrossPts G) :
    (∃ kH : Fin G.ham.edges.length,
      isChainStep (ptAdd (ptScale 13 c) cW) (ptAdd (ptScale 13 c) cE)
        ((ptScale 13 (coarseV G G.ham.edges[kH.val].u) :: fineInteriorPts G kH) ++
         [ptScale 13 (coarseV G G.ham.edges[kH.val].v)])) ∧
    (∃ kV : Fin G.ham.edges.length,
      isChainStep (ptAdd (ptScale 13 c) cS) (ptAdd (ptScale 13 c) cN)
        ((ptScale 13 (coarseV G G.ham.edges[kV.val].u) :: fineInteriorPts G kV) ++
         [ptScale 13 (coarseV G G.ham.edges[kV.val].v)])) := by
  have hc_b := (mem_allCrossPts_iff G c).mp hc
  have hc_b' := hc_b
  unfold isCrossPt at hc_b'
  simp only [Bool.and_eq_true, List.any_eq_true] at hc_b'
  rcases hc_b'.1 with ⟨kH, _, sH, hsH, hiH⟩
  rcases hc_b'.2 with ⟨kV, _, sV, hsV, hiV⟩
  have hchain_eq : ∀ k : Fin G.ham.edges.length,
      (ptScale 13 (coarseV G G.ham.edges[k.val].u) :: fineInteriorPts G k) ++
      [ptScale 13 (coarseV G G.ham.edges[k.val].v)] =
      ptScale 13 (coarseV G G.ham.edges[k.val].u) :: edgeFineFull G k := fun k => by
    rw [List.cons_append, ← edgeFineFull_eq_append_end G hdeg k]
  constructor
  · refine ⟨kH, ?_⟩; rw [hchain_eq kH]
    rcases edgeHSegs_strictInt_dirSteps G hdeg kH hsH hiH with ⟨h12, h23⟩ | ⟨h12, h23⟩
    · have hem := expandCoarse_emits_cross_step (isCrossPt G) (edgeBumpOpt G kH)
        (fun b1 b2 h => ⟨(edgeBumpOpt_props G hdeg kH b1 b2 h).1, (edgeBumpOpt_props G hdeg kH b1 b2 h).2.1⟩)
        (edgeCoarsePath G kH) (ptScale 13 (coarseV G G.ham.edges[kH.val].u)) (c.1 - 1, c.2) c (c.1 + 1, c.2)
        (edgeCoarsePath_props G hdeg kH).1 h12 h23 hc_b
      have he1 : stepEndPt (isCrossPt G) (c.1 - 1, c.2) c = ptAdd (ptScale 13 c) cW := by
        simp [stepEndPt, hc_b, ptAdd, ptScale, cW]; ring
      have he2 : stepStartPt (isCrossPt G) c (c.1 + 1, c.2) = ptAdd (ptScale 13 c) cE := by
        simp [stepStartPt, hc_b, ptAdd, ptScale, cE]
      rwa [he1, he2] at hem
    · have hem := expandCoarse_emits_cross_step (isCrossPt G) (edgeBumpOpt G kH)
        (fun b1 b2 h => ⟨(edgeBumpOpt_props G hdeg kH b1 b2 h).1, (edgeBumpOpt_props G hdeg kH b1 b2 h).2.1⟩)
        (edgeCoarsePath G kH) (ptScale 13 (coarseV G G.ham.edges[kH.val].u)) (c.1 + 1, c.2) c (c.1 - 1, c.2)
        (edgeCoarsePath_props G hdeg kH).1 h12 h23 hc_b
      have he1 : stepEndPt (isCrossPt G) (c.1 + 1, c.2) c = ptAdd (ptScale 13 c) cE := by
        simp [stepEndPt, hc_b, ptAdd, ptScale, cE]
      have he2 : stepStartPt (isCrossPt G) c (c.1 - 1, c.2) = ptAdd (ptScale 13 c) cW := by
        simp [stepStartPt, hc_b, ptAdd, ptScale, cW]
      rw [he1, he2] at hem
      exact isChainStep_symm hem
  · refine ⟨kV, ?_⟩; rw [hchain_eq kV]
    rcases edgeVSegs_strictInt_dirSteps G hdeg kV hsV hiV with ⟨h12, h23⟩ | ⟨h12, h23⟩
    · have hem := expandCoarse_emits_cross_step (isCrossPt G) (edgeBumpOpt G kV)
        (fun b1 b2 h => ⟨(edgeBumpOpt_props G hdeg kV b1 b2 h).1, (edgeBumpOpt_props G hdeg kV b1 b2 h).2.1⟩)
        (edgeCoarsePath G kV) (ptScale 13 (coarseV G G.ham.edges[kV.val].u)) (c.1, c.2 - 1) c (c.1, c.2 + 1)
        (edgeCoarsePath_props G hdeg kV).1 h12 h23 hc_b
      have he1 : stepEndPt (isCrossPt G) (c.1, c.2 - 1) c = ptAdd (ptScale 13 c) cS := by
        simp [stepEndPt, hc_b, ptAdd, ptScale, cS]; ring
      have he2 : stepStartPt (isCrossPt G) c (c.1, c.2 + 1) = ptAdd (ptScale 13 c) cN := by
        simp [stepStartPt, hc_b, ptAdd, ptScale, cN]
      rwa [he1, he2] at hem
    · have hem := expandCoarse_emits_cross_step (isCrossPt G) (edgeBumpOpt G kV)
        (fun b1 b2 h => ⟨(edgeBumpOpt_props G hdeg kV b1 b2 h).1, (edgeBumpOpt_props G hdeg kV b1 b2 h).2.1⟩)
        (edgeCoarsePath G kV) (ptScale 13 (coarseV G G.ham.edges[kV.val].u)) (c.1, c.2 + 1) c (c.1, c.2 - 1)
        (edgeCoarsePath_props G hdeg kV).1 h12 h23 hc_b
      have he1 : stepEndPt (isCrossPt G) (c.1, c.2 + 1) c = ptAdd (ptScale 13 c) cN := by
        simp [stepEndPt, hc_b, ptAdd, ptScale, cN]
      have he2 : stepStartPt (isCrossPt G) c (c.1, c.2 - 1) = ptAdd (ptScale 13 c) cS := by
        simp [stepStartPt, hc_b, ptAdd, ptScale, cS]
      rw [he1, he2] at hem
      exact isChainStep_symm hem

/-! ### 4. Degree-`≤ 3` `GridSignedHeis R` → `CrossingPreTri` → `SignedTriHam` → Positive Triangular -/

lemma edgeListMat_perm {N : ℕ} {l₁ l₂ : List (SignedHeisEdge N)} (hp : l₁.Perm l₂) :
    edgeListMat l₁ = edgeListMat l₂ := by
  unfold edgeListMat
  exact (hp.map _).sum_eq

lemma totNorm_of_perm {N : ℕ} (c : ℝ) {l₁ l₂ : List (SignedHeisEdge N)} (hp : l₁.Perm l₂) :
    (SignedHeisHam.mk c l₁).totNorm = (SignedHeisHam.mk c l₂).totNorm := by
  unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm
  rw [(hp.map _).sum_eq]

set_option maxHeartbeats 1600000 in
/-- **Stage 1**: Any degree-`≤ 3` `G : GridSignedHeis R` compiles via `routeSubdivRounds R` parallel
    `subdivideOddPaths` rounds into a `CrossingPreTri`! -/
theorem deg3Grid_to_crossingPreTri {R : ℕ} (G : GridSignedHeis R)
    (hdeg : ∀ u, edgeDeg G.ham.edges u ≤ 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ CPT : CrossingPreTri,
      CPT.N ≤ G.N + (3 ^ routeSubdivRounds R - 1) * G.ham.edges.length ∧
      CPT.ham.edges.length ≤ 3 ^ routeSubdivRounds R * G.ham.edges.length ∧
      CPT.ham.totNorm ≤ polyIter (routeSubdivRounds R)
        (3 ^ routeSubdivRounds R * (G.ham.totNorm + (G.ham.edges.length : ℝ) + ((routeSubdivRounds R : ℝ) + 1) / ε + ε + 1)) ∧
      |groundEnergy CPT.ham.toMatrix - groundEnergy G.ham.toMatrix| ≤ ε := by
  have hS := routeS_bounds R
  let pos0 : Fin G.N → Point := fun w => ptScale 13 (coarseV G w)
  have hpos0_inj : Function.Injective pos0 := by
    intro u v h
    have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h
    simp only [pos0, ptScale, coarseV] at hx hy
    exact G.pos_inj (Prod.ext (mul_left_cancel₀ hS.2.2.2.ne' (by omega))
                              (mul_left_cancel₀ hS.2.2.2.ne' (by omega)))
  let items0 : List (SignedHeisEdge G.N × List Point) :=
    (List.finRange G.ham.edges.length).map fun k => (G.ham.edges[k.val], fineInteriorPts G k)
  have hitems0_fst : items0.map Prod.fst = G.ham.edges := by
    apply List.ext_getElem (by simp [items0]); intro i hi _; simp [items0]
  have hnd_disj := fineInteriorPts_nodup_and_disj G hdeg
  let P0 : PathGraph := {
    N := G.N
    pos := pos0
    pos_inj := hpos0_inj
    const := G.ham.const
    items := items0
    edges_nodup := by
      have : items0.map (fun p => (p.1.u, p.1.v)) = (items0.map Prod.fst).map (fun e => (e.u, e.v)) := by
        simp [List.map_map, Function.comp_def]
      rw [this, hitems0_fst]; exact G.edges_nodup
    edges_lt := by
      intro p hp; rcases List.mem_map.mp hp with ⟨k, _, rfl⟩; exact G.edges_lt _ (List.getElem_mem k.isLt)
    edges_nonzero := by
      intro p hp; rcases List.mem_map.mp hp with ⟨k, _, rfl⟩; exact G.edges_nonzero _ (List.getElem_mem k.isLt)
    pts_even := by
      intro p hp; rcases List.mem_map.mp hp with ⟨k, _, rfl⟩; exact fineInteriorPts_even G hdeg k
    pts_nodup := hnd_disj.1
    pts_disj := by
      intro w q hq heq; subst heq
      rw [List.mem_flatMap] at hq
      rcases hq with ⟨it, hit, hmem⟩
      rcases List.mem_map.mp hit with ⟨k, _, rfl⟩
      exact hnd_disj.2 w k hmem
  }
  have hP0_ham : P0.ham = G.ham := by
    cases h : G.ham
    unfold PathGraph.ham; dsimp only [P0]; rw [hitems0_fst]; simp [h]
  have hP0_len : ∀ p ∈ P0.items, p.2.length + 1 ≤ 3 ^ routeSubdivRounds R := by
    intro p hp; rcases List.mem_map.mp hp with ⟨k, _, rfl⟩; exact fineInteriorPts_len_le G hdeg k
  obtain ⟨P1, hN1, hE1, hnil1, hverts1, hsteps1, hnorm1, herr1⟩ :=
    subdivideOddPaths (routeSubdivRounds R) P0 hP0_len hε
  let allE : List (SignedHeisEdge P1.N) := P1.items.map Prod.fst
  have hallE_nodup : (allE.map fun e => (e.u, e.v)).Nodup := by
    dsimp only [allE]; rw [List.map_map]; exact P1.edges_nodup
  have hallE_lt : ∀ e ∈ allE, e.u.val < e.v.val := by
    intro e he; rcases List.mem_map.mp he with ⟨it, hit, rfl⟩; exact P1.edges_lt it hit
  have hallE_nz : ∀ e ∈ allE, e.w ≠ 0 := by
    intro e he; rcases List.mem_map.mp he with ⟨it, hit, rfl⟩; exact P1.edges_nonzero it hit
  -- Helper: any two edges in `allE` with the same unordered endpoint positions are EQUAL!
  have hallE_uniq : ∀ {e₁ e₂ : SignedHeisEdge P1.N}, e₁ ∈ allE → e₂ ∈ allE →
      ((P1.pos e₁.u = P1.pos e₂.u ∧ P1.pos e₁.v = P1.pos e₂.v) ∨
       (P1.pos e₁.u = P1.pos e₂.v ∧ P1.pos e₁.v = P1.pos e₂.u)) → e₁ = e₂ := by
    intro e₁ e₂ h1 h2 hpos
    have hlt1 := hallE_lt e₁ h1; have hlt2 := hallE_lt e₂ h2
    have huv : (e₁.u, e₁.v) = (e₂.u, e₂.v) := by
      rcases hpos with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Prod.ext (P1.pos_inj hu) (P1.pos_inj hv)
      · have h1' := P1.pos_inj hu; have h2' := P1.pos_inj hv; omega
    obtain ⟨i₁, hi1, rfl⟩ := List.getElem_of_mem h1
    obtain ⟨i₂, hi2, rfl⟩ := List.getElem_of_mem h2
    have hinj := List.nodup_iff_injective_getElem.mp hallE_nodup
    have hi_eq : i₁ = i₂ := by
      have := hinj (a₁ := ⟨i₁, by simpa using hi1⟩) (a₂ := ⟨i₂, by simpa using hi2⟩) (by simpa using huv)
      exact congrArg Fin.val this
    subst hi_eq; rfl
  -- Extract the unique crossing edges `eH(c)` and `eV(c)` for every `c ∈ allCrossPts G`!
  let isHEdge (c : Point) (e : SignedHeisEdge P1.N) : Bool :=
    decide ((P1.pos e.u = ptAdd (ptScale 13 c) cW ∧ P1.pos e.v = ptAdd (ptScale 13 c) cE) ∨
            (P1.pos e.u = ptAdd (ptScale 13 c) cE ∧ P1.pos e.v = ptAdd (ptScale 13 c) cW))
  let isVEdge (c : Point) (e : SignedHeisEdge P1.N) : Bool :=
    decide ((P1.pos e.u = ptAdd (ptScale 13 c) cS ∧ P1.pos e.v = ptAdd (ptScale 13 c) cN) ∨
            (P1.pos e.u = ptAdd (ptScale 13 c) cN ∧ P1.pos e.v = ptAdd (ptScale 13 c) cS))
  have hex_H : ∀ c ∈ allCrossPts G, ∃ e ∈ allE, isHEdge c e = true := by
    intro c hc
    obtain ⟨kH, hst⟩ := (crossPt_has_HV_steps G hdeg hc).1
    have hmem0 : (G.ham.edges[kH.val], fineInteriorPts G kH) ∈ P0.items :=
      List.mem_map.mpr ⟨kH, List.mem_finRange _, rfl⟩
    obtain ⟨it, hit, hpair⟩ := (hsteps1 (ptAdd (ptScale 13 c) cW) (ptAdd (ptScale 13 c) cE)).mpr
      ⟨(G.ham.edges[kH.val], fineInteriorPts G kH), hmem0, hst⟩
    exact ⟨it.1, List.mem_map.mpr ⟨it, hit, rfl⟩, decide_eq_true hpair⟩
  have hex_V : ∀ c ∈ allCrossPts G, ∃ e ∈ allE, isVEdge c e = true := by
    intro c hc
    obtain ⟨kV, hst⟩ := (crossPt_has_HV_steps G hdeg hc).2
    have hmem0 : (G.ham.edges[kV.val], fineInteriorPts G kV) ∈ P0.items :=
      List.mem_map.mpr ⟨kV, List.mem_finRange _, rfl⟩
    obtain ⟨it, hit, hpair⟩ := (hsteps1 (ptAdd (ptScale 13 c) cS) (ptAdd (ptScale 13 c) cN)).mpr
      ⟨(G.ham.edges[kV.val], fineInteriorPts G kV), hmem0, hst⟩
    exact ⟨it.1, List.mem_map.mpr ⟨it, hit, rfl⟩, decide_eq_true hpair⟩
  -- For each `c ∈ allCrossPts G`, `allE.find? (isHEdge c)` and `allE.find? (isVEdge c)` are `some`!
  let triE : List (SignedHeisEdge P1.N) := allE.filter fun e => decide (triAdj (P1.pos e.u) (P1.pos e.v))
  let crossPtsDedup : List Point := (allCrossPts G).dedup
  let crossList : List (Point × SignedHeisEdge P1.N × SignedHeisEdge P1.N) :=
    crossPtsDedup.filterMap fun c =>
      match allE.find? (isHEdge c), allE.find? (isVEdge c) with
      | some eH, some eV => some (c, eH, eV)
      | _, _ => none
  have hcross_spec : ∀ c ∈ allCrossPts G,
      ∃ eH eV, (c, eH, eV) ∈ crossList ∧ eH ∈ allE ∧ eV ∈ allE ∧ isHEdge c eH = true ∧ isVEdge c eV = true := by
    intro c hc
    obtain ⟨eH0, hH0, hpH0⟩ := hex_H c hc
    obtain ⟨eV0, hV0, hpV0⟩ := hex_V c hc
    cases hfH : allE.find? (isHEdge c) with
    | none => exact absurd (List.find?_eq_none.mp hfH eH0 hH0) (by simp [hpH0])
    | some eH =>
        cases hfV : allE.find? (isVEdge c) with
        | none => exact absurd (List.find?_eq_none.mp hfV eV0 hV0) (by simp [hpV0])
        | some eV =>
            refine ⟨eH, eV, ?_, List.mem_of_find?_eq_some hfH, List.mem_of_find?_eq_some hfV,
                    List.find?_some hfH, List.find?_some hfV⟩
            exact List.mem_filterMap.mpr ⟨c, List.mem_dedup.mpr hc, by simp [hfH, hfV]⟩
  -- Classify EVERY `e ∈ allE`: either `triAdj` OR `isHEdge c e` OR `isVEdge c e` for some `c ∈ allCrossPts G`!
  have hallE_char : ∀ e ∈ allE,
      triAdj (P1.pos e.u) (P1.pos e.v) ∨
      ∃ c ∈ allCrossPts G, isHEdge c e = true ∨ isVEdge c e = true := by
    intro e he
    rcases List.mem_map.mp he with ⟨it, hit, rfl⟩
    obtain ⟨it0, hit0, hst0⟩ := (hsteps1 (P1.pos it.1.u) (P1.pos it.1.v)).mp ⟨it, hit, Or.inl ⟨rfl, rfl⟩⟩
    rcases List.mem_map.mp hit0 with ⟨k, _, rfl⟩
    rcases fineChain_steps_char G hdeg k hst0 with hadj | ⟨c, hc, hH | hV⟩
    · exact Or.inl hadj
    · exact Or.inr ⟨c, hc, Or.inl (decide_eq_true hH)⟩
    · exact Or.inr ⟨c, hc, Or.inr (decide_eq_true hV)⟩
  -- Non-`triAdj` for crossing edges (distance 10 > 1)!
  have hH_not_tri : ∀ c e, isHEdge c e = true → ¬ triAdj (P1.pos e.u) (P1.pos e.v) := by
    intro c e h hadj
    simp only [isHEdge, decide_eq_true_eq] at h
    unfold triAdj ptSub dirList at hadj
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hadj
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [hu, hv] at hadj <;> simp only [ptAdd, ptScale, cW, cE] at hadj <;> omega
  have hV_not_tri : ∀ c e, isVEdge c e = true → ¬ triAdj (P1.pos e.u) (P1.pos e.v) := by
    intro c e h hadj
    simp only [isVEdge, decide_eq_true_eq] at h
    unfold triAdj ptSub dirList at hadj
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hadj
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [hu, hv] at hadj <;> simp only [ptAdd, ptScale, cS, cN] at hadj <;> omega
  -- Uniqueness of `(c, dir)` for any crossing edge:
  have hHV_disj : ∀ c₁ c₂ e, isHEdge c₁ e = true → isVEdge c₂ e = true → False := by
    intro c₁ c₂ e hH hV
    simp only [isHEdge, isVEdge, decide_eq_true_eq] at hH hV
    rcases hH with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases hV with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩ <;>
    · have h1 := congrArg Prod.fst (hu1.symm.trans hu2); have h2 := congrArg Prod.fst (hv1.symm.trans hv2)
      simp only [ptAdd, ptScale, cW, cE, cS, cN] at h1 h2; omega
  have hHH_eq : ∀ c₁ c₂ e, isHEdge c₁ e = true → isHEdge c₂ e = true → c₁ = c₂ := by
    intro c₁ c₂ e h1 h2
    simp only [isHEdge, decide_eq_true_eq] at h1 h2
    rcases h1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases h2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩ <;>
    · have hx1 := congrArg Prod.fst (hu1.symm.trans hu2); have hx2 := congrArg Prod.fst (hv1.symm.trans hv2)
      have hy1 := congrArg Prod.snd (hu1.symm.trans hu2)
      simp only [ptAdd, ptScale, cW, cE] at hx1 hx2 hy1
      exact Prod.ext (by omega) (by omega)
  have hVV_eq : ∀ c₁ c₂ e, isVEdge c₁ e = true → isVEdge c₂ e = true → c₁ = c₂ := by
    intro c₁ c₂ e h1 h2
    simp only [isVEdge, decide_eq_true_eq] at h1 h2
    rcases h1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases h2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩ <;>
    · have hy1 := congrArg Prod.snd (hu1.symm.trans hu2); have hy2 := congrArg Prod.snd (hv1.symm.trans hv2)
      have hx1 := congrArg Prod.fst (hu1.symm.trans hu2)
      simp only [ptAdd, ptScale, cS, cN] at hy1 hy2 hx1
      exact Prod.ext (by omega) (by omega)
  -- `crossPtsDedup` is `Nodup`, hence `crossList.map Prod.fst` is `Nodup`!
  have hallCross_nd : crossPtsDedup.Nodup := List.nodup_dedup _
  have hcross_fst_nd : (crossList.map Prod.fst).Nodup := by
    have hsub : crossList.map Prod.fst = crossPtsDedup := by
      dsimp only [crossList]
      have hfm : ∀ l : List Point, (∀ c ∈ l, ∃ eH eV, allE.find? (isHEdge c) = some eH ∧ allE.find? (isVEdge c) = some eV) →
          (l.filterMap fun c => match allE.find? (isHEdge c), allE.find? (isVEdge c) with | some eH, some eV => some (c, eH, eV) | _, _ => none).map Prod.fst = l := by
        intro l hl; induction l with
        | nil => rfl
        | cons c tl ih =>
            obtain ⟨eH, eV, hfH, hfV⟩ := hl c List.mem_cons_self
            simp only [List.filterMap_cons, hfH, hfV, List.map_cons]
            congr 1; exact ih (fun c' hc' => hl c' (List.mem_cons_of_mem c hc'))
      exact hfm crossPtsDedup (fun c hc => by
        have hc' := List.mem_dedup.mp hc
        obtain ⟨eH0, hH0, hpH0⟩ := hex_H c hc'; obtain ⟨eV0, hV0, hpV0⟩ := hex_V c hc'
        cases hfH : allE.find? (isHEdge c) with
        | none => exact absurd (List.find?_eq_none.mp hfH eH0 hH0) (by simp [hpH0])
        | some eH =>
            cases hfV : allE.find? (isVEdge c) with
            | none => exact absurd (List.find?_eq_none.mp hfV eV0 hV0) (by simp [hpV0])
            | some eV => exact ⟨eH, eV, rfl, rfl⟩)
    rw [hsub]; exact hallCross_nd
  -- Prove `(triE ++ crossList.flatMap fun x => [x.2.1, x.2.2]).Perm allE` via `Nodup` + same membership!
  have hallE_self_nd : allE.Nodup :=
    List.Nodup.of_map (fun e => (e.u, e.v)) hallE_nodup
  have hcomb_nd : (triE ++ crossList.flatMap fun x => [x.2.1, x.2.2]).Nodup := by
    have htri_nd : triE.Nodup := hallE_self_nd.filter _
    have hcross_flat_nd : (crossList.flatMap fun x => [x.2.1, x.2.2]).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_filterMap.mp hx with ⟨c, _, hfx⟩
        cases hfH : allE.find? (isHEdge c) with
        | none => simp [hfH] at hfx
        | some eH =>
            cases hfV : allE.find? (isVEdge c) with
            | none => simp [hfH, hfV] at hfx
            | some eV =>
                simp only [hfH, hfV, Option.some.injEq] at hfx; subst hfx
                rw [List.nodup_cons]; refine ⟨?_, List.nodup_singleton _⟩
                simp only [List.mem_singleton]
                intro heq; subst heq
                exact hHV_disj c c eH (List.find?_some hfH) (List.find?_some hfV)
      · have hnd_cl : crossList.Nodup := List.Nodup.of_map Prod.fst hcross_fst_nd
        exact hnd_cl.pairwise_of_forall_ne fun x₁ hx1 x₂ hx2 hne => by
          apply List.disjoint_left.mpr; intro e he1 he2
          rcases List.mem_filterMap.mp hx1 with ⟨c₁, _, hfx1⟩
          rcases List.mem_filterMap.mp hx2 with ⟨c₂, _, hfx2⟩
          cases hfH1 : allE.find? (isHEdge c₁) with
          | none => simp [hfH1] at hfx1
          | some eH1 =>
              cases hfV1 : allE.find? (isVEdge c₁) with
              | none => simp [hfH1, hfV1] at hfx1
              | some eV1 =>
                  simp only [hfH1, hfV1, Option.some.injEq] at hfx1; subst hfx1
                  cases hfH2 : allE.find? (isHEdge c₂) with
                  | none => simp [hfH2] at hfx2
                  | some eH2 =>
                      cases hfV2 : allE.find? (isVEdge c₂) with
                      | none => simp [hfH2, hfV2] at hfx2
                      | some eV2 =>
                          simp only [hfH2, hfV2, Option.some.injEq] at hfx2; subst hfx2
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at he1 he2
                          have hc_eq : c₁ = c₂ := by
                            rcases he1 with rfl | rfl <;> rcases he2 with h | h
                            · exact hHH_eq c₁ c₂ e (List.find?_some hfH1) (h ▸ List.find?_some hfH2)
                            · exact (hHV_disj c₁ c₂ e (List.find?_some hfH1) (h ▸ List.find?_some hfV2)).elim
                            · exact (hHV_disj c₂ c₁ e (h ▸ List.find?_some hfH2) (List.find?_some hfV1)).elim
                            · exact hVV_eq c₁ c₂ e (List.find?_some hfV1) (h ▸ List.find?_some hfV2)
                          subst hc_eq
                          rw [hfH1] at hfH2; injection hfH2 with heH
                          rw [hfV1] at hfV2; injection hfV2 with heV
                          exact hne (by simp [heH, heV])
    rw [List.nodup_append]
    refine ⟨htri_nd, hcross_flat_nd, fun a ha b hb heq => ?_⟩
    subst heq
    have htri_a : triAdj (P1.pos a.u) (P1.pos a.v) := by
      have := (List.mem_filter.mp ha).2; simpa using this
    rcases List.mem_flatMap.mp hb with ⟨x, hx, ha_x⟩
    rcases List.mem_filterMap.mp hx with ⟨c, _, hfx⟩
    cases hfH : allE.find? (isHEdge c) with
    | none => simp [hfH] at hfx
    | some eH =>
        cases hfV : allE.find? (isVEdge c) with
        | none => simp [hfH, hfV] at hfx
        | some eV =>
            simp only [hfH, hfV, Option.some.injEq] at hfx; subst hfx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_x
            rcases ha_x with rfl | rfl
            · exact hH_not_tri c a (List.find?_some hfH) htri_a
            · exact hV_not_tri c a (List.find?_some hfV) htri_a
  have hperm : (triE ++ crossList.flatMap fun x => [x.2.1, x.2.2]).Perm allE := by
    refine (List.perm_ext_iff_of_nodup hcomb_nd hallE_self_nd).mpr fun e => ?_
    constructor
    · intro h
      rcases List.mem_append.mp h with h1 | h2
      · exact (List.mem_filter.mp h1).1
      · rcases List.mem_flatMap.mp h2 with ⟨x, hx, hex⟩
        rcases List.mem_filterMap.mp hx with ⟨c, _, hfx⟩
        cases hfH : allE.find? (isHEdge c) with
        | none => simp [hfH] at hfx
        | some eH =>
            cases hfV : allE.find? (isVEdge c) with
            | none => simp [hfH, hfV] at hfx
            | some eV =>
                simp only [hfH, hfV, Option.some.injEq] at hfx; subst hfx
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
                rcases hex with rfl | rfl
                · exact List.mem_of_find?_eq_some hfH
                · exact List.mem_of_find?_eq_some hfV
    · intro he
      rcases hallE_char e he with hadj | ⟨c, hc, hH | hV⟩
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨he, decide_eq_true hadj⟩)
      · refine List.mem_append_right _ ?_
        obtain ⟨eH, eV, hx, hH_mem, _, hH_p, _⟩ := hcross_spec c hc
        have he_eq : e = eH := by
          simp only [isHEdge, decide_eq_true_eq] at hH hH_p
          exact hallE_uniq he hH_mem (by
            rcases hH with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hH_p with ⟨c', d'⟩ | ⟨c', d'⟩
            · exact Or.inl ⟨a.trans c'.symm, b.trans d'.symm⟩
            · exact Or.inr ⟨a.trans d'.symm, b.trans c'.symm⟩
            · exact Or.inr ⟨a.trans d'.symm, b.trans c'.symm⟩
            · exact Or.inl ⟨a.trans c'.symm, b.trans d'.symm⟩)
        subst he_eq
        exact List.mem_flatMap.mpr ⟨(c, e, eV), hx, List.mem_cons_self⟩
      · refine List.mem_append_right _ ?_
        obtain ⟨eH, eV, hx, _, hV_mem, _, hV_p⟩ := hcross_spec c hc
        have he_eq : e = eV := by
          simp only [isVEdge, decide_eq_true_eq] at hV hV_p
          exact hallE_uniq he hV_mem (by
            rcases hV with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hV_p with ⟨c', d'⟩ | ⟨c', d'⟩
            · exact Or.inl ⟨a.trans c'.symm, b.trans d'.symm⟩
            · exact Or.inr ⟨a.trans d'.symm, b.trans c'.symm⟩
            · exact Or.inr ⟨a.trans d'.symm, b.trans c'.symm⟩
            · exact Or.inl ⟨a.trans c'.symm, b.trans d'.symm⟩)
        subst he_eq
        exact List.mem_flatMap.mpr ⟨(c, eH, e), hx, List.mem_cons_of_mem _ List.mem_cons_self⟩
  -- Build `CPT : CrossingPreTri`!
  let CPT : CrossingPreTri := {
    N := P1.N
    pos := P1.pos
    pos_inj := P1.pos_inj
    const := P1.const
    triEdges := triE
    crossings := crossList
    tri_nodup := by
      -- Sublist of `allE`, so `triE.map (u, v)` is a sublist of `allE.map (u, v)`!
      exact hallE_nodup.sublist ((List.filter_sublist).map _)
    tri_lt := fun e he => hallE_lt e (List.mem_filter.mp he).1
    tri_nonzero := fun e he => hallE_nz e (List.mem_filter.mp he).1
    tri_adj := fun e he => of_decide_eq_true (List.mem_filter.mp he).2
    cross_centers_nodup := hcross_fst_nd
    cross_nonzero := by
      intro x hx
      rcases List.mem_filterMap.mp hx with ⟨c, _, hfx⟩
      cases hfH : allE.find? (isHEdge c) with
      | none => simp [hfH] at hfx
      | some eH =>
          cases hfV : allE.find? (isVEdge c) with
          | none => simp [hfH, hfV] at hfx
          | some eV =>
              simp only [hfH, hfV, Option.some.injEq] at hfx; subst hfx
              exact ⟨hallE_nz eH (List.mem_of_find?_eq_some hfH), hallE_nz eV (List.mem_of_find?_eq_some hfV)⟩
    cross_H_ends := by
      intro x hx
      rcases List.mem_filterMap.mp hx with ⟨c, _, hfx⟩
      cases hfH : allE.find? (isHEdge c) with
      | none => simp [hfH] at hfx
      | some eH =>
          cases hfV : allE.find? (isVEdge c) with
          | none => simp [hfH, hfV] at hfx
          | some eV =>
              simp only [hfH, hfV, Option.some.injEq] at hfx; subst hfx
              have hH := List.find?_some hfH; dsimp only [isHEdge] at hH; exact of_decide_eq_true hH
    cross_V_ends := by
      intro x hx
      rcases List.mem_filterMap.mp hx with ⟨c, _, hfx⟩
      cases hfH : allE.find? (isHEdge c) with
      | none => simp [hfH] at hfx
      | some eH =>
          cases hfV : allE.find? (isVEdge c) with
          | none => simp [hfH, hfV] at hfx
          | some eV =>
              simp only [hfH, hfV, Option.some.injEq] at hfx; subst hfx
              have hV := List.find?_some hfV; dsimp only [isVEdge] at hV; exact of_decide_eq_true hV
    box_empty := by
      intro x hx i d hd hW hE hN hS' heq
      rcases List.mem_filterMap.mp hx with ⟨c, hc, hfx⟩
      have hc' := List.mem_dedup.mp hc
      cases hfH : allE.find? (isHEdge c) with
      | none => simp [hfH] at hfx
      | some eH =>
          cases hfV : allE.find? (isVEdge c) with
          | none => simp [hfH, hfV] at hfx
          | some eV =>
              simp only [hfH, hfV, Option.some.injEq] at hfx; subst hfx
              have hbe := fine_box_empty G hdeg ((mem_allCrossPts_iff G c).mp hc') hd hW hE hN hS'
              have hi_mem := (hverts1 (P1.pos i)).mp ⟨i, rfl⟩
              rw [heq] at hi_mem
              rcases hi_mem with ⟨w, hw⟩ | hflat
              · exact hbe.1 w hw
              · rcases List.mem_flatMap.mp hflat with ⟨it, hit, hmem⟩
                rcases List.mem_map.mp hit with ⟨k, _, rfl⟩
                exact hbe.2 k hmem
  }
  have hCPT_mat : CPT.ham.toMatrix = P1.ham.toMatrix := by
    unfold CrossingPreTri.ham PathGraph.ham SignedHeisHam.toMatrix
    dsimp only [CPT]
    change _ + edgeListMat _ = _ + edgeListMat allE
    rw [edgeListMat_perm hperm]
  have hCPT_norm : CPT.ham.totNorm = P1.ham.totNorm := by
    exact totNorm_of_perm P1.const hperm
  have hCPT_len : CPT.ham.edges.length = P1.items.length := by
    change (triE ++ crossList.flatMap fun x => [x.2.1, x.2.2]).length = P1.items.length
    rw [hperm.length_eq]; simp [allE]
  have hP0_items_len : P0.items.length = G.ham.edges.length := by simp [P0, items0]
  refine ⟨CPT, ?_, ?_, ?_, ?_⟩
  · dsimp only [CPT]; rw [hP0_items_len] at hN1; exact hN1
  · rw [hCPT_len]; rw [hP0_items_len] at hE1; exact hE1
  · rw [hCPT_norm]; rw [hP0_ham, hP0_items_len] at hnorm1; exact hnorm1
  · rw [hCPT_mat]; rw [hP0_ham] at herr1; exact herr1

set_option maxHeartbeats 1600000 in
/-- **MASTER THEOREM: UNCONDITIONAL `GridSignedHeis R` → POSITIVE TRIANGULAR HEISENBERG REDUCTION**:
    For ANY fixed interaction radius `R : ℕ`, there exist explicit constants `C_N, C_E : ℕ`, `C_W : ℝ`,
    `D_W : ℕ` (depending ONLY on `R`!) such that for EVERY `G : GridSignedHeis R` and EVERY `ε > 0`,
    there exist `sites : List Point` (`Nodup`), strictly positive rational triangular-lattice `weights`,
    and energy shift `C_shift : ℝ` with:
    - `sites.length ≤ G.N + C_N * G.ham.edges.length`
    - `weights.length ≤ C_E * G.ham.edges.length`
    - `∀ e ∈ weights, 0 < e.2.2 ∧ (e.2.2 : ℝ) ≤ C_W * (G.ham.totNorm + |E| + 1/ε + ε + 1) ^ D_W`
    - `∀ e ∈ weights, triAdj sites[e.1.val] sites[e.2.1.val]`
    - `|E_0(H_posTri) + C_shift - E_0(G.ham)| ≤ ε`! -/
theorem gridSignedHeis_to_posTri (R : ℕ) :
    ∃ (C_N C_E : ℕ) (C_W : ℝ) (D_W : ℕ), 0 < C_W ∧
      ∀ (G : GridSignedHeis R) {ε : ℝ} (_hε : 0 < ε),
        ∃ (sites : List Point) (_hnd : sites.Nodup)
          (weights : List (Fin sites.length × Fin sites.length × ℚ))
          (C_shift : ℝ),
          sites.length ≤ G.N + C_N * G.ham.edges.length ∧
          weights.length ≤ C_E * G.ham.edges.length ∧
          (∀ e ∈ weights, 0 < e.2.2) ∧
          (∀ e ∈ weights, (e.2.2 : ℝ) ≤ C_W * (G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / ε + ε + 1) ^ D_W) ∧
          (∀ e ∈ weights, triAdj sites[e.1.val] sites[e.2.1.val]) ∧
          |groundEnergy ((weights.map fun e => ((e.2.2 : ℝ) : ℂ) • heisenberg sites.length e.1 e.2.1).sum) +
            C_shift - groundEnergy G.ham.toMatrix| ≤ ε := by
  let R1 := deg3Radius R
  let Kdeg := 3 ^ (deg3Rounds R + 1)
  let mSub := routeSubdivRounds R1
  let Ksub := 3 ^ mSub
  -- Monomial bounds for each of the 4 stages (`reduceDegToThree`, `subdivideOddPaths mSub`, `crossingPreTri_to_signedTri`, `signedTri_to_posTri`)!
  let D1 : ℕ := 16 ^ (deg3Rounds R + 1)
  obtain ⟨C1, hC1, hmono1⟩ := deg3NormBound_poly R
  obtain ⟨C2, D2m, hC2, hmono2⟩ := polyIter_le_monomial mSub
  obtain ⟨C3, D3m, hC3, hmono3⟩ := polyIter_le_monomial 3
  -- Stage 1 bound on `B1 := G1.totNorm + |E1| + 1/(ε/4) + ε/4 + 1` in terms of `B := G.totNorm + |E| + 1/ε + ε + 1`:
  let D1' : ℕ := max D1 1
  let A1 : ℝ := C1 * (4 : ℝ) ^ D1 + (Kdeg : ℝ) + 6
  have hA1 : 1 ≤ A1 := by
    have : (0 : ℝ) ≤ C1 * (4 : ℝ) ^ D1 + (Kdeg : ℝ) := by positivity
    dsimp only [A1]; linarith
  -- Stage 2 (`deg3Grid_to_crossingPreTri` with `ε/4`):
  let K2in : ℝ := (Ksub : ℝ) * (4 * (mSub : ℝ) + 4) * A1
  let D2 : ℕ := max (D1' * D2m) 1
  let A2 : ℝ := C2 * K2in ^ D2m + (Ksub : ℝ) * (Kdeg : ℝ) + 6
  have hK2in : 1 ≤ K2in := by
    have hk : (1 : ℝ) ≤ (Ksub : ℝ) := by exact_mod_cast (Nat.one_le_pow mSub 3 (by decide) : 1 ≤ Ksub)
    have hm : (1 : ℝ) ≤ 4 * (mSub : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) mSub]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk hm) hA1
  have hD2_pos : 1 ≤ D2 := le_max_right _ 1
  have hA2 : 1 ≤ A2 := by
    have : (0 : ℝ) ≤ C2 * K2in ^ D2m + (Ksub : ℝ) * (Kdeg : ℝ) := by positivity
    dsimp only [A2]; linarith
  -- Stage 3 (`crossingPreTri_to_signedTri` with `ε/4`):
  let K3in : ℝ := 27 * ((3 * 10 ^ 20 : ℝ) * 2 ^ 16 + 20)
  let D3 : ℕ := max ((16 * D2) * D3m) 1
  let A3 : ℝ := C3 * (K3in * A2 ^ 16) ^ D3m + 140 * (Ksub : ℝ) * (Kdeg : ℝ) + 6
  have hK3in : 1 ≤ K3in := by norm_num [K3in]
  have hD3_pos : 1 ≤ D3 := le_max_right _ 1
  have hA3 : 1 ≤ A3 := by
    have : (0 : ℝ) ≤ C3 * (K3in * A2 ^ 16) ^ D3m + 140 * (Ksub : ℝ) * (Kdeg : ℝ) := by positivity
    dsimp only [A3]; linarith
  -- Stage 4 (`signedTri_to_posTri` with `ε/4`):
  let C_W : ℝ := ((10 : ℝ) ^ 12 * A3 ^ 15) ^ 350
  let D_W : ℕ := (15 * D3) * 350
  let C_N : ℕ := Kdeg + (Ksub - 1) * Kdeg + 250 * (Ksub * Kdeg) + 26 * (140 * (Ksub * Kdeg))
  let C_E : ℕ := 36 * (140 * (Ksub * Kdeg))
  refine ⟨C_N, C_E, C_W, D_W, by positivity, ?_⟩
  intro G ε hε
  have hε4 : 0 < ε / 4 := by positivity
  -- Execute the 4 stages!
  obtain ⟨G1, hdeg1, hN1, hE1, hnorm1, herr1⟩ := reduceDegToThree G hε4
  obtain ⟨CPT, hN2, hE2, hnorm2, herr2⟩ := deg3Grid_to_crossingPreTri G1 hdeg1 hε4
  obtain ⟨G3, hN3, hE3, hnorm3, herr3⟩ := crossingPreTri_to_signedTri CPT hε4
  obtain ⟨sites, hnd, weights, C_shift, hN4, hE4, hpos, hw_le, hadj, herr4⟩ := signedTri_to_posTri G3 hε4
  refine ⟨sites, hnd, weights, C_shift, ?_, ?_, hpos, ?_, hadj, ?_⟩
  · -- Vertex count bound:
    have hE2' : CPT.ham.edges.length ≤ Ksub * Kdeg * G.ham.edges.length := by
      calc CPT.ham.edges.length ≤ Ksub * G1.ham.edges.length := hE2
        _ ≤ Ksub * (Kdeg * G.ham.edges.length) := Nat.mul_le_mul_left Ksub hE1
        _ = Ksub * Kdeg * G.ham.edges.length := by ring
    have hE3' : G3.ham.edges.length ≤ 140 * (Ksub * Kdeg) * G.ham.edges.length := by
      calc G3.ham.edges.length ≤ 140 * CPT.ham.edges.length := hE3
        _ ≤ 140 * (Ksub * Kdeg * G.ham.edges.length) := Nat.mul_le_mul_left 140 hE2'
        _ = 140 * (Ksub * Kdeg) * G.ham.edges.length := by ring
    have hN1' : G1.N ≤ G.N + Kdeg * G.ham.edges.length := hN1
    have hN2a : CPT.N ≤ G1.N + (Ksub - 1) * G1.ham.edges.length := hN2
    have hN2' : CPT.N ≤ G.N + (Kdeg + (Ksub - 1) * Kdeg) * G.ham.edges.length := by
      have hmul : (Ksub - 1) * G1.ham.edges.length ≤ (Ksub - 1) * (Kdeg * G.ham.edges.length) :=
        Nat.mul_le_mul_left _ hE1
      have hring : Kdeg * G.ham.edges.length + (Ksub - 1) * (Kdeg * G.ham.edges.length) =
          (Kdeg + (Ksub - 1) * Kdeg) * G.ham.edges.length := by ring
      omega
    have hN3' : G3.N ≤ G.N + (Kdeg + (Ksub - 1) * Kdeg + 250 * (Ksub * Kdeg)) * G.ham.edges.length := by
      have hmul : 250 * CPT.ham.edges.length ≤ 250 * (Ksub * Kdeg * G.ham.edges.length) :=
        Nat.mul_le_mul_left 250 hE2'
      have hring : (Kdeg + (Ksub - 1) * Kdeg) * G.ham.edges.length + 250 * (Ksub * Kdeg * G.ham.edges.length) =
          (Kdeg + (Ksub - 1) * Kdeg + 250 * (Ksub * Kdeg)) * G.ham.edges.length := by ring
      omega
    have hmul4 : 26 * G3.ham.edges.length ≤ 26 * (140 * (Ksub * Kdeg) * G.ham.edges.length) :=
      Nat.mul_le_mul_left 26 hE3'
    have hring4 : (Kdeg + (Ksub - 1) * Kdeg + 250 * (Ksub * Kdeg)) * G.ham.edges.length +
        26 * (140 * (Ksub * Kdeg) * G.ham.edges.length) = C_N * G.ham.edges.length := by
      dsimp only [C_N]; ring
    omega
  · -- Edge count bound:
    calc weights.length ≤ 36 * G3.ham.edges.length := hE4
      _ ≤ 36 * (140 * CPT.ham.edges.length) := Nat.mul_le_mul_left 36 hE3
      _ ≤ 36 * (140 * (Ksub * G1.ham.edges.length)) := Nat.mul_le_mul_left 36 (Nat.mul_le_mul_left 140 hE2)
      _ ≤ 36 * (140 * (Ksub * (Kdeg * G.ham.edges.length))) :=
          Nat.mul_le_mul_left 36 (Nat.mul_le_mul_left 140 (Nat.mul_le_mul_left Ksub hE1))
      _ = C_E * G.ham.edges.length := by dsimp only [C_E]; ring
  · -- Weight polynomial bound:
    set B : ℝ := G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / ε + ε + 1
    have hG0 := G.ham.totNorm_nonneg
    have hE0 : (0 : ℝ) ≤ (G.ham.edges.length : ℝ) := Nat.cast_nonneg _
    have hinv0 : (0 : ℝ) < 1 / ε := by positivity
    have hB1 : 1 ≤ B := by dsimp only [B]; linarith only [hG0, hE0, hinv0, hε]
    have h4B1 : 1 ≤ 4 * B := by linarith only [hB1]
    have hinv4 : 1 / (ε / 4) = 4 * (1 / ε) := by field_simp [hε.ne']
    have hE_le_B : (G.ham.edges.length : ℝ) ≤ B := by dsimp only [B]; linarith only [hG0, hinv0, hε]
    have hinv_le_B : 1 / ε ≤ B := by dsimp only [B]; linarith only [hG0, hE0, hε]
    have heps_le_B : ε / 4 ≤ B := by dsimp only [B]; linarith only [hG0, hE0, hinv0, hε]
    have hpow_le : ∀ {a b : ℕ}, a ≤ b → B ^ a ≤ B ^ b := fun hab => pow_le_pow_right₀ hB1 hab
    -- Stage 1 norm bound: `G1.ham.totNorm ≤ C1 * 4 ^ D1 * B ^ D1'`
    have hG1_norm : G1.ham.totNorm ≤ C1 * 4 ^ D1 * B ^ D1' := by
      have harg : G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / (ε / 4) + ε / 4 + 1 ≤ 4 * B := by
        rw [hinv4]; dsimp only [B]; linarith only [hG0, hE0, hinv0, hε]
      have hnn : 0 ≤ G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / (ε / 4) + ε / 4 + 1 := by
        have : 0 < 1 / (ε / 4) := by positivity
        linarith only [hG0, hE0, this, hε4]
      have hdeg_mono : deg3NormBound R (G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / (ε / 4) + ε / 4 + 1) ≤
          deg3NormBound R (4 * B) := by
        unfold deg3NormBound
        have h3nn : (0 : ℝ) ≤ (3 : ℝ) ^ (deg3Rounds R) := by positivity
        refine polyIterFork_mono _ (by positivity) (mul_le_mul_of_nonneg_left ?_ h3nn)
        have hp16 : (2 * (G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / (ε / 4) + ε / 4 + 1)) ^ 16 ≤
            (2 * (4 * B)) ^ 16 := pow_le_pow_left₀ (by linarith) (by linarith) 16
        have hlin : (2 * (deg3Rounds R : ℝ) + 7) * (G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / (ε / 4) + ε / 4 + 1) ≤
            (2 * (deg3Rounds R : ℝ) + 7) * (4 * B) :=
          mul_le_mul_of_nonneg_left harg (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_left hp16 (by positivity)) hlin
      calc G1.ham.totNorm ≤ deg3NormBound R (4 * B) := le_trans hnorm1 hdeg_mono
        _ ≤ C1 * (4 * B) ^ D1 := hmono1 h4B1
        _ = C1 * 4 ^ D1 * B ^ D1 := by rw [mul_pow, mul_assoc]
        _ ≤ C1 * 4 ^ D1 * B ^ D1' :=
            mul_le_mul_of_nonneg_left (hpow_le (le_max_left D1 1)) (by positivity)
    -- Stage 2 norm bound: `CPT.ham.totNorm ≤ C2 * K2in ^ D2m * B ^ D2`
    have hE1_R : (G1.ham.edges.length : ℝ) ≤ (Kdeg : ℝ) * B := by
      have h1 : (G1.ham.edges.length : ℝ) ≤ (Kdeg : ℝ) * (G.ham.edges.length : ℝ) := by exact_mod_cast hE1
      exact le_trans h1 (mul_le_mul_of_nonneg_left hE_le_B (Nat.cast_nonneg _))
    have hBD1' : B ≤ B ^ D1' := by simpa using hpow_le (le_max_right D1 1)
    have hCPT_norm : CPT.ham.totNorm ≤ C2 * K2in ^ D2m * B ^ D2 := by
      have harg2 : (Ksub : ℝ) * (G1.ham.totNorm + (G1.ham.edges.length : ℝ) + ((mSub : ℝ) + 1) / (ε / 4) + ε / 4 + 1) ≤
          K2in * B ^ D1' := by
        have hdiv : ((mSub : ℝ) + 1) / (ε / 4) = (4 * (mSub : ℝ) + 4) * (1 / ε) := by field_simp [hε.ne']
        have hdiv_le : (4 * (mSub : ℝ) + 4) * (1 / ε) ≤ (4 * (mSub : ℝ) + 4) * B :=
          mul_le_mul_of_nonneg_left hinv_le_B (by positivity)
        have hm1 : (1 : ℝ) ≤ 4 * (mSub : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) mSub]
        have hB_le_D1 : B ≤ B ^ D1' := hBD1'
        have h1_le_D1 : 1 ≤ B ^ D1' := one_le_pow₀ hB1
        have hE1_le : (G1.ham.edges.length : ℝ) ≤ (Kdeg : ℝ) * B ^ D1' :=
          le_trans hE1_R (mul_le_mul_of_nonneg_left hB_le_D1 (Nat.cast_nonneg _))
        have hinner : G1.ham.totNorm + (G1.ham.edges.length : ℝ) + ((mSub : ℝ) + 1) / (ε / 4) + ε / 4 + 1 ≤
            (4 * (mSub : ℝ) + 4) * A1 * B ^ D1' := by
          rw [hdiv]
          have h4m_ge1 : (1 : ℝ) ≤ 4 * (mSub : ℝ) + 4 := hm1
          have hA1_part : C1 * 4 ^ D1 * B ^ D1' + (Kdeg : ℝ) * B ^ D1' + (4 * (mSub : ℝ) + 4) * B ^ D1' + B ^ D1' + B ^ D1' ≤
              (4 * (mSub : ℝ) + 4) * (C1 * 4 ^ D1 + (Kdeg : ℝ) + 6) * B ^ D1' := by
            have hnn_B : 0 ≤ B ^ D1' := by positivity
            have hnn_C : 0 ≤ C1 * 4 ^ D1 := by positivity
            have hnn_K : 0 ≤ (Kdeg : ℝ) := Nat.cast_nonneg _
            have hcoef : C1 * 4 ^ D1 + (Kdeg : ℝ) + (4 * (mSub : ℝ) + 4) + 1 + 1 ≤
                (4 * (mSub : ℝ) + 4) * (C1 * 4 ^ D1 + (Kdeg : ℝ) + 6) := by
              nlinarith only [h4m_ge1, hnn_C, hnn_K]
            have hmul := mul_le_mul_of_nonneg_right hcoef hnn_B
            linarith only [hmul]
          have hdiv_D1 : (4 * (mSub : ℝ) + 4) * (1 / ε) ≤ (4 * (mSub : ℝ) + 4) * B ^ D1' :=
            le_trans hdiv_le (mul_le_mul_of_nonneg_left hB_le_D1 (by positivity))
          dsimp only [A1]
          linarith only [hG1_norm, hE1_le, hdiv_D1, heps_le_B, hB_le_D1, h1_le_D1, hA1_part]
        dsimp only [K2in]
        have hks : (0 : ℝ) ≤ (Ksub : ℝ) := Nat.cast_nonneg _
        calc (Ksub : ℝ) * (G1.ham.totNorm + (G1.ham.edges.length : ℝ) + ((mSub : ℝ) + 1) / (ε / 4) + ε / 4 + 1)
            ≤ (Ksub : ℝ) * ((4 * (mSub : ℝ) + 4) * A1 * B ^ D1') := mul_le_mul_of_nonneg_left hinner hks
          _ = (Ksub : ℝ) * (4 * (mSub : ℝ) + 4) * A1 * B ^ D1' := by ring
      have harg2_nn : 0 ≤ (Ksub : ℝ) * (G1.ham.totNorm + (G1.ham.edges.length : ℝ) + ((mSub : ℝ) + 1) / (ε / 4) + ε / 4 + 1) := by
        have h0 := G1.ham.totNorm_nonneg; have h1 : (0 : ℝ) ≤ (G1.ham.edges.length : ℝ) := Nat.cast_nonneg _
        have h2 : 0 ≤ ((mSub : ℝ) + 1) / (ε / 4) := by positivity
        exact mul_nonneg (Nat.cast_nonneg _) (by linarith only [h0, h1, h2, hε4])
      have hK2B1 : 1 ≤ K2in * B ^ D1' :=
        one_le_mul_of_one_le_of_one_le hK2in (one_le_pow₀ hB1)
      have hcast_Ksub : (3 : ℝ) ^ mSub = (Ksub : ℝ) := by dsimp only [Ksub]; push_cast; rfl
      rw [hcast_Ksub] at hnorm2
      calc CPT.ham.totNorm ≤ polyIter mSub (K2in * B ^ D1') := le_trans hnorm2 (polyIter_mono mSub harg2_nn harg2)
        _ ≤ C2 * (K2in * B ^ D1') ^ D2m := hmono2 (K2in * B ^ D1') hK2B1
        _ = C2 * K2in ^ D2m * B ^ (D1' * D2m) := by rw [mul_pow, ← pow_mul, mul_assoc]
        _ ≤ C2 * K2in ^ D2m * B ^ D2 :=
            mul_le_mul_of_nonneg_left (hpow_le (le_max_left _ 1)) (by positivity)
    -- Stage 3 norm bound: `G3.ham.totNorm ≤ C3 * (K3in * A2 ^ 16) ^ D3m * B ^ D3`
    have hE2_R : (CPT.ham.edges.length : ℝ) ≤ (Ksub : ℝ) * (Kdeg : ℝ) * B := by
      have h1 : (CPT.ham.edges.length : ℝ) ≤ (Ksub : ℝ) * (Kdeg : ℝ) * (G.ham.edges.length : ℝ) := by
        have : CPT.ham.edges.length ≤ Ksub * Kdeg * G.ham.edges.length := by
          calc CPT.ham.edges.length ≤ Ksub * G1.ham.edges.length := hE2
            _ ≤ Ksub * (Kdeg * G.ham.edges.length) := Nat.mul_le_mul_left Ksub hE1
            _ = Ksub * Kdeg * G.ham.edges.length := by ring
        exact_mod_cast this
      exact le_trans h1 (mul_le_mul_of_nonneg_left hE_le_B (by positivity))
    have hB_le_D2 : B ≤ B ^ D2 := by simpa using hpow_le hD2_pos
    have h1_le_D2 : 1 ≤ B ^ D2 := one_le_pow₀ hB1
    have hB2_le : CPT.ham.totNorm + (CPT.ham.edges.length : ℝ) + 1 / (ε / 4) + ε / 4 + 1 ≤ A2 * B ^ D2 := by
      rw [hinv4]
      have hE2_D2 : (CPT.ham.edges.length : ℝ) ≤ (Ksub : ℝ) * (Kdeg : ℝ) * B ^ D2 :=
        le_trans hE2_R (mul_le_mul_of_nonneg_left hB_le_D2 (by positivity))
      dsimp only [A2]
      linarith only [hCPT_norm, hE2_D2, hinv_le_B, heps_le_B, hB_le_D2, h1_le_D2]
    have hG3_norm : G3.ham.totNorm ≤ C3 * (K3in * A2 ^ 16) ^ D3m * B ^ D3 := by
      set B2 : ℝ := CPT.ham.totNorm + (CPT.ham.edges.length : ℝ) + 1 / (ε / 4) + ε / 4 + 1
      have hB2_ge1 : 1 ≤ B2 := by
        have h0 := CPT.ham.totNorm_nonneg; have h1 : (0 : ℝ) ≤ (CPT.ham.edges.length : ℝ) := Nat.cast_nonneg _
        have h2 : 0 < 1 / (ε / 4) := by positivity
        dsimp only [B2]; linarith only [h0, h1, h2, hε4]
      have hB2_le_16 : B2 ≤ B2 ^ 16 := by simpa using pow_le_pow_right₀ hB2_ge1 (by decide : 1 ≤ 16)
      have harg3 : (27 : ℝ) * ((3 * 10 ^ 20 : ℝ) * (2 * B2) ^ 16 + 20 * B2) ≤ K3in * A2 ^ 16 * B ^ (16 * D2) := by
        have h1 : (27 : ℝ) * ((3 * 10 ^ 20 : ℝ) * (2 * B2) ^ 16 + 20 * B2) ≤ K3in * B2 ^ 16 := by
          have h20 : 20 * B2 ≤ 20 * B2 ^ 16 := mul_le_mul_of_nonneg_left hB2_le_16 (by norm_num)
          have hadd : (3 * 10 ^ 20 : ℝ) * (2 * B2) ^ 16 + 20 * B2 ≤
              ((3 * 10 ^ 20 : ℝ) * 2 ^ 16 + 20) * B2 ^ 16 := by
            have heq : (3 * 10 ^ 20 : ℝ) * (2 * B2) ^ 16 = (3 * 10 ^ 20 : ℝ) * 2 ^ 16 * B2 ^ 16 := by
              rw [mul_pow, ← mul_assoc]
            rw [heq, add_mul]
            exact add_le_add_right h20 _
          calc (27 : ℝ) * ((3 * 10 ^ 20 : ℝ) * (2 * B2) ^ 16 + 20 * B2)
              ≤ 27 * (((3 * 10 ^ 20 : ℝ) * 2 ^ 16 + 20) * B2 ^ 16) := mul_le_mul_of_nonneg_left hadd (by norm_num)
            _ = K3in * B2 ^ 16 := by dsimp only [K3in]; rw [← mul_assoc]
        have h2 : B2 ^ 16 ≤ (A2 * B ^ D2) ^ 16 := pow_le_pow_left₀ (by linarith) hB2_le 16
        calc (27 : ℝ) * ((3 * 10 ^ 20 : ℝ) * (2 * B2) ^ 16 + 20 * B2)
            ≤ K3in * B2 ^ 16 := h1
          _ ≤ K3in * (A2 * B ^ D2) ^ 16 := mul_le_mul_of_nonneg_left h2 (by linarith)
          _ = K3in * A2 ^ 16 * B ^ (16 * D2) := by rw [mul_pow, ← pow_mul, mul_comm D2 16, ← mul_assoc]
      have harg3_nn : 0 ≤ (27 : ℝ) * ((3 * 10 ^ 20 : ℝ) * (2 * B2) ^ 16 + 20 * B2) := by positivity
      have hK3B1 : 1 ≤ K3in * A2 ^ 16 * B ^ (16 * D2) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK3in (one_le_pow₀ hA2)) (one_le_pow₀ hB1)
      calc G3.ham.totNorm ≤ polyIter 3 (K3in * A2 ^ 16 * B ^ (16 * D2)) :=
            le_trans hnorm3 (polyIter_mono 3 harg3_nn harg3)
        _ ≤ C3 * (K3in * A2 ^ 16 * B ^ (16 * D2)) ^ D3m := hmono3 (K3in * A2 ^ 16 * B ^ (16 * D2)) hK3B1
        _ = C3 * (K3in * A2 ^ 16) ^ D3m * B ^ ((16 * D2) * D3m) := by rw [mul_pow, ← pow_mul, ← mul_assoc]
        _ ≤ C3 * (K3in * A2 ^ 16) ^ D3m * B ^ D3 :=
            mul_le_mul_of_nonneg_left (hpow_le (le_max_left _ 1)) (by positivity)
    -- Stage 4 weight bound:
    have hE3_R : (G3.ham.edges.length : ℝ) ≤ 140 * (Ksub : ℝ) * (Kdeg : ℝ) * B := by
      have h1 : (G3.ham.edges.length : ℝ) ≤ 140 * (Ksub : ℝ) * (Kdeg : ℝ) * (G.ham.edges.length : ℝ) := by
        have : G3.ham.edges.length ≤ 140 * Ksub * Kdeg * G.ham.edges.length := by
          calc G3.ham.edges.length ≤ 140 * CPT.ham.edges.length := hE3
            _ ≤ 140 * (Ksub * G1.ham.edges.length) := Nat.mul_le_mul_left 140 hE2
            _ ≤ 140 * (Ksub * (Kdeg * G.ham.edges.length)) := Nat.mul_le_mul_left 140 (Nat.mul_le_mul_left Ksub hE1)
            _ = 140 * Ksub * Kdeg * G.ham.edges.length := by ring
        exact_mod_cast this
      exact le_trans h1 (mul_le_mul_of_nonneg_left hE_le_B (by positivity))
    have hB_le_D3 : B ≤ B ^ D3 := by simpa using hpow_le hD3_pos
    have h1_le_D3 : 1 ≤ B ^ D3 := one_le_pow₀ hB1
    have hB3_le : G3.ham.totNorm + (G3.ham.edges.length : ℝ) + 1 / (ε / 4) + ε / 4 + 1 ≤ A3 * B ^ D3 := by
      rw [hinv4]
      have hE3_D3 : (G3.ham.edges.length : ℝ) ≤ 140 * (Ksub : ℝ) * (Kdeg : ℝ) * B ^ D3 :=
        le_trans hE3_R (mul_le_mul_of_nonneg_left hB_le_D3 (by positivity))
      dsimp only [A3]; rw [add_mul, add_mul]
      have htail : 4 * (1 / ε) + ε / 4 + 1 ≤ 6 * B ^ D3 := by
        linarith only [hinv_le_B, heps_le_B, hB_le_D3, h1_le_D3]
      calc G3.ham.totNorm + (G3.ham.edges.length : ℝ) + 4 * (1 / ε) + ε / 4 + 1
          = (G3.ham.totNorm + (G3.ham.edges.length : ℝ)) + (4 * (1 / ε) + ε / 4 + 1) := by ring
        _ ≤ (C3 * (K3in * A2 ^ 16) ^ D3m * B ^ D3 + 140 * (Ksub : ℝ) * (Kdeg : ℝ) * B ^ D3) + 6 * B ^ D3 :=
            add_le_add (add_le_add hG3_norm hE3_D3) htail
    intro e he
    have hB3_nn : 0 ≤ G3.ham.totNorm + (G3.ham.edges.length : ℝ) + 1 / (ε / 4) + ε / 4 + 1 := by
      have h0 := G3.ham.totNorm_nonneg; have h1 : (0 : ℝ) ≤ (G3.ham.edges.length : ℝ) := Nat.cast_nonneg _
      have h2 : 0 < 1 / (ε / 4) := by positivity
      linarith only [h0, h1, h2, hε4]
    calc (e.2.2 : ℝ)
        ≤ ((10 : ℝ) ^ 12 * (G3.ham.totNorm + (G3.ham.edges.length : ℝ) + 1 / (ε / 4) + ε / 4 + 1) ^ 15) ^ 350 := hw_le e he
      _ ≤ ((10 : ℝ) ^ 12 * (A3 * B ^ D3) ^ 15) ^ 350 := by
          refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB3_nn hB3_le 15) (by positivity)) 350
      _ = C_W * B ^ D_W := by
          dsimp only [C_W, D_W]
          rw [mul_pow A3 (B ^ D3) 15, ← mul_assoc, mul_pow _ ((B ^ D3) ^ 15) 350, ← pow_mul, ← pow_mul]
          have hexp : D3 * (15 * 350) = 15 * D3 * 350 := by ring
          rw [hexp]
  · -- Total ground-energy error `≤ ε / 4 + ε / 4 + ε / 4 + ε / 4 = ε`!
    have h1 := abs_le.mp herr1; have h2 := abs_le.mp herr2
    have h3 := abs_le.mp herr3; have h4 := abs_le.mp herr4
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.1, h3.1, h4.1], by linarith only [h1.2, h2.2, h3.2, h4.2]⟩

end
end QMC.Preconditions.GridToSignedTri
