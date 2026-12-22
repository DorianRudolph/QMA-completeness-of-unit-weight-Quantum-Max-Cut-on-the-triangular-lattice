import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import QMC.Routing.InducedLattice
import QMC.Preconditions.SingletDimerBDL
import QMC.Preconditions.SignedToPosTri
import QMC.Preconditions.SubdivideGrid

/-!
# Kernel-Verified `[-5, 5]^2` Crossing Box & Parallel Crossing Resolution on `𝕋`

Given a `CrossingPreTri` — a simple signed Heisenberg graph on `ℤ²` whose edges are either
unit triangular-lattice edges (`triAdj`) or paired 90°-crossing edges `(13c + (-5,0), 13c + (5,0))`
and `(13c + (0,-5), 13c + (0,5))` around distinct coarse centers `c` whose boxes `13c + [-5, 5]^2`
contain no other vertices — resolves ALL crossings simultaneously via:

1. **1 parallel `DimerGadget.crossing` round** (placing `A = 13c + (-1,1)`, `B = 13c + (0,0)`),
2. **3 parallel `SubdivideGrid.subdivideOddPaths` rounds** along kernel-verified (`by decide`)
   internally vertex-disjoint odd-length (`5` and `11`) `𝕋`-paths inside `[-5, 5]^2`.

Produces a genuine `SignedTriHam` with linear vertex/edge blowup, explicit polynomial `totNorm`,
and `|E_0(G') - E_0(G)| ≤ ε`!
-/

namespace QMC.Preconditions.CrossBoxTri

open Matrix BigOperators Finset QMC.Spin QMC.Routing QMC.Reduction
open QMC.Preconditions.BDL QMC.Preconditions.Mediator QMC.Preconditions.SingletDimer
open QMC.Preconditions.SignedToPosTri QMC.Preconditions.SubdivideGrid

/-! ### 1. Kernel-Verified `[-5, 5]^2` Crossing Box Geometry (`by decide`) -/

def cW : Point := (-5, 0)
def cE : Point := (5, 0)
def cN : Point := (0, 5)
def cS : Point := (0, -5)
def cA : Point := (-1, 1)
def cB : Point := (0, 0)

def cbWA : List Point := [(-4, 0), (-3, 0), (-2, 0), (-2, 1)]
def cbNA : List Point := [(0, 4), (0, 3), (0, 2), (-1, 2)]
def cbSB : List Point := [(0, -4), (0, -3), (0, -2), (0, -1)]
def cbEB : List Point := [(4, 0), (3, 0), (2, 0), (1, 0)]
def cbNE : List Point := [(1, 4), (2, 3), (3, 2), (4, 1)]
def cbWS : List Point := [(-4, -1), (-3, -2), (-2, -3), (-1, -4)]
def cbWN : List Point := [(-5, 1), (-5, 2), (-5, 3), (-4, 3), (-5, 4), (-5, 5), (-4, 5), (-3, 5), (-2, 5), (-1, 5)]
def cbSE : List Point := [(1, -5), (2, -5), (3, -5), (4, -5), (5, -5), (5, -4), (4, -3), (5, -3), (5, -2), (5, -1)]

/-- Decidable check that every consecutive pair in a point chain is `triAdj`. -/
def chainTriAdjBool : List Point → Bool
  | [] => true
  | [_] => true
  | a :: b :: tl => decide (triAdj a b) && chainTriAdjBool (b :: tl)

lemma chainTriAdjBool_spec (l : List Point) (h : chainTriAdjBool l = true) :
    ∀ p q : Point, isChainStep p q l → triAdj p q := by
  induction l with
  | nil => intro p q hst; cases hst
  | cons a tl ih =>
      cases tl with
      | nil => intro p q hst; cases hst
      | cons b tl' =>
          simp only [chainTriAdjBool, Bool.and_eq_true, decide_eq_true_eq] at h
          intro p q hst
          rcases hst with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hrec
          · exact h.1
          · exact SignedToPosTri.triAdj_symm a b h.1
          · exact ih h.2 p q hrec

def cbAllInterior : List Point :=
  cbWA ++ cbNA ++ cbSB ++ cbEB ++ cbWN ++ cbSE ++ cbWS ++ cbNE

def cbAllPts : List Point :=
  [cW, cE, cN, cS, cA, cB] ++ cbAllInterior

def inBox5Bool (p : Point) : Bool :=
  decide (-5 ≤ p.1 ∧ p.1 ≤ 5 ∧ -5 ≤ p.2 ∧ p.2 ≤ 5)

/-- **Kernel-Verified `[-5, 5]^2` Crossing-Box Certificate**:
    All 8 interior point lists have even length `≤ 10` (`≤ 3^3 - 1`), all 9 chains are `triAdj`,
    all 50 points are pairwise distinct, and all 50 points lie inside `[-5, 5]^2`! -/
theorem crossBox_cert :
    decide (triAdj cA cB) = true ∧
    chainTriAdjBool ((cW :: cbWA) ++ [cA]) = true ∧
    chainTriAdjBool ((cN :: cbNA) ++ [cA]) = true ∧
    chainTriAdjBool ((cS :: cbSB) ++ [cB]) = true ∧
    chainTriAdjBool ((cE :: cbEB) ++ [cB]) = true ∧
    chainTriAdjBool ((cW :: cbWN) ++ [cN]) = true ∧
    chainTriAdjBool ((cS :: cbSE) ++ [cE]) = true ∧
    chainTriAdjBool ((cW :: cbWS) ++ [cS]) = true ∧
    chainTriAdjBool ((cN :: cbNE) ++ [cE]) = true ∧
    cbAllPts.Nodup ∧
    cbAllPts.all inBox5Bool = true := by
  decide

lemma triAdj_translate (t p q : Point) (h : triAdj p q) :
    triAdj (ptAdd t p) (ptAdd t q) := by
  unfold triAdj ptSub at h ⊢
  simp only [ptAdd]
  have heq : (t.1 + q.1 - (t.1 + p.1), t.2 + q.2 - (t.2 + p.2)) = (q.1 - p.1, q.2 - p.2) := by
    ext <;> ring
  rw [heq]; exact h

lemma chainTriAdj_translate (t : Point) (l : List Point) (h : chainTriAdjBool l = true) :
    ∀ p q : Point, isChainStep p q (l.map (ptAdd t)) → triAdj p q := by
  induction l with
  | nil => intro p q hst; cases hst
  | cons a tl ih =>
      cases tl with
      | nil => intro p q hst; cases hst
      | cons b tl' =>
          simp only [chainTriAdjBool, Bool.and_eq_true, decide_eq_true_eq] at h
          intro p q hst
          simp only [List.map_cons] at hst
          rcases hst with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hrec
          · exact triAdj_translate t a b h.1
          · exact SignedToPosTri.triAdj_symm _ _ (triAdj_translate t a b h.1)
          · exact ih h.2 p q hrec

/-- Key `13`-grid box separation lemma: boxes `13 • c + [-5, 5]^2` are pairwise disjoint! -/
lemma box13_disjoint (c₁ c₂ d₁ d₂ : Point)
    (h1 : -5 ≤ d₁.1 ∧ d₁.1 ≤ 5 ∧ -5 ≤ d₁.2 ∧ d₁.2 ≤ 5)
    (h2 : -5 ≤ d₂.1 ∧ d₂.1 ≤ 5 ∧ -5 ≤ d₂.2 ∧ d₂.2 ≤ 5)
    (heq : ptAdd (ptScale 13 c₁) d₁ = ptAdd (ptScale 13 c₂) d₂) :
    c₁ = c₂ ∧ d₁ = d₂ := by
  unfold ptAdd ptScale at heq
  have hx := congrArg Prod.fst heq
  have hy := congrArg Prod.snd heq
  dsimp only at hx hy
  have hc1 : c₁.1 = c₂.1 := by omega
  have hc2 : c₁.2 = c₂.2 := by omega
  exact ⟨Prod.ext hc1 hc2, Prod.ext (by omega) (by omega)⟩

noncomputable section

/-- Canonical orientation of an item `(e, pts)` so `e.u.val < e.v.val`, reversing `pts` if swapped. -/
def orientItem {N : ℕ} (e : SignedHeisEdge N) (pts : List Point) : SignedHeisEdge N × List Point :=
  if h : e.u.val < e.v.val then (e, pts)
  else (⟨e.v, e.u, e.hne.symm, e.w⟩, pts.reverse)

lemma orientItem_lt {N : ℕ} (e : SignedHeisEdge N) (pts : List Point) :
    (orientItem e pts).1.u.val < (orientItem e pts).1.v.val := by
  unfold orientItem; split_ifs with h
  · exact h
  · have := Fin.val_ne_of_ne e.hne; dsimp only; omega

lemma orientItem_w {N : ℕ} (e : SignedHeisEdge N) (pts : List Point) :
    (orientItem e pts).1.w = e.w := by
  unfold orientItem; split_ifs <;> rfl

lemma orientItem_pts_perm {N : ℕ} (e : SignedHeisEdge N) (pts : List Point) :
    (orientItem e pts).2.Perm pts := by
  unfold orientItem; split_ifs
  · exact List.Perm.refl _
  · exact List.reverse_perm pts

lemma orientItem_mat {N : ℕ} (e : SignedHeisEdge N) (pts : List Point) :
    ((orientItem e pts).1.w : ℂ) • heisenberg N (orientItem e pts).1.u (orientItem e pts).1.v =
    (e.w : ℂ) • heisenberg N e.u e.v := by
  unfold orientItem; split_ifs
  · rfl
  · simp only [heisenberg_symm e.hne]

lemma orientItem_chain {N : ℕ} (pos : Fin N → Point) (e : SignedHeisEdge N) (pts : List Point)
    (p q : Point) :
    isChainStep p q ((pos (orientItem e pts).1.u :: (orientItem e pts).2) ++ [pos (orientItem e pts).1.v]) ↔
    isChainStep p q ((pos e.u :: pts) ++ [pos e.v]) := by
  unfold orientItem; split_ifs
  · rfl
  · dsimp only
    rw [← isChainStep_reverse]
    simp [List.reverse_append]

/-! ### 2. `CrossingPreTri` Structure & Parallel Crossing-Box Resolution -/

/-- A simple signed Heisenberg graph on `ℤ²` whose edges decompose into:
    - `triEdges`: already unit `𝕋`-edges (`triAdj`), and
    - `crossings`: paired 90° crossing edges `(W, E)` and `(S, N)` at distinct `13`-grid centers `c`,
      with NO vertex lying inside `13 • c + ([-5, 5]^2 \ {W, E, N, S})`! -/
structure CrossingPreTri where
  N : ℕ
  pos : Fin N → Point
  pos_inj : Function.Injective pos
  const : ℝ
  triEdges : List (SignedHeisEdge N)
  crossings : List (Point × SignedHeisEdge N × SignedHeisEdge N)
  tri_nodup : (triEdges.map fun e => (e.u, e.v)).Nodup
  tri_lt : ∀ e ∈ triEdges, e.u.val < e.v.val
  tri_nonzero : ∀ e ∈ triEdges, e.w ≠ 0
  tri_adj : ∀ e ∈ triEdges, triAdj (pos e.u) (pos e.v)
  cross_centers_nodup : (crossings.map Prod.fst).Nodup
  cross_nonzero : ∀ x ∈ crossings, x.2.1.w ≠ 0 ∧ x.2.2.w ≠ 0
  cross_H_ends : ∀ x ∈ crossings,
    (pos x.2.1.u = ptAdd (ptScale 13 x.1) cW ∧ pos x.2.1.v = ptAdd (ptScale 13 x.1) cE) ∨
    (pos x.2.1.u = ptAdd (ptScale 13 x.1) cE ∧ pos x.2.1.v = ptAdd (ptScale 13 x.1) cW)
  cross_V_ends : ∀ x ∈ crossings,
    (pos x.2.2.u = ptAdd (ptScale 13 x.1) cS ∧ pos x.2.2.v = ptAdd (ptScale 13 x.1) cN) ∨
    (pos x.2.2.u = ptAdd (ptScale 13 x.1) cN ∧ pos x.2.2.v = ptAdd (ptScale 13 x.1) cS)
  box_empty : ∀ x ∈ crossings, ∀ i : Fin N, ∀ d : Point,
    (-5 ≤ d.1 ∧ d.1 ≤ 5 ∧ -5 ≤ d.2 ∧ d.2 ≤ 5) →
    d ≠ cW → d ≠ cE → d ≠ cN → d ≠ cS →
    pos i ≠ ptAdd (ptScale 13 x.1) d

/-- Full `SignedHeisHam` represented by a `CrossingPreTri`. -/
def CrossingPreTri.ham (G : CrossingPreTri) : SignedHeisHam G.N where
  const := G.const
  edges := G.triEdges ++ G.crossings.flatMap fun x => [x.2.1, x.2.2]

set_option maxHeartbeats 2400000 in
/-- **MASTER THEOREM: PARALLEL CROSSING-BOX RESOLUTION TO `SignedTriHam`**:
    Given ANY `G : CrossingPreTri` and ANY `ε > 0`, runs **1 parallel `DimerGadget.crossing` round**
    followed by **3 parallel `subdivideOddPaths` rounds** to produce a genuine `SignedTriHam` `G'` with:
    - `G'.N ≤ G.N + 250 * (G.triEdges.length + 2 * G.crossings.length)`
    - `G'.ham.edges.length ≤ 140 * (G.triEdges.length + 2 * G.crossings.length)`
    - explicit polynomial `totNorm` bound `≤ polyIter 3 (27 * ((3 * 10 ^ 20) * (2 * B) ^ 16 + 10 * B))`
    - `|E_0(G'.ham) - E_0(G.ham)| ≤ ε`! -/
theorem crossingPreTri_to_signedTri (G : CrossingPreTri) {ε : ℝ} (hε : 0 < ε) :
    ∃ G' : SignedTriHam,
      G'.N ≤ G.N + 250 * G.ham.edges.length ∧
      G'.ham.edges.length ≤ 140 * G.ham.edges.length ∧
      G'.ham.totNorm ≤ polyIter 3 ((27 : ℝ) *
        ((3 * 10 ^ 20 : ℝ) * (2 * (G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / ε + ε + 1)) ^ 16 +
         20 * (G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / ε + ε + 1))) ∧
      |groundEnergy G'.ham.toMatrix - groundEnergy G.ham.toMatrix| ≤ ε := by
  have hε2 : 0 < ε / 2 := by positivity
  let M := G.crossings.length
  let cOf : Fin M → Point := fun k => G.crossings[k.val].1
  let eHOf : Fin M → SignedHeisEdge G.N := fun k => G.crossings[k.val].2.1
  let eVOf : Fin M → SignedHeisEdge G.N := fun k => G.crossings[k.val].2.2
  -- Extract canonical `W, E, N, S` vertices of crossing `k`!
  let vW : Fin M → Fin G.N := fun k =>
    if G.pos (eHOf k).u = ptAdd (ptScale 13 (cOf k)) cW then (eHOf k).u else (eHOf k).v
  let vE : Fin M → Fin G.N := fun k =>
    if G.pos (eHOf k).u = ptAdd (ptScale 13 (cOf k)) cW then (eHOf k).v else (eHOf k).u
  let vS : Fin M → Fin G.N := fun k =>
    if G.pos (eVOf k).u = ptAdd (ptScale 13 (cOf k)) cS then (eVOf k).u else (eVOf k).v
  let vN : Fin M → Fin G.N := fun k =>
    if G.pos (eVOf k).u = ptAdd (ptScale 13 (cOf k)) cS then (eVOf k).v else (eVOf k).u
  have hpos_W : ∀ k : Fin M, G.pos (vW k) = ptAdd (ptScale 13 (cOf k)) cW := by
    intro k; dsimp only [vW]
    rcases G.cross_H_ends G.crossings[k.val] (List.getElem_mem k.isLt) with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simp [eHOf, cOf, hu]
    · have hne : ptAdd (ptScale 13 (cOf k)) cE ≠ ptAdd (ptScale 13 (cOf k)) cW := by
        intro h; have := congrArg Prod.fst h; simp [ptAdd, ptScale, cW, cE] at this
      simp [eHOf, cOf, hu, hv, hne]
  have hpos_E : ∀ k : Fin M, G.pos (vE k) = ptAdd (ptScale 13 (cOf k)) cE := by
    intro k; dsimp only [vE]
    rcases G.cross_H_ends G.crossings[k.val] (List.getElem_mem k.isLt) with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simp [eHOf, cOf, hu, hv]
    · have hne : ptAdd (ptScale 13 (cOf k)) cE ≠ ptAdd (ptScale 13 (cOf k)) cW := by
        intro h; have := congrArg Prod.fst h; simp [ptAdd, ptScale, cW, cE] at this
      simp [eHOf, cOf, hu, hne]
  have hpos_S : ∀ k : Fin M, G.pos (vS k) = ptAdd (ptScale 13 (cOf k)) cS := by
    intro k; dsimp only [vS]
    rcases G.cross_V_ends G.crossings[k.val] (List.getElem_mem k.isLt) with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simp [eVOf, cOf, hu]
    · have hne : ptAdd (ptScale 13 (cOf k)) cN ≠ ptAdd (ptScale 13 (cOf k)) cS := by
        intro h; have := congrArg Prod.snd h; simp [ptAdd, ptScale, cS, cN] at this
      simp [eVOf, cOf, hu, hv, hne]
  have hpos_N : ∀ k : Fin M, G.pos (vN k) = ptAdd (ptScale 13 (cOf k)) cN := by
    intro k; dsimp only [vN]
    rcases G.cross_V_ends G.crossings[k.val] (List.getElem_mem k.isLt) with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simp [eVOf, cOf, hu, hv]
    · have hne : ptAdd (ptScale 13 (cOf k)) cN ≠ ptAdd (ptScale 13 (cOf k)) cS := by
        intro h; have := congrArg Prod.snd h; simp [ptAdd, ptScale, cS, cN] at this
      simp [eVOf, cOf, hu, hne]
  have hne_pt : ∀ (k : Fin M) (u v : Fin G.N) (du dv : Point),
      G.pos u = ptAdd (ptScale 13 (cOf k)) du → G.pos v = ptAdd (ptScale 13 (cOf k)) dv →
      du ≠ dv → u ≠ v := by
    intro k u v du dv hu hv hdu huv
    subst huv
    have heq := hu.symm.trans hv
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    simp [ptAdd, ptScale] at h1 h2
    exact hdu (Prod.ext h1 h2)
  have hWN : ∀ k : Fin M, vW k ≠ vN k := fun k => hne_pt k _ _ cW cN (hpos_W k) (hpos_N k) (by decide)
  have hWS : ∀ k : Fin M, vW k ≠ vS k := fun k => hne_pt k _ _ cW cS (hpos_W k) (hpos_S k) (by decide)
  have hWE : ∀ k : Fin M, vW k ≠ vE k := fun k => hne_pt k _ _ cW cE (hpos_W k) (hpos_E k) (by decide)
  have hNS : ∀ k : Fin M, vN k ≠ vS k := fun k => hne_pt k _ _ cN cS (hpos_N k) (hpos_S k) (by decide)
  have hNE : ∀ k : Fin M, vN k ≠ vE k := fun k => hne_pt k _ _ cN cE (hpos_N k) (hpos_E k) (by decide)
  have hSE : ∀ k : Fin M, vS k ≠ vE k := fun k => hne_pt k _ _ cS cE (hpos_S k) (hpos_E k) (by decide)
  have hc_inj : Function.Injective cOf := by
    intro k₁ k₂ heq
    have hnd := List.nodup_iff_injective_getElem.mp G.cross_centers_nodup
    have h := hnd (a₁ := ⟨k₁.val, by simp [M]⟩) (a₂ := ⟨k₂.val, by simp [M]⟩)
      (by simpa [List.getElem_map, cOf] using heq)
    exact Fin.ext (by simpa using congrArg Fin.val h)
  -- Step 1: Parallel `DimerGadget.crossing` round!
  let H_keep : SignedHeisHam G.N := ⟨G.const, G.triEdges⟩
  let gs : Fin M → DimerGadget G.N := fun k =>
    DimerGadget.crossing (vW k) (vN k) (vS k) (vE k)
      (hWN k) (hWS k) (hWE k) (hNS k) (hNE k) (hSE k)
      (eHOf k).w (eVOf k).w 1 1
  obtain ⟨Δ, hΔ_def⟩ : { x : ℝ // x = parallelDimerDelta H_keep gs (ε / 2) } := ⟨_, rfl⟩
  have hΔ_pos : 0 < Δ := by rw [hΔ_def]; exact parallelDimerDelta_pos' H_keep gs hε2
  have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  let simHam := parallelDimerSimHam H_keep gs Δ
  -- Positions on `Fin (G.N + 2 * M)`: keep `G.pos u`, place `dimerA k` at `13c + cA`, `dimerB k` at `13c + cB`!
  let pos1 : Fin (G.N + 2 * M) → Point := fun x =>
    if h : x.val < G.N then G.pos ⟨x.val, h⟩
    else
      let idx := x.val - G.N
      let k : Fin M := ⟨idx / 2, by omega⟩
      if idx % 2 = 0 then ptAdd (ptScale 13 (cOf k)) cA
      else ptAdd (ptScale 13 (cOf k)) cB
  have hpos1_orig : ∀ u : Fin G.N, pos1 (origEmb G.N (2 * M) u) = G.pos u := by
    intro u; simp [pos1, origEmb_val, u.isLt]
  have hpos1_A : ∀ k : Fin M, pos1 (dimerA G.N M k) = ptAdd (ptScale 13 (cOf k)) cA := by
    intro k
    have h1 : ¬ (dimerA G.N M k).val < G.N := by simp [dimerA]
    have h2 : ((dimerA G.N M k).val - G.N) % 2 = 0 := by simp [dimerA]
    have h3 : ((dimerA G.N M k).val - G.N) / 2 = k.val := by simp [dimerA]
    simp only [pos1, h1, ↓reduceDIte, h2, ↓reduceIte, h3]
  have hpos1_B : ∀ k : Fin M, pos1 (dimerB G.N M k) = ptAdd (ptScale 13 (cOf k)) cB := by
    intro k
    have h1 : ¬ (dimerB G.N M k).val < G.N := by simp [dimerB]; omega
    have h2 : ((dimerB G.N M k).val - G.N) % 2 ≠ 0 := by simp [dimerB]; omega
    have h3 : ((dimerB G.N M k).val - G.N) / 2 = k.val := by simp [dimerB]; omega
    simp only [pos1, h1, ↓reduceDIte, h2, ↓reduceIte, h3]
  have hboxA : -5 ≤ cA.1 ∧ cA.1 ≤ 5 ∧ -5 ≤ cA.2 ∧ cA.2 ≤ 5 := by decide
  have hboxB : -5 ≤ cB.1 ∧ cB.1 ≤ 5 ∧ -5 ≤ cB.2 ∧ cB.2 ≤ 5 := by decide
  have hpos1_inj : Function.Injective pos1 := by
    have hclassify : ∀ x : Fin (G.N + 2 * M),
        (∃ u : Fin G.N, x = origEmb G.N (2 * M) u) ∨
        (∃ k : Fin M, x = dimerA G.N M k) ∨
        (∃ k : Fin M, x = dimerB G.N M k) := by
      intro x
      by_cases hx : x.val < G.N
      · exact Or.inl ⟨⟨x.val, hx⟩, Fin.ext (by simp [origEmb_val])⟩
      · by_cases hev : (x.val - G.N) % 2 = 0
        · exact Or.inr (Or.inl ⟨⟨(x.val - G.N) / 2, by omega⟩, Fin.ext (by simp [dimerA]; omega)⟩)
        · exact Or.inr (Or.inr ⟨⟨(x.val - G.N) / 2, by omega⟩, Fin.ext (by simp [dimerB]; omega)⟩)
    intro x y hxy
    rcases hclassify x with ⟨u₁, rfl⟩ | ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩ <;>
    rcases hclassify y with ⟨u₂, rfl⟩ | ⟨k₂, rfl⟩ | ⟨k₂, rfl⟩
    · rw [hpos1_orig, hpos1_orig] at hxy; rw [G.pos_inj hxy]
    · rw [hpos1_orig, hpos1_A] at hxy
      exact absurd hxy (G.box_empty G.crossings[k₂.val] (List.getElem_mem k₂.isLt) u₁ cA hboxA (by decide) (by decide) (by decide) (by decide))
    · rw [hpos1_orig, hpos1_B] at hxy
      exact absurd hxy (G.box_empty G.crossings[k₂.val] (List.getElem_mem k₂.isLt) u₁ cB hboxB (by decide) (by decide) (by decide) (by decide))
    · rw [hpos1_A, hpos1_orig] at hxy
      exact absurd hxy.symm (G.box_empty G.crossings[k₁.val] (List.getElem_mem k₁.isLt) u₂ cA hboxA (by decide) (by decide) (by decide) (by decide))
    · rw [hpos1_A, hpos1_A] at hxy
      rw [hc_inj (box13_disjoint _ _ _ _ hboxA hboxA hxy).1]
    · rw [hpos1_A, hpos1_B] at hxy
      exact absurd (box13_disjoint _ _ _ _ hboxA hboxB hxy).2 (by decide)
    · rw [hpos1_B, hpos1_orig] at hxy
      exact absurd hxy.symm (G.box_empty G.crossings[k₁.val] (List.getElem_mem k₁.isLt) u₂ cB hboxB (by decide) (by decide) (by decide) (by decide))
    · rw [hpos1_B, hpos1_A] at hxy
      exact absurd (box13_disjoint _ _ _ _ hboxB hboxA hxy).2 (by decide)
    · rw [hpos1_B, hpos1_B] at hxy
      rw [hc_inj (box13_disjoint _ _ _ _ hboxB hboxB hxy).1]
  -- Build the `PathGraph` `P1` representing `simHam` with our `by decide`-verified crossing-box interior paths!
  let tr (k : Fin M) (l : List Point) : List Point := l.map (ptAdd (ptScale 13 (cOf k)))
  let liftE (e : SignedHeisEdge G.N) : SignedHeisEdge (G.N + 2 * M) := e.liftOrig (M := M)
  let itemsTri : List (SignedHeisEdge (G.N + 2 * M) × List Point) :=
    G.triEdges.map fun e => (liftE e, [])
  let itemsH0 : List (SignedHeisEdge (G.N + 2 * M) × List Point) :=
    (List.finRange M).map fun k => (⟨dimerA G.N M k, dimerB G.N M k, dimerA_ne_dimerB G.N M k, Δ * (1 / 2)⟩, [])
  let itemsVm : List (SignedHeisEdge (G.N + 2 * M) × List Point) :=
    (List.finRange M).flatMap fun k =>
      [ (⟨origEmb G.N (2 * M) (vW k), dimerA G.N M k, origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * (eHOf k).w⟩, tr k cbWA),
        (⟨origEmb G.N (2 * M) (vN k), dimerA G.N M k, origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * (eVOf k).w⟩, tr k cbNA),
        (⟨origEmb G.N (2 * M) (vS k), dimerB G.N M k, origEmb_ne_dimerB _ _ _ _, Real.sqrt Δ * 1⟩, tr k cbSB),
        (⟨origEmb G.N (2 * M) (vE k), dimerB G.N M k, origEmb_ne_dimerB _ _ _ _, Real.sqrt Δ * 1⟩, tr k cbEB) ]
  let itemsVe : List (SignedHeisEdge (G.N + 2 * M) × List Point) :=
    (List.finRange M).flatMap fun k =>
      [ orientItem (liftE ⟨vW k, vN k, hWN k, (eHOf k).w * (eVOf k).w⟩) (tr k cbWN),
        orientItem (liftE ⟨vS k, vE k, hSE k, 1 * 1⟩) (tr k cbSE),
        orientItem (liftE ⟨vW k, vS k, hWS k, -((eHOf k).w * 1)⟩) (tr k cbWS),
        orientItem (liftE ⟨vN k, vE k, hNE k, -((eVOf k).w * 1)⟩) (tr k cbNE) ]
  let allItems : List (SignedHeisEdge (G.N + 2 * M) × List Point) :=
    itemsH0 ++ itemsVm ++ (itemsTri ++ itemsVe)
  -- Helper: `cbAllPts` membership & box bounds from `crossBox_cert`!
  have hcert := crossBox_cert
  have hbox_all : ∀ d ∈ cbAllPts, -5 ≤ d.1 ∧ d.1 ≤ 5 ∧ -5 ≤ d.2 ∧ d.2 ≤ 5 := by
    intro d hd
    have hall := List.all_eq_true.mp hcert.2.2.2.2.2.2.2.2.2.2 d hd
    simpa [inBox5Bool] using hall
  have hint_not_port : ∀ d ∈ cbAllInterior,
      d ≠ cW ∧ d ≠ cE ∧ d ≠ cN ∧ d ≠ cS ∧ d ≠ cA ∧ d ≠ cB := by
    intro d hd
    have hnd := hcert.2.2.2.2.2.2.2.2.2.1
    unfold cbAllPts at hnd
    have hdisj := (List.nodup_append.mp hnd).2.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · intro heq; exact hdisj d (by rw [heq]; simp) d hd rfl
  -- Helper: `allItems.flatMap Prod.snd` equals `(List.finRange M).flatMap (fun k => tr k cbAllInterior)` up to permutation!
  have hflat_tri : itemsTri.flatMap Prod.snd = [] := by
    dsimp only [itemsTri]; rw [List.flatMap_map]
    exact List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
  have hflat_H0 : itemsH0.flatMap Prod.snd = [] := by
    dsimp only [itemsH0]; rw [List.flatMap_map]
    exact List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
  have hflat_perm : (allItems.flatMap Prod.snd).Perm ((List.finRange M).flatMap fun k => tr k cbAllInterior) := by
    have hVm_fl : itemsVm.flatMap Prod.snd =
        (List.finRange M).flatMap fun k => tr k (cbWA ++ cbNA ++ cbSB ++ cbEB) := by
      dsimp only [itemsVm]; rw [List.flatMap_assoc]
      refine congrArg (fun f => (List.finRange M).flatMap f) (funext fun k => ?_)
      simp [tr, List.map_append, List.append_assoc]
    have hVe_fl : (itemsVe.flatMap Prod.snd).Perm
        ((List.finRange M).flatMap fun k => tr k (cbWN ++ cbSE ++ cbWS ++ cbNE)) := by
      dsimp only [itemsVe]; rw [List.flatMap_assoc]
      have hgen : ∀ l : List (Fin M),
          (l.flatMap fun k =>
            ([ orientItem (liftE ⟨vW k, vN k, hWN k, (eHOf k).w * (eVOf k).w⟩) (tr k cbWN),
               orientItem (liftE ⟨vS k, vE k, hSE k, 1 * 1⟩) (tr k cbSE),
               orientItem (liftE ⟨vW k, vS k, hWS k, -((eHOf k).w * 1)⟩) (tr k cbWS),
               orientItem (liftE ⟨vN k, vE k, hNE k, -((eVOf k).w * 1)⟩) (tr k cbNE) ]).flatMap Prod.snd).Perm
          (l.flatMap fun k => tr k (cbWN ++ cbSE ++ cbWS ++ cbNE)) := by
        intro l; induction l with
        | nil => simp
        | cons k tl ih =>
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at ih ⊢
            have htr : tr k (cbWN ++ cbSE ++ cbWS ++ cbNE) = tr k cbWN ++ (tr k cbSE ++ (tr k cbWS ++ tr k cbNE)) := by
              simp [tr, List.map_append, List.append_assoc]
            rw [htr]
            have h1 := orientItem_pts_perm (liftE ⟨vW k, vN k, hWN k, (eHOf k).w * (eVOf k).w⟩) (tr k cbWN)
            have h2 := orientItem_pts_perm (liftE ⟨vS k, vE k, hSE k, 1 * 1⟩) (tr k cbSE)
            have h3 := orientItem_pts_perm (liftE ⟨vW k, vS k, hWS k, -((eHOf k).w * 1)⟩) (tr k cbWS)
            have h4 := orientItem_pts_perm (liftE ⟨vN k, vE k, hNE k, -((eVOf k).w * 1)⟩) (tr k cbNE)
            simpa only [List.append_assoc] using (h1.append (h2.append (h3.append (h4.append ih))))
      exact hgen (List.finRange M)
    have hpair_fl : ∀ l : List (Fin M),
        ((l.flatMap fun k => tr k (cbWA ++ cbNA ++ cbSB ++ cbEB)) ++
         (l.flatMap fun k => tr k (cbWN ++ cbSE ++ cbWS ++ cbNE))).Perm
        (l.flatMap fun k => tr k cbAllInterior) := by
      intro l; induction l with
      | nil => simp
      | cons k tl ih =>
          simp only [List.flatMap_cons]
          have hcomm := List.perm_append_comm
            (l₁ := tl.flatMap fun k => tr k (cbWA ++ cbNA ++ cbSB ++ cbEB))
            (l₂ := tr k (cbWN ++ cbSE ++ cbWS ++ cbNE))
          have h1 : ((tr k (cbWA ++ cbNA ++ cbSB ++ cbEB) ++ tl.flatMap fun k => tr k (cbWA ++ cbNA ++ cbSB ++ cbEB)) ++
              (tr k (cbWN ++ cbSE ++ cbWS ++ cbNE) ++ tl.flatMap fun k => tr k (cbWN ++ cbSE ++ cbWS ++ cbNE))).Perm
              ((tr k (cbWA ++ cbNA ++ cbSB ++ cbEB) ++ tr k (cbWN ++ cbSE ++ cbWS ++ cbNE)) ++
               ((tl.flatMap fun k => tr k (cbWA ++ cbNA ++ cbSB ++ cbEB)) ++
                (tl.flatMap fun k => tr k (cbWN ++ cbSE ++ cbWS ++ cbNE)))) := by
            simpa only [List.append_assoc] using
              (hcomm.append_right (tl.flatMap fun k => tr k (cbWN ++ cbSE ++ cbWS ++ cbNE))).append_left
                (tr k (cbWA ++ cbNA ++ cbSB ++ cbEB))
          have hcomb : tr k (cbWA ++ cbNA ++ cbSB ++ cbEB) ++ tr k (cbWN ++ cbSE ++ cbWS ++ cbNE) =
              tr k cbAllInterior := by
            simp [tr, cbAllInterior, List.map_append, List.append_assoc]
          rw [hcomb] at h1
          exact h1.trans (ih.append_left (tr k cbAllInterior))
    dsimp only [allItems]
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_append, hflat_H0, hflat_tri, List.nil_append, List.nil_append, hVm_fl]
    exact (hVe_fl.append_left _).trans (hpair_fl (List.finRange M))
  have hpts_nodup : (allItems.flatMap Prod.snd).Nodup := by
    rw [hflat_perm.nodup_iff, List.nodup_flatMap]
    have hnd_int : cbAllInterior.Nodup := (List.nodup_append.mp hcert.2.2.2.2.2.2.2.2.2.1).2.1
    refine ⟨fun k _ => hnd_int.map (fun d₁ d₂ h => by
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      simp [ptAdd] at h1 h2; exact Prod.ext h1 h2),
      (List.nodup_finRange M).pairwise_of_forall_ne fun k₁ _ k₂ _ hne => ?_⟩
    intro p hp1 hp2
    rcases List.mem_map.mp hp1 with ⟨d₁, hd₁, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨d₂, hd₂, h12⟩
    have hb1 := hbox_all d₁ (List.mem_append_right _ hd₁)
    have hb2 := hbox_all d₂ (List.mem_append_right _ hd₂)
    exact hne (hc_inj (box13_disjoint _ _ _ _ hb1 hb2 h12.symm).1)
  have hpts_disj : ∀ (i : Fin (G.N + 2 * M)) (q : Point), q ∈ allItems.flatMap Prod.snd → pos1 i ≠ q := by
    intro i q hq
    rw [hflat_perm.mem_iff] at hq
    rcases List.mem_flatMap.mp hq with ⟨k, _, hqk⟩
    rcases List.mem_map.mp hqk with ⟨d, hd, rfl⟩
    have hb := hbox_all d (List.mem_append_right _ hd)
    have hnp := hint_not_port d hd
    by_cases hi : i.val < G.N
    · have hi_eq : i = origEmb G.N (2 * M) ⟨i.val, hi⟩ := Fin.ext (by simp [origEmb_val])
      rw [hi_eq, hpos1_orig]
      exact G.box_empty G.crossings[k.val] (List.getElem_mem k.isLt) ⟨i.val, hi⟩ d hb
        hnp.1 hnp.2.1 hnp.2.2.1 hnp.2.2.2.1
    · by_cases hev : (i.val - G.N) % 2 = 0
      · have hi_eq : i = dimerA G.N M ⟨(i.val - G.N) / 2, by omega⟩ := Fin.ext (by simp [dimerA]; omega)
        rw [hi_eq, hpos1_A]
        intro heq; exact hnp.2.2.2.2.1 (box13_disjoint _ _ _ _ hboxA hb heq).2.symm
      · have hi_eq : i = dimerB G.N M ⟨(i.val - G.N) / 2, by omega⟩ := Fin.ext (by simp [dimerB]; omega)
        rw [hi_eq, hpos1_B]
        intro heq; exact hnp.2.2.2.2.2 (box13_disjoint _ _ _ _ hboxB hb heq).2.symm
  -- `edges_nodup` for `allItems`!
  have hbox_uv_eq : ∀ (k : Fin M) (u v : Fin G.N) (du dv : Point),
      G.pos u = ptAdd (ptScale 13 (cOf k)) du → G.pos v = ptAdd (ptScale 13 (cOf k)) dv →
      (-5 ≤ du.1 ∧ du.1 ≤ 5 ∧ -5 ≤ du.2 ∧ du.2 ≤ 5) →
      (-5 ≤ dv.1 ∧ dv.1 ≤ 5 ∧ -5 ≤ dv.2 ∧ dv.2 ≤ 5) →
      ∀ (k' : Fin M) (u' v' : Fin G.N) (du' dv' : Point),
      G.pos u' = ptAdd (ptScale 13 (cOf k')) du' → G.pos v' = ptAdd (ptScale 13 (cOf k')) dv' →
      (-5 ≤ du'.1 ∧ du'.1 ≤ 5 ∧ -5 ≤ du'.2 ∧ du'.2 ≤ 5) →
      (-5 ≤ dv'.1 ∧ dv'.1 ≤ 5 ∧ -5 ≤ dv'.2 ∧ dv'.2 ≤ 5) →
      (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') →
      k = k' ∧ ((du = du' ∧ dv = dv') ∨ (du = dv' ∧ dv = du')) := by
    intro k u v du dv hu hv hbu hbv k' u' v' du' dv' hu' hv' hbu' hbv' hpair
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 := box13_disjoint _ _ _ _ hbu hbu' (hu.symm.trans hu')
      have h2 := box13_disjoint _ _ _ _ hbv hbv' (hv.symm.trans hv')
      exact ⟨hc_inj h1.1, Or.inl ⟨h1.2, h2.2⟩⟩
    · have h1 := box13_disjoint _ _ _ _ hbu hbv' (hu.symm.trans hv')
      have h2 := box13_disjoint _ _ _ _ hbv hbu' (hv.symm.trans hu')
      exact ⟨hc_inj h1.1, Or.inr ⟨h1.2, h2.2⟩⟩
  have hboxW : -5 ≤ cW.1 ∧ cW.1 ≤ 5 ∧ -5 ≤ cW.2 ∧ cW.2 ≤ 5 := by decide
  have hboxE : -5 ≤ cE.1 ∧ cE.1 ≤ 5 ∧ -5 ≤ cE.2 ∧ cE.2 ≤ 5 := by decide
  have hboxN : -5 ≤ cN.1 ∧ cN.1 ≤ 5 ∧ -5 ≤ cN.2 ∧ cN.2 ≤ 5 := by decide
  have hboxS : -5 ≤ cS.1 ∧ cS.1 ≤ 5 ∧ -5 ≤ cS.2 ∧ cS.2 ≤ 5 := by decide
  have hall_nodup : (allItems.map fun p => (p.1.u, p.1.v)).Nodup := by
    dsimp only [allItems]
    rw [List.map_append, List.map_append, List.map_append, List.nodup_append, List.nodup_append, List.nodup_append]
    have hnd_H0 : (itemsH0.map fun p => (p.1.u, p.1.v)).Nodup := by
      dsimp only [itemsH0]; rw [List.map_map]
      exact (List.nodup_finRange M).map fun k₁ k₂ h => by
        have hv := congrArg (fun p : Fin (G.N + 2 * M) × Fin (G.N + 2 * M) => p.1.val) h
        simp [dimerA] at hv; exact Fin.ext hv
    have hnd_Vm : (itemsVm.map fun p => (p.1.u, p.1.v)).Nodup := by
      dsimp only [itemsVm]; rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun k _ => ?_, (List.nodup_finRange M).pairwise_of_forall_ne fun k₁ _ k₂ _ hne => ?_⟩
      · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, not_false_eq_true, List.nodup_nil, or_false, and_true]
        refine ⟨?_, ?_, ?_⟩
        · rintro (h | h | h)
          · have hv := congrArg (fun p : Fin (G.N + 2 * M) × Fin (G.N + 2 * M) => p.1.val) h
            simp [origEmb_val] at hv; exact hWN k (Fin.ext hv)
          · have hv := congrArg (fun p : Fin (G.N + 2 * M) × Fin (G.N + 2 * M) => p.2.val) h
            simp [dimerA, dimerB] at hv
          · have hv := congrArg (fun p : Fin (G.N + 2 * M) × Fin (G.N + 2 * M) => p.2.val) h
            simp [dimerA, dimerB] at hv
        · rintro (h | h)
          · have hv := congrArg (fun p : Fin (G.N + 2 * M) × Fin (G.N + 2 * M) => p.2.val) h
            simp [dimerA, dimerB] at hv
          · have hv := congrArg (fun p : Fin (G.N + 2 * M) × Fin (G.N + 2 * M) => p.2.val) h
            simp [dimerA, dimerB] at hv
        · intro h
          have hv := congrArg (fun p : Fin (G.N + 2 * M) × Fin (G.N + 2 * M) => p.1.val) h
          simp [origEmb_val] at hv; exact hSE k (Fin.ext hv)
      · intro p hp1 hp2
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
        rcases hp1 with rfl | rfl | rfl | rfl <;> rcases hp2 with h | h | h | h <;>
        have hv := congrArg (fun q : Fin (G.N + 2 * M) × Fin (G.N + 2 * M) => q.2.val) h <;>
        simp [dimerA, dimerB] at hv <;> exact hne (Fin.ext (by omega))
    have hnd_Tri : (itemsTri.map fun p => (p.1.u, p.1.v)).Nodup := by
      dsimp only [itemsTri]; rw [List.map_map]
      have hinj : Function.Injective (fun p : Fin G.N × Fin G.N => (origEmb G.N (2 * M) p.1, origEmb G.N (2 * M) p.2)) := by
        intro p₁ p₂ h
        have h1 := congrArg (fun q : Fin (G.N + 2 * M) × Fin (G.N + 2 * M) => q.1.val) h
        have h2 := congrArg (fun q : Fin (G.N + 2 * M) × Fin (G.N + 2 * M) => q.2.val) h
        simp [origEmb_val] at h1 h2; exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      have hmap : (G.triEdges.map ((fun p : SignedHeisEdge (G.N + 2 * M) × List Point => (p.1.u, p.1.v)) ∘
          fun e => (liftE e, []))) =
          (G.triEdges.map fun e => (e.u, e.v)).map (fun p => (origEmb G.N (2 * M) p.1, origEmb G.N (2 * M) p.2)) := by
        rw [List.map_map]; rfl
      rw [hmap]; exact G.tri_nodup.map hinj
    have horient_ends : ∀ (e : SignedHeisEdge (G.N + 2 * M)) (pts : List Point),
        ((orientItem e pts).1.u = e.u ∧ (orientItem e pts).1.v = e.v) ∨
        ((orientItem e pts).1.u = e.v ∧ (orientItem e pts).1.v = e.u) := by
      intro e pts; unfold orientItem; split_ifs
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have hnd_Ve : (itemsVe.map fun p => (p.1.u, p.1.v)).Nodup := by
      have hpair_orig : ∀ (u₁ v₁ u₂ v₂ : Fin G.N) (pts₁ pts₂ : List Point) (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂) (w₁ w₂ : ℝ),
          let it1 := orientItem (liftE ⟨u₁, v₁, h1, w₁⟩) pts₁
          let it2 := orientItem (liftE ⟨u₂, v₂, h2, w₂⟩) pts₂
          (it1.1.u, it1.1.v) = (it2.1.u, it2.1.v) → (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
        intro u₁ v₁ u₂ v₂ pts₁ pts₂ h1 h2 w₁ w₂ it1 it2 heq
        have hu : it1.1.u = it2.1.u := congrArg Prod.fst heq
        have hv : it1.1.v = it2.1.v := congrArg Prod.snd heq
        rcases horient_ends (liftE ⟨u₁, v₁, h1, w₁⟩) pts₁ with ⟨h1u, h1v⟩ | ⟨h1u, h1v⟩ <;>
        rcases horient_ends (liftE ⟨u₂, v₂, h2, w₂⟩) pts₂ with ⟨h2u, h2v⟩ | ⟨h2u, h2v⟩ <;>
        dsimp only [it1, it2] at hu hv <;> rw [h1u, h2u] at hu <;> rw [h1v, h2v] at hv
        · exact Or.inl ⟨Fin.ext (by have := congrArg Fin.val hu; simpa [liftE, SignedHeisEdge.liftOrig, origEmb_val] using this),
                        Fin.ext (by have := congrArg Fin.val hv; simpa [liftE, SignedHeisEdge.liftOrig, origEmb_val] using this)⟩
        · exact Or.inr ⟨Fin.ext (by have := congrArg Fin.val hu; simpa [liftE, SignedHeisEdge.liftOrig, origEmb_val] using this),
                        Fin.ext (by have := congrArg Fin.val hv; simpa [liftE, SignedHeisEdge.liftOrig, origEmb_val] using this)⟩
        · exact Or.inr ⟨Fin.ext (by have := congrArg Fin.val hv; simpa [liftE, SignedHeisEdge.liftOrig, origEmb_val] using this),
                        Fin.ext (by have := congrArg Fin.val hu; simpa [liftE, SignedHeisEdge.liftOrig, origEmb_val] using this)⟩
        · exact Or.inl ⟨Fin.ext (by have := congrArg Fin.val hv; simpa [liftE, SignedHeisEdge.liftOrig, origEmb_val] using this),
                        Fin.ext (by have := congrArg Fin.val hu; simpa [liftE, SignedHeisEdge.liftOrig, origEmb_val] using this)⟩
      dsimp only [itemsVe]; rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun k _ => ?_, (List.nodup_finRange M).pairwise_of_forall_ne fun k₁ _ k₂ _ hne => ?_⟩
      · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, not_false_eq_true, List.nodup_nil, or_false, and_true]
        refine ⟨?_, ?_, ?_⟩
        · rintro (h | h | h)
          · have hp := hpair_orig _ _ _ _ _ _ _ _ _ _ h
            have hc := (hbox_uv_eq k _ _ cW cN (hpos_W k) (hpos_N k) hboxW hboxN k _ _ cS cE (hpos_S k) (hpos_E k) hboxS hboxE hp).2
            revert hc; decide
          · have hp := hpair_orig _ _ _ _ _ _ _ _ _ _ h
            have hc := (hbox_uv_eq k _ _ cW cN (hpos_W k) (hpos_N k) hboxW hboxN k _ _ cW cS (hpos_W k) (hpos_S k) hboxW hboxS hp).2
            revert hc; decide
          · have hp := hpair_orig _ _ _ _ _ _ _ _ _ _ h
            have hc := (hbox_uv_eq k _ _ cW cN (hpos_W k) (hpos_N k) hboxW hboxN k _ _ cN cE (hpos_N k) (hpos_E k) hboxN hboxE hp).2
            revert hc; decide
        · rintro (h | h)
          · have hp := hpair_orig _ _ _ _ _ _ _ _ _ _ h
            have hc := (hbox_uv_eq k _ _ cS cE (hpos_S k) (hpos_E k) hboxS hboxE k _ _ cW cS (hpos_W k) (hpos_S k) hboxW hboxS hp).2
            revert hc; decide
          · have hp := hpair_orig _ _ _ _ _ _ _ _ _ _ h
            have hc := (hbox_uv_eq k _ _ cS cE (hpos_S k) (hpos_E k) hboxS hboxE k _ _ cN cE (hpos_N k) (hpos_E k) hboxN hboxE hp).2
            revert hc; decide
        · intro h
          have hp := hpair_orig _ _ _ _ _ _ _ _ _ _ h
          have hc := (hbox_uv_eq k _ _ cW cS (hpos_W k) (hpos_S k) hboxW hboxS k _ _ cN cE (hpos_N k) (hpos_E k) hboxN hboxE hp).2
          revert hc; decide
      · intro p hp1 hp2
        have hbox_of_ve : ∀ (k : Fin M) (q : Fin (G.N + 2 * M) × Fin (G.N + 2 * M)),
            q ∈ ([ orientItem (liftE ⟨vW k, vN k, hWN k, (eHOf k).w * (eVOf k).w⟩) (tr k cbWN),
                   orientItem (liftE ⟨vS k, vE k, hSE k, 1 * 1⟩) (tr k cbSE),
                   orientItem (liftE ⟨vW k, vS k, hWS k, -((eHOf k).w * 1)⟩) (tr k cbWS),
                   orientItem (liftE ⟨vN k, vE k, hNE k, -((eVOf k).w * 1)⟩) (tr k cbNE) ].map fun r => (r.1.u, r.1.v)) →
            ∃ d : Point, (-5 ≤ d.1 ∧ d.1 ≤ 5 ∧ -5 ≤ d.2 ∧ d.2 ≤ 5) ∧ pos1 q.1 = ptAdd (ptScale 13 (cOf k)) d := by
          intro k q hq
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl <;>
          rcases horient_ends _ _ with ⟨hu, _⟩ | ⟨hu, _⟩ <;> dsimp only <;> rw [hu] <;>
          simp only [liftE, SignedHeisEdge.liftOrig, hpos1_orig]
          · exact ⟨cW, hboxW, hpos_W k⟩
          · exact ⟨cN, hboxN, hpos_N k⟩
          · exact ⟨cS, hboxS, hpos_S k⟩
          · exact ⟨cE, hboxE, hpos_E k⟩
          · exact ⟨cW, hboxW, hpos_W k⟩
          · exact ⟨cS, hboxS, hpos_S k⟩
          · exact ⟨cN, hboxN, hpos_N k⟩
          · exact ⟨cE, hboxE, hpos_E k⟩
        obtain ⟨d₁, hb1, hp1_eq⟩ := hbox_of_ve k₁ p hp1
        obtain ⟨d₂, hb2, hp2_eq⟩ := hbox_of_ve k₂ p hp2
        exact hne (hc_inj (box13_disjoint _ _ _ _ hb1 hb2 (hp1_eq.symm.trans hp2_eq)).1)
    have hTri_Ve_disj : ∀ p₁ ∈ itemsTri.map (fun p => (p.1.u, p.1.v)),
        ∀ p₂ ∈ itemsVe.map (fun p => (p.1.u, p.1.v)), p₁ ≠ p₂ := by
      intro p₁ hp1 p₂ hp2 heq
      subst heq
      rcases List.mem_map.mp hp1 with ⟨it1, hit1, rfl⟩
      rcases List.mem_map.mp hit1 with ⟨et, het, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨it2, hit2, h12⟩
      rcases List.mem_flatMap.mp hit2 with ⟨k, _, hk⟩
      -- Every `et ∈ G.triEdges` has `triAdj (G.pos et.u) (G.pos et.v)`, so `|(pos et.u).1 - (pos et.v).1| ≤ 1`,
      -- whereas every `itemsVe` edge has `|(pos u).1 - (pos v).1| = 5`!
      have hadj := G.tri_adj et het
      have hdiff1 : |(G.pos et.u).1 - (G.pos et.v).1| ≤ 1 := by
        unfold triAdj ptSub dirList at hadj
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hadj
        rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [abs_le] <;> omega
      have hpos_eq : (G.pos et.u = pos1 it2.1.u ∧ G.pos et.v = pos1 it2.1.v) := by
        have hu : origEmb G.N (2 * M) et.u = it2.1.u := congrArg Prod.fst h12.symm
        have hv : origEmb G.N (2 * M) et.v = it2.1.v := congrArg Prod.snd h12.symm
        exact ⟨by rw [← hpos1_orig et.u, hu], by rw [← hpos1_orig et.v, hv]⟩
      have hdist5 : ∀ (u v : Fin G.N) (du dv : Point) (pts : List Point) (huv : u ≠ v) (w : ℝ),
          G.pos u = ptAdd (ptScale 13 (cOf k)) du → G.pos v = ptAdd (ptScale 13 (cOf k)) dv →
          |du.1 - dv.1| = 5 →
          it2 = orientItem (liftE ⟨u, v, huv, w⟩) pts → False := by
        intro u v du dv pts huv w hu hv h5 hit2_eq
        rw [hit2_eq] at hpos_eq
        rcases horient_ends (liftE ⟨u, v, huv, w⟩) pts with ⟨h1u, h1v⟩ | ⟨h1u, h1v⟩
        · rw [h1u, h1v] at hpos_eq
          dsimp only [liftE, SignedHeisEdge.liftOrig] at hpos_eq
          rw [hpos1_orig, hpos1_orig, hu, hv] at hpos_eq
          rw [hpos_eq.1, hpos_eq.2] at hdiff1
          have : (ptAdd (ptScale 13 (cOf k)) du).1 - (ptAdd (ptScale 13 (cOf k)) dv).1 = du.1 - dv.1 := by
            simp [ptAdd, ptScale]
          rw [this, h5] at hdiff1; omega
        · rw [h1u, h1v] at hpos_eq
          dsimp only [liftE, SignedHeisEdge.liftOrig] at hpos_eq
          rw [hpos1_orig, hpos1_orig, hu, hv] at hpos_eq
          rw [hpos_eq.1, hpos_eq.2] at hdiff1
          have : (ptAdd (ptScale 13 (cOf k)) dv).1 - (ptAdd (ptScale 13 (cOf k)) du).1 = -(du.1 - dv.1) := by
            simp [ptAdd, ptScale]
          rw [this, abs_neg, h5] at hdiff1; omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · exact hdist5 _ _ cW cN _ _ _ (hpos_W k) (hpos_N k) (by decide) rfl
      · exact hdist5 _ _ cS cE _ _ _ (hpos_S k) (hpos_E k) (by decide) rfl
      · exact hdist5 _ _ cW cS _ _ _ (hpos_W k) (hpos_S k) (by decide) rfl
      · exact hdist5 _ _ cN cE _ _ _ (hpos_N k) (hpos_E k) (by decide) rfl
    refine ⟨⟨hnd_H0, hnd_Vm, ?_⟩, ⟨hnd_Tri, hnd_Ve, hTri_Ve_disj⟩, ?_⟩
    · intro p₁ hp1 p₂ hp2 heq; subst heq
      rcases List.mem_map.mp hp1 with ⟨it1, hit1, rfl⟩
      rcases List.mem_map.mp hit1 with ⟨k1, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨it2, hit2, h12⟩
      rcases List.mem_flatMap.mp hit2 with ⟨k2, _, hk2⟩
      have hv := congrArg (fun q : Fin (G.N + 2 * M) × Fin (G.N + 2 * M) => q.1.val) h12
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk2
      rcases hk2 with rfl | rfl | rfl | rfl <;>
      simp [dimerA, origEmb_val] at hv <;>
      have := (vW k2).isLt <;> have := (vN k2).isLt <;> have := (vS k2).isLt <;> have := (vE k2).isLt <;> omega
    · intro p₁ hp1 p₂ hp2 heq; subst heq
      have hp1_v : G.N ≤ p₁.2.val := by
        rcases List.mem_append.mp hp1 with h | h
        · rcases List.mem_map.mp h with ⟨it1, hit1, rfl⟩
          rcases List.mem_map.mp hit1 with ⟨k1, _, rfl⟩; simp [dimerB]; omega
        · rcases List.mem_map.mp h with ⟨it1, hit1, rfl⟩
          rcases List.mem_flatMap.mp hit1 with ⟨k1, _, hk1⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk1
          rcases hk1 with rfl | rfl | rfl | rfl <;> simp [dimerA, dimerB] <;> omega
      have hp2_v : p₁.2.val < G.N := by
        rcases List.mem_append.mp hp2 with h | h
        · rcases List.mem_map.mp h with ⟨it2, hit2, rfl⟩
          rcases List.mem_map.mp hit2 with ⟨et, _, rfl⟩; simp [liftE, SignedHeisEdge.liftOrig, origEmb_val, et.v.isLt]
        · rcases List.mem_map.mp h with ⟨it2, hit2, rfl⟩
          rcases List.mem_flatMap.mp hit2 with ⟨k2, _, hk2⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk2
          rcases hk2 with rfl | rfl | rfl | rfl <;>
          (rcases horient_ends _ _ with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;>
            simp [liftE, SignedHeisEdge.liftOrig, origEmb_val, (vW k2).isLt, (vN k2).isLt, (vS k2).isLt, (vE k2).isLt])
      omega
  let P1 : PathGraph := {
    N := G.N + 2 * M
    pos := pos1
    pos_inj := hpos1_inj
    const := simHam.const
    items := allItems
    edges_nodup := hall_nodup
    edges_lt := by
      intro it hit
      dsimp only [allItems] at hit
      rw [List.mem_append, List.mem_append, List.mem_append] at hit
      rcases hit with (h0 | h1) | (h2 | h3)
      · rcases List.mem_map.mp h0 with ⟨k, _, rfl⟩; simp [dimerA, dimerB]
      · rcases List.mem_flatMap.mp h1 with ⟨k, _, hk⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> simp [origEmb_val, dimerA, dimerB] <;>
        have := (vW k).isLt <;> have := (vN k).isLt <;> have := (vS k).isLt <;> have := (vE k).isLt <;> omega
      · rcases List.mem_map.mp h2 with ⟨et, het, rfl⟩
        simp only [liftE, SignedHeisEdge.liftOrig, origEmb_val]; exact G.tri_lt et het
      · rcases List.mem_flatMap.mp h3 with ⟨k, _, hk⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> exact orientItem_lt _ _
    edges_nonzero := by
      intro it hit
      dsimp only [allItems] at hit
      rw [List.mem_append, List.mem_append, List.mem_append] at hit
      rcases hit with (h0 | h1) | (h2 | h3)
      · rcases List.mem_map.mp h0 with ⟨k, _, rfl⟩; positivity
      · rcases List.mem_flatMap.mp h1 with ⟨k, _, hk⟩
        have hnz := G.cross_nonzero G.crossings[k.val] (List.getElem_mem k.isLt)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl
        · exact mul_ne_zero hsqrt_pos.ne' hnz.1
        · exact mul_ne_zero hsqrt_pos.ne' hnz.2
        · positivity
        · positivity
      · rcases List.mem_map.mp h2 with ⟨et, het, rfl⟩; exact G.tri_nonzero et het
      · rcases List.mem_flatMap.mp h3 with ⟨k, _, hk⟩
        have hnz := G.cross_nonzero G.crossings[k.val] (List.getElem_mem k.isLt)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> rw [orientItem_w]
        · exact mul_ne_zero hnz.1 hnz.2
        · simp [liftE, SignedHeisEdge.liftOrig]
        · exact neg_ne_zero.mpr (mul_ne_zero hnz.1 one_ne_zero)
        · exact neg_ne_zero.mpr (mul_ne_zero hnz.2 one_ne_zero)
    pts_even := by
      intro it hit
      dsimp only [allItems] at hit
      rw [List.mem_append, List.mem_append, List.mem_append] at hit
      rcases hit with (h0 | h1) | (h2 | h3)
      · rcases List.mem_map.mp h0 with ⟨k, _, rfl⟩; exact ⟨0, rfl⟩
      · rcases List.mem_flatMap.mp h1 with ⟨k, _, hk⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> exact ⟨2, by simp [tr, cbWA, cbNA, cbSB, cbEB]⟩
      · rcases List.mem_map.mp h2 with ⟨et, _, rfl⟩; exact ⟨0, rfl⟩
      · rcases List.mem_flatMap.mp h3 with ⟨k, _, hk⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl <;>
        rw [(orientItem_pts_perm _ _).length_eq]
        · exact ⟨5, by simp [tr, cbWN]⟩
        · exact ⟨5, by simp [tr, cbSE]⟩
        · exact ⟨2, by simp [tr, cbWS]⟩
        · exact ⟨2, by simp [tr, cbNE]⟩
    pts_nodup := hpts_nodup
    pts_disj := hpts_disj
  }
  -- Check `P1.items` length ≤ 3^3 = 27!
  have hP1_len3 : ∀ it ∈ P1.items, it.2.length + 1 ≤ 3 ^ 3 := by
    intro it hit
    dsimp only [P1, allItems] at hit
    rw [List.mem_append, List.mem_append, List.mem_append] at hit
    rcases hit with (h0 | h1) | (h2 | h3)
    · rcases List.mem_map.mp h0 with ⟨k, _, rfl⟩; simp
    · rcases List.mem_flatMap.mp h1 with ⟨k, _, hk⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> simp [tr, cbWA, cbNA, cbSB, cbEB]
    · rcases List.mem_map.mp h2 with ⟨et, _, rfl⟩; simp
    · rcases List.mem_flatMap.mp h3 with ⟨k, _, hk⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;>
      rw [(orientItem_pts_perm _ _).length_eq] <;> simp [tr, cbWN, cbSE, cbWS, cbNE]
  -- Check EVERY step of EVERY item chain in `P1` satisfies `triAdj`!
  have hP1_steps_adj : ∀ it ∈ P1.items, ∀ p q : Point, isChainStep p q (P1.itemChain it) → triAdj p q := by
    intro it hit p q hst
    dsimp only [P1, allItems] at hit
    rw [List.mem_append, List.mem_append, List.mem_append] at hit
    unfold PathGraph.itemChain at hst; dsimp only [P1] at hst
    rcases hit with (h0 | h1) | (h2 | h3)
    · rcases List.mem_map.mp h0 with ⟨k, _, rfl⟩
      rw [hpos1_A, hpos1_B] at hst
      rcases hst with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hrec
      · exact triAdj_translate _ cA cB (of_decide_eq_true hcert.1)
      · exact SignedToPosTri.triAdj_symm _ _ (triAdj_translate _ cA cB (of_decide_eq_true hcert.1))
      · cases hrec
    · rcases List.mem_flatMap.mp h1 with ⟨k, _, hk⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · rw [hpos1_orig, hpos_W, hpos1_A] at hst
        exact chainTriAdj_translate (ptScale 13 (cOf k)) ((cW :: cbWA) ++ [cA]) hcert.2.1 p q (by simpa [tr] using hst)
      · rw [hpos1_orig, hpos_N, hpos1_A] at hst
        exact chainTriAdj_translate (ptScale 13 (cOf k)) ((cN :: cbNA) ++ [cA]) hcert.2.2.1 p q (by simpa [tr] using hst)
      · rw [hpos1_orig, hpos_S, hpos1_B] at hst
        exact chainTriAdj_translate (ptScale 13 (cOf k)) ((cS :: cbSB) ++ [cB]) hcert.2.2.2.1 p q (by simpa [tr] using hst)
      · rw [hpos1_orig, hpos_E, hpos1_B] at hst
        exact chainTriAdj_translate (ptScale 13 (cOf k)) ((cE :: cbEB) ++ [cB]) hcert.2.2.2.2.1 p q (by simpa [tr] using hst)
    · rcases List.mem_map.mp h2 with ⟨et, het, rfl⟩
      dsimp only [liftE, SignedHeisEdge.liftOrig] at hst
      rw [hpos1_orig, hpos1_orig] at hst
      rcases hst with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hrec
      · exact G.tri_adj et het
      · exact SignedToPosTri.triAdj_symm _ _ (G.tri_adj et het)
      · cases hrec
    · rcases List.mem_flatMap.mp h3 with ⟨k, _, hk⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> rw [orientItem_chain] at hst <;>
      dsimp only [liftE, SignedHeisEdge.liftOrig] at hst <;> rw [hpos1_orig, hpos1_orig] at hst
      · rw [hpos_W, hpos_N] at hst
        exact chainTriAdj_translate (ptScale 13 (cOf k)) ((cW :: cbWN) ++ [cN]) hcert.2.2.2.2.2.1 p q (by simpa [tr] using hst)
      · rw [hpos_S, hpos_E] at hst
        exact chainTriAdj_translate (ptScale 13 (cOf k)) ((cS :: cbSE) ++ [cE]) hcert.2.2.2.2.2.2.1 p q (by simpa [tr] using hst)
      · rw [hpos_W, hpos_S] at hst
        exact chainTriAdj_translate (ptScale 13 (cOf k)) ((cW :: cbWS) ++ [cS]) hcert.2.2.2.2.2.2.2.1 p q (by simpa [tr] using hst)
      · rw [hpos_N, hpos_E] at hst
        exact chainTriAdj_translate (ptScale 13 (cOf k)) ((cN :: cbNE) ++ [cE]) hcert.2.2.2.2.2.2.2.2.1 p q (by simpa [tr] using hst)
  -- Check `P1.ham.toMatrix = simHam.toMatrix` and `P1.ham.totNorm = simHam.totNorm`!
  have hP1_mat : P1.ham.toMatrix = simHam.toMatrix := by
    unfold PathGraph.ham SignedHeisHam.toMatrix
    change (simHam.const : ℂ) • 1 + edgeListMat (allItems.map Prod.fst) = (simHam.const : ℂ) • 1 + edgeListMat simHam.edges
    congr 1
    dsimp only [allItems, simHam, parallelDimerSimHam]
    rw [List.map_append, List.map_append, List.map_append, edgeListMat_append, edgeListMat_append, edgeListMat_append,
        edgeListMat_append, edgeListMat_append]
    congr 1
    · congr 1
      · dsimp only [itemsH0, dimerH0Ham]; rw [List.map_map, List.map_map]; rfl
      · dsimp only [itemsVm, parallelDimerVmHam]; rw [List.map_flatMap, List.map_flatMap]; rfl
    · dsimp only [parallelDimerVeHam, H_keep, itemsTri, itemsVe]
      rw [List.map_append, edgeListMat_append]
      congr 1
      · rw [List.map_map]; rfl
      · rw [List.map_flatMap, List.map_flatMap, edgeListMat_flatMap_finRange, edgeListMat_flatMap_finRange]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [edgeListMat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          gs, DimerGadget.veEdges, liftE, orientItem_mat]
  have hP1_norm : P1.ham.totNorm = simHam.totNorm := by
    unfold PathGraph.ham SignedHeisHam.totNorm SignedHeisHam.edgeNorm
    dsimp only [P1, allItems, simHam, parallelDimerSimHam]
    congr 1
    simp only [List.map_append, List.sum_append]
    congr 1
    · congr 1
      · dsimp only [itemsH0, dimerH0Ham]; simp only [List.map_map]; rfl
      · dsimp only [itemsVm, parallelDimerVmHam]
        simp only [List.map_flatMap]; rfl
    · dsimp only [parallelDimerVeHam, H_keep, itemsTri, itemsVe]
      simp only [List.map_append, List.sum_append]
      congr 1
      · simp only [List.map_map]; rfl
      · rw [List.map_flatMap, List.map_flatMap, List.map_flatMap, List.map_flatMap, list_sum_flatMap, list_sum_flatMap]
        congr 1; apply List.map_congr_left; intro k _
        simp [gs, DimerGadget.veEdges, liftE, orientItem_w]
  -- Check `(parallelDimerTargetHam H_keep gs).toMatrix = G.ham.toMatrix`!
  have htgt_mat : (parallelDimerTargetHam H_keep gs).toMatrix = G.ham.toMatrix := by
    unfold parallelDimerTargetHam CrossingPreTri.ham SignedHeisHam.toMatrix
    dsimp only [H_keep]
    change _ + edgeListMat _ = _ + edgeListMat _
    congr 1
    rw [edgeListMat_append G.triEdges, edgeListMat_append G.triEdges]
    congr 1
    rw [edgeListMat_flatMap_finRange]
    have hrhs : edgeListMat (G.crossings.flatMap fun x => [x.2.1, x.2.2]) =
        ∑ k : Fin M, edgeListMat [eHOf k, eVOf k] := by
      have hm : G.crossings = (List.finRange M).map fun k => G.crossings[k.val] := by
        apply List.ext_getElem (by simp [M]); intro i hi _; simp
      conv_lhs => rw [hm]
      rw [List.flatMap_map]
      exact edgeListMat_flatMap_finRange (fun k : Fin M => [eHOf k, eVOf k])
    rw [hrhs]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [gs, DimerGadget.targetEdges, edgeListMat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, mul_one]
    have hH : heisenberg G.N (vW k) (vE k) = heisenberg G.N (eHOf k).u (eHOf k).v := by
      dsimp only [vW, vE]; split_ifs
      · rfl
      · exact heisenberg_symm (eHOf k).hne
    have hV : heisenberg G.N (vN k) (vS k) = heisenberg G.N (eVOf k).u (eVOf k).v := by
      dsimp only [vN, vS]; split_ifs
      · exact heisenberg_symm (eVOf k).hne
      · rfl
    rw [hH, hV]
  -- Step 1 BDL error & polynomial `totNorm` bound!
  have hE_len : G.ham.edges.length = G.triEdges.length + 2 * M := by
    dsimp only [CrossingPreTri.ham]; rw [List.length_append, List.length_flatMap]
    have h2 : (G.crossings.map fun x => ([x.2.1, x.2.2] : List (SignedHeisEdge G.N)).length) = List.replicate M 2 := by
      apply List.ext_getElem (by simp [M]); intro i hi _; simp
    rw [h2, List.sum_replicate, smul_eq_mul]; omega
  have hP1_items_len : P1.items.length ≤ 5 * G.ham.edges.length := by
    dsimp only [P1, allItems]
    rw [List.length_append, List.length_append, List.length_append]
    have h1 : itemsH0.length = M := by simp [itemsH0]
    have h2 : itemsVm.length = 4 * M := by
      dsimp only [itemsVm]; rw [List.length_flatMap]
      have hm : ((List.finRange M).map fun k =>
          ([ (⟨origEmb G.N (2 * M) (vW k), dimerA G.N M k, origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * (eHOf k).w⟩, tr k cbWA),
             (⟨origEmb G.N (2 * M) (vN k), dimerA G.N M k, origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * (eVOf k).w⟩, tr k cbNA),
             (⟨origEmb G.N (2 * M) (vS k), dimerB G.N M k, origEmb_ne_dimerB _ _ _ _, Real.sqrt Δ * 1⟩, tr k cbSB),
             (⟨origEmb G.N (2 * M) (vE k), dimerB G.N M k, origEmb_ne_dimerB _ _ _ _, Real.sqrt Δ * 1⟩, tr k cbEB) ] :
            List (SignedHeisEdge (G.N + 2 * M) × List Point)).length) = List.replicate M 4 := by
        apply List.ext_getElem (by simp); intro i hi _; simp
      rw [hm, List.sum_replicate, smul_eq_mul]; omega
    have h3 : itemsTri.length = G.triEdges.length := by simp [itemsTri]
    have h4 : itemsVe.length = 4 * M := by
      dsimp only [itemsVe]; rw [List.length_flatMap]
      have hm : ((List.finRange M).map fun k =>
          ([ orientItem (liftE ⟨vW k, vN k, hWN k, (eHOf k).w * (eVOf k).w⟩) (tr k cbWN),
             orientItem (liftE ⟨vS k, vE k, hSE k, 1 * 1⟩) (tr k cbSE),
             orientItem (liftE ⟨vW k, vS k, hWS k, -((eHOf k).w * 1)⟩) (tr k cbWS),
             orientItem (liftE ⟨vN k, vE k, hNE k, -((eVOf k).w * 1)⟩) (tr k cbNE) ] :
            List (SignedHeisEdge (G.N + 2 * M) × List Point)).length) = List.replicate M 4 := by
        apply List.ext_getElem (by simp); intro i hi _; simp
      rw [hm, List.sum_replicate, smul_eq_mul]; omega
    omega
  obtain ⟨B, hB_def⟩ : ∃ x : ℝ, x = G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / ε + ε + 1 := ⟨_, rfl⟩
  have hG0 := G.ham.totNorm_nonneg
  have hE0 : (0 : ℝ) ≤ (G.ham.edges.length : ℝ) := Nat.cast_nonneg _
  have hinv0 : (0 : ℝ) < 1 / ε := by positivity
  have hB1 : 1 ≤ B := by linarith only [hB_def, hG0, hE0, hinv0, hε]
  have h2B1 : 1 ≤ 2 * B := by linarith only [hB1]
  have h2B_le_sq : 2 * B ≤ (2 * B) ^ 2 := by nlinarith only [h2B1]
  have hM_le_E : (M : ℝ) ≤ (G.ham.edges.length : ℝ) := by exact_mod_cast (by omega : M ≤ G.ham.edges.length)
  have hM_le_2B : (M : ℝ) ≤ 2 * B := by linarith only [hM_le_E, hB_def, hG0, hinv0, hε]
  have hG_le_2B : G.ham.totNorm ≤ 2 * B := by linarith only [hB_def, hG0, hE0, hinv0, hε]
  have hsum_HV : ∑ k : Fin M, (3 * |(eHOf k).w| + 3 * |(eVOf k).w|) ≤ G.ham.totNorm := by
    unfold CrossingPreTri.ham SignedHeisHam.totNorm SignedHeisHam.edgeNorm
    rw [List.map_append, List.sum_append]
    have htri_nn : 0 ≤ (G.triEdges.map fun e => 3 * |e.w|).sum :=
      List.sum_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨e, _, rfl⟩; positivity
    have hfl : ((G.crossings.flatMap fun x => [x.2.1, x.2.2]).map fun e => 3 * |e.w|).sum =
        ∑ k : Fin M, (3 * |(eHOf k).w| + 3 * |(eVOf k).w|) := by
      have hm : G.crossings = (List.finRange M).map fun k => G.crossings[k.val] := by
        apply List.ext_getElem (by simp [M]); intro i hi _; simp
      conv_lhs => rw [hm]
      rw [List.flatMap_map, List.map_flatMap, list_sum_flatMap, ← List.sum_ofFn]
      congr 1; apply List.ext_getElem (by simp)
      intro i hi _
      have hiM : i < M := by simpa using hi
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rfl
    linarith only [htri_nn, hfl, abs_nonneg G.const]
  have hsum_abs_HV : ∑ k : Fin M, (|(eHOf k).w| + |(eVOf k).w|) ≤ G.ham.totNorm := by
    have h3 : 3 * ∑ k : Fin M, (|(eHOf k).w| + |(eVOf k).w|) =
        ∑ k : Fin M, (3 * |(eHOf k).w| + 3 * |(eVOf k).w|) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have hnn : 0 ≤ ∑ k : Fin M, (|(eHOf k).w| + |(eVOf k).w|) := Finset.sum_nonneg fun k _ => by positivity
    linarith only [h3, hsum_HV, hnn]
  have hsq_HV : ∑ k : Fin M, ((eHOf k).w ^ 2 + (eVOf k).w ^ 2) ≤ G.ham.totNorm ^ 2 := by
    have h1 : ∀ k : Fin M, (eHOf k).w ^ 2 + (eVOf k).w ^ 2 ≤ (|(eHOf k).w| + |(eVOf k).w|) ^ 2 := fun k => by
      have h0 := abs_nonneg (eHOf k).w; have h1 := abs_nonneg (eVOf k).w
      have s0 : (eHOf k).w ^ 2 = |(eHOf k).w| ^ 2 := (sq_abs _).symm
      have s1 : (eVOf k).w ^ 2 = |(eVOf k).w| ^ 2 := (sq_abs _).symm
      nlinarith only [h0, h1, s0, s1]
    calc ∑ k : Fin M, ((eHOf k).w ^ 2 + (eVOf k).w ^ 2)
        ≤ ∑ k : Fin M, (|(eHOf k).w| + |(eVOf k).w|) ^ 2 := Finset.sum_le_sum fun k _ => h1 k
      _ ≤ (∑ k : Fin M, (|(eHOf k).w| + |(eVOf k).w|)) ^ 2 :=
          sum_sq_le_sq_sum_nn Finset.univ _ (fun k _ => by positivity)
      _ ≤ G.ham.totNorm ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => by positivity) hsum_abs_HV 2
  have hvm_le : (parallelDimerVmHam gs).totNorm ≤ 40 * (2 * B) ^ 2 := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerVmHam
    simp only [abs_zero, zero_add]
    rw [List.map_flatMap, list_sum_flatMap]
    have hmap : ((List.finRange M).map fun k => ((gs k).vmEdges k).map (fun e => 3 * |e.w|) |>.sum) =
        List.ofFn fun k : Fin M => (3 * |(eHOf k).w| + 3 * |(eVOf k).w|) + 6 := by
      apply List.ext_getElem (by simp)
      intro i hi _; simp [gs, DimerGadget.vmEdges]; ring
    change ((List.finRange M).map fun k => ((gs k).vmEdges k).map (fun e => 3 * |e.w|) |>.sum).sum ≤ 40 * (2 * B) ^ 2
    rw [hmap, List.sum_ofFn, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith only [hsum_HV, hG_le_2B, hM_le_2B, h2B_le_sq]
  have hconst_le : |G.const| ≤ G.ham.totNorm := by
    unfold CrossingPreTri.ham SignedHeisHam.totNorm SignedHeisHam.edgeNorm
    have hnn : 0 ≤ ((G.triEdges ++ G.crossings.flatMap fun x => [x.2.1, x.2.2]).map fun e => 3 * |e.w|).sum :=
      List.sum_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨e, _, rfl⟩; positivity
    linarith only [hnn]
  have htri_edge_le : (G.triEdges.map fun e => 3 * |e.w|).sum ≤ G.ham.totNorm := by
    unfold CrossingPreTri.ham SignedHeisHam.totNorm SignedHeisHam.edgeNorm
    rw [List.map_append, List.sum_append]
    have hnn : 0 ≤ ((G.crossings.flatMap fun x => [x.2.1, x.2.2]).map fun e => 3 * |e.w|).sum :=
      List.sum_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨e, _, rfl⟩; positivity
    linarith only [hnn, abs_nonneg G.const]
  have hve_le : (parallelDimerVeHam H_keep gs).totNorm ≤ 40 * (2 * B) ^ 2 := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerVeHam
    dsimp only [H_keep]
    have hmap_lift : (((G.triEdges ++ (List.finRange M).flatMap fun k => (gs k).veEdges).map
        (SignedHeisEdge.liftOrig (M := M))).map fun e => 3 * |e.w|).sum =
        (G.triEdges.map fun e => 3 * |e.w|).sum +
        (((List.finRange M).flatMap fun k => (gs k).veEdges).map fun e => 3 * |e.w|).sum := by
      rw [List.map_map, List.map_append, List.sum_append]; rfl
    change |G.const + ∑ k : Fin M, (gs k).selfShift| +
      (((G.triEdges ++ (List.finRange M).flatMap fun k => (gs k).veEdges).map
        (SignedHeisEdge.liftOrig (M := M))).map fun e => 3 * |e.w|).sum ≤ 40 * (2 * B) ^ 2
    rw [hmap_lift, List.map_flatMap, list_sum_flatMap]
    have hss_le : |∑ k : Fin M, (gs k).selfShift| ≤ (3 / 2 : ℝ) * G.ham.totNorm ^ 2 + 3 * (M : ℝ) := by
      have hss_eq : ∑ k : Fin M, (gs k).selfShift =
          (3 / 2 : ℝ) * ((∑ k : Fin M, ((eHOf k).w ^ 2 + (eVOf k).w ^ 2)) + 2 * (M : ℝ)) := by
        have h1 : ∀ k : Fin M, (gs k).selfShift = (3 / 2 : ℝ) * (((eHOf k).w ^ 2 + (eVOf k).w ^ 2) + 2) := fun k => by
          simp [gs, DimerGadget.selfShift]; ring
        simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hss_eq, abs_of_nonneg (by positivity)]
      linarith only [hsq_HV]
    have hve_e : ((List.finRange M).map fun k => ((gs k).veEdges.map fun e => 3 * |e.w|).sum).sum ≤
        3 * G.ham.totNorm ^ 2 + G.ham.totNorm + 3 * (M : ℝ) := by
      have hmap : ((List.finRange M).map fun k => ((gs k).veEdges.map fun e => 3 * |e.w|).sum) =
          List.ofFn fun k : Fin M => 3 * (|(eHOf k).w| * |(eVOf k).w|) + (3 * |(eHOf k).w| + 3 * |(eVOf k).w|) + 3 := by
        apply List.ext_getElem (by simp)
        intro i hi _; simp [gs, DimerGadget.veEdges, abs_mul]; ring
      rw [hmap, List.sum_ofFn, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hprod : ∑ k : Fin M, |(eHOf k).w| * |(eVOf k).w| ≤ ∑ k : Fin M, ((eHOf k).w ^ 2 + (eVOf k).w ^ 2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h0 : 0 ≤ (|(eHOf k).w| - |(eVOf k).w|) ^ 2 := sq_nonneg _
        have s0 : (eHOf k).w ^ 2 = |(eHOf k).w| ^ 2 := (sq_abs _).symm
        have s1 : (eVOf k).w ^ 2 = |(eVOf k).w| ^ 2 := (sq_abs _).symm
        nlinarith only [h0, s0, s1]
      linarith only [hprod, hsq_HV, hsum_HV]
    have htri := abs_add_le G.const (∑ k : Fin M, (gs k).selfShift)
    have hG2_le : G.ham.totNorm ^ 2 ≤ (2 * B) ^ 2 := pow_le_pow_left₀ hG0 hG_le_2B 2
    change |G.const + ∑ k : Fin M, (gs k).selfShift| +
      ((G.triEdges.map fun e => 3 * |e.w|).sum +
       ((List.finRange M).map fun k => ((gs k).veEdges.map fun e => 3 * |e.w|).sum).sum) ≤ 40 * (2 * B) ^ 2
    nlinarith only [htri, hconst_le, hss_le, htri_edge_le, hve_e, hG_le_2B, hG2_le, hM_le_2B, h2B_le_sq]
  have htgt_le : (parallelDimerTargetHam H_keep gs).totNorm ≤ 40 * (2 * B) ^ 2 := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerTargetHam
    dsimp only [H_keep]
    change |G.const| + ((G.triEdges ++ (List.finRange M).flatMap fun k => (gs k).targetEdges).map fun e => 3 * |e.w|).sum ≤ 40 * (2 * B) ^ 2
    rw [List.map_append, List.sum_append, List.map_flatMap, list_sum_flatMap]
    have hmap : ((List.finRange M).map fun k => ((gs k).targetEdges.map fun e => 3 * |e.w|).sum) =
        List.ofFn fun k : Fin M => 3 * |(eHOf k).w| + 3 * |(eVOf k).w| := by
      apply List.ext_getElem (by simp)
      intro i hi _; simp [gs, DimerGadget.targetEdges]
    change |G.const| + ((G.triEdges.map fun e => 3 * |e.w|).sum +
        ((List.finRange M).map fun k => ((gs k).targetEdges.map fun e => 3 * |e.w|).sum).sum) ≤ 40 * (2 * B) ^ 2
    rw [hmap, List.sum_ofFn]
    nlinarith only [hconst_le, htri_edge_le, hsum_HV, hG_le_2B, h2B_le_sq]
  have hP1_totNorm : P1.ham.totNorm ≤ (3 * 10 ^ 20 : ℝ) * (2 * B) ^ 16 := by
    rw [hP1_norm]
    have hinv2 : 1 / (ε / 2) ≤ 2 * B := by
      have h1 : 1 / (ε / 2) = 2 * (1 / ε) := by field_simp [hε.ne']
      rw [h1]; linarith only [hB_def, hG0, hE0, hε]
    have heps2 : ε / 2 ≤ 2 * B := by linarith only [hB_def, hG0, hE0, hinv0, hε]
    have hsim_le := parallelDimerSimHam_totNorm_le H_keep gs hε2 h2B1 (by norm_num : (1 : ℝ) ≤ 40)
      hM_le_2B hinv2 heps2 hvm_le hve_le htgt_le
    rw [← hΔ_def] at hsim_le
    have hcoef : (2 * 10 ^ 8 : ℝ) * (40 : ℝ) ^ 7 ≤ (3 * 10 ^ 20 : ℝ) := by norm_num
    have hnn : 0 ≤ (2 * B) ^ 16 := by positivity
    exact le_trans hsim_le (mul_le_mul_of_nonneg_right hcoef hnn)
  have herr1 : |groundEnergy P1.ham.toMatrix - groundEnergy G.ham.toMatrix| ≤ ε / 2 := by
    rw [hP1_mat]
    have hbdl := parallel_dimer_bdl_simulation H_keep gs hε2
    dsimp only at hbdl
    rw [← hΔ_def, htgt_mat] at hbdl
    exact hbdl
  -- Step 2: 3 parallel `subdivideOddPaths` rounds on `P1`!
  obtain ⟨P2, hN2, hE2, hnil2, _, hsteps2, hnorm2, herr2⟩ := subdivideOddPaths 3 P1 hP1_len3 hε2
  -- Build `SignedTriHam` from `P2`!
  let G' : SignedTriHam := {
    N := P2.N
    pos := P2.pos
    pos_inj := P2.pos_inj
    ham := P2.ham
    edges_nodup := by
      unfold PathGraph.ham; rw [List.map_map]; exact P2.edges_nodup
    edges_lt := by
      intro e he; rcases List.mem_map.mp he with ⟨it, hit, rfl⟩; exact P2.edges_lt it hit
    edges_nonzero := by
      intro e he; rcases List.mem_map.mp he with ⟨it, hit, rfl⟩; exact P2.edges_nonzero it hit
    edges_adj := by
      intro e he
      rcases List.mem_map.mp he with ⟨it, hit, rfl⟩
      obtain ⟨it1, hit1, hst1⟩ := (hsteps2 (P2.pos it.1.u) (P2.pos it.1.v)).mp ⟨it, hit, Or.inl ⟨rfl, rfl⟩⟩
      exact hP1_steps_adj it1 hit1 (P2.pos it.1.u) (P2.pos it.1.v) hst1
  }
  refine ⟨G', ?_, ?_, ?_, ?_⟩
  · dsimp only [G']
    have h1 : P1.N = G.N + 2 * M := rfl
    have h2 : (3 ^ 3 - 1) * P1.items.length ≤ 26 * (5 * G.ham.edges.length) := by omega
    omega
  · dsimp only [G', PathGraph.ham]; rw [List.length_map]
    have h1 : 3 ^ 3 * P1.items.length ≤ 27 * (5 * G.ham.edges.length) := by omega
    omega
  · dsimp only [G']; rw [← hB_def]
    have h3 : (3 : ℝ) ^ 3 = 27 := by norm_num
    rw [h3] at hnorm2
    have harg_le : (27 : ℝ) * (P1.ham.totNorm + (P1.items.length : ℝ) + ((3 : ℝ) + 1) / (ε / 2) + ε / 2 + 1) ≤
        (27 : ℝ) * ((3 * 10 ^ 20 : ℝ) * (2 * B) ^ 16 + 20 * B) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hP1E : (P1.items.length : ℝ) ≤ 5 * (G.ham.edges.length : ℝ) := by exact_mod_cast hP1_items_len
      have hinv4 : ((3 : ℝ) + 1) / (ε / 2) = 8 * (1 / ε) := by field_simp [hε.ne']; ring
      have hE_le_B : (G.ham.edges.length : ℝ) ≤ B := by linarith only [hB_def, hG0, hinv0, hε]
      have hinv_le_B : 1 / ε ≤ B := by linarith only [hB_def, hG0, hE0, hε]
      have heps_le_B : ε / 2 ≤ B := by linarith only [hB_def, hG0, hE0, hinv0, hε]
      rw [hinv4]
      linarith only [hP1_totNorm, hP1E, hE_le_B, hinv_le_B, heps_le_B, hB1]
    have harg_nn : 0 ≤ (27 : ℝ) * (P1.ham.totNorm + (P1.items.length : ℝ) + ((3 : ℝ) + 1) / (ε / 2) + ε / 2 + 1) := by
      have h0 := P1.ham.totNorm_nonneg
      have h1 : (0 : ℝ) ≤ (P1.items.length : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ ((3 : ℝ) + 1) / (ε / 2) := by positivity
      linarith only [h0, h1, h2, hε2]
    exact le_trans hnorm2 (polyIter_mono 3 harg_nn harg_le)
  · dsimp only [G']
    have h1 := abs_le.mp herr1
    have h2 := abs_le.mp herr2
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩

end
end QMC.Preconditions.CrossBoxTri
