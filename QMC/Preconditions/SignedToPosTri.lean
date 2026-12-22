import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import QMC.Routing.InducedLattice
import QMC.Preconditions.SingletDimerBDL
import QMC.Reduction.MainTheorem

/-!
# Signed-to-Positive Triangular-Lattice Heisenberg Reduction (`Piddock–Montanaro [2017]`)

Proves unconditionally in **3 fixed parallel 2nd-order BDL rounds** (`scale 1 → 3 → 9` + `negSub`)
plus rational weight rounding that ANY signed-weight triangular-lattice Heisenberg Hamiltonian
`SignedTriHam` can be simulated to arbitrary accuracy `ε > 0` by a strictly positive-weight
rational `TriangularWeightedHeisenbergInstance`, with:
- linear vertex/edge blowup (`|V'| ≤ 1 + 19 |V| + 20 |E|`, `|E'| ≤ 21 |E|`),
- explicit polynomial weight bound in `(N, |E|, totNorm, 1/ε)`!

Also provides the exact 0-round algebraic duplicate-edge merger `mergeSimpleEdges` preserving
`SignedHeisHam.toMatrix` identically.
-/

namespace QMC.Preconditions.SignedToPosTri

open Matrix BigOperators Finset QMC.Spin QMC.Routing QMC.Preconditions.BDL QMC.Preconditions.Mediator QMC.Preconditions.SingletDimer QMC.Reduction

noncomputable section

/-! ### 1. Exact 0-Round Algebraic Duplicate-Edge Merger (`mergeSimpleEdges`) -/

lemma heisenberg_symm {N : ℕ} {u v : Fin N} (huv : u ≠ v) :
    heisenberg N v u = heisenberg N u v := by
  rw [heisenberg_eq_two_swap_sub_one N huv.symm, heisenberg_eq_two_swap_sub_one N huv, swapOp_symm]

/-- Canonicalize an edge so `u.val < v.val`. -/
def canonEdge {N : ℕ} (e : SignedHeisEdge N) : SignedHeisEdge N :=
  if h : e.u.val < e.v.val then e
  else ⟨e.v, e.u, e.hne.symm, e.w⟩

lemma canonEdge_lt {N : ℕ} (e : SignedHeisEdge N) : (canonEdge e).u.val < (canonEdge e).v.val := by
  unfold canonEdge
  split_ifs with h
  · exact h
  · have hne : e.u.val ≠ e.v.val := Fin.val_ne_of_ne e.hne
    dsimp only; omega

lemma canonEdge_mat {N : ℕ} (e : SignedHeisEdge N) :
    ((canonEdge e).w : ℂ) • heisenberg N (canonEdge e).u (canonEdge e).v =
    (e.w : ℂ) • heisenberg N e.u e.v := by
  unfold canonEdge
  split_ifs with h
  · rfl
  · simp only [heisenberg_symm e.hne]

/-- Insert a canonical edge into a simple edge list, summing weights if `(u, v)` is already present. -/
def insertMergeEdge {N : ℕ} (e : SignedHeisEdge N) :
    List (SignedHeisEdge N) → List (SignedHeisEdge N)
  | [] => [e]
  | hd :: tl =>
      if hd.u = e.u ∧ hd.v = e.v then
        { hd with w := hd.w + e.w } :: tl
      else
        hd :: insertMergeEdge e tl

lemma insertMergeEdge_mat {N : ℕ} (e : SignedHeisEdge N) (l : List (SignedHeisEdge N)) :
    edgeListMat (insertMergeEdge e l) = (e.w : ℂ) • heisenberg N e.u e.v + edgeListMat l := by
  induction l with
  | nil => simp [insertMergeEdge, edgeListMat]
  | cons hd tl ih =>
      simp only [insertMergeEdge]
      split_ifs with h
      · rcases h with ⟨h1, h2⟩
        simp only [edgeListMat, List.map_cons, List.sum_cons, h1, h2, Complex.ofReal_add, add_smul]
        abel
      · simp only [edgeListMat, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]; abel

lemma insertMergeEdge_mem_pair {N : ℕ} (e : SignedHeisEdge N) (l : List (SignedHeisEdge N)) :
    ∀ x ∈ insertMergeEdge e l, (x.u = e.u ∧ x.v = e.v) ∨ ∃ y ∈ l, x.u = y.u ∧ x.v = y.v := by
  induction l with
  | nil =>
      intro x hx
      simp only [insertMergeEdge, List.mem_singleton] at hx
      subst hx; exact Or.inl ⟨rfl, rfl⟩
  | cons hd tl ih =>
      intro x hx
      simp only [insertMergeEdge] at hx
      split_ifs at hx with h
      · rcases List.mem_cons.mp hx with rfl | htl
        · exact Or.inr ⟨hd, List.mem_cons_self .., rfl, rfl⟩
        · exact Or.inr ⟨x, List.mem_cons_of_mem _ htl, rfl, rfl⟩
      · rcases List.mem_cons.mp hx with rfl | htl
        · exact Or.inr ⟨x, List.mem_cons_self .., rfl, rfl⟩
        · rcases ih x htl with he | ⟨y, hy, hy1, hy2⟩
          · exact Or.inl he
          · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hy1, hy2⟩

lemma insertMergeEdge_nodup_pairs {N : ℕ} (e : SignedHeisEdge N) (l : List (SignedHeisEdge N))
    (hnd : (l.map fun x => (x.u, x.v)).Nodup) :
    ((insertMergeEdge e l).map fun x => (x.u, x.v)).Nodup := by
  induction l with
  | nil => simp [insertMergeEdge]
  | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [insertMergeEdge]
      split_ifs with h
      · simp only [List.map_cons, List.nodup_cons]
        exact hnd
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨x, hx, hxeq⟩
        rcases insertMergeEdge_mem_pair e tl x hx with ⟨hx1, hx2⟩ | ⟨y, hy, hy1, hy2⟩
        · apply h; rw [← hx1, ← hx2]; exact Prod.mk.inj hxeq.symm
        · apply hnd.1
          refine List.mem_map.mpr ⟨y, hy, ?_⟩
          rw [← hy1, ← hy2]; exact hxeq

lemma insertMergeEdge_length_le {N : ℕ} (e : SignedHeisEdge N) (l : List (SignedHeisEdge N)) :
    (insertMergeEdge e l).length ≤ l.length + 1 := by
  induction l with
  | nil => simp [insertMergeEdge]
  | cons hd tl ih =>
      simp only [insertMergeEdge]
      split_ifs <;> simp <;> omega

lemma insertMergeEdge_norm_le {N : ℕ} (e : SignedHeisEdge N) (l : List (SignedHeisEdge N)) :
    ((insertMergeEdge e l).map fun x => 3 * |x.w|).sum ≤
    3 * |e.w| + (l.map fun x => 3 * |x.w|).sum := by
  induction l with
  | nil => simp [insertMergeEdge]
  | cons hd tl ih =>
      simp only [insertMergeEdge]
      split_ifs
      · simp only [List.map_cons, List.sum_cons]
        have htri := abs_add_le hd.w e.w
        linarith
      · simp only [List.map_cons, List.sum_cons] at ih ⊢
        linarith

/-- Merge all duplicate unordered edges in a `SignedHeisHam N` and drop zero-weight edges. -/
def mergeEdgesList {N : ℕ} : List (SignedHeisEdge N) → List (SignedHeisEdge N)
  | [] => []
  | e :: tl => insertMergeEdge (canonEdge e) (mergeEdgesList tl)

def mergeSimpleHam {N : ℕ} (H : SignedHeisHam N) : SignedHeisHam N where
  const := H.const
  edges := (mergeEdgesList H.edges).filter fun e => decide (e.w ≠ 0)

lemma mergeEdgesList_mat {N : ℕ} (l : List (SignedHeisEdge N)) :
    edgeListMat (mergeEdgesList l) = edgeListMat l := by
  induction l with
  | nil => simp [mergeEdgesList, edgeListMat]
  | cons e tl ih =>
      simp only [mergeEdgesList]
      rw [insertMergeEdge_mat, canonEdge_mat, ih]
      simp [edgeListMat]

lemma filter_nonzero_edgeListMat {N : ℕ} (l : List (SignedHeisEdge N)) :
    edgeListMat (l.filter fun e => decide (e.w ≠ 0)) = edgeListMat l := by
  induction l with
  | nil => simp [edgeListMat]
  | cons e tl ih =>
      simp only [List.filter_cons]
      by_cases hw : e.w = 0
      · have hdec : decide (e.w ≠ 0) = false := decide_eq_false (not_not.mpr hw)
        rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte, ih]
        simp [edgeListMat, hw]
      · have hdec : decide (e.w ≠ 0) = true := decide_eq_true hw
        rw [hdec]; simp only [↓reduceIte]
        simp only [edgeListMat, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]

theorem mergeSimpleHam_toMatrix {N : ℕ} (H : SignedHeisHam N) :
    (mergeSimpleHam H).toMatrix = H.toMatrix := by
  unfold mergeSimpleHam SignedHeisHam.toMatrix
  change (H.const : ℂ) • 1 + edgeListMat _ = (H.const : ℂ) • 1 + edgeListMat H.edges
  rw [filter_nonzero_edgeListMat, mergeEdgesList_mat]

lemma mergeEdgesList_props {N : ℕ} (l : List (SignedHeisEdge N)) :
    ((mergeEdgesList l).map fun e => (e.u, e.v)).Nodup ∧
    (∀ e ∈ mergeEdgesList l, e.u.val < e.v.val) ∧
    (∀ e ∈ mergeEdgesList l, ∃ e₀ ∈ l,
      (e.u = e₀.u ∧ e.v = e₀.v) ∨ (e.u = e₀.v ∧ e.v = e₀.u)) ∧
    (mergeEdgesList l).length ≤ l.length ∧
    ((mergeEdgesList l).map fun e => 3 * |e.w|).sum ≤ (l.map fun e => 3 * |e.w|).sum := by
  induction l with
  | nil => simp [mergeEdgesList]
  | cons e tl ih =>
      rcases ih with ⟨hnd, hlt, hmem, hlen, hnorm⟩
      refine ⟨insertMergeEdge_nodup_pairs (canonEdge e) (mergeEdgesList tl) hnd, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases insertMergeEdge_mem_pair (canonEdge e) (mergeEdgesList tl) x hx with ⟨h1, h2⟩ | ⟨y, hy, h1, h2⟩
        · rw [h1, h2]; exact canonEdge_lt e
        · rw [h1, h2]; exact hlt y hy
      · intro x hx
        rcases insertMergeEdge_mem_pair (canonEdge e) (mergeEdgesList tl) x hx with ⟨h1, h2⟩ | ⟨y, hy, h1, h2⟩
        · refine ⟨e, List.mem_cons_self .., ?_⟩
          rw [h1, h2]; unfold canonEdge; split_ifs
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rcases hmem y hy with ⟨e₀, he₀, hor⟩
          refine ⟨e₀, List.mem_cons_of_mem _ he₀, ?_⟩
          rwa [h1, h2]
      · exact le_trans (insertMergeEdge_length_le _ _) (by simp; omega)
      · have hw : (canonEdge e).w = e.w := by unfold canonEdge; split_ifs <;> rfl
        have h1 := insertMergeEdge_norm_le (canonEdge e) (mergeEdgesList tl)
        rw [hw] at h1
        simp only [mergeEdgesList, List.map_cons, List.sum_cons]
        linarith

/-! ### 2. Signed Triangular-Lattice Hamiltonians (`SignedTriHam`) -/

/-- A simple signed-weight triangular-lattice Heisenberg Hamiltonian:
    injective lattice positions `pos : Fin N → Point`, simple canonical edges `u < v`
    with `triAdj (pos u) (pos v)` and `e.w ≠ 0`. -/
structure SignedTriHam where
  N : ℕ
  pos : Fin N → Point
  pos_inj : Function.Injective pos
  ham : SignedHeisHam N
  edges_nodup : (ham.edges.map fun e => (e.u, e.v)).Nodup
  edges_lt : ∀ e ∈ ham.edges, e.u.val < e.v.val
  edges_nonzero : ∀ e ∈ ham.edges, e.w ≠ 0
  edges_adj : ∀ e ∈ ham.edges, triAdj (pos e.u) (pos e.v)

/-- The 3 canonical positive triangular directions `{(1,0), (0,1), (1,-1)}`. -/
def isPosTriDir (d : Point) : Prop :=
  d = (1, 0) ∨ d = (0, 1) ∨ d = (1, -1)

instance (d : Point) : Decidable (isPosTriDir d) := by
  unfold isPosTriDir; infer_instance

lemma triAdj_iff_posDir_or_neg (p q : Point) :
    triAdj p q ↔ isPosTriDir (ptSub q p) ∨ isPosTriDir (ptSub p q) := by
  unfold triAdj dirList isPosTriDir ptSub
  rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨h1, h2⟩))
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩))
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))

lemma triAdj_symm (p q : Point) (h : triAdj p q) : triAdj q p := by
  rw [triAdj_iff_posDir_or_neg] at h ⊢; exact h.symm

lemma triAdj_ptAdd_dir (p d : Point) (hd : d ∈ dirList) : triAdj p (ptAdd p d) := by
  unfold triAdj ptSub ptAdd
  have : (p.1 + d.1 - p.1, p.2 + d.2 - p.2) = d := by ext <;> ring
  rw [this]; exact hd

/-! ### 3. Round 1 & 2: Exact Scale-3 Parallel `posSub` Subdivision on `𝕋` -/

/-- Scale a `SignedTriHam` by `3` (`p ↦ 3 p`) in ONE parallel `posSub` BDL round!
    - Original vertex `u` moves to `3 * pos u`.
    - For edge `k : Fin M` (`e_k = (u, v, w)` with `d = pos v - pos u ∈ dirList`):
      - `a_k` sits at `3 * pos u + d`, `b_k` sits at `3 * pos u + 2 * d`!
      - If `putNegOnFirst = false`: `lam = 1, mu = w` (so `(u, a_k)` and `(a_k, b_k)` are POSITIVE,
        only `(b_k, v)` inherits the sign of `w`!).
      - If `putNegOnFirst = true`: `lam = w, mu = 1` (so `(a_k, b_k)` and `(b_k, v)` are POSITIVE,
        only `(u, a_k)` inherits the sign of `w`!).
    Every resulting edge is `triAdj`, all positions are injective (mod-3 disjointness!),
    and `|E_0(G'.ham) - E_0(G.ham)| ≤ ε`! -/
def scale3Pos (G : SignedTriHam) : Fin (G.N + 2 * G.ham.edges.length) → Point :=
  fun i =>
    if h : i.val < G.N then
      ptScale 3 (G.pos ⟨i.val, h⟩)
    else
      let idx := i.val - G.N
      let k : Fin G.ham.edges.length := ⟨idx / 2, by omega⟩
      let e := G.ham.edges[k.val]
      let p := G.pos e.u
      let d := ptSub (G.pos e.v) p
      if idx % 2 = 0 then
        ptAdd (ptScale 3 p) d
      else
        ptAdd (ptScale 3 p) (ptScale 2 d)

lemma scale3Pos_orig (G : SignedTriHam) (u : Fin G.N) :
    scale3Pos G (origEmb G.N (2 * G.ham.edges.length) u) = ptScale 3 (G.pos u) := by
  unfold scale3Pos; simp [origEmb_val, u.isLt]

lemma scale3Pos_dimerA (G : SignedTriHam) (k : Fin G.ham.edges.length) :
    scale3Pos G (dimerA G.N G.ham.edges.length k) =
      ptAdd (ptScale 3 (G.pos G.ham.edges[k.val].u))
            (ptSub (G.pos G.ham.edges[k.val].v) (G.pos G.ham.edges[k.val].u)) := by
  unfold scale3Pos dimerA
  have h1 : ¬(G.N + 2 * k.val < G.N) := by omega
  have h2 : (G.N + 2 * k.val - G.N) / 2 = k.val := by omega
  have h3 : (G.N + 2 * k.val - G.N) % 2 = 0 := by omega
  simp only [h1, ↓reduceDIte, h2, h3, ↓reduceIte]

lemma scale3Pos_dimerB (G : SignedTriHam) (k : Fin G.ham.edges.length) :
    scale3Pos G (dimerB G.N G.ham.edges.length k) =
      ptAdd (ptScale 3 (G.pos G.ham.edges[k.val].u))
            (ptScale 2 (ptSub (G.pos G.ham.edges[k.val].v) (G.pos G.ham.edges[k.val].u))) := by
  unfold scale3Pos dimerB
  have h1 : ¬(G.N + 2 * k.val + 1 < G.N) := by omega
  have h2 : (G.N + 2 * k.val + 1 - G.N) / 2 = k.val := by omega
  have h3 : ¬((G.N + 2 * k.val + 1 - G.N) % 2 = 0) := by omega
  simp only [h1, ↓reduceDIte, h2, h3, ↓reduceIte]

private lemma mod3_dir_ne_zero {d : Point} (hd : d ∈ dirList) :
    ¬(d.1 % 3 = 0 ∧ d.2 % 3 = 0) := by
  unfold dirList at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma scale3_step_inj {p₁ p₂ d₁ d₂ : Point}
    (hd₁ : d₁ ∈ dirList) (hd₂ : d₂ ∈ dirList)
    (heq : ptAdd (ptScale 3 p₁) d₁ = ptAdd (ptScale 3 p₂) d₂) :
    p₁ = p₂ ∧ d₁ = d₂ := by
  unfold dirList at hd₁ hd₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd₁ hd₂
  simp only [ptAdd, ptScale, Prod.mk.injEq] at heq
  rcases hd₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hd₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try (constructor <;> (ext <;> omega))) <;> omega

lemma scale3Pos_inj (G : SignedTriHam) : Function.Injective (scale3Pos G) := by
  -- Helper: `a_k = 3 p_u + d`, `b_k = 3 p_v + (-d)`!
  have hb_rewrite : ∀ k : Fin G.ham.edges.length,
      ptAdd (ptScale 3 (G.pos G.ham.edges[k.val].u))
            (ptScale 2 (ptSub (G.pos G.ham.edges[k.val].v) (G.pos G.ham.edges[k.val].u))) =
      ptAdd (ptScale 3 (G.pos G.ham.edges[k.val].v))
            (ptSub (G.pos G.ham.edges[k.val].u) (G.pos G.ham.edges[k.val].v)) := fun k => by
    unfold ptAdd ptScale ptSub; ext <;> ring
  have hneg_dir : ∀ {d : Point}, d ∈ dirList → (-d.1, -d.2) ∈ dirList := fun hd => by
    unfold dirList at hd ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hadj_rev : ∀ k : Fin G.ham.edges.length,
      ptSub (G.pos G.ham.edges[k.val].u) (G.pos G.ham.edges[k.val].v) ∈ dirList := fun k =>
    triAdj_symm _ _ (G.edges_adj _ (List.getElem_mem _))
  intro i j hij
  -- Case split on whether `i, j < G.N` or dimer A/B!
  by_cases hi : i.val < G.N <;> by_cases hj : j.val < G.N
  · simp only [scale3Pos, hi, hj, ↓reduceDIte, ptScale, Prod.mk.injEq] at hij
    have hp : G.pos ⟨i.val, hi⟩ = G.pos ⟨j.val, hj⟩ := by ext <;> omega
    have hfin := G.pos_inj hp
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  · exfalso
    simp only [scale3Pos, hi, hj, ↓reduceDIte] at hij
    let k : Fin G.ham.edges.length := ⟨(j.val - G.N) / 2, by omega⟩
    have hd : ptSub (G.pos G.ham.edges[k.val].v) (G.pos G.ham.edges[k.val].u) ∈ dirList :=
      G.edges_adj _ (List.getElem_mem _)
    split_ifs at hij with hev
    · simp only [ptAdd, ptScale, Prod.mk.injEq] at hij
      exact mod3_dir_ne_zero hd ⟨by dsimp only [k]; omega, by dsimp only [k]; omega⟩
    · rw [show ptAdd (ptScale 3 (G.pos G.ham.edges[(j.val - G.N) / 2].u))
            (ptScale 2 (ptSub (G.pos G.ham.edges[(j.val - G.N) / 2].v) (G.pos G.ham.edges[(j.val - G.N) / 2].u))) =
          ptAdd (ptScale 3 (G.pos G.ham.edges[k.val].v))
            (ptSub (G.pos G.ham.edges[k.val].u) (G.pos G.ham.edges[k.val].v)) from hb_rewrite k] at hij
      simp only [ptAdd, ptScale, Prod.mk.injEq] at hij
      exact mod3_dir_ne_zero (hadj_rev k) ⟨by omega, by omega⟩
  · exfalso
    simp only [scale3Pos, hi, hj, ↓reduceDIte] at hij
    let k : Fin G.ham.edges.length := ⟨(i.val - G.N) / 2, by omega⟩
    have hd : ptSub (G.pos G.ham.edges[k.val].v) (G.pos G.ham.edges[k.val].u) ∈ dirList :=
      G.edges_adj _ (List.getElem_mem _)
    split_ifs at hij with hev
    · simp only [ptAdd, ptScale, Prod.mk.injEq] at hij
      exact mod3_dir_ne_zero hd ⟨by dsimp only [k]; omega, by dsimp only [k]; omega⟩
    · rw [show ptAdd (ptScale 3 (G.pos G.ham.edges[(i.val - G.N) / 2].u))
            (ptScale 2 (ptSub (G.pos G.ham.edges[(i.val - G.N) / 2].v) (G.pos G.ham.edges[(i.val - G.N) / 2].u))) =
          ptAdd (ptScale 3 (G.pos G.ham.edges[k.val].v))
            (ptSub (G.pos G.ham.edges[k.val].u) (G.pos G.ham.edges[k.val].v)) from hb_rewrite k] at hij
      simp only [ptAdd, ptScale, Prod.mk.injEq] at hij
      exact mod3_dir_ne_zero (hadj_rev k) ⟨by omega, by omega⟩
  · simp only [scale3Pos, hi, hj, ↓reduceDIte] at hij
    let ki : Fin G.ham.edges.length := ⟨(i.val - G.N) / 2, by omega⟩
    let kj : Fin G.ham.edges.length := ⟨(j.val - G.N) / 2, by omega⟩
    have hdi : ptSub (G.pos G.ham.edges[ki.val].v) (G.pos G.ham.edges[ki.val].u) ∈ dirList :=
      G.edges_adj _ (List.getElem_mem _)
    have hdj : ptSub (G.pos G.ham.edges[kj.val].v) (G.pos G.ham.edges[kj.val].u) ∈ dirList :=
      G.edges_adj _ (List.getElem_mem _)
    have hki_eq_kj : ∀ (hu : G.ham.edges[ki.val].u = G.ham.edges[kj.val].u)
        (hv : G.ham.edges[ki.val].v = G.ham.edges[kj.val].v), ki.val = kj.val := fun hu hv => by
      have hnd := G.edges_nodup
      exact (List.Nodup.getElem_inj_iff hnd (i := ki.val) (j := kj.val)
        (hi := by simp) (hj := by simp)).mp (by
        simp only [List.getElem_map]; exact Prod.ext hu hv)
    split_ifs at hij with hei hej hej
    · obtain ⟨hp, hd⟩ := scale3_step_inj hdi hdj hij
      have hu : G.ham.edges[ki.val].u = G.ham.edges[kj.val].u := G.pos_inj hp
      have hv : G.ham.edges[ki.val].v = G.ham.edges[kj.val].v := G.pos_inj (by
        simp only [ptSub, Prod.mk.injEq] at hd
        have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp
        dsimp only [ki, kj] at h1 h2 hd ⊢; ext <;> omega)
      have hk := hki_eq_kj hu hv
      dsimp only [ki, kj] at hk; exact Fin.ext (by omega)
    · rw [show ptAdd (ptScale 3 (G.pos G.ham.edges[(j.val - G.N) / 2].u))
            (ptScale 2 (ptSub (G.pos G.ham.edges[(j.val - G.N) / 2].v) (G.pos G.ham.edges[(j.val - G.N) / 2].u))) =
          ptAdd (ptScale 3 (G.pos G.ham.edges[kj.val].v))
            (ptSub (G.pos G.ham.edges[kj.val].u) (G.pos G.ham.edges[kj.val].v)) from hb_rewrite kj] at hij
      obtain ⟨hp, hd⟩ := scale3_step_inj hdi (hadj_rev kj) hij
      have hu : G.ham.edges[ki.val].u = G.ham.edges[kj.val].v := G.pos_inj hp
      have hv : G.ham.edges[ki.val].v = G.ham.edges[kj.val].u := G.pos_inj (by
        simp only [ptSub, Prod.mk.injEq] at hd
        have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp
        dsimp only [ki, kj] at h1 h2 hd ⊢; ext <;> omega)
      have hlt1 := G.edges_lt _ (List.getElem_mem ki.isLt)
      have hlt2 := G.edges_lt _ (List.getElem_mem kj.isLt)
      rw [hu, hv] at hlt1; omega
    · rw [show ptAdd (ptScale 3 (G.pos G.ham.edges[(i.val - G.N) / 2].u))
            (ptScale 2 (ptSub (G.pos G.ham.edges[(i.val - G.N) / 2].v) (G.pos G.ham.edges[(i.val - G.N) / 2].u))) =
          ptAdd (ptScale 3 (G.pos G.ham.edges[ki.val].v))
            (ptSub (G.pos G.ham.edges[ki.val].u) (G.pos G.ham.edges[ki.val].v)) from hb_rewrite ki] at hij
      obtain ⟨hp, hd⟩ := scale3_step_inj (hadj_rev ki) hdj hij
      have hu : G.ham.edges[ki.val].v = G.ham.edges[kj.val].u := G.pos_inj hp
      have hv : G.ham.edges[ki.val].u = G.ham.edges[kj.val].v := G.pos_inj (by
        simp only [ptSub, Prod.mk.injEq] at hd
        have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp
        dsimp only [ki, kj] at h1 h2 hd ⊢; ext <;> omega)
      have hlt1 := G.edges_lt _ (List.getElem_mem ki.isLt)
      have hlt2 := G.edges_lt _ (List.getElem_mem kj.isLt)
      rw [hu, hv] at hlt1; omega
    · rw [show ptAdd (ptScale 3 (G.pos G.ham.edges[(i.val - G.N) / 2].u))
            (ptScale 2 (ptSub (G.pos G.ham.edges[(i.val - G.N) / 2].v) (G.pos G.ham.edges[(i.val - G.N) / 2].u))) =
          ptAdd (ptScale 3 (G.pos G.ham.edges[ki.val].v))
            (ptSub (G.pos G.ham.edges[ki.val].u) (G.pos G.ham.edges[ki.val].v)) from hb_rewrite ki,
          show ptAdd (ptScale 3 (G.pos G.ham.edges[(j.val - G.N) / 2].u))
            (ptScale 2 (ptSub (G.pos G.ham.edges[(j.val - G.N) / 2].v) (G.pos G.ham.edges[(j.val - G.N) / 2].u))) =
          ptAdd (ptScale 3 (G.pos G.ham.edges[kj.val].v))
            (ptSub (G.pos G.ham.edges[kj.val].u) (G.pos G.ham.edges[kj.val].v)) from hb_rewrite kj] at hij
      obtain ⟨hp, hd⟩ := scale3_step_inj (hadj_rev ki) (hadj_rev kj) hij
      have hv : G.ham.edges[ki.val].v = G.ham.edges[kj.val].v := G.pos_inj hp
      have hu : G.ham.edges[ki.val].u = G.ham.edges[kj.val].u := G.pos_inj (by
        simp only [ptSub, Prod.mk.injEq] at hd
        have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp
        dsimp only [ki, kj] at h1 h2 hd ⊢; ext <;> omega)
      have hk := hki_eq_kj hu hv
      dsimp only [ki, kj] at hk; exact Fin.ext (by omega)

private lemma parallelDimerDelta_pos {N M : ℕ} (H : SignedHeisHam N)
    (gs : Fin M → DimerGadget N) {ε : ℝ} (hε : 0 < ε) :
    0 < parallelDimerDelta H gs ε := by
  unfold parallelDimerDelta
  have hΛ : 0 < max (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H gs).totNorm)
                    (parallelDimerTargetHam H gs).totNorm + 1 := by
    have h0 := (parallelDimerVmHam gs).totNorm_nonneg
    have h1 := le_max_left (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H gs).totNorm
    have h2 := le_max_left (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H gs).totNorm)
                           (parallelDimerTargetHam H gs).totNorm
    linarith
  positivity

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  have h1 : ∀ i ∈ s, f i ≤ ∑ j ∈ s, f j := fun i hi => Finset.single_le_sum hf hi
  calc ∑ i ∈ s, (f i) ^ 2 = ∑ i ∈ s, f i * f i := Finset.sum_congr rfl fun i _ => sq (f i)
    _ ≤ ∑ i ∈ s, f i * (∑ j ∈ s, f j) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h1 i hi) (hf i hi)
    _ = (∑ i ∈ s, f i) * (∑ j ∈ s, f j) := (Finset.sum_mul ..).symm
    _ = (∑ i ∈ s, f i) ^ 2 := (sq _).symm

set_option maxHeartbeats 800000 in
/-- One scale-3 parallel `posSub` BDL round on a `SignedTriHam`!
    Returns a new `SignedTriHam` on `G.N + 2 * |E|` vertices with `3 * |E|` edges,
    where `|E_0(G'.ham) - E_0(G.ham)| ≤ ε`, ONLY the designated edge per triple
    (`(b_k, v)` if `putNegOnFirst = false`, or `(u, a_k)` if `putNegOnFirst = true`)
    can have negative weight, every edge has exact scaled endpoints, AND
    `G'.ham.totNorm ≤ 5 * 10^10 * (G.ham.totNorm + |E| + 1/ε + ε + 1)^15`! -/
def signedTri_scale3 (G : SignedTriHam) (putNegOnFirst : Bool) {ε : ℝ} (hε : 0 < ε) :
    { G' : SignedTriHam //
      ∃ hN : G'.N = G.N + 2 * G.ham.edges.length,
      (∀ i : Fin G'.N, G'.pos i = scale3Pos G (i.cast hN)) ∧
      G'.ham.edges.length = 3 * G.ham.edges.length ∧
      G'.ham.totNorm ≤ 5 * (10 : ℝ) ^ 10 *
        (G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / ε + ε + 1) ^ 15 ∧
      |groundEnergy G'.ham.toMatrix - groundEnergy G.ham.toMatrix| ≤ ε ∧
      (∀ e ∈ G'.ham.edges,
        ∃ k : Fin G.ham.edges.length,
          let p := G.pos G.ham.edges[k.val].u
          let d := ptSub (G.pos G.ham.edges[k.val].v) p
          (G'.pos e.u = ptScale 3 p ∧ G'.pos e.v = ptAdd (ptScale 3 p) d) ∨
          (G'.pos e.u = ptAdd (ptScale 3 p) (ptScale 3 d) ∧ G'.pos e.v = ptAdd (ptScale 3 p) (ptScale 2 d)) ∨
          (G'.pos e.u = ptAdd (ptScale 3 p) d ∧ G'.pos e.v = ptAdd (ptScale 3 p) (ptScale 2 d))) ∧
      (∀ e ∈ G'.ham.edges, e.w < 0 →
        ∃ k : Fin G.ham.edges.length,
          G.ham.edges[k.val].w < 0 ∧
          if putNegOnFirst then
            G'.pos e.u = ptScale 3 (G.pos G.ham.edges[k.val].u) ∧
            G'.pos e.v = ptAdd (ptScale 3 (G.pos G.ham.edges[k.val].u))
              (ptSub (G.pos G.ham.edges[k.val].v) (G.pos G.ham.edges[k.val].u))
          else
            G'.pos e.u = ptScale 3 (G.pos G.ham.edges[k.val].v) ∧
            G'.pos e.v = ptAdd (ptScale 3 (G.pos G.ham.edges[k.val].u))
              (ptScale 2 (ptSub (G.pos G.ham.edges[k.val].v) (G.pos G.ham.edges[k.val].u)))) } := by
  let M := G.ham.edges.length
  let H_keep : SignedHeisHam G.N := ⟨G.ham.const, []⟩
  let gs : Fin M → DimerGadget G.N := fun k =>
    let e := G.ham.edges[k.val]
    if putNegOnFirst then DimerGadget.posSub e.u e.v e.hne e.w 1
    else DimerGadget.posSub e.u e.v e.hne 1 e.w
  obtain ⟨Δ, hΔ_def⟩ : { x : ℝ // x = parallelDimerDelta H_keep gs ε } := ⟨_, rfl⟩
  have hΔ_pos : 0 < Δ := hΔ_def ▸ parallelDimerDelta_pos H_keep gs hε
  have hsqrtΔ_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  -- Build the exact canonical simple edge list for `parallelDimerSimHam H_keep gs Δ`:
  -- For each `k : Fin M`, the 3 edges are:
  --   1. `(orig u, a_k, √Δ * lam)` (`orig u < a_k`)
  --   2. `(orig v, b_k, √Δ * mu)` (`orig v < b_k`)
  --   3. `(a_k, b_k, Δ / 2)` (`a_k < b_k`)
  let simEdges : List (SignedHeisEdge (G.N + 2 * M)) :=
    (List.finRange M).flatMap fun k =>
      let e := G.ham.edges[k.val]
      let lam := if putNegOnFirst then e.w else 1
      let mu := if putNegOnFirst then 1 else e.w
      [ ⟨origEmb G.N (2 * M) e.u, dimerA G.N M k, origEmb_ne_dimerA G.N M e.u k, Real.sqrt Δ * lam⟩,
        ⟨origEmb G.N (2 * M) e.v, dimerB G.N M k, origEmb_ne_dimerB G.N M e.v k, Real.sqrt Δ * mu⟩,
        ⟨dimerA G.N M k, dimerB G.N M k, dimerA_ne_dimerB G.N M k, Δ * (1 / 2)⟩ ]
  let H_sim_clean : SignedHeisHam (G.N + 2 * M) :=
    ⟨(parallelDimerSimHam H_keep gs Δ).const, simEdges⟩
  -- Prove `H_sim_clean.toMatrix = (parallelDimerSimHam H_keep gs Δ).toMatrix`!
  have hmat_eq : H_sim_clean.toMatrix = (parallelDimerSimHam H_keep gs Δ).toMatrix := by
    dsimp only [H_sim_clean, parallelDimerSimHam, SignedHeisHam.toMatrix]
    congr 1
    change edgeListMat simEdges = edgeListMat _
    rw [edgeListMat_append, edgeListMat_append]
    have hve_nil : (parallelDimerVeHam H_keep gs).edges = [] := by
      dsimp only [parallelDimerVeHam, H_keep]
      have hflat : ((List.finRange M).flatMap fun k => (gs k).veEdges) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro k _; dsimp only [gs]; split_ifs <;> rfl
      rw [hflat]; rfl
    rw [hve_nil, show edgeListMat ([] : List (SignedHeisEdge (G.N + 2 * M))) = 0 from rfl, add_zero]
    -- Both sides sum over `k : Fin M` the EXACT same 3 terms!
    have hLHS : edgeListMat simEdges = ∑ k : Fin M,
        (((Real.sqrt Δ * (if putNegOnFirst then G.ham.edges[k.val].w else 1) : ℝ) : ℂ) •
          heisenberg (G.N + 2 * M) (origEmb G.N (2 * M) G.ham.edges[k.val].u) (dimerA G.N M k) +
         ((Real.sqrt Δ * (if putNegOnFirst then 1 else G.ham.edges[k.val].w) : ℝ) : ℂ) •
          heisenberg (G.N + 2 * M) (origEmb G.N (2 * M) G.ham.edges[k.val].v) (dimerB G.N M k) +
         ((Δ * (1 / 2) : ℝ) : ℂ) • heisenberg (G.N + 2 * M) (dimerA G.N M k) (dimerB G.N M k)) := by
      dsimp only [simEdges]
      rw [edgeListMat_flatMap_finRange]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [edgeListMat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
    have hH0 : edgeListMat ((dimerH0Ham G.N M).edges.map fun e => { e with w := Δ * e.w }) =
        ∑ k : Fin M, ((Δ * (1 / 2) : ℝ) : ℂ) • heisenberg (G.N + 2 * M) (dimerA G.N M k) (dimerB G.N M k) := by
      dsimp only [dimerH0Ham, edgeListMat]
      rw [List.map_map, List.map_map, ← List.sum_ofFn]
      congr 1; apply List.ext_getElem (by simp)
      intro i hi _; simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn,
        Function.comp_apply, Fin.cast_mk]
    have hVm : edgeListMat ((parallelDimerVmHam gs).edges.map fun e => { e with w := Real.sqrt Δ * e.w }) =
        ∑ k : Fin M,
          (((Real.sqrt Δ * (if putNegOnFirst then G.ham.edges[k.val].w else 1) : ℝ) : ℂ) •
            heisenberg (G.N + 2 * M) (origEmb G.N (2 * M) G.ham.edges[k.val].u) (dimerA G.N M k) +
           ((Real.sqrt Δ * (if putNegOnFirst then 1 else G.ham.edges[k.val].w) : ℝ) : ℂ) •
            heisenberg (G.N + 2 * M) (origEmb G.N (2 * M) G.ham.edges[k.val].v) (dimerB G.N M k)) := by
      dsimp only [parallelDimerVmHam]
      rw [List.map_flatMap, edgeListMat_flatMap_finRange]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [gs]
      cases putNegOnFirst <;>
        simp only [↓reduceIte, Bool.false_eq_true, DimerGadget.vmEdges, edgeListMat,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hLHS, hH0, hVm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by abel
  -- Prove `(parallelDimerTargetHam H_keep gs).toMatrix = G.ham.toMatrix`!
  have htgt_eq : (parallelDimerTargetHam H_keep gs).toMatrix = G.ham.toMatrix := by
    dsimp only [parallelDimerTargetHam, H_keep, SignedHeisHam.toMatrix]
    congr 1
    change edgeListMat ([] ++ _) = edgeListMat G.ham.edges
    rw [List.nil_append, edgeListMat_flatMap_finRange]
    have h1 : ∀ k : Fin M, edgeListMat (gs k).targetEdges =
        (G.ham.edges[k.val].w : ℂ) • heisenberg G.N G.ham.edges[k.val].u G.ham.edges[k.val].v := fun k => by
      dsimp only [gs]
      cases putNegOnFirst <;>
        simp only [↓reduceIte, Bool.false_eq_true, DimerGadget.targetEdges, edgeListMat,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_one, one_mul]
    simp_rw [h1]
    dsimp only [edgeListMat]
    rw [← List.sum_ofFn]
    congr 1; apply List.ext_getElem (by simp [M])
    intro i hi _; simp [List.getElem_ofFn]
  have hbdl := parallel_dimer_bdl_simulation H_keep gs hε
  dsimp only at hbdl
  rw [← hΔ_def, ← hmat_eq, htgt_eq] at hbdl
  -- Check `Nodup`, `lt`, `nonzero`, `adj`, `length`, and `neg` on `simEdges`!
  have hlen : simEdges.length = 3 * M := by
    have hgen : ∀ l : List (Fin M),
        (l.flatMap fun k =>
          let e := G.ham.edges[k.val]
          let lam := if putNegOnFirst then e.w else 1
          let mu := if putNegOnFirst then 1 else e.w
          ([ ⟨origEmb G.N (2 * M) e.u, dimerA G.N M k, origEmb_ne_dimerA G.N M e.u k, Real.sqrt Δ * lam⟩,
             ⟨origEmb G.N (2 * M) e.v, dimerB G.N M k, origEmb_ne_dimerB G.N M e.v k, Real.sqrt Δ * mu⟩,
             ⟨dimerA G.N M k, dimerB G.N M k, dimerA_ne_dimerB G.N M k, Δ * (1 / 2)⟩ ] :
            List (SignedHeisEdge (G.N + 2 * M)))).length = 3 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
    simpa [simEdges] using hgen (List.finRange M)
  have hnodup : (simEdges.map fun e => (e.u, e.v)).Nodup := by
    dsimp only [simEdges]
    rw [List.map_flatMap]
    have hpair : ∀ l : List (Fin M), l.Nodup →
        (l.flatMap fun k =>
          [(origEmb G.N (2 * M) G.ham.edges[k.val].u, dimerA G.N M k),
           (origEmb G.N (2 * M) G.ham.edges[k.val].v, dimerB G.N M k),
           (dimerA G.N M k, dimerB G.N M k)]).Nodup := by
      intro l hl; induction l with
      | nil => simp
      | cons k tl ih =>
          rcases List.nodup_cons.mp hl with ⟨hk, htl⟩
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
          have hdisj : ∀ p : Fin (G.N + 2 * M) × Fin (G.N + 2 * M),
              (p.2 = dimerA G.N M k ∨ p.2 = dimerB G.N M k) →
              p ∉ tl.flatMap (fun k' =>
                [(origEmb G.N (2 * M) G.ham.edges[k'.val].u, dimerA G.N M k'),
                 (origEmb G.N (2 * M) G.ham.edges[k'.val].v, dimerB G.N M k'),
                 (dimerA G.N M k', dimerB G.N M k')]) := by
            intro p hp hmem
            rcases List.mem_flatMap.mp hmem with ⟨k', hk', hp'⟩
            have hne : k ≠ k' := fun h => hk (h ▸ hk')
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
            rcases hp' with rfl | rfl | rfl <;> rcases hp with h | h
            · exact dimerA_ne_dimerA hne h.symm
            · exact dimerA_ne_dimerB' k' k h
            · exact dimerA_ne_dimerB' k k' h.symm
            · exact dimerB_ne_dimerB hne h.symm
            · exact dimerA_ne_dimerB' k k' h.symm
            · exact dimerB_ne_dimerB hne h.symm
          refine ⟨?_, ?_, ?_, ih htl⟩
          · intro hmem
            rcases List.mem_cons.mp hmem with h1 | hmem
            · exact dimerA_ne_dimerB G.N M k (congrArg Prod.snd h1)
            · rcases List.mem_cons.mp hmem with h2 | hmem
              · exact dimerA_ne_dimerB G.N M k (congrArg Prod.snd h2)
              · exact hdisj _ (Or.inl rfl) hmem
          · intro hmem
            rcases List.mem_cons.mp hmem with h1 | hmem
            · exact origEmb_ne_dimerA G.N M _ k (congrArg Prod.fst h1)
            · exact hdisj _ (Or.inr rfl) hmem
          · exact hdisj _ (Or.inr rfl)
    simpa [List.map_cons, List.map_nil] using hpair (List.finRange M) (List.nodup_finRange M)
  have hlt : ∀ e ∈ simEdges, e.u.val < e.v.val := by
    intro e he
    rcases List.mem_flatMap.mp he with ⟨k, _, hek⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hek
    rcases hek with rfl | rfl | rfl <;> simp [origEmb_val, dimerA, dimerB] <;> omega
  have hnz : ∀ e ∈ simEdges, e.w ≠ 0 := by
    intro e he
    rcases List.mem_flatMap.mp he with ⟨k, _, hek⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hek
    have hwk := G.edges_nonzero _ (List.getElem_mem k.isLt)
    rcases hek with rfl | rfl | rfl
    · dsimp only; split_ifs <;> exact mul_ne_zero (ne_of_gt hsqrtΔ_pos) (by first | exact hwk | norm_num)
    · dsimp only; split_ifs <;> exact mul_ne_zero (ne_of_gt hsqrtΔ_pos) (by first | exact hwk | norm_num)
    · dsimp only; exact mul_ne_zero (ne_of_gt hΔ_pos) (by norm_num)
  have hadj : ∀ e ∈ simEdges, triAdj (scale3Pos G e.u) (scale3Pos G e.v) := by
    intro e he
    rcases List.mem_flatMap.mp he with ⟨k, _, hek⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hek
    have hd : ptSub (G.pos G.ham.edges[k.val].v) (G.pos G.ham.edges[k.val].u) ∈ dirList :=
      G.edges_adj _ (List.getElem_mem k.isLt)
    rcases hek with rfl | rfl | rfl
    · rw [scale3Pos_orig, scale3Pos_dimerA]; exact triAdj_ptAdd_dir _ _ hd
    · rw [scale3Pos_orig, scale3Pos_dimerB]
      have hrev : ptSub (G.pos G.ham.edges[k.val].u) (G.pos G.ham.edges[k.val].v) ∈ dirList :=
        triAdj_symm _ _ hd
      have hsub : ptSub (ptAdd (ptScale 3 (G.pos G.ham.edges[k.val].u))
            (ptScale 2 (ptSub (G.pos G.ham.edges[k.val].v) (G.pos G.ham.edges[k.val].u))))
            (ptScale 3 (G.pos G.ham.edges[k.val].v)) =
          ptSub (G.pos G.ham.edges[k.val].u) (G.pos G.ham.edges[k.val].v) := by
        unfold ptAdd ptScale ptSub; ext <;> ring
      unfold triAdj; rw [hsub]; exact hrev
    · rw [scale3Pos_dimerA, scale3Pos_dimerB]
      have hsub : ptSub (ptAdd (ptScale 3 (G.pos G.ham.edges[k.val].u))
            (ptScale 2 (ptSub (G.pos G.ham.edges[k.val].v) (G.pos G.ham.edges[k.val].u))))
            (ptAdd (ptScale 3 (G.pos G.ham.edges[k.val].u))
            (ptSub (G.pos G.ham.edges[k.val].v) (G.pos G.ham.edges[k.val].u))) =
          ptSub (G.pos G.ham.edges[k.val].v) (G.pos G.ham.edges[k.val].u) := by
        unfold ptAdd ptScale ptSub; ext <;> ring
      unfold triAdj; rw [hsub]; exact hd
  have hedges_pos : ∀ e ∈ simEdges,
      ∃ k : Fin M,
        let p := G.pos G.ham.edges[k.val].u
        let d := ptSub (G.pos G.ham.edges[k.val].v) p
        (scale3Pos G e.u = ptScale 3 p ∧ scale3Pos G e.v = ptAdd (ptScale 3 p) d) ∨
        (scale3Pos G e.u = ptAdd (ptScale 3 p) (ptScale 3 d) ∧ scale3Pos G e.v = ptAdd (ptScale 3 p) (ptScale 2 d)) ∨
        (scale3Pos G e.u = ptAdd (ptScale 3 p) d ∧ scale3Pos G e.v = ptAdd (ptScale 3 p) (ptScale 2 d)) := by
    intro e he
    rcases List.mem_flatMap.mp he with ⟨k, _, hek⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hek
    refine ⟨k, ?_⟩
    rcases hek with rfl | rfl | rfl
    · exact Or.inl ⟨scale3Pos_orig G _, scale3Pos_dimerA G k⟩
    · refine Or.inr (Or.inl ⟨?_, scale3Pos_dimerB G k⟩)
      rw [scale3Pos_orig]
      unfold ptAdd ptScale ptSub; ext <;> ring
    · exact Or.inr (Or.inr ⟨scale3Pos_dimerA G k, scale3Pos_dimerB G k⟩)
  have hneg : ∀ e ∈ simEdges, e.w < 0 →
      ∃ k : Fin M, G.ham.edges[k.val].w < 0 ∧
        if putNegOnFirst then
          scale3Pos G e.u = ptScale 3 (G.pos G.ham.edges[k.val].u) ∧
          scale3Pos G e.v = ptAdd (ptScale 3 (G.pos G.ham.edges[k.val].u))
            (ptSub (G.pos G.ham.edges[k.val].v) (G.pos G.ham.edges[k.val].u))
        else
          scale3Pos G e.u = ptScale 3 (G.pos G.ham.edges[k.val].v) ∧
          scale3Pos G e.v = ptAdd (ptScale 3 (G.pos G.ham.edges[k.val].u))
            (ptScale 2 (ptSub (G.pos G.ham.edges[k.val].v) (G.pos G.ham.edges[k.val].u))) := by
    intro e he hneg_w
    rcases List.mem_flatMap.mp he with ⟨k, _, hek⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hek
    rcases hek with rfl | rfl | rfl
    · cases putNegOnFirst
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hneg_w; exfalso; linarith
      · refine ⟨k, ?_, scale3Pos_orig G _, scale3Pos_dimerA G k⟩
        simp only [↓reduceIte] at hneg_w; nlinarith
    · cases putNegOnFirst
      · refine ⟨k, ?_, scale3Pos_orig G _, scale3Pos_dimerB G k⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hneg_w; nlinarith
      · simp only [↓reduceIte, mul_one] at hneg_w; exfalso; linarith
    · dsimp only at hneg_w; exfalso; linarith
  -- Polynomial `totNorm` upper bound on `H_sim_clean`:
  have htotNorm : H_sim_clean.totNorm ≤ 5 * (10 : ℝ) ^ 10 *
      (G.ham.totNorm + (M : ℝ) + 1 / ε + ε + 1) ^ 15 := by
    clear hmat_eq htgt_eq hbdl hlen hnodup hlt hnz hadj hedges_pos hneg
    obtain ⟨B, hB_def⟩ : ∃ x : ℝ, x = G.ham.totNorm + (M : ℝ) + 1 / ε + ε + 1 := ⟨_, rfl⟩
    rw [← hB_def]
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hG0 : 0 ≤ G.ham.totNorm := G.ham.totNorm_nonneg
    have hGe0 : 0 ≤ G.ham.edgeNorm := G.ham.edgeNorm_nonneg
    have hGe_le : G.ham.edgeNorm ≤ G.ham.totNorm := by
      unfold SignedHeisHam.totNorm; linarith [abs_nonneg G.ham.const]
    have hB1 : 1 ≤ B := by
      have : 0 < 1 / ε := by positivity
      linarith
    have hB_ge_G : G.ham.totNorm ≤ B := by
      have : 0 < 1 / ε := by positivity
      linarith
    have hB_ge_M : (M : ℝ) ≤ B := by
      have : 0 < 1 / ε := by positivity
      linarith
    have hB_ge_inv : 1 / ε ≤ B := by linarith
    have hB_ge_eps : ε ≤ B := by
      have : 0 < 1 / ε := by positivity
      linarith
    have hsum_abs_edges : (∑ k : Fin M, 3 * |G.ham.edges[k.val].w|) = G.ham.edgeNorm := by
      unfold SignedHeisHam.edgeNorm
      rw [← List.sum_ofFn]
      congr 1; apply List.ext_getElem (by simp [M])
      intro i hi _; simp [List.getElem_ofFn]
    have hself_sum : 0 ≤ ∑ k : Fin M, (gs k).selfShift ∧
        ∑ k : Fin M, (gs k).selfShift ≤ 3 * B ^ 2 := by
      have hterm : ∀ k : Fin M, (gs k).selfShift = (3 / 2 : ℝ) * (1 + |G.ham.edges[k.val].w| ^ 2) := fun k => by
        dsimp only [gs]; cases putNegOnFirst <;> simp [DimerGadget.selfShift, sq_abs] <;> ring
      simp_rw [hterm]
      have hnn : 0 ≤ ∑ k : Fin M, (3 / 2 : ℝ) * (1 + |G.ham.edges[k.val].w| ^ 2) :=
        Finset.sum_nonneg fun k _ => by positivity
      refine ⟨hnn, ?_⟩
      have hsq : ∑ k : Fin M, |G.ham.edges[k.val].w| ^ 2 ≤ (∑ k : Fin M, |G.ham.edges[k.val].w|) ^ 2 :=
        sum_sq_le_sq_sum_nonneg Finset.univ (fun (k : Fin M) => |G.ham.edges[k.val].w|) (fun _ _ => abs_nonneg _)
      have hsum_w : ∑ k : Fin M, |G.ham.edges[k.val].w| ≤ B := by
        have h3 : 3 * ∑ k : Fin M, |G.ham.edges[k.val].w| = G.ham.edgeNorm := by
          rw [Finset.mul_sum]; exact hsum_abs_edges
        linarith
      have hsum_w_nn : 0 ≤ ∑ k : Fin M, |G.ham.edges[k.val].w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hsq_B : (∑ k : Fin M, |G.ham.edges[k.val].w|) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hsum_w_nn hsum_w 2
      have hexp : ∑ k : Fin M, (3 / 2 : ℝ) * (1 + |G.ham.edges[k.val].w| ^ 2) =
          (3 / 2 : ℝ) * (M : ℝ) + (3 / 2 : ℝ) * ∑ k : Fin M, |G.ham.edges[k.val].w| ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      rw [hexp]; nlinarith
    have hvm_norm : (parallelDimerVmHam gs).totNorm ≤ 3 * (M : ℝ) + G.ham.edgeNorm := by
      unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerVmHam
      simp only [abs_zero, zero_add, List.map_flatMap]
      have hfm : ∀ l : List (Fin M),
          ((l.flatMap fun k => ((gs k).vmEdges k).map fun e => 3 * |e.w|).sum) =
          (l.map fun k => 3 + 3 * |G.ham.edges[k.val].w|).sum := by
        intro l; induction l with
        | nil => simp
        | cons k tl ih =>
            simp only [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
            dsimp only [gs]
            cases putNegOnFirst <;> simp [DimerGadget.vmEdges, abs_one] <;> ring
      rw [hfm (List.finRange M)]
      have hfin : ((List.finRange M).map fun k => 3 + 3 * |G.ham.edges[k.val].w|).sum =
          ∑ k : Fin M, (3 + 3 * |G.ham.edges[k.val].w|) := by
        rw [← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp)
        intro i hi _; simp [List.getElem_ofFn]
      rw [hfin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum_abs_edges]
      unfold SignedHeisHam.edgeNorm; linarith
    have hve_norm : (parallelDimerVeHam H_keep gs).totNorm ≤ G.ham.totNorm + 3 * B ^ 2 := by
      unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerVeHam H_keep
      have hflat : ((List.finRange M).flatMap fun k => (gs k).veEdges) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro k _; dsimp only [gs]; split_ifs <;> rfl
      simp only [hflat, List.nil_append, List.map_nil, List.sum_nil, add_zero]
      calc |G.ham.const + ∑ k : Fin M, (gs k).selfShift|
          ≤ |G.ham.const| + |∑ k : Fin M, (gs k).selfShift| := abs_add_le _ _
        _ = |G.ham.const| + ∑ k : Fin M, (gs k).selfShift := by rw [abs_of_nonneg hself_sum.1]
        _ ≤ G.ham.totNorm + 3 * B ^ 2 := by unfold SignedHeisHam.totNorm; linarith [hself_sum.2]
    have htgt_norm : (parallelDimerTargetHam H_keep gs).totNorm ≤ G.ham.totNorm := by
      unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerTargetHam H_keep
      simp only [List.nil_append, List.map_flatMap]
      have hfm : ∀ l : List (Fin M),
          ((l.flatMap fun k => (gs k).targetEdges.map fun e => 3 * |e.w|).sum) =
          (l.map fun k => 3 * |G.ham.edges[k.val].w|).sum := by
        intro l; induction l with
        | nil => simp
        | cons k tl ih =>
            simp only [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
            dsimp only [gs]; cases putNegOnFirst <;> simp [DimerGadget.targetEdges]
      rw [hfm (List.finRange M)]
      have hfin : ((List.finRange M).map fun k => 3 * |G.ham.edges[k.val].w|).sum = G.ham.edgeNorm := by
        rw [← hsum_abs_edges, ← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp)
        intro i hi _; simp [List.getElem_ofFn]
      rw [hfin]; exact le_refl _
    obtain ⟨Λ, hΛ_def⟩ : ∃ x : ℝ, x = max (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm)
                     (parallelDimerTargetHam H_keep gs).totNorm + 1 := ⟨_, rfl⟩
    have hΛ_nonneg : 0 ≤ Λ := by
      have := (parallelDimerVmHam gs).totNorm_nonneg
      have h1 := le_max_left (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm
      have h2 := le_max_left (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm)
                             (parallelDimerTargetHam H_keep gs).totNorm
      linarith
    have hB_pow : ∀ {a b : ℕ}, a ≤ b → B ^ a ≤ B ^ b := fun h => pow_le_pow_right₀ hB1 h
    have hB1_2 : B ≤ B ^ 2 := by simpa using hB_pow (a := 1) (b := 2) (by norm_num)
    have hΛ_le : Λ ≤ 5 * B ^ 2 := by
      have hmax1 : max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm ≤ 4 * B ^ 2 :=
        max_le (by linarith) (by linarith)
      have hmax2 : max (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm)
                       (parallelDimerTargetHam H_keep gs).totNorm ≤ 4 * B ^ 2 :=
        max_le hmax1 (by linarith)
      have h1_2 : 1 ≤ B ^ 2 := one_le_pow₀ hB1
      linarith
    obtain ⟨s, hs_def⟩ : ∃ x : ℝ, x = (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε + 16 * Λ + 2 * ε + 2 := ⟨_, rfl⟩
    have hs_pos : 0 < s := by rw [hs_def]; positivity
    have hs_ge1 : 1 ≤ s := by
      have : 0 ≤ (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε := by positivity
      linarith
    have hs_le : s ≤ 82000 * B ^ 7 := by
      have hΛ2 : Λ ^ 2 ≤ 25 * B ^ 4 := by
        have := pow_le_pow_left₀ hΛ_nonneg hΛ_le 2
        have hp : (5 * B ^ 2) ^ 2 = 25 * B ^ 4 := by ring
        linarith
      have hΛ3 : Λ ^ 3 ≤ 125 * B ^ 6 := by
        have := pow_le_pow_left₀ hΛ_nonneg hΛ_le 3
        have hp : (5 * B ^ 2) ^ 3 = 125 * B ^ 6 := by ring
        linarith
      have hB4_6 : B ^ 4 ≤ B ^ 6 := hB_pow (by norm_num)
      have hB2_7 : B ^ 2 ≤ B ^ 7 := hB_pow (by norm_num)
      have hB1_7 : B ≤ B ^ 7 := by simpa using hB_pow (a := 1) (b := 7) (by norm_num)
      have h1_7 : 1 ≤ B ^ 7 := one_le_pow₀ hB1
      have hdiv : (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε ≤ (75 * 25 + 624 * 125) * B ^ 7 := by
        rw [div_eq_mul_inv, show ε⁻¹ = 1 / ε from (one_div ε).symm]
        have hmul := mul_le_mul (by linarith : 75 * Λ ^ 2 + 624 * Λ ^ 3 ≤ (75 * 25 + 624 * 125) * B ^ 6)
          hB_ge_inv (by positivity) (by positivity)
        have hp : (75 * 25 + 624 * 125) * B ^ 6 * B = (75 * 25 + 624 * 125) * B ^ 7 := by ring
        linarith
      linarith
    have hΔ_eq : Δ = s ^ 2 := by
      rw [hΔ_def, hs_def, hΛ_def]; rfl
    have hsqrtΔ_eq : Real.sqrt Δ = s := by rw [hΔ_eq, Real.sqrt_sq hs_pos.le]
    have hΔ_le : Δ ≤ (82000 : ℝ) ^ 2 * B ^ 14 := by
      rw [hΔ_eq]
      have hsq := pow_le_pow_left₀ hs_pos.le hs_le 2
      have hpow : (82000 * B ^ 7) ^ 2 = (82000 : ℝ) ^ 2 * B ^ 14 := by ring
      linarith
    have hs_le_Δ : s ≤ Δ := by rw [hΔ_eq]; nlinarith
    have hedge_clean : H_sim_clean.edgeNorm =
        Real.sqrt Δ * (3 * (M : ℝ) + G.ham.edgeNorm) + (3 / 2) * (M : ℝ) * Δ := by
      show (simEdges.map fun e => 3 * |e.w|).sum =
        Real.sqrt Δ * (3 * (M : ℝ) + G.ham.edgeNorm) + (3 / 2) * (M : ℝ) * Δ
      dsimp only [simEdges]
      rw [List.map_flatMap]
      have hfm : ∀ l : List (Fin M),
          (l.flatMap fun k =>
            ([ ⟨origEmb G.N (2 * M) G.ham.edges[k.val].u, dimerA G.N M k,
                origEmb_ne_dimerA G.N M G.ham.edges[k.val].u k,
                Real.sqrt Δ * (if putNegOnFirst then G.ham.edges[k.val].w else 1)⟩,
               ⟨origEmb G.N (2 * M) G.ham.edges[k.val].v, dimerB G.N M k,
                origEmb_ne_dimerB G.N M G.ham.edges[k.val].v k,
                Real.sqrt Δ * (if putNegOnFirst then 1 else G.ham.edges[k.val].w)⟩,
               ⟨dimerA G.N M k, dimerB G.N M k, dimerA_ne_dimerB G.N M k, Δ * (1 / 2)⟩ ] :
              List (SignedHeisEdge (G.N + 2 * M))).map fun e => 3 * |e.w|).sum =
          (l.map fun k =>
            Real.sqrt Δ * (3 + 3 * |G.ham.edges[k.val].w|) + (3 / 2) * Δ).sum := by
        intro l; induction l with
        | nil => simp
        | cons k tl ih =>
            rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
            cases putNegOnFirst <;>
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                Bool.false_eq_true, ↓reduceIte, abs_mul, abs_one,
                abs_of_pos hsqrtΔ_pos, abs_of_pos hΔ_pos,
                abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] <;> ring
      rw [hfm (List.finRange M)]
      have hfin : ((List.finRange M).map fun k =>
            Real.sqrt Δ * (3 + 3 * |G.ham.edges[k.val].w|) + (3 / 2) * Δ).sum =
          ∑ k : Fin M, (Real.sqrt Δ * (3 + 3 * |G.ham.edges[k.val].w|) + (3 / 2) * Δ) := by
        rw [← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp)
        intro i hi _; simp [List.getElem_ofFn]
      rw [hfin, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
          Finset.sum_const, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, nsmul_eq_mul,
          hsum_abs_edges]
      ring
    have hconst_clean : |H_sim_clean.const| ≤ G.ham.totNorm + 3 * B ^ 2 + (3 / 2) * (M : ℝ) * Δ := by
      have hc : H_sim_clean.const =
          Δ * ((3 / 2 : ℝ) * (M : ℝ)) + (G.ham.const + ∑ k : Fin M, (gs k).selfShift) := by
        dsimp only [H_sim_clean, parallelDimerSimHam, dimerH0Ham, parallelDimerVeHam, H_keep]
        ring
      rw [hc]
      calc |Δ * ((3 / 2 : ℝ) * (M : ℝ)) + (G.ham.const + ∑ k : Fin M, (gs k).selfShift)|
          ≤ |Δ * ((3 / 2 : ℝ) * (M : ℝ))| + |G.ham.const + ∑ k : Fin M, (gs k).selfShift| := abs_add_le _ _
        _ ≤ (3 / 2) * (M : ℝ) * Δ + (|G.ham.const| + |∑ k : Fin M, (gs k).selfShift|) := by
            rw [abs_of_nonneg (by positivity)]
            linarith [abs_add_le G.ham.const (∑ k : Fin M, (gs k).selfShift)]
        _ = (3 / 2) * (M : ℝ) * Δ + (|G.ham.const| + ∑ k : Fin M, (gs k).selfShift) := by
            rw [abs_of_nonneg hself_sum.1]
        _ ≤ G.ham.totNorm + 3 * B ^ 2 + (3 / 2) * (M : ℝ) * Δ := by
            unfold SignedHeisHam.totNorm; linarith [hself_sum.2]
    unfold SignedHeisHam.totNorm
    rw [hedge_clean, hsqrtΔ_eq]
    have hB_le_B15 : B ≤ B ^ 15 := by simpa using hB_pow (a := 1) (b := 15) (by norm_num)
    have hB2_le_B15 : B ^ 2 ≤ B ^ 15 := hB_pow (by norm_num)
    have hBΔ : B * Δ ≤ (82000 : ℝ) ^ 2 * B ^ 15 := by
      have := mul_le_mul_of_nonneg_left hΔ_le (by linarith : (0 : ℝ) ≤ B)
      calc B * Δ ≤ B * ((82000 : ℝ) ^ 2 * B ^ 14) := this
        _ = (82000 : ℝ) ^ 2 * B ^ 15 := by ring
    have h1 : s * (3 * (M : ℝ) + G.ham.edgeNorm) ≤ Δ * (4 * B) := by
      exact mul_le_mul hs_le_Δ (by linarith) (by positivity) hΔ_pos.le
    have h2 : (3 / 2) * (M : ℝ) * Δ ≤ (3 / 2) * B * Δ := by
      have := mul_le_mul_of_nonneg_right hB_ge_M hΔ_pos.le; linarith
    calc |H_sim_clean.const| + (s * (3 * (M : ℝ) + G.ham.edgeNorm) + (3 / 2) * (M : ℝ) * Δ)
        ≤ (B + 3 * B ^ 2 + (3 / 2) * B * Δ) + (Δ * (4 * B) + (3 / 2) * B * Δ) := by linarith
      _ = B + 3 * B ^ 2 + 7 * (B * Δ) := by ring
      _ ≤ B ^ 15 + 3 * B ^ 15 + 7 * ((82000 : ℝ) ^ 2 * B ^ 15) := by linarith
      _ ≤ 5 * (10 : ℝ) ^ 10 * B ^ 15 := by
          have : (0 : ℝ) ≤ B ^ 15 := by positivity
          nlinarith
  exact ⟨⟨G.N + 2 * M, scale3Pos G, scale3Pos_inj G, H_sim_clean, hnodup, hlt, hnz, hadj⟩,
    ⟨rfl, fun _ => rfl, hlen, htotNorm, hbdl, hedges_pos, hneg⟩⟩

/-! ### 4. Round 3: Exact Mod-9 Negative-Edge Elimination (`signedTri_to_posTri`) -/

/-- Canonical positive direction `d ∈ {(1,0), (0,1), (1,-1)}` and oriented base point `base`
    for any triangular-lattice edge `(p, q)`:
    if `q - p ∈ {(1,0), (0,1), (1,-1)}` then `(p, q - p)` else `(q, p - q)`. -/
def orientTriEdge (p q : Point) : Point × Point :=
  if isPosTriDir (ptSub q p) then (p, ptSub q p) else (q, ptSub p q)

lemma orientTriEdge_spec {p q : Point} (h : triAdj p q) :
    let (b, d) := orientTriEdge p q
    isPosTriDir d ∧ ((b = p ∧ ptAdd b d = q) ∨ (b = q ∧ ptAdd b d = p)) := by
  unfold orientTriEdge
  split_ifs with hp
  · refine ⟨hp, Or.inl ⟨rfl, ?_⟩⟩
    unfold ptAdd ptSub; ext <;> ring
  · have hq : isPosTriDir (ptSub p q) := by
      rcases (triAdj_iff_posDir_or_neg p q).mp h with h1 | h2
      · exact (hp h1).elim
      · exact h2
    refine ⟨hq, Or.inr ⟨rfl, ?_⟩⟩
    unfold ptAdd ptSub; ext <;> ring

/-- For a positive direction `d ∈ {(1,0), (0,1), (1,-1)}`, `rot60 d` forms a triangle with `d`! -/
lemma rot60_posDir_tri {d : Point} (hd : isPosTriDir d) :
    rot60 d ∈ dirList ∧ ptSub (rot60 d) d ∈ dirList := by
  unfold isPosTriDir at hd
  rcases hd with rfl | rfl | rfl <;> decide

private def pathResidues9 : List (ZMod 9 × ZMod 9) :=
  (List.finRange 9).flatMap fun k =>
    [((k.val : ZMod 9), 0), (0, (k.val : ZMod 9)), ((k.val : ZMod 9), ((9 - k.val : ℕ) : ZMod 9))]

private def negApexResidue9 (dIdx : Fin 3) (isTwo : Bool) (isB : Bool) : ZMod 9 × ZMod 9 :=
  let d : Point := match dIdx with | ⟨0, _⟩ => (1, 0) | ⟨1, _⟩ => (0, 1) | ⟨2, _⟩ => (1, -1)
  let r : Point := rot60 d
  let m : ℤ := (if isTwo then 2 else 6) + (if isB then 1 else 0)
  let pt : Point := (m * d.1 + r.1, m * d.2 + r.2)
  ((pt.1 : ZMod 9), (pt.2 : ZMod 9))

private lemma negApexResidues9_disjoint :
    (∀ (d : Fin 3) (t b : Bool), negApexResidue9 d t b ∉ pathResidues9) ∧
    (∀ (d₁ d₂ : Fin 3) (t₁ t₂ b₁ b₂ : Bool),
      negApexResidue9 d₁ t₁ b₁ = negApexResidue9 d₂ t₂ b₂ → d₁ = d₂ ∧ t₁ = t₂ ∧ b₁ = b₂) := by
  decide

private lemma pt_mod9_eq_of_eq {p q : Point} (h : p = q) :
    ((p.1 : ZMod 9), (p.2 : ZMod 9)) = ((q.1 : ZMod 9), (q.2 : ZMod 9)) := by rw [h]

private lemma orientTriEdge_adj {p q : Point} (h : triAdj p q) :
    let bd := orientTriEdge p q
    let a := ptAdd bd.1 (rot60 bd.2)
    let b := ptAdd a bd.2
    triAdj p a ∧ triAdj q a ∧ triAdj a b := by
  have hspec := orientTriEdge_spec h
  generalize orientTriEdge p q = bd at hspec ⊢
  rcases bd with ⟨base, dir⟩
  dsimp only at hspec ⊢
  obtain ⟨hrot, hrotd⟩ := rot60_posDir_tri hspec.1
  have hdir : dir ∈ dirList := by
    have h1 := hspec.1; unfold isPosTriDir at h1
    rcases h1 with rfl | rfl | rfl <;> decide
  refine ⟨?_, ?_, ?_⟩
  · rcases hspec.2 with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact triAdj_ptAdd_dir _ _ hrot
    · unfold triAdj
      have hsub : ptSub (ptAdd base (rot60 dir)) (ptAdd base dir) = ptSub (rot60 dir) dir := by
        unfold ptSub ptAdd; ext <;> ring
      rw [hsub]; exact hrotd
  · rcases hspec.2 with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · unfold triAdj
      have hsub : ptSub (ptAdd base (rot60 dir)) (ptAdd base dir) = ptSub (rot60 dir) dir := by
        unfold ptSub ptAdd; ext <;> ring
      rw [hsub]; exact hrotd
    · exact triAdj_ptAdd_dir _ _ hrot
  · exact triAdj_ptAdd_dir _ _ hdir

private lemma pathResidues9_mem_of_scale9 (p d : Point) (m : Fin 9) (hd : d ∈ dirList) :
    let q := ptAdd (ptScale 9 p) (ptScale (m.val : ℤ) d)
    ((q.1 : ZMod 9), (q.2 : ZMod 9)) ∈ pathResidues9 := by
  dsimp only
  have hmod9 : ((ptAdd (ptScale 9 p) (ptScale (m.val : ℤ) d)).1 : ZMod 9) = ((m.val : ℤ) * d.1 : ZMod 9) ∧
      ((ptAdd (ptScale 9 p) (ptScale (m.val : ℤ) d)).2 : ZMod 9) = ((m.val : ℤ) * d.2 : ZMod 9) := by
    have h9 : (9 : ZMod 9) = 0 := by decide
    simp [ptAdd, ptScale, h9]
  rw [hmod9.1, hmod9.2]
  have hcheck : ∀ (d : Point), d ∈ dirList → ∀ (m : Fin 9),
      (((m.val : ℤ) * d.1 : ZMod 9), ((m.val : ℤ) * d.2 : ZMod 9)) ∈ pathResidues9 := by
    decide
  exact hcheck d hd m

private lemma orient_6d_7d_mod9 (p d : Point) (hd : d ∈ dirList) :
    let (base, dir) := orientTriEdge (ptAdd (ptScale 9 p) (ptScale 6 d))
                                     (ptAdd (ptScale 9 p) (ptScale 7 d))
    ∃ (dIdx : Fin 3) (isTwo : Bool),
      dir = (match dIdx with | ⟨0, _⟩ => (1, 0) | ⟨1, _⟩ => (0, 1) | ⟨2, _⟩ => (1, -1)) ∧
      ((ptAdd base (rot60 dir)).1 : ZMod 9) = (negApexResidue9 dIdx isTwo false).1 ∧
      ((ptAdd base (rot60 dir)).2 : ZMod 9) = (negApexResidue9 dIdx isTwo false).2 ∧
      ((ptAdd (ptAdd base (rot60 dir)) dir).1 : ZMod 9) = (negApexResidue9 dIdx isTwo true).1 ∧
      ((ptAdd (ptAdd base (rot60 dir)) dir).2 : ZMod 9) = (negApexResidue9 dIdx isTwo true).2 := by
  have hsub : ptSub (ptAdd (ptScale 9 p) (ptScale 7 d)) (ptAdd (ptScale 9 p) (ptScale 6 d)) = d := by
    unfold ptSub ptAdd ptScale; ext <;> ring
  have hsub_rev : ptSub (ptAdd (ptScale 9 p) (ptScale 6 d)) (ptAdd (ptScale 9 p) (ptScale 7 d)) = (-d.1, -d.2) := by
    unfold ptSub ptAdd ptScale; ext <;> ring
  have h9 : (9 : ZMod 9) = 0 := by decide
  unfold orientTriEdge
  rw [hsub, hsub_rev]
  unfold dirList at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · have hp : isPosTriDir (1, 0) := Or.inl rfl
    rw [if_pos hp]
    refine ⟨⟨0, by decide⟩, false, rfl, ?_, ?_, ?_, ?_⟩ <;>
      simp [ptAdd, ptScale, rot60, negApexResidue9, h9] <;> decide
  · have hp : isPosTriDir (0, 1) := Or.inr (Or.inl rfl)
    rw [if_pos hp]
    refine ⟨⟨1, by decide⟩, false, rfl, ?_, ?_, ?_, ?_⟩ <;>
      simp [ptAdd, ptScale, rot60, negApexResidue9, h9] <;> decide
  · have hp : ¬isPosTriDir (-1, 1) := by unfold isPosTriDir; decide
    rw [if_neg hp]
    refine ⟨⟨2, by decide⟩, true, by decide, ?_, ?_, ?_, ?_⟩ <;>
      simp [ptAdd, ptScale, rot60, negApexResidue9, h9] <;> decide
  · have hp : ¬isPosTriDir (-1, 0) := by unfold isPosTriDir; decide
    rw [if_neg hp]
    refine ⟨⟨0, by decide⟩, true, by decide, ?_, ?_, ?_, ?_⟩ <;>
      simp [ptAdd, ptScale, rot60, negApexResidue9, h9] <;> decide
  · have hp : ¬isPosTriDir (0, -1) := by unfold isPosTriDir; decide
    rw [if_neg hp]
    refine ⟨⟨1, by decide⟩, true, by decide, ?_, ?_, ?_, ?_⟩ <;>
      simp [ptAdd, ptScale, rot60, negApexResidue9, h9] <;> decide
  · have hp : isPosTriDir (1, -1) := Or.inr (Or.inr rfl)
    rw [if_pos hp]
    refine ⟨⟨2, by decide⟩, false, rfl, ?_, ?_, ?_, ?_⟩ <;>
      simp [ptAdd, ptScale, rot60, negApexResidue9, h9] <;> decide

/-- Positive rational weight rounding that ALSO preserves the upper bound `(q : ℝ) ≤ e.w`! -/
lemma signedHeisHam_rational_round_le {N : ℕ} (H : SignedHeisHam N)
    (hpos : ∀ e ∈ H.edges, 0 < e.w) {ε : ℝ} (hε : 0 < ε) :
    ∃ (qs : List (Fin N × Fin N × ℚ)),
      ∃ (hlen : qs.length = H.edges.length),
      (∀ (i : ℕ) (hi : i < qs.length),
        qs[i].1 = (H.edges[i]'(by omega)).u ∧
        qs[i].2.1 = (H.edges[i]'(by omega)).v ∧
        0 < qs[i].2.2 ∧
        (qs[i].2.2 : ℝ) ≤ (H.edges[i]'(by omega)).w) ∧
      |groundEnergy ((qs.map fun e => ((e.2.2 : ℝ) : ℂ) • heisenberg N e.1 e.2.1).sum) -
       groundEnergy ((H.edges.map fun e => (e.w : ℂ) • heisenberg N e.u e.v).sum)| ≤ ε := by
  let δ : ℝ := ε / (3 * ((H.edges.length : ℝ) + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hround_one : ∀ w : ℝ, 0 < w → ∃ q : ℚ, 0 < q ∧ (q : ℝ) ≤ w ∧ |(q : ℝ) - w| ≤ δ := fun w hw => by
    let lo : ℝ := max (w / 2) (w - δ)
    have hlo_lt : lo < w := by
      dsimp only [lo]; rw [max_lt_iff]; exact ⟨by linarith, by linarith⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo_lt
    have hq_pos : 0 < q := by
      have : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hq1.le)
      exact_mod_cast this
    have hq_lo : w - δ ≤ (q : ℝ) := le_trans (le_max_right _ _) hq1.le
    refine ⟨q, hq_pos, hq2.le, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hgen : ∀ l : List (SignedHeisEdge N), (∀ e ∈ l, 0 < e.w) →
      ∃ qs : List (Fin N × Fin N × ℚ),
        ∃ (hlen : qs.length = l.length),
        (∀ (i : ℕ) (hi : i < qs.length),
          qs[i].1 = (l[i]'(by omega)).u ∧
          qs[i].2.1 = (l[i]'(by omega)).v ∧
          0 < qs[i].2.2 ∧
          (qs[i].2.2 : ℝ) ≤ (l[i]'(by omega)).w) ∧
        opNormBound
          ((qs.map fun e => ((e.2.2 : ℝ) : ℂ) • heisenberg N e.1 e.2.1).sum -
           (l.map fun e => (e.w : ℂ) • heisenberg N e.u e.v).sum)
          (3 * (l.length : ℝ) * δ) := by
    intro l hl
    induction l with
    | nil =>
        refine ⟨[], rfl, fun i hi => by simp at hi, ?_⟩
        simp only [List.map_nil, List.sum_nil, sub_self, List.length_nil, Nat.cast_zero, mul_zero, zero_mul]
        exact ⟨le_refl 0, fun v => by simp [vNormSq]⟩
    | cons e tl ih =>
        obtain ⟨q, hq_pos, hq_le, hq_err⟩ := hround_one e.w (hl e (List.mem_cons_self ..))
        obtain ⟨qs_tl, hlen_tl, hprop_tl, hnorm_tl⟩ :=
          ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        refine ⟨(e.u, e.v, q) :: qs_tl, by simp [hlen_tl], ?_, ?_⟩
        · intro i hi
          cases i with
          | zero => exact ⟨rfl, rfl, hq_pos, hq_le⟩
          | succ j => exact hprop_tl j (by simpa using hi)
        · have hdiff :
              (((e.u, e.v, q) :: qs_tl).map fun x => ((x.2.2 : ℝ) : ℂ) • heisenberg N x.1 x.2.1).sum -
              ((e :: tl).map fun x => (x.w : ℂ) • heisenberg N x.u x.v).sum =
              (((q : ℝ) - e.w : ℝ) : ℂ) • heisenberg N e.u e.v +
              ((qs_tl.map fun x => ((x.2.2 : ℝ) : ℂ) • heisenberg N x.1 x.2.1).sum -
               (tl.map fun x => (x.w : ℂ) • heisenberg N x.u x.v).sum) := by
            simp only [List.map_cons, List.sum_cons, Complex.ofReal_sub, sub_smul]; abel
          rw [hdiff]
          have h1 : opNormBound ((((q : ℝ) - e.w : ℝ) : ℂ) • heisenberg N e.u e.v) (3 * δ) := by
            have hraw := opNormBound_smul_real ((q : ℝ) - e.w) (heisenberg_opNormBound e.hne)
            refine ⟨by positivity, fun v => le_trans (hraw.2 v) (mul_le_mul_of_nonneg_right ?_ (vNormSq_nonneg v))⟩
            exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
          have hadd := opNormBound_add h1 hnorm_tl
          have hcoeff : 3 * δ + 3 * (tl.length : ℝ) * δ = 3 * ((e :: tl).length : ℝ) * δ := by
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
          rwa [hcoeff] at hadd
  obtain ⟨qs, hlen, hprop, hnorm⟩ := hgen H.edges hpos
  refine ⟨qs, hlen, hprop, ?_⟩
  have hweyl := weyl_groundEnergy_le (Nat.two_pow_pos N) hnorm
  have hle : 3 * (H.edges.length : ℝ) * δ ≤ ε := by
    dsimp only [δ]
    have hden : (0 : ℝ) < 3 * ((H.edges.length : ℝ) + 1) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hden]
    nlinarith
  exact le_trans hweyl hle

private lemma groundEnergy_eq_of_eq {N₁ N₂ : ℕ} (h : N₁ = N₂)
    (l₁ : List (Fin N₁ × Fin N₁ × ℚ)) (l₂ : List (Fin N₂ × Fin N₂ × ℚ))
    (hlen : l₁.length = l₂.length)
    (heq : ∀ (i : ℕ) (hi : i < l₁.length),
      l₁[i].1.val = (l₂[i]'(by omega)).1.val ∧
      l₁[i].2.1.val = (l₂[i]'(by omega)).2.1.val ∧
      l₁[i].2.2 = (l₂[i]'(by omega)).2.2) :
    groundEnergy ((l₁.map fun e => ((e.2.2 : ℝ) : ℂ) • heisenberg N₁ e.1 e.2.1).sum) =
    groundEnergy ((l₂.map fun e => ((e.2.2 : ℝ) : ℂ) • heisenberg N₂ e.1 e.2.1).sum) := by
  subst h
  congr 2
  apply List.ext_getElem (by simpa using hlen)
  intro i hi _
  simp only [List.getElem_map]
  obtain ⟨h1, h2, h3⟩ := heq i (by simpa using hi)
  rw [Fin.ext h1, Fin.ext h2, h3]

private lemma signedHeisHam_groundEnergy_eq {N : ℕ} (H : SignedHeisHam N) :
    groundEnergy H.toMatrix =
    groundEnergy ((H.edges.map fun e => (e.w : ℂ) • heisenberg N e.u e.v).sum) + H.const := by
  unfold SignedHeisHam.toMatrix
  rw [groundEnergy_add_const (Nat.two_pow_pos N), add_comm]

private lemma mem_edgeNorm_le {N : ℕ} (l : List (SignedHeisEdge N)) (e : SignedHeisEdge N)
    (he : e ∈ l) : 3 * |e.w| ≤ (l.map fun x => 3 * |x.w|).sum := by
  induction l with
  | nil => cases he
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have htl0 : 0 ≤ (tl.map fun x => 3 * |x.w|).sum :=
        list_sum_nonneg_real _ fun r hr => by rcases List.mem_map.mp hr with ⟨x, _, rfl⟩; positivity
      rcases List.mem_cons.mp he with rfl | htl
      · linarith
      · linarith [ih htl, abs_nonneg a.w]

private lemma filter_edgeNorm_le {N : ℕ} (l : List (SignedHeisEdge N)) (p : SignedHeisEdge N → Bool) :
    ((l.filter p).map fun x => 3 * |x.w|).sum ≤ (l.map fun x => 3 * |x.w|).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases p a
      · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [abs_nonneg a.w]
      · simp only [↓reduceIte, List.map_cons, List.sum_cons]; linarith

set_option maxHeartbeats 2400000 in
/-- **UNCONDITIONAL 3-ROUND SIGNED-TO-POSITIVE TRIANGULAR LATTICE THEOREM**:
    For ANY `SignedTriHam G` and ANY `ε > 0`, produces a **STRICTLY POSITIVE-WEIGHT**
    rational triangular-lattice Hamiltonian `(sites, weights)` and scalar shift `C_shift : ℝ`
    such that:
    - `sites.length ≤ G.N + 26 * G.ham.edges.length` (linear!),
    - `weights.length ≤ 36 * G.ham.edges.length` (linear!),
    - `∀ e ∈ weights, 0 < e.2.2` (strictly positive rational weights!),
    - `∀ e ∈ weights, (e.2.2 : ℝ) ≤ ((10 : ℝ) ^ 12 * (G.ham.totNorm + |E| + 1/ε + ε + 1)^15)^350` (explicit polynomial!),
    - `∀ e ∈ weights, triAdj sites[e.1.val] sites[e.2.1.val]`,
    - `|groundEnergy (∑ e ∈ weights, e.w • h_{u,v}) + C_shift - groundEnergy G.ham.toMatrix| ≤ ε`! -/
theorem signedTri_to_posTri (G : SignedTriHam) {ε : ℝ} (hε : 0 < ε) :
    ∃ (sites : List Point) (hnd : sites.Nodup)
      (weights : List (Fin sites.length × Fin sites.length × ℚ))
      (C_shift : ℝ),
      sites.length ≤ G.N + 26 * G.ham.edges.length ∧
      weights.length ≤ 36 * G.ham.edges.length ∧
      (∀ e ∈ weights, 0 < e.2.2) ∧
      (∀ e ∈ weights, (e.2.2 : ℝ) ≤
        ((10 : ℝ) ^ 12 * (G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / ε + ε + 1) ^ 15) ^ 350) ∧
      (∀ e ∈ weights, triAdj sites[e.1.val] sites[e.2.1.val]) ∧
      |groundEnergy ((weights.map fun e => ((e.2.2 : ℝ) : ℂ) • heisenberg sites.length e.1 e.2.1).sum) +
        C_shift - groundEnergy G.ham.toMatrix| ≤ ε := by
  have hε4 : 0 < ε / 4 := by positivity
  -- Round 1 (`1 → 3`): negative sign only on `(3p + 3d, 3p + 2d)`!
  obtain ⟨G1, hN1, hpos1, hE1, hnorm1, herr1, hedges1, hneg1⟩ := signedTri_scale3 G false hε4
  -- Round 2 (`3 → 9`): negative sign only on `(9p + 6d, 9p + 7d)`!
  obtain ⟨G2, hN2, hpos2, hE2, hnorm2, herr2, hedges2, hneg2⟩ := signedTri_scale3 G1 false hε4
  -- Step A: Every site of `G2` has mod-9 residue in `pathResidues9`!
  have hG2_res : ∀ i : Fin G2.N,
      (((G2.pos i).1 : ZMod 9), ((G2.pos i).2 : ZMod 9)) ∈ pathResidues9 := by
    intro i
    have hi2 := hpos2 i
    set j : Fin (G1.N + 2 * G1.ham.edges.length) := i.cast hN2
    rw [hi2]
    by_cases hj : j.val < G1.N
    · -- `G2.pos i = 3 * G1.pos j'`!
      have h1 : scale3Pos G1 j = ptScale 3 (G1.pos ⟨j.val, hj⟩) := by
        unfold scale3Pos; simp [hj]
      rw [h1]
      set j1 : Fin G1.N := ⟨j.val, hj⟩
      rw [hpos1 j1]
      set j1' : Fin (G.N + 2 * G.ham.edges.length) := j1.cast hN1
      by_cases hj1 : j1'.val < G.N
      · have h2 : scale3Pos G j1' = ptScale 3 (G.pos ⟨j1'.val, hj1⟩) := by
          unfold scale3Pos; simp [hj1]
        rw [h2]
        have hpt : ptScale 3 (ptScale 3 (G.pos ⟨j1'.val, hj1⟩)) =
            ptAdd (ptScale 9 (G.pos ⟨j1'.val, hj1⟩)) (ptScale ((⟨0, by decide⟩ : Fin 9).val : ℤ) (1, 0)) := by
          unfold ptAdd ptScale; ext <;> ring
        rw [hpt]
        exact pathResidues9_mem_of_scale9 _ _ ⟨0, by decide⟩ (by decide)
      · unfold scale3Pos
        simp only [hj1, ↓reduceDIte]
        set k0 : Fin G.ham.edges.length := ⟨(j1'.val - G.N) / 2, by omega⟩
        have hd0 : ptSub (G.pos G.ham.edges[k0.val].v) (G.pos G.ham.edges[k0.val].u) ∈ dirList :=
          G.edges_adj _ (List.getElem_mem k0.isLt)
        split_ifs with hev
        · have hpt : ptScale 3 (ptAdd (ptScale 3 (G.pos G.ham.edges[k0.val].u))
                (ptSub (G.pos G.ham.edges[k0.val].v) (G.pos G.ham.edges[k0.val].u))) =
              ptAdd (ptScale 9 (G.pos G.ham.edges[k0.val].u))
                (ptScale ((⟨3, by decide⟩ : Fin 9).val : ℤ)
                  (ptSub (G.pos G.ham.edges[k0.val].v) (G.pos G.ham.edges[k0.val].u))) := by
            unfold ptAdd ptScale; ext <;> ring
          rw [hpt]
          exact pathResidues9_mem_of_scale9 _ _ ⟨3, by decide⟩ hd0
        · have hpt : ptScale 3 (ptAdd (ptScale 3 (G.pos G.ham.edges[k0.val].u))
                (ptScale 2 (ptSub (G.pos G.ham.edges[k0.val].v) (G.pos G.ham.edges[k0.val].u)))) =
              ptAdd (ptScale 9 (G.pos G.ham.edges[k0.val].u))
                (ptScale ((⟨6, by decide⟩ : Fin 9).val : ℤ)
                  (ptSub (G.pos G.ham.edges[k0.val].v) (G.pos G.ham.edges[k0.val].u))) := by
            unfold ptAdd ptScale; ext <;> ring
          rw [hpt]
          exact pathResidues9_mem_of_scale9 _ _ ⟨6, by decide⟩ hd0
    · -- `j.val ≥ G1.N`: dimer vertex of edge `k1` of `G1`!
      unfold scale3Pos
      simp only [hj, ↓reduceDIte]
      set k1 : Fin G1.ham.edges.length := ⟨(j.val - G1.N) / 2, by omega⟩
      obtain ⟨k0, hk0⟩ := hedges1 G1.ham.edges[k1.val] (List.getElem_mem k1.isLt)
      set p0 := G.pos G.ham.edges[k0.val].u
      set d0 := ptSub (G.pos G.ham.edges[k0.val].v) p0
      have hd0 : d0 ∈ dirList := G.edges_adj _ (List.getElem_mem k0.isLt)
      rcases hk0 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rw [hu1, hv1] <;> split_ifs with hev
      · have hpt : ptAdd (ptScale 3 (ptScale 3 p0)) (ptSub (ptAdd (ptScale 3 p0) d0) (ptScale 3 p0)) =
            ptAdd (ptScale 9 p0) (ptScale ((⟨1, by decide⟩ : Fin 9).val : ℤ) d0) := by
          unfold ptAdd ptScale ptSub; ext <;> ring
        rw [hpt]; exact pathResidues9_mem_of_scale9 _ _ ⟨1, by decide⟩ hd0
      · have hpt : ptAdd (ptScale 3 (ptScale 3 p0))
              (ptScale 2 (ptSub (ptAdd (ptScale 3 p0) d0) (ptScale 3 p0))) =
            ptAdd (ptScale 9 p0) (ptScale ((⟨2, by decide⟩ : Fin 9).val : ℤ) d0) := by
          unfold ptAdd ptScale ptSub; ext <;> ring
        rw [hpt]; exact pathResidues9_mem_of_scale9 _ _ ⟨2, by decide⟩ hd0
      · have hpt : ptAdd (ptScale 3 (ptAdd (ptScale 3 p0) (ptScale 3 d0)))
              (ptSub (ptAdd (ptScale 3 p0) (ptScale 2 d0)) (ptAdd (ptScale 3 p0) (ptScale 3 d0))) =
            ptAdd (ptScale 9 p0) (ptScale ((⟨8, by decide⟩ : Fin 9).val : ℤ) d0) := by
          unfold ptAdd ptScale ptSub; ext <;> ring
        rw [hpt]; exact pathResidues9_mem_of_scale9 _ _ ⟨8, by decide⟩ hd0
      · have hpt : ptAdd (ptScale 3 (ptAdd (ptScale 3 p0) (ptScale 3 d0)))
              (ptScale 2 (ptSub (ptAdd (ptScale 3 p0) (ptScale 2 d0)) (ptAdd (ptScale 3 p0) (ptScale 3 d0)))) =
            ptAdd (ptScale 9 p0) (ptScale ((⟨7, by decide⟩ : Fin 9).val : ℤ) d0) := by
          unfold ptAdd ptScale ptSub; ext <;> ring
        rw [hpt]; exact pathResidues9_mem_of_scale9 _ _ ⟨7, by decide⟩ hd0
      · have hpt : ptAdd (ptScale 3 (ptAdd (ptScale 3 p0) d0))
              (ptSub (ptAdd (ptScale 3 p0) (ptScale 2 d0)) (ptAdd (ptScale 3 p0) d0)) =
            ptAdd (ptScale 9 p0) (ptScale ((⟨4, by decide⟩ : Fin 9).val : ℤ) d0) := by
          unfold ptAdd ptScale ptSub; ext <;> ring
        rw [hpt]; exact pathResidues9_mem_of_scale9 _ _ ⟨4, by decide⟩ hd0
      · have hpt : ptAdd (ptScale 3 (ptAdd (ptScale 3 p0) d0))
              (ptScale 2 (ptSub (ptAdd (ptScale 3 p0) (ptScale 2 d0)) (ptAdd (ptScale 3 p0) d0))) =
            ptAdd (ptScale 9 p0) (ptScale ((⟨5, by decide⟩ : Fin 9).val : ℤ) d0) := by
          unfold ptAdd ptScale ptSub; ext <;> ring
        rw [hpt]; exact pathResidues9_mem_of_scale9 _ _ ⟨5, by decide⟩ hd0
  -- Step B: Every negative edge `e ∈ G2.ham.edges` sits at `(9p + 6d, 9p + 7d)` for some `p, d ∈ dirList`!
  have hG2_neg_pos : ∀ e ∈ G2.ham.edges, e.w < 0 →
      ∃ (p d : Point), d ∈ dirList ∧
        G2.pos e.u = ptAdd (ptScale 9 p) (ptScale 6 d) ∧
        G2.pos e.v = ptAdd (ptScale 9 p) (ptScale 7 d) := by
    intro e he hneg_w
    obtain ⟨k2, hk2_neg, hu2, hv2⟩ := hneg2 e he hneg_w
    obtain ⟨k1, _, hu1, hv1⟩ := hneg1 G1.ham.edges[k2.val] (List.getElem_mem k2.isLt) hk2_neg
    refine ⟨G.pos G.ham.edges[k1.val].u,
            ptSub (G.pos G.ham.edges[k1.val].v) (G.pos G.ham.edges[k1.val].u),
            G.edges_adj _ (List.getElem_mem k1.isLt), ?_, ?_⟩
    · rw [hu2, hv1]; unfold ptAdd ptScale; ext <;> ring
    · rw [hv2, hu1, hv1]; unfold ptAdd ptScale ptSub; ext <;> ring
  -- Step C: Partition `G2.ham.edges` into `posEdges` (`0 < e.w`) and `negEdges` (`e.w < 0`)!
  let posEdges : List (SignedHeisEdge G2.N) := G2.ham.edges.filter fun e => decide (0 < e.w)
  let negEdges : List (SignedHeisEdge G2.N) := G2.ham.edges.filter fun e => decide (e.w < 0)
  let M3 := negEdges.length
  have hM3_le : M3 ≤ G2.ham.edges.length := List.length_filter_le _ _
  have hpos_le : posEdges.length ≤ G2.ham.edges.length := List.length_filter_le _ _
  -- Round 3 BDL simulation: `H_keep = ⟨G2.ham.const, posEdges⟩`, `gs3 k = negSub u v hne 1 (-w)`!
  let H_keep3 : SignedHeisHam G2.N := ⟨G2.ham.const, posEdges⟩
  let gs3 : Fin M3 → DimerGadget G2.N := fun k =>
    let e := negEdges[k.val]
    DimerGadget.negSub e.u e.v e.hne 1 (-e.w)
  obtain ⟨Δ3, hΔ3_def⟩ : ∃ x : ℝ, x = parallelDimerDelta H_keep3 gs3 (ε / 4) := ⟨_, rfl⟩
  have hΔ3_pos : 0 < Δ3 := hΔ3_def ▸ parallelDimerDelta_pos H_keep3 gs3 hε4
  have hsqrtΔ3_pos : 0 < Real.sqrt Δ3 := Real.sqrt_pos.mpr hΔ3_pos
  -- Prove `(parallelDimerTargetHam H_keep3 gs3).toMatrix = G2.ham.toMatrix`!
  have htgt3_eq : (parallelDimerTargetHam H_keep3 gs3).toMatrix = G2.ham.toMatrix := by
    dsimp only [parallelDimerTargetHam, H_keep3, SignedHeisHam.toMatrix]
    congr 1
    change edgeListMat (posEdges ++ _) = edgeListMat G2.ham.edges
    rw [edgeListMat_append, edgeListMat_flatMap_finRange]
    have hneg_mat : (∑ k : Fin M3, edgeListMat (gs3 k).targetEdges) = edgeListMat negEdges := by
      have h1 : ∀ k : Fin M3, edgeListMat (gs3 k).targetEdges =
          (negEdges[k.val].w : ℂ) • heisenberg G2.N negEdges[k.val].u negEdges[k.val].v := fun k => by
        dsimp only [gs3, DimerGadget.targetEdges, edgeListMat]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul, neg_neg]
      simp_rw [h1]
      dsimp only [edgeListMat]
      rw [← List.sum_ofFn]
      congr 1; apply List.ext_getElem (by simp [M3])
      intro i hi _; simp [List.getElem_ofFn]
    rw [hneg_mat]
    -- `edgeListMat posEdges + edgeListMat negEdges = edgeListMat G2.ham.edges` since `e.w ≠ 0`!
    have hpart : ∀ l : List (SignedHeisEdge G2.N), (∀ e ∈ l, e.w ≠ 0) →
        edgeListMat (l.filter fun e => decide (0 < e.w)) +
        edgeListMat (l.filter fun e => decide (e.w < 0)) = edgeListMat l := by
      intro l hl; induction l with
      | nil => simp [edgeListMat]
      | cons e tl ih =>
          have hne := hl e (List.mem_cons_self ..)
          have ihtl := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          simp only [List.filter_cons]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hnot : ¬(0 < e.w) := by linarith
            rw [decide_eq_false hnot, decide_eq_true hlt]
            simp only [Bool.false_eq_true, ↓reduceIte]
            simp only [edgeListMat, List.map_cons, List.sum_cons] at ihtl ⊢
            rw [← ihtl]; abel
          · have hnot : ¬(e.w < 0) := by linarith
            rw [decide_eq_true hgt, decide_eq_false hnot]
            simp only [Bool.false_eq_true, ↓reduceIte]
            simp only [edgeListMat, List.map_cons, List.sum_cons] at ihtl ⊢
            rw [← ihtl]; abel
    exact hpart G2.ham.edges G2.edges_nonzero
  have hbdl3 := parallel_dimer_bdl_simulation H_keep3 gs3 hε4
  dsimp only at hbdl3
  rw [← hΔ3_def, htgt3_eq] at hbdl3
  -- Build the clean positive-weight `H3 : SignedHeisHam (G2.N + 2 * M3)` matching `parallelDimerSimHam`:
  let simEdges3 : List (SignedHeisEdge (G2.N + 2 * M3)) :=
    (posEdges.map (SignedHeisEdge.liftOrig (M := M3))) ++
    (List.finRange M3).flatMap fun k =>
      let e := negEdges[k.val]
      [ ⟨origEmb G2.N (2 * M3) e.u, dimerA G2.N M3 k, origEmb_ne_dimerA G2.N M3 e.u k, Real.sqrt Δ3 * 1⟩,
        ⟨origEmb G2.N (2 * M3) e.v, dimerA G2.N M3 k, origEmb_ne_dimerA G2.N M3 e.v k, Real.sqrt Δ3 * (-e.w)⟩,
        ⟨dimerA G2.N M3 k, dimerB G2.N M3 k, dimerA_ne_dimerB G2.N M3 k, Δ3 * (1 / 2)⟩ ]
  let H3 : SignedHeisHam (G2.N + 2 * M3) := ⟨(parallelDimerSimHam H_keep3 gs3 Δ3).const, simEdges3⟩
  have hH3_mat : H3.toMatrix = (parallelDimerSimHam H_keep3 gs3 Δ3).toMatrix := by
    dsimp only [H3, parallelDimerSimHam, SignedHeisHam.toMatrix]
    congr 1
    change edgeListMat simEdges3 = edgeListMat _
    rw [edgeListMat_append, edgeListMat_append, edgeListMat_append]
    have hve3 : (parallelDimerVeHam H_keep3 gs3).edges =
        posEdges.map (SignedHeisEdge.liftOrig (M := M3)) := by
      dsimp only [parallelDimerVeHam, H_keep3]
      have hflat : ((List.finRange M3).flatMap fun k => (gs3 k).veEdges) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro k _; rfl
      rw [hflat, List.append_nil]
    rw [hve3]
    have hH0_3 : edgeListMat ((dimerH0Ham G2.N M3).edges.map fun e => { e with w := Δ3 * e.w }) =
        ∑ k : Fin M3, ((Δ3 * (1 / 2) : ℝ) : ℂ) • heisenberg (G2.N + 2 * M3) (dimerA G2.N M3 k) (dimerB G2.N M3 k) := by
      dsimp only [dimerH0Ham, edgeListMat]
      rw [List.map_map, List.map_map, ← List.sum_ofFn]
      congr 1; apply List.ext_getElem (by simp)
      intro i hi _; simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn,
        Function.comp_apply, Fin.cast_mk]
    have hVm_3 : edgeListMat ((parallelDimerVmHam gs3).edges.map fun e => { e with w := Real.sqrt Δ3 * e.w }) =
        ∑ k : Fin M3,
          (((Real.sqrt Δ3 * 1 : ℝ) : ℂ) •
            heisenberg (G2.N + 2 * M3) (origEmb G2.N (2 * M3) negEdges[k.val].u) (dimerA G2.N M3 k) +
           ((Real.sqrt Δ3 * (-negEdges[k.val].w) : ℝ) : ℂ) •
            heisenberg (G2.N + 2 * M3) (origEmb G2.N (2 * M3) negEdges[k.val].v) (dimerA G2.N M3 k)) := by
      dsimp only [parallelDimerVmHam]
      rw [List.map_flatMap, edgeListMat_flatMap_finRange]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [gs3, DimerGadget.vmEdges, edgeListMat]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hLHS_3 : edgeListMat ((List.finRange M3).flatMap fun k =>
          ([ ⟨origEmb G2.N (2 * M3) negEdges[k.val].u, dimerA G2.N M3 k,
              origEmb_ne_dimerA G2.N M3 negEdges[k.val].u k, Real.sqrt Δ3 * 1⟩,
             ⟨origEmb G2.N (2 * M3) negEdges[k.val].v, dimerA G2.N M3 k,
              origEmb_ne_dimerA G2.N M3 negEdges[k.val].v k, Real.sqrt Δ3 * (-negEdges[k.val].w)⟩,
             ⟨dimerA G2.N M3 k, dimerB G2.N M3 k, dimerA_ne_dimerB G2.N M3 k, Δ3 * (1 / 2)⟩ ] :
            List (SignedHeisEdge (G2.N + 2 * M3)))) =
        ∑ k : Fin M3,
          (((Real.sqrt Δ3 * 1 : ℝ) : ℂ) •
            heisenberg (G2.N + 2 * M3) (origEmb G2.N (2 * M3) negEdges[k.val].u) (dimerA G2.N M3 k) +
           ((Real.sqrt Δ3 * (-negEdges[k.val].w) : ℝ) : ℂ) •
            heisenberg (G2.N + 2 * M3) (origEmb G2.N (2 * M3) negEdges[k.val].v) (dimerA G2.N M3 k) +
           ((Δ3 * (1 / 2) : ℝ) : ℂ) •
            heisenberg (G2.N + 2 * M3) (dimerA G2.N M3 k) (dimerB G2.N M3 k)) := by
      rw [edgeListMat_flatMap_finRange]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [edgeListMat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
    rw [hLHS_3, hH0_3, hVm_3]
    have hsum : (∑ k : Fin M3,
          (((Real.sqrt Δ3 * 1 : ℝ) : ℂ) •
            heisenberg (G2.N + 2 * M3) (origEmb G2.N (2 * M3) negEdges[k.val].u) (dimerA G2.N M3 k) +
           ((Real.sqrt Δ3 * (-negEdges[k.val].w) : ℝ) : ℂ) •
            heisenberg (G2.N + 2 * M3) (origEmb G2.N (2 * M3) negEdges[k.val].v) (dimerA G2.N M3 k) +
           ((Δ3 * (1 / 2) : ℝ) : ℂ) •
            heisenberg (G2.N + 2 * M3) (dimerA G2.N M3 k) (dimerB G2.N M3 k))) =
        (∑ k : Fin M3, ((Δ3 * (1 / 2) : ℝ) : ℂ) •
            heisenberg (G2.N + 2 * M3) (dimerA G2.N M3 k) (dimerB G2.N M3 k)) +
        (∑ k : Fin M3,
          (((Real.sqrt Δ3 * 1 : ℝ) : ℂ) •
            heisenberg (G2.N + 2 * M3) (origEmb G2.N (2 * M3) negEdges[k.val].u) (dimerA G2.N M3 k) +
           ((Real.sqrt Δ3 * (-negEdges[k.val].w) : ℝ) : ℂ) •
            heisenberg (G2.N + 2 * M3) (origEmb G2.N (2 * M3) negEdges[k.val].v) (dimerA G2.N M3 k))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by abel
    rw [hsum]; abel
  -- Step D: Define positions `pos3 : Fin (G2.N + 2 * M3) → Point` and prove injectivity via mod-9!
  let pos3 : Fin (G2.N + 2 * M3) → Point := fun i =>
    if h : i.val < G2.N then
      G2.pos ⟨i.val, h⟩
    else
      let idx := i.val - G2.N
      let k : Fin M3 := ⟨idx / 2, by omega⟩
      let e := negEdges[k.val]
      let (base, dir) := orientTriEdge (G2.pos e.u) (G2.pos e.v)
      if idx % 2 = 0 then ptAdd base (rot60 dir)
      else ptAdd (ptAdd base (rot60 dir)) dir
  have hpos3_orig : ∀ u : Fin G2.N, pos3 (origEmb G2.N (2 * M3) u) = G2.pos u := fun u => by
    dsimp only [pos3]; simp [origEmb_val]
  have hpos3_A : ∀ k : Fin M3,
      pos3 (dimerA G2.N M3 k) =
        ptAdd (orientTriEdge (G2.pos negEdges[k.val].u) (G2.pos negEdges[k.val].v)).1
              (rot60 (orientTriEdge (G2.pos negEdges[k.val].u) (G2.pos negEdges[k.val].v)).2) := fun k => by
    dsimp only [pos3, dimerA]
    have h1 : ¬(G2.N + 2 * k.val < G2.N) := by omega
    have h2 : (G2.N + 2 * k.val - G2.N) / 2 = k.val := by omega
    have h3 : (G2.N + 2 * k.val - G2.N) % 2 = 0 := by omega
    simp only [h1, ↓reduceDIte, h2, h3, ↓reduceIte]
  have hpos3_B : ∀ k : Fin M3,
      pos3 (dimerB G2.N M3 k) =
        ptAdd (ptAdd (orientTriEdge (G2.pos negEdges[k.val].u) (G2.pos negEdges[k.val].v)).1
                     (rot60 (orientTriEdge (G2.pos negEdges[k.val].u) (G2.pos negEdges[k.val].v)).2))
              (orientTriEdge (G2.pos negEdges[k.val].u) (G2.pos negEdges[k.val].v)).2 := fun k => by
    dsimp only [pos3, dimerB]
    have h1 : ¬(G2.N + 2 * k.val + 1 < G2.N) := by omega
    have h2 : (G2.N + 2 * k.val + 1 - G2.N) / 2 = k.val := by omega
    have h3 : ¬((G2.N + 2 * k.val + 1 - G2.N) % 2 = 0) := by omega
    simp only [h1, ↓reduceDIte, h2, h3, ↓reduceIte]
  have hneg_mem : ∀ k : Fin M3, negEdges[k.val] ∈ G2.ham.edges ∧ negEdges[k.val].w < 0 := fun k => by
    have hmem := List.getElem_mem k.isLt
    have hfilt := List.mem_filter.mp hmem
    exact ⟨hfilt.1, of_decide_eq_true hfilt.2⟩
  have hneg_nodup : (negEdges.map fun e => (e.u, e.v)).Nodup := by
    dsimp only [negEdges]
    exact G2.edges_nodup.sublist ((List.filter_sublist).map _)
  have hdimer_mod9 : ∀ (k : Fin M3),
      ∃ (dIdx : Fin 3) (isTwo : Bool),
        let bd := orientTriEdge (G2.pos negEdges[k.val].u) (G2.pos negEdges[k.val].v)
        bd.2 = (match dIdx with | ⟨0, _⟩ => (1, 0) | ⟨1, _⟩ => (0, 1) | ⟨2, _⟩ => (1, -1)) ∧
        (((ptAdd bd.1 (rot60 bd.2)).1 : ZMod 9), ((ptAdd bd.1 (rot60 bd.2)).2 : ZMod 9)) =
          negApexResidue9 dIdx isTwo false ∧
        (((ptAdd (ptAdd bd.1 (rot60 bd.2)) bd.2).1 : ZMod 9),
         ((ptAdd (ptAdd bd.1 (rot60 bd.2)) bd.2).2 : ZMod 9)) =
          negApexResidue9 dIdx isTwo true := fun k => by
    obtain ⟨hmem, hlt⟩ := hneg_mem k
    obtain ⟨p, d, hd, hu, hv⟩ := hG2_neg_pos _ hmem hlt
    rw [hu, hv]
    obtain ⟨dIdx, isTwo, hdir, ha1, ha2, hb1, hb2⟩ := orient_6d_7d_mod9 p d hd
    exact ⟨dIdx, isTwo, hdir, Prod.ext ha1 ha2, Prod.ext hb1 hb2⟩
  have hpos3_inj : Function.Injective pos3 := by
    intro i j hij
    by_cases hi : i.val < G2.N <;> by_cases hj : j.val < G2.N
    · dsimp only [pos3] at hij; simp only [hi, hj, ↓reduceDIte] at hij
      have hfin := G2.pos_inj hij
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
    · exfalso
      have hri := hG2_res ⟨i.val, hi⟩
      dsimp only [pos3] at hij; simp only [hi, hj, ↓reduceDIte] at hij
      set kj : Fin M3 := ⟨(j.val - G2.N) / 2, by omega⟩
      obtain ⟨dIdx, isTwo, _, hA, hB⟩ := hdimer_mod9 kj
      have hmod := pt_mod9_eq_of_eq hij
      split_ifs at hmod with hev
      · rw [hA] at hmod; rw [hmod] at hri
        exact negApexResidues9_disjoint.1 dIdx isTwo false hri
      · rw [hB] at hmod; rw [hmod] at hri
        exact negApexResidues9_disjoint.1 dIdx isTwo true hri
    · exfalso
      have hrj := hG2_res ⟨j.val, hj⟩
      dsimp only [pos3] at hij; simp only [hi, hj, ↓reduceDIte] at hij
      set ki : Fin M3 := ⟨(i.val - G2.N) / 2, by omega⟩
      obtain ⟨dIdx, isTwo, _, hA, hB⟩ := hdimer_mod9 ki
      have hmod := pt_mod9_eq_of_eq hij.symm
      split_ifs at hmod with hev
      · rw [hA] at hmod; rw [hmod] at hrj
        exact negApexResidues9_disjoint.1 dIdx isTwo false hrj
      · rw [hB] at hmod; rw [hmod] at hrj
        exact negApexResidues9_disjoint.1 dIdx isTwo true hrj
    · set ki : Fin M3 := ⟨(i.val - G2.N) / 2, by omega⟩
      set kj : Fin M3 := ⟨(j.val - G2.N) / 2, by omega⟩
      obtain ⟨di, ti, hdiri, hAi, hBi⟩ := hdimer_mod9 ki
      obtain ⟨dj, tj, hdirj, hAj, hBj⟩ := hdimer_mod9 kj
      have hki_eq_kj : ∀ (hbd : orientTriEdge (G2.pos negEdges[ki.val].u) (G2.pos negEdges[ki.val].v) =
          orientTriEdge (G2.pos negEdges[kj.val].u) (G2.pos negEdges[kj.val].v)), ki.val = kj.val := fun hbd => by
        have hspeci := orientTriEdge_spec (G2.edges_adj _ (hneg_mem ki).1)
        have hspecj := orientTriEdge_spec (G2.edges_adj _ (hneg_mem kj).1)
        rw [hbd] at hspeci
        have hlti := G2.edges_lt _ (hneg_mem ki).1
        have hltj := G2.edges_lt _ (hneg_mem kj).1
        have hpair : negEdges[ki.val].u = negEdges[kj.val].u ∧ negEdges[ki.val].v = negEdges[kj.val].v := by
          rcases hspeci.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hspecj.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact ⟨G2.pos_inj (h1.symm.trans h3), G2.pos_inj (h2.symm.trans h4)⟩
          · have hu := G2.pos_inj (h1.symm.trans h3)
            have hv := G2.pos_inj (h2.symm.trans h4)
            rw [hu, hv] at hlti; omega
          · have hu := G2.pos_inj (h1.symm.trans h3)
            have hv := G2.pos_inj (h2.symm.trans h4)
            rw [hu, hv] at hlti; omega
          · exact ⟨G2.pos_inj (h2.symm.trans h4), G2.pos_inj (h1.symm.trans h3)⟩
        exact (List.Nodup.getElem_inj_iff hneg_nodup (i := ki.val) (j := kj.val)
          (hi := by simp only [List.length_map]; exact ki.isLt)
          (hj := by simp only [List.length_map]; exact kj.isLt)).mp (by
          simp only [List.getElem_map]; exact Prod.ext hpair.1 hpair.2)
      by_cases hei : (i.val - G2.N) % 2 = 0 <;> by_cases hej : (j.val - G2.N) % 2 = 0
      · have hi_eq : i = dimerA G2.N M3 ki := Fin.ext (by dsimp only [dimerA, ki]; omega)
        have hj_eq : j = dimerA G2.N M3 kj := Fin.ext (by dsimp only [dimerA, kj]; omega)
        rw [hi_eq, hj_eq, hpos3_A, hpos3_A] at hij
        have hmod := pt_mod9_eq_of_eq hij
        rw [hAi, hAj] at hmod
        obtain ⟨hd_eq, _, _⟩ := negApexResidues9_disjoint.2 _ _ _ _ _ _ hmod
        have hdir_eq : (orientTriEdge (G2.pos negEdges[ki.val].u) (G2.pos negEdges[ki.val].v)).2 =
            (orientTriEdge (G2.pos negEdges[kj.val].u) (G2.pos negEdges[kj.val].v)).2 := by
          rw [hdiri, hdirj, hd_eq]
        have hbase_eq : (orientTriEdge (G2.pos negEdges[ki.val].u) (G2.pos negEdges[ki.val].v)).1 =
            (orientTriEdge (G2.pos negEdges[kj.val].u) (G2.pos negEdges[kj.val].v)).1 := by
          rw [hdir_eq] at hij
          simp only [ptAdd, Prod.mk.injEq] at hij
          ext <;> omega
        have hk := hki_eq_kj (Prod.ext hbase_eq hdir_eq)
        dsimp only [ki, kj] at hk; exact Fin.ext (by omega)
      · have hi_eq : i = dimerA G2.N M3 ki := Fin.ext (by dsimp only [dimerA, ki]; omega)
        have hj_eq : j = dimerB G2.N M3 kj := Fin.ext (by dsimp only [dimerB, kj]; omega)
        rw [hi_eq, hj_eq, hpos3_A, hpos3_B] at hij
        have hmod := pt_mod9_eq_of_eq hij
        rw [hAi, hBj] at hmod
        obtain ⟨_, _, hfalse⟩ := negApexResidues9_disjoint.2 _ _ _ _ _ _ hmod
        exact absurd hfalse (by decide)
      · have hi_eq : i = dimerB G2.N M3 ki := Fin.ext (by dsimp only [dimerB, ki]; omega)
        have hj_eq : j = dimerA G2.N M3 kj := Fin.ext (by dsimp only [dimerA, kj]; omega)
        rw [hi_eq, hj_eq, hpos3_B, hpos3_A] at hij
        have hmod := pt_mod9_eq_of_eq hij
        rw [hBi, hAj] at hmod
        obtain ⟨_, _, hfalse⟩ := negApexResidues9_disjoint.2 _ _ _ _ _ _ hmod
        exact absurd hfalse (by decide)
      · have hi_eq : i = dimerB G2.N M3 ki := Fin.ext (by dsimp only [dimerB, ki]; omega)
        have hj_eq : j = dimerB G2.N M3 kj := Fin.ext (by dsimp only [dimerB, kj]; omega)
        rw [hi_eq, hj_eq, hpos3_B, hpos3_B] at hij
        have hmod := pt_mod9_eq_of_eq hij
        rw [hBi, hBj] at hmod
        obtain ⟨hd_eq, _, _⟩ := negApexResidues9_disjoint.2 _ _ _ _ _ _ hmod
        have hdir_eq : (orientTriEdge (G2.pos negEdges[ki.val].u) (G2.pos negEdges[ki.val].v)).2 =
            (orientTriEdge (G2.pos negEdges[kj.val].u) (G2.pos negEdges[kj.val].v)).2 := by
          rw [hdiri, hdirj, hd_eq]
        have hbase_eq : (orientTriEdge (G2.pos negEdges[ki.val].u) (G2.pos negEdges[ki.val].v)).1 =
            (orientTriEdge (G2.pos negEdges[kj.val].u) (G2.pos negEdges[kj.val].v)).1 := by
          rw [hdir_eq] at hij
          simp only [ptAdd, Prod.mk.injEq] at hij
          ext <;> omega
        have hk := hki_eq_kj (Prod.ext hbase_eq hdir_eq)
        dsimp only [ki, kj] at hk; exact Fin.ext (by omega)
  -- Step E: All edges of `H3` are strictly positive AND `triAdj` under `pos3`!
  have hH3_pos : ∀ e ∈ H3.edges, 0 < e.w := by
    intro e he
    rcases List.mem_append.mp he with hpos_e | hneg_e
    · rcases List.mem_map.mp hpos_e with ⟨e0, he0, rfl⟩
      exact of_decide_eq_true (List.mem_filter.mp he0).2
    · rcases List.mem_flatMap.mp hneg_e with ⟨k, _, hek⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hek
      have hkw := (hneg_mem k).2
      rcases hek with rfl | rfl | rfl
      · dsimp only; exact mul_pos hsqrtΔ3_pos zero_lt_one
      · dsimp only; exact mul_pos hsqrtΔ3_pos (by linarith only [hkw])
      · dsimp only; exact mul_pos hΔ3_pos (by norm_num)
  have hH3_adj : ∀ e ∈ H3.edges, triAdj (pos3 e.u) (pos3 e.v) := by
    intro e he
    rcases List.mem_append.mp he with hpos_e | hneg_e
    · rcases List.mem_map.mp hpos_e with ⟨e0, he0, rfl⟩
      dsimp only [SignedHeisEdge.liftOrig]
      rw [hpos3_orig, hpos3_orig]
      exact G2.edges_adj e0 (List.mem_filter.mp he0).1
    · rcases List.mem_flatMap.mp hneg_e with ⟨k, _, hek⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hek
      have hadj3 := orientTriEdge_adj (G2.edges_adj _ (hneg_mem k).1)
      rcases hek with rfl | rfl | rfl
      · rw [hpos3_orig, hpos3_A]; exact hadj3.1
      · rw [hpos3_orig, hpos3_A]; exact hadj3.2.1
      · rw [hpos3_A, hpos3_B]; exact hadj3.2.2
  -- Step F: Explicit polynomial upper bound on every weight of `H3`!
  have hH3_weight_le : ∀ e ∈ H3.edges,
      e.w ≤ ((10 : ℝ) ^ 12 * (G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / ε + ε + 1) ^ 15) ^ 350 := by
    clear hpos1 herr1 hedges1 hneg1 hpos2 herr2 hedges2 hneg2 hG2_res hG2_neg_pos
      htgt3_eq hbdl3 hH3_mat hpos3_orig hpos3_A hpos3_B hneg_nodup hdimer_mod9 hpos3_inj hH3_pos hH3_adj
    obtain ⟨B0, hB0_def⟩ : ∃ x : ℝ, x = G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / ε + ε + 1 := ⟨_, rfl⟩
    obtain ⟨X, hX_def⟩ : ∃ x : ℝ, x = (10 : ℝ) ^ 12 * B0 ^ 15 := ⟨_, rfl⟩
    rw [← hB0_def, ← hX_def]
    have hB0_ge1 : 1 ≤ B0 := by
      have h0 : 0 ≤ G.ham.totNorm := G.ham.totNorm_nonneg
      have h1 : (0 : ℝ) ≤ (G.ham.edges.length : ℝ) := Nat.cast_nonneg _
      have h2 : 0 < 1 / ε := by positivity
      linarith only [hB0_def, h0, h1, h2, hε]
    have hX_big : (10 : ℝ) ^ 12 ≤ X := by
      have h1 : 1 ≤ B0 ^ 15 := one_le_pow₀ hB0_ge1
      rw [hX_def]; exact le_mul_of_one_le_right (by positivity) h1
    have hX_ge1 : 1 ≤ X := by linarith only [hX_big]
    have hB0_le_X : B0 ≤ X := by
      have h1 : B0 ^ 1 ≤ B0 ^ 15 := pow_le_pow_right₀ hB0_ge1 (by norm_num)
      simp only [pow_one] at h1
      linarith only [hX_def, h1, hB0_ge1]
    have hE_B0 : (G.ham.edges.length : ℝ) ≤ B0 := by
      have h0 : 0 ≤ G.ham.totNorm := G.ham.totNorm_nonneg
      have h2 : 0 < 1 / ε := by positivity
      linarith only [hB0_def, h0, h2, hε]
    have hinv_B0 : 1 / ε ≤ B0 := by
      have h0 : 0 ≤ G.ham.totNorm := G.ham.totNorm_nonneg
      have h1 : (0 : ℝ) ≤ (G.ham.edges.length : ℝ) := Nat.cast_nonneg _
      linarith only [hB0_def, h0, h1, hε]
    have heps_B0 : ε ≤ B0 := by
      have h0 : 0 ≤ G.ham.totNorm := G.ham.totNorm_nonneg
      have h1 : (0 : ℝ) ≤ (G.ham.edges.length : ℝ) := Nat.cast_nonneg _
      have h2 : 0 < 1 / ε := by positivity
      linarith only [hB0_def, h0, h1, h2]
    -- Round 1 norm bound: `G1.ham.totNorm ≤ 10^9 * X`!
    have hB1_base : G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / (ε / 4) + ε / 4 + 1 ≤ 4 * B0 := by
      have h1 : 1 / (ε / 4) = 4 * (1 / ε) := by field_simp
      have h0 : 0 ≤ G.ham.totNorm := G.ham.totNorm_nonneg
      have h2 : (0 : ℝ) ≤ (G.ham.edges.length : ℝ) := Nat.cast_nonneg _
      rw [h1]; linarith only [hB0_def, h0, h2, hε]
    have hG1_le_tight : G1.ham.totNorm ≤ (10 : ℝ) ^ 9 * X := by
      have hnn1 : 0 ≤ G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / (ε / 4) + ε / 4 + 1 := by
        have h0 := G.ham.totNorm_nonneg
        have h1 : (0 : ℝ) ≤ (G.ham.edges.length : ℝ) := Nat.cast_nonneg _
        have h2 : 0 < 1 / (ε / 4) := by positivity
        linarith only [h0, h1, h2, hε]
      have hpow := pow_le_pow_left₀ hnn1 hB1_base 15
      have h1 : G1.ham.totNorm ≤ 5 * (10 : ℝ) ^ 10 * (4 * B0) ^ 15 :=
        le_trans hnorm1 (mul_le_mul_of_nonneg_left hpow (by positivity))
      have h2 : 5 * (10 : ℝ) ^ 10 * (4 * B0) ^ 15 = (5 * 4 ^ 15 * (10 : ℝ) ^ 10) * B0 ^ 15 := by ring
      have h3 : (10 : ℝ) ^ 9 * X = (10 : ℝ) ^ 21 * B0 ^ 15 := by rw [hX_def]; ring
      have hB15 : (0 : ℝ) ≤ B0 ^ 15 := by positivity
      nlinarith only [h1, h2, h3, hB15]
    -- Round 2 norm bound: `G2.ham.totNorm ≤ X ^ 28`!
    have hB2_base : G1.ham.totNorm + (G1.ham.edges.length : ℝ) + 1 / (ε / 4) + ε / 4 + 1 ≤ 2 * (10 : ℝ) ^ 9 * X := by
      have h1 : 1 / (ε / 4) = 4 * (1 / ε) := by field_simp
      have hE1' : (G1.ham.edges.length : ℝ) = 3 * (G.ham.edges.length : ℝ) := by exact_mod_cast hE1
      rw [h1, hE1']; linarith only [hG1_le_tight, hE_B0, hinv_B0, heps_B0, hB0_le_X, hX_ge1]
    have hG2_le : G2.ham.totNorm ≤ X ^ 28 := by
      have hnn2 : 0 ≤ G1.ham.totNorm + (G1.ham.edges.length : ℝ) + 1 / (ε / 4) + ε / 4 + 1 := by
        have h0 := G1.ham.totNorm_nonneg
        have h1 : (0 : ℝ) ≤ (G1.ham.edges.length : ℝ) := Nat.cast_nonneg _
        have h2 : 0 < 1 / (ε / 4) := by positivity
        linarith only [h0, h1, h2, hε]
      have hpow := pow_le_pow_left₀ hnn2 hB2_base 15
      have h1 : G2.ham.totNorm ≤ 5 * (10 : ℝ) ^ 10 * (2 * (10 : ℝ) ^ 9 * X) ^ 15 :=
        le_trans hnorm2 (mul_le_mul_of_nonneg_left hpow (by positivity))
      have h2 : 5 * (10 : ℝ) ^ 10 * (2 * (10 : ℝ) ^ 9 * X) ^ 15 = (5 * 2 ^ 15 * (10 : ℝ) ^ 145) * X ^ 15 := by ring
      have hX13 : (5 * 2 ^ 15 * (10 : ℝ) ^ 145) ≤ X ^ 13 := by
        have h12 : ((10 : ℝ) ^ 12) ^ 13 ≤ X ^ 13 := pow_le_pow_left₀ (by positivity) hX_big 13
        have hval : (5 * 2 ^ 15 * (10 : ℝ) ^ 145) ≤ ((10 : ℝ) ^ 12) ^ 13 := by norm_num
        linarith only [h12, hval]
      have h3 : (5 * 2 ^ 15 * (10 : ℝ) ^ 145) * X ^ 15 ≤ X ^ 13 * X ^ 15 :=
        mul_le_mul_of_nonneg_right hX13 (by positivity)
      have h4 : X ^ 13 * X ^ 15 = X ^ 28 := by ring
      linarith only [h1, h2, h3, h4]
    have hG2_edge_le : G2.ham.edgeNorm ≤ X ^ 28 := by
      have h1 : G2.ham.edgeNorm ≤ G2.ham.totNorm := by
        unfold SignedHeisHam.totNorm; linarith only [abs_nonneg G2.ham.const]
      linarith only [h1, hG2_le]
    have hM3_real : (M3 : ℝ) ≤ 9 * X := by
      have h1 : M3 ≤ 9 * G.ham.edges.length := by omega
      have h2 : (M3 : ℝ) ≤ 9 * (G.ham.edges.length : ℝ) := by exact_mod_cast h1
      linarith only [h2, hE_B0, hB0_le_X]
    have hX_mono : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => pow_le_pow_right₀ hX_ge1 h
    have hvm3_le : (parallelDimerVmHam gs3).totNorm ≤ 3 * (M3 : ℝ) + G2.ham.edgeNorm := by
      unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerVmHam
      simp only [abs_zero, zero_add, List.map_flatMap]
      have hfm : ∀ l : List (Fin M3),
          (l.flatMap fun k => ((gs3 k).vmEdges k).map fun e => 3 * |e.w|).sum =
          (l.map fun k => 3 + 3 * |negEdges[k.val].w|).sum := by
        intro l; induction l with
        | nil => simp
        | cons k tl ih =>
            simp only [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
            simp [gs3, DimerGadget.vmEdges, abs_one, abs_neg]
      rw [hfm (List.finRange M3)]
      have hfin : ((List.finRange M3).map fun k => 3 + 3 * |negEdges[k.val].w|).sum =
          3 * (M3 : ℝ) + (negEdges.map fun e => 3 * |e.w|).sum := by
        have hsum : ((List.finRange M3).map fun k => 3 + 3 * |negEdges[k.val].w|).sum =
            ∑ k : Fin M3, (3 + 3 * |negEdges[k.val].w|) := by
          rw [← List.sum_ofFn]; congr 1
          apply List.ext_getElem (by simp); intro i hi _; simp [List.getElem_ofFn]
        have hneg_sum : (∑ k : Fin M3, 3 * |negEdges[k.val].w|) =
            (negEdges.map fun e => 3 * |e.w|).sum := by
          rw [← List.sum_ofFn]; congr 1
          apply List.ext_getElem (by simp [M3]); intro i hi _; simp [List.getElem_ofFn]
        rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hneg_sum]
        ring
      rw [hfin]
      have hfn := filter_edgeNorm_le G2.ham.edges (fun e => decide (e.w < 0))
      linarith only [hfn]
    have hself3_sum : 0 ≤ ∑ k : Fin M3, (gs3 k).selfShift ∧
        ∑ k : Fin M3, (gs3 k).selfShift ≤ 20 * X ^ 56 := by
      have hterm : ∀ k : Fin M3, (gs3 k).selfShift = (3 / 2 : ℝ) * (1 + |negEdges[k.val].w| ^ 2) := fun k => by
        simp [gs3, DimerGadget.selfShift, sq_abs]
      simp_rw [hterm]
      refine ⟨Finset.sum_nonneg fun _ _ => by positivity, ?_⟩
      have hsq := sum_sq_le_sq_sum_nonneg Finset.univ (fun k : Fin M3 => |negEdges[k.val].w|)
        (fun _ _ => abs_nonneg _)
      have hsum_w : ∑ k : Fin M3, |negEdges[k.val].w| ≤ X ^ 28 := by
        have h3 : 3 * ∑ k : Fin M3, |negEdges[k.val].w| = (negEdges.map fun e => 3 * |e.w|).sum := by
          rw [Finset.mul_sum, ← List.sum_ofFn]; congr 1
          apply List.ext_getElem (by simp [M3]); intro i hi _; simp [List.getElem_ofFn]
        have hfn := filter_edgeNorm_le G2.ham.edges (fun e => decide (e.w < 0))
        unfold SignedHeisHam.edgeNorm at hG2_edge_le
        have hsum_nn : 0 ≤ ∑ k : Fin M3, |negEdges[k.val].w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith only [h3, hfn, hG2_edge_le, hsum_nn]
      have hsum_w_nn : 0 ≤ ∑ k : Fin M3, |negEdges[k.val].w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hsq_X : (∑ k : Fin M3, |negEdges[k.val].w|) ^ 2 ≤ X ^ 56 := by
        have hpow := pow_le_pow_left₀ hsum_w_nn hsum_w 2
        have hp : (X ^ 28) ^ 2 = X ^ 56 := by ring
        linarith only [hpow, hp]
      have hexp : ∑ k : Fin M3, (3 / 2 : ℝ) * (1 + |negEdges[k.val].w| ^ 2) =
          (3 / 2 : ℝ) * (M3 : ℝ) + (3 / 2 : ℝ) * ∑ k : Fin M3, |negEdges[k.val].w| ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      have hX1_56 : X ≤ X ^ 56 := by simpa using hX_mono (a := 1) (b := 56) (by norm_num)
      rw [hexp]; linarith only [hM3_real, hX1_56, hsq, hsq_X]
    have hve3_le : (parallelDimerVeHam H_keep3 gs3).totNorm ≤ G2.ham.totNorm + 20 * X ^ 56 := by
      unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerVeHam H_keep3
      have hflat : ((List.finRange M3).flatMap fun k => (gs3 k).veEdges) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro k _; rfl
      simp only [hflat, List.append_nil, List.map_map]
      have hlift_map : (posEdges.map ((fun e : SignedHeisEdge (G2.N + 2 * M3) => 3 * |e.w|) ∘
          (SignedHeisEdge.liftOrig (M := M3)))).sum = (posEdges.map fun e => 3 * |e.w|).sum := rfl
      rw [hlift_map]
      have hfn := filter_edgeNorm_le G2.ham.edges (fun e => decide (0 < e.w))
      have habs : |G2.ham.const + ∑ k : Fin M3, (gs3 k).selfShift| ≤
          |G2.ham.const| + ∑ k : Fin M3, (gs3 k).selfShift := by
        have := abs_add_le G2.ham.const (∑ k : Fin M3, (gs3 k).selfShift)
        rwa [abs_of_nonneg hself3_sum.1] at this
      linarith only [habs, hfn, hself3_sum.2]
    have htgt3_le : (parallelDimerTargetHam H_keep3 gs3).totNorm ≤ 2 * G2.ham.totNorm := by
      unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerTargetHam H_keep3
      simp only [List.map_append, List.sum_append, List.map_flatMap]
      have hfm : ∀ l : List (Fin M3),
          (l.flatMap fun k => (gs3 k).targetEdges.map fun e => 3 * |e.w|).sum =
          (l.map fun k => 3 * |negEdges[k.val].w|).sum := by
        intro l; induction l with
        | nil => simp
        | cons k tl ih =>
            simp only [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
            simp [gs3, DimerGadget.targetEdges]
      rw [hfm (List.finRange M3)]
      have hneg_sum : ((List.finRange M3).map fun k => 3 * |negEdges[k.val].w|).sum =
          (negEdges.map fun e => 3 * |e.w|).sum := by
        have h1 : ((List.finRange M3).map fun k => 3 * |negEdges[k.val].w|).sum =
            ∑ k : Fin M3, 3 * |negEdges[k.val].w| := by
          rw [← List.sum_ofFn]; congr 1
          apply List.ext_getElem (by simp); intro i hi _; simp [List.getElem_ofFn]
        rw [h1, ← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp [M3]); intro i hi _; simp [List.getElem_ofFn]
      rw [hneg_sum]
      have hf1 := filter_edgeNorm_le G2.ham.edges (fun e => decide (0 < e.w))
      have hf2 := filter_edgeNorm_le G2.ham.edges (fun e => decide (e.w < 0))
      linarith only [hf1, hf2, abs_nonneg G2.ham.const]
    obtain ⟨Λ3, hΛ3_def⟩ : ∃ x : ℝ, x = max (max (parallelDimerVmHam gs3).totNorm (parallelDimerVeHam H_keep3 gs3).totNorm)
                      (parallelDimerTargetHam H_keep3 gs3).totNorm + 1 := ⟨_, rfl⟩
    have hΛ3_nonneg : 0 ≤ Λ3 := by
      have h0 := (parallelDimerVmHam gs3).totNorm_nonneg
      have h1 := le_max_left (parallelDimerVmHam gs3).totNorm (parallelDimerVeHam H_keep3 gs3).totNorm
      have h2 := le_max_left (max (parallelDimerVmHam gs3).totNorm (parallelDimerVeHam H_keep3 gs3).totNorm)
                             (parallelDimerTargetHam H_keep3 gs3).totNorm
      linarith only [hΛ3_def, h0, h1, h2]
    have hΛ3_le : Λ3 ≤ X ^ 57 := by
      have hX1_56 : X ≤ X ^ 56 := by simpa using hX_mono (a := 1) (b := 56) (by norm_num)
      have hX28_56 : X ^ 28 ≤ X ^ 56 := hX_mono (by norm_num)
      have h1_56 : 1 ≤ X ^ 56 := one_le_pow₀ hX_ge1
      have hmax1 : max (parallelDimerVmHam gs3).totNorm (parallelDimerVeHam H_keep3 gs3).totNorm ≤ 28 * X ^ 56 :=
        max_le (by linarith only [hvm3_le, hM3_real, hG2_edge_le, hX1_56, hX28_56, h1_56])
               (by linarith only [hve3_le, hG2_le, hX28_56, h1_56])
      have hmax2 : max (max (parallelDimerVmHam gs3).totNorm (parallelDimerVeHam H_keep3 gs3).totNorm)
                       (parallelDimerTargetHam H_keep3 gs3).totNorm ≤ 28 * X ^ 56 :=
        max_le hmax1 (by linarith only [htgt3_le, hG2_le, hX28_56, h1_56])
      have h30 : 29 * X ^ 56 ≤ X * X ^ 56 := mul_le_mul_of_nonneg_right (by linarith only [hX_big]) (by positivity)
      have hpow : X * X ^ 56 = X ^ 57 := by ring
      linarith only [hΛ3_def, hmax2, h1_56, h30, hpow]
    obtain ⟨s3, hs3_def⟩ : ∃ x : ℝ, x = (75 * Λ3 ^ 2 + 624 * Λ3 ^ 3) / (ε / 4) + 16 * Λ3 + 2 * (ε / 4) + 2 := ⟨_, rfl⟩
    have hs3_pos : 0 < s3 := by rw [hs3_def]; positivity
    have hs3_le : s3 ≤ X ^ 173 := by
      have hΛ2 : Λ3 ^ 2 ≤ X ^ 114 := by
        have hsq := pow_le_pow_left₀ hΛ3_nonneg hΛ3_le 2
        have hp : (X ^ 57) ^ 2 = X ^ 114 := by ring
        linarith only [hsq, hp]
      have hΛ3 : Λ3 ^ 3 ≤ X ^ 171 := by
        have hcb := pow_le_pow_left₀ hΛ3_nonneg hΛ3_le 3
        have hp : (X ^ 57) ^ 3 = X ^ 171 := by ring
        linarith only [hcb, hp]
      have hX114_171 : X ^ 114 ≤ X ^ 171 := hX_mono (by norm_num)
      have hX57_171 : X ^ 57 ≤ X ^ 171 := hX_mono (by norm_num)
      have hX1_171 : X ≤ X ^ 171 := by simpa using hX_mono (a := 1) (b := 171) (by norm_num)
      have h1_171 : 1 ≤ X ^ 171 := one_le_pow₀ hX_ge1
      have hdiv : (75 * Λ3 ^ 2 + 624 * Λ3 ^ 3) / (ε / 4) ≤ 2800 * X ^ 172 := by
        have hnum : 75 * Λ3 ^ 2 + 624 * Λ3 ^ 3 ≤ 700 * X ^ 171 := by linarith only [hΛ2, hΛ3, hX114_171, h1_171]
        have hinv4 : 1 / (ε / 4) ≤ 4 * X := by
          have h4 : 1 / (ε / 4) = 4 * (1 / ε) := by field_simp
          linarith only [h4, hinv_B0, hB0_le_X]
        rw [div_eq_mul_inv, show (ε / 4)⁻¹ = 1 / (ε / 4) from (one_div _).symm]
        have hmul := mul_le_mul hnum hinv4 (by positivity) (by positivity)
        have hp : 700 * X ^ 171 * (4 * X) = 2800 * X ^ 172 := by ring
        linarith only [hmul, hp]
      have hX171_172 : X ^ 171 ≤ X ^ 172 := hX_mono (by norm_num)
      have h3000 : 3000 * X ^ 172 ≤ X * X ^ 172 := mul_le_mul_of_nonneg_right (by linarith only [hX_big]) (by positivity)
      have hp : X * X ^ 172 = X ^ 173 := by ring
      linarith only [hs3_def, hdiv, hΛ3_le, hX57_171, hX171_172, heps_B0, hB0_le_X, hX1_171, h1_171, h3000, hp]
    have hΔ3_eq : Δ3 = s3 ^ 2 := by rw [hΔ3_def, hs3_def, hΛ3_def]; rfl
    have hsqrtΔ3_eq : Real.sqrt Δ3 = s3 := by rw [hΔ3_eq, Real.sqrt_sq hs3_pos.le]
    have hΔ3_le : Δ3 ≤ X ^ 350 := by
      rw [hΔ3_eq]
      have hsq := pow_le_pow_left₀ hs3_pos.le hs3_le 2
      have hp : (X ^ 173) ^ 2 = X ^ 346 := by ring
      have h346 : X ^ 346 ≤ X ^ 350 := hX_mono (by norm_num)
      linarith only [hsq, hp, h346]
    intro e he
    have hX28_350 : X ^ 28 ≤ X ^ 350 := hX_mono (by norm_num)
    have hX173_350 : X ^ 173 ≤ X ^ 350 := hX_mono (by norm_num)
    have hX201_350 : X ^ 201 ≤ X ^ 350 := hX_mono (by norm_num)
    rcases List.mem_append.mp he with hpos_e | hneg_e
    · rcases List.mem_map.mp hpos_e with ⟨e0, he0, rfl⟩
      have hmem := (List.mem_filter.mp he0).1
      have h3w := mem_edgeNorm_le G2.ham.edges e0 hmem
      have hw_le : e0.w ≤ G2.ham.edgeNorm := by
        unfold SignedHeisHam.edgeNorm; linarith only [h3w, le_abs_self e0.w, abs_nonneg e0.w]
      dsimp only [SignedHeisEdge.liftOrig]; linarith only [hw_le, hG2_edge_le, hX28_350]
    · rcases List.mem_flatMap.mp hneg_e with ⟨k, _, hek⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hek
      rcases hek with rfl | rfl | rfl
      · dsimp only; rw [mul_one, hsqrtΔ3_eq]; linarith only [hs3_le, hX173_350]
      · dsimp only; rw [hsqrtΔ3_eq]
        have h3w := mem_edgeNorm_le G2.ham.edges negEdges[k.val] (hneg_mem k).1
        have hw_le : -negEdges[k.val].w ≤ X ^ 28 := by
          have hab : -negEdges[k.val].w ≤ |negEdges[k.val].w| := neg_le_abs _
          have hab0 : 0 ≤ |negEdges[k.val].w| := abs_nonneg _
          unfold SignedHeisHam.edgeNorm at hG2_edge_le
          linarith only [h3w, hab, hab0, hG2_edge_le]
        have hmul := mul_le_mul hs3_le hw_le (by linarith only [(hneg_mem k).2]) (by positivity)
        have hp : X ^ 173 * X ^ 28 = X ^ 201 := by ring
        linarith only [hmul, hp, hX201_350]
      · dsimp only; linarith only [hΔ3_le, hΔ3_pos]
  -- Step G: Rational rounding on `H3` with accuracy `ε / 4`!
  obtain ⟨qs, hqs_len, hqs_prop, hqs_err⟩ := signedHeisHam_rational_round_le H3 hH3_pos hε4
  -- Assemble `sites := List.ofFn pos3` and `weights`!
  let sites : List Point := List.ofFn pos3
  have hsites_len : sites.length = G2.N + 2 * M3 := List.length_ofFn
  have hsites_nodup : sites.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.val < G2.N + 2 * M3 := by omega
    have hj : j.val < G2.N + 2 * M3 := by omega
    simp only [sites, List.getElem_ofFn] at hij
    have hfin := hpos3_inj hij
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  let weights : List (Fin sites.length × Fin sites.length × ℚ) :=
    qs.map fun e => (e.1.cast hsites_len.symm, e.2.1.cast hsites_len.symm, e.2.2)
  refine ⟨sites, hsites_nodup, weights, H3.const, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `sites.length ≤ G.N + 26 * G.ham.edges.length`
    omega
  · -- `weights.length ≤ 27 * G.ham.edges.length`
    have hsim3_len : simEdges3.length = posEdges.length + 3 * M3 := by
      dsimp only [simEdges3]
      rw [List.length_append, List.length_map]
      have hgen : ∀ l : List (Fin M3),
          (l.flatMap fun k =>
            ([ ⟨origEmb G2.N (2 * M3) negEdges[k.val].u, dimerA G2.N M3 k,
                origEmb_ne_dimerA G2.N M3 negEdges[k.val].u k, Real.sqrt Δ3 * 1⟩,
               ⟨origEmb G2.N (2 * M3) negEdges[k.val].v, dimerA G2.N M3 k,
                origEmb_ne_dimerA G2.N M3 negEdges[k.val].v k, Real.sqrt Δ3 * (-negEdges[k.val].w)⟩,
               ⟨dimerA G2.N M3 k, dimerB G2.N M3 k, dimerA_ne_dimerB G2.N M3 k, Δ3 * (1 / 2)⟩ ] :
              List (SignedHeisEdge (G2.N + 2 * M3)))).length = 3 * l.length := by
        intro l; induction l with
        | nil => simp
        | cons a tl ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
      have hfm := hgen (List.finRange M3)
      simp only [List.length_finRange] at hfm
      omega
    have hw_len : weights.length = simEdges3.length := by
      dsimp only [weights]; rw [List.length_map, hqs_len]
    omega
  · -- `∀ e ∈ weights, 0 < e.2.2`
    intro e he
    rcases List.mem_map.mp he with ⟨q, hq, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    exact (hqs_prop i hi).2.2.1
  · -- polynomial weight upper bound
    intro e he
    rcases List.mem_map.mp he with ⟨q, hq, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have hle1 := (hqs_prop i hi).2.2.2
    have hle2 := hH3_weight_le (H3.edges[i]'(by omega)) (List.getElem_mem _)
    exact le_trans hle1 hle2
  · -- `∀ e ∈ weights, triAdj sites[e.1.val] sites[e.2.1.val]`
    intro e he
    rcases List.mem_map.mp he with ⟨q, hq, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    obtain ⟨hu_eq, hv_eq, _, _⟩ := hqs_prop i hi
    simp only [Fin.coe_cast, sites, List.getElem_ofFn]
    have he_adj := hH3_adj (H3.edges[i]'(by omega)) (List.getElem_mem _)
    have h1 : (⟨qs[i].1.val, by omega⟩ : Fin (G2.N + 2 * M3)) = (H3.edges[i]'(by omega)).u :=
      Fin.ext (congrArg Fin.val hu_eq)
    have h2 : (⟨qs[i].2.1.val, by omega⟩ : Fin (G2.N + 2 * M3)) = (H3.edges[i]'(by omega)).v :=
      Fin.ext (congrArg Fin.val hv_eq)
    rwa [h1, h2]
  · -- Ground energy approximation `≤ ε`!
    have hge_eq :
        groundEnergy ((weights.map fun e => ((e.2.2 : ℝ) : ℂ) • heisenberg sites.length e.1 e.2.1).sum) =
        groundEnergy ((qs.map fun e => ((e.2.2 : ℝ) : ℂ) • heisenberg (G2.N + 2 * M3) e.1 e.2.1).sum) := by
      refine groundEnergy_eq_of_eq hsites_len weights qs (by simp [weights]) fun i hi => ?_
      simp [weights]
    rw [hge_eq]
    have hH3_const := signedHeisHam_groundEnergy_eq H3
    have hE3 : |groundEnergy ((qs.map fun e => ((e.2.2 : ℝ) : ℂ) • heisenberg (G2.N + 2 * M3) e.1 e.2.1).sum) +
        H3.const - groundEnergy H3.toMatrix| ≤ ε / 4 := by
      rw [hH3_const]
      have hsub : groundEnergy ((qs.map fun e => ((e.2.2 : ℝ) : ℂ) • heisenberg (G2.N + 2 * M3) e.1 e.2.1).sum) +
            H3.const -
            (groundEnergy ((H3.edges.map fun e => (e.w : ℂ) • heisenberg (G2.N + 2 * M3) e.u e.v).sum) + H3.const) =
          groundEnergy ((qs.map fun e => ((e.2.2 : ℝ) : ℂ) • heisenberg (G2.N + 2 * M3) e.1 e.2.1).sum) -
          groundEnergy ((H3.edges.map fun e => (e.w : ℂ) • heisenberg (G2.N + 2 * M3) e.u e.v).sum) := by ring
      rw [hsub]; exact hqs_err
    rw [← hH3_mat] at hbdl3
    have h1 := abs_le.mp herr1
    have h2 := abs_le.mp herr2
    have h3 := abs_le.mp hbdl3
    have h4 := abs_le.mp hE3
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.1, h3.1, h4.1], by linarith only [h1.2, h2.2, h3.2, h4.2]⟩

end
end QMC.Preconditions.SignedToPosTri
