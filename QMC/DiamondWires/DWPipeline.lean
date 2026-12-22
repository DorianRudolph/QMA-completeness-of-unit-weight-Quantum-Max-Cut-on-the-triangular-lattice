import Mathlib.Tactic
import QMC.QMA.QMCProblem
import QMC.QMA.RoutingCompile
import QMC.QMA.Sec8Stage1Params
import QMC.DiamondWires.SpinCell
import QMC.DiamondWires.ActiveSector
import QMC.DiamondWires.PathEncoding
import QMC.DiamondWires.LatticeEmbedding
import QMC.DiamondWires.DWEvalSpec
import QMC.DiamondWires.DWEvalJobFmt
import QMC.DiamondWires.DWEmbedRAM
import QMC.DiamondWires.DWEvalJobsRAM
import QMC.DiamondWires.DWEvalRunRAM

/-!
# End-to-End Degree-3 Diamond-Wires Polynomial-Time Reduction Pipeline (`DWPipeline.lean`)

Assembles all four independently verified `PolyTimeComputable` (`TM2ComputableInPolyTime`) RAM
stages of the degree-3 diamond-wires reduction (Sections 3 & Appendix B):
1. **Stage 1 (`DWEmbedRAM.dwEmbedFn`)**: coordinate compression, edge coalescing, parameter
   schedule `(q, t, h)`, coarse tile-and-contact graph, and Appendix B physical lattice embedding.
2. **Stage 2A (`DWEvalJobsRAM.dwJobsStageFn`)**: degree-3 validation, 11 isolated pair jobs,
   `N` isolated star jobs, and `O_k(N)` connected Möbius subset jobs (`1 ≤ |S| ≤ k_cut`).
3. **Stage 2B (`DWEvalRunRAM.dwRunStageFn`)**: spectral schedule, fixed-point bisection +
   Newton–Schulz matrix sign iteration over every component job, exact numerator assembly, and
   signed truncating rational threshold rounding.
4. **Stage 3 (`RoutingCompile.routingStage3Fn`)**: nonnegative-quadrant shift `shiftPointsToNat`
   and unary canonical `encodeRawTriInstance`.

Proves unconditionally:
- `dwReduceFn_polyTimeComputable`: genuine `QAlgorithms.Complexity.PolyTimeComputable`.
- `shiftPointsToNat_graph_spec`: translation invariance of `Nodup`, `deg` (preserving max degree
  `≤ 3`), and exact `heisenbergHam` / `groundEnergy`.
- `embeddedNetwork_to_DWNetwork`: exact `DWNetwork` realization of `embedNetwork G q t h` with
  `G_net.heisenbergHam = 4 • dwNet.ham` (`groundEnergy G_net.heisenbergHam = 4 * groundEnergy dwNet.ham`).
- `sourceGraphOfRaw_groundEnergy_eq`: `groundEnergy y.ham = 4 * groundEnergy (H_source_weighted ...)`.
- `coarseEdges_to_H_centers`: exact match between the coarse effective Heisenberg Hamiltonian on
  `N = nS * tileSize q` centers and `PathEncoding.H_centers`, with `F_sum_exact = 4 * E_paths_shift`.
- `dwReduceFn_on_raw_eq`: exact syntactic output `encodeRawTriInstance ⟨shiftPointsToNat net.allSites, ...⟩`.
- `dwReduceFn_sound_of_analytical`: conditional ONLY on the `DWAnalyticalBridge` bundle (to be
  discharged unconditionally by `NetworkAdditivity.lean`), gives degree-3 well-formedness,
  YES completeness, and NO soundness for every valid `RawWeightedTriInstance`.

- ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace QMC.DiamondWires.DWPipeline

open Matrix BigOperators Finset
open QAlgorithms.Complexity QMC.Spin QMC.Routing QMC.Routing.FullCompiler QMC.Reduction
open QMC.Preconditions.Tensor QMC.QMA QMC.QMA.PolyRAM QMC.QMA.RoutingRAM QMC.QMA.RoutingCompile QMC.QMA.Sec8Stage1
open QMC.DiamondWires QMC.DiamondWires.ActiveSector QMC.DiamondWires.PathEncoding
open QMC.DiamondWires.LatticeEmbedding QMC.DiamondWires.DWEvalPure QMC.DiamondWires.DWEvalSpec
open QMC.DiamondWires.DWEvalJobFmt QMC.DiamondWires.DWEmbedRAM
open QMC.DiamondWires.DWEvalJobsRAM QMC.DiamondWires.DWEvalRunRAM

/-! ## Section 1: Translation Invariance of `shiftPointsToNat` & Source Hamiltonian Bridge -/

private lemma sum_fin_eq_list_sum {α : Type*} [AddCommMonoid α] (l : List α) :
    ∑ i : Fin l.length, l[i.val] = l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    change ∑ i : Fin (tl.length + 1), (a :: tl)[i.val] = a + tl.sum
    rw [Fin.sum_univ_succ]
    simp [ih]

private lemma fin_sum_eq_of_eq {α : Type*} [AddCommMonoid α] {n m : ℕ} (h : n = m)
    (f : Fin n → α) (g : Fin m → α)
    (hfg : ∀ i : Fin n, f i = g ⟨i.val, h ▸ i.isLt⟩) :
    ∑ i : Fin n, f i = ∑ j : Fin m, g j := by
  subst h
  exact Finset.sum_congr rfl fun i _ => hfg i

private lemma mat_list_map_sum_apply {α m n : Type*} (l : List α) (f : α → Matrix m n ℂ) (r : m) (c : n) :
    (l.map f).sum r c = (l.map fun x => f x r c).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [Matrix.add_apply, ih]

private lemma mat_dite_apply {p : Prop} [Decidable p] {m n : Type*}
    (f : p → Matrix m n ℂ) (g : ¬ p → Matrix m n ℂ) (r : m) (c : n) :
    (if h : p then f h else g h) r c = if h : p then f h r c else g h r c := by
  split_ifs <;> rfl

/-- Matrix ground energy is preserved by exact length-equality entrywise casts. -/
lemma groundEnergy_eq_of_cast {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (A : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ n₁)) ℂ)
    (B : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ n₂)) ℂ)
    (hAB : ∀ i j : Fin (2 ^ n₁),
      A i j = B ⟨i.val, by rw [← h]; exact i.isLt⟩ ⟨j.val, by rw [← h]; exact j.isLt⟩) :
    groundEnergy A = groundEnergy B := by
  subst h
  congr 1
  ext i j
  exact hAB i j

/-- `groundEnergy (4 • H) = 4 * groundEnergy H` for any `n`-qubit Hamiltonian `H`. -/
lemma groundEnergy_four_smul {n : ℕ} (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    groundEnergy ((4 : ℂ) • H) = 4 * groundEnergy H := by
  have h1 : (4 : ℂ) • H = ((0 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) +
      ((4 : ℝ) : ℂ) • H := by simp
  rw [h1, groundEnergy_shift_scale (by positivity : 0 < 2 ^ n) 0 4 (by norm_num), zero_add]

set_option backward.isDefEq.respectTransparency false in
/-- Shifting `pts : List Point` to `rawSitesToPoints (shiftPointsToNat pts)` preserves
    `Nodup`, exact pairwise `triAdj`, vertex degrees (in particular max degree `≤ 3`),
    and exact `heisenbergHam` ground-state energy! -/
theorem shiftPointsToNat_graph_spec (pts : List Point) (hnd : pts.Nodup) :
    let pts' := rawSitesToPoints (shiftPointsToNat pts)
    ∃ hnd' : pts'.Nodup,
      let G : InducedTriangularGraph := ⟨pts, hnd⟩
      let G' : InducedTriangularGraph := ⟨pts', hnd'⟩
      pts'.length = pts.length ∧
      (∀ (i j : ℕ) (hi : i < pts.length) (hj : j < pts.length),
        triAdj (pts'[i]'(by simp [pts', rawSitesToPoints, shiftPointsToNat_length]; exact hi))
          (pts'[j]'(by simp [pts', rawSitesToPoints, shiftPointsToNat_length]; exact hj)) ↔
        triAdj (pts[i]'hi) (pts[j]'hj)) ∧
      (∀ i : Fin G'.numQubits,
        G'.deg i = G.deg ⟨i.val, by simpa [G, G', InducedTriangularGraph.numQubits, pts',
          rawSitesToPoints, shiftPointsToNat_length] using i.isLt⟩) ∧
      groundEnergy G'.heisenbergHam = groundEnergy G.heisenbergHam := by
  intro pts'
  have hpts'_eq : pts' = pts.map fun p => (p.1 - minX pts, p.2 - minY pts) :=
    shiftPointsToNat_toPoints pts
  have hlen : pts'.length = pts.length := by rw [hpts'_eq, List.length_map]
  have hnd' : pts'.Nodup := by
    rw [hpts'_eq]
    refine hnd.map fun p₁ p₂ heq => ?_
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (by omega) (by omega)
  refine ⟨hnd', hlen, ?_, ?_, ?_⟩
  · intro i j hi hj
    have hi' : i < pts'.length := hlen.symm ▸ hi
    have hj' : j < pts'.length := hlen.symm ▸ hj
    have hgi : pts'[i]'hi' = ((pts[i]'hi).1 - minX pts, (pts[i]'hi).2 - minY pts) := by
      simp [hpts'_eq]
    have hgj : pts'[j]'hj' = ((pts[j]'hj).1 - minX pts, (pts[j]'hj).2 - minY pts) := by
      simp [hpts'_eq]
    rw [hgi, hgj, triAdj_translate]
  · intro i
    dsimp only [InducedTriangularGraph.deg, InducedTriangularGraph.numQubits]
    let eFin : Fin pts'.length ≃ Fin pts.length :=
      { toFun := fun k => ⟨k.val, hlen ▸ k.isLt⟩
        invFun := fun k => ⟨k.val, hlen.symm ▸ k.isLt⟩
        left_inv := fun _ => Fin.ext rfl
        right_inv := fun _ => Fin.ext rfl }
    refine Finset.card_bij (fun j _ => eFin j) ?_ (fun _ _ _ _ h => eFin.injective h) ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hgi : pts'[i.val] = ((pts[i.val]'(hlen ▸ i.isLt)).1 - minX pts,
          (pts[i.val]'(hlen ▸ i.isLt)).2 - minY pts) := by simp [hpts'_eq]
      have hgj : pts'[j.val] = ((pts[j.val]'(hlen ▸ j.isLt)).1 - minX pts,
          (pts[j.val]'(hlen ▸ j.isLt)).2 - minY pts) := by simp [hpts'_eq]
      rw [hgi, hgj, triAdj_translate] at hj
      exact hj
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨eFin.symm j, ?_, eFin.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hgi : pts'[i.val] = ((pts[i.val]'(hlen ▸ i.isLt)).1 - minX pts,
          (pts[i.val]'(hlen ▸ i.isLt)).2 - minY pts) := by simp [hpts'_eq]
      have hgj : pts'[(eFin.symm j).val] = ((pts[j.val]'j.isLt).1 - minX pts,
          (pts[j.val]'j.isLt).2 - minY pts) := by simp [hpts'_eq, eFin]
      rw [hgi, hgj, triAdj_translate]
      exact hj
  · -- Exact ground-energy equality via `groundEnergy_eq_of_cast`:
    dsimp only [InducedTriangularGraph.heisenbergHam, InducedTriangularGraph.numQubits]
    refine groundEnergy_eq_of_cast hlen _ _ fun r c => ?_
    simp only [Matrix.sum_apply]
    let ePair : Fin pts'.length × Fin pts'.length ≃ Fin pts.length × Fin pts.length :=
      { toFun := fun p => (⟨p.1.val, hlen ▸ p.1.isLt⟩, ⟨p.2.val, hlen ▸ p.2.isLt⟩)
        invFun := fun p => (⟨p.1.val, hlen.symm ▸ p.1.isLt⟩, ⟨p.2.val, hlen.symm ▸ p.2.isLt⟩)
        left_inv := fun ⟨_, _⟩ => Prod.ext (Fin.ext rfl) (Fin.ext rfl)
        right_inv := fun ⟨_, _⟩ => Prod.ext (Fin.ext rfl) (Fin.ext rfl) }
    have hheis : ∀ (u v : Fin pts'.length),
        heisenberg pts'.length u v r c =
        heisenberg pts.length ⟨u.val, hlen ▸ u.isLt⟩ ⟨v.val, hlen ▸ v.isLt⟩
          ⟨r.val, by rw [← hlen]; exact r.isLt⟩ ⟨c.val, by rw [← hlen]; exact c.isLt⟩ := by
      intro u v
      have haux : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (u v : Fin n₁) (r c : Fin (2 ^ n₁)),
          heisenberg n₁ u v r c =
          heisenberg n₂ ⟨u.val, h ▸ u.isLt⟩ ⟨v.val, h ▸ v.isLt⟩
            ⟨r.val, by rw [← h]; exact r.isLt⟩ ⟨c.val, by rw [← h]; exact c.isLt⟩ := by
        intro n₁ n₂ h u v r c; subst h; rfl
      exact haux hlen u v r c
    refine Finset.sum_bij (fun p _ => ePair p) ?_ (fun _ _ _ _ h => ePair.injective h) ?_ ?_
    · intro p hp
      simp only [InducedTriangularGraph.edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hgi : pts'[p.1.val] = ((pts[p.1.val]'(hlen ▸ p.1.isLt)).1 - minX pts,
          (pts[p.1.val]'(hlen ▸ p.1.isLt)).2 - minY pts) := by simp [hpts'_eq]
      have hgj : pts'[p.2.val] = ((pts[p.2.val]'(hlen ▸ p.2.isLt)).1 - minX pts,
          (pts[p.2.val]'(hlen ▸ p.2.isLt)).2 - minY pts) := by simp [hpts'_eq]
      rw [hgi, hgj, triAdj_translate] at hp
      exact hp
    · intro p hp
      simp only [InducedTriangularGraph.edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨ePair.symm p, ?_, ePair.apply_symm_apply p⟩
      simp only [InducedTriangularGraph.edges, Finset.mem_filter, Finset.mem_univ, true_and]
      have hgi : pts'[(ePair.symm p).1.val] = ((pts[p.1.val]'p.1.isLt).1 - minX pts,
          (pts[p.1.val]'p.1.isLt).2 - minY pts) := by simp [hpts'_eq, ePair]
      have hgj : pts'[(ePair.symm p).2.val] = ((pts[p.2.val]'p.2.isLt).1 - minX pts,
          (pts[p.2.val]'p.2.isLt).2 - minY pts) := by simp [hpts'_eq, ePair]
      rw [hgi, hgj, triAdj_translate]
      exact hp
    · intro p _
      exact hheis p.1 p.2

private lemma foldl_add_eq_foldr_add {α : Type*} (f : α → ℕ) (l : List α) (acc : ℕ) :
    l.foldl (fun a e => a + f e) acc = acc + l.foldr (fun e a => f e + a) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons x tl ih => simp only [List.foldl_cons, List.foldr_cons, ih]; omega

private lemma pairWeightSum_eq_nat_sum {n : ℕ} (ws : List (ℕ × ℕ × ℕ))
    (hws : ∀ e ∈ ws, e.1 < n ∧ e.2.1 < n) (u v : Fin n) :
    let wsQ : List (Fin n × Fin n × ℚ) := ws.attach.map fun ⟨e, he⟩ =>
      (⟨e.1, (hws e he).1⟩, ⟨e.2.1, (hws e he).2⟩, (e.2.2 : ℚ))
    pairWeightSum wsQ u v =
      (((ws.filter fun e => decide ((e.1 = u.val ∧ e.2.1 = v.val) ∨ (e.1 = v.val ∧ e.2.1 = u.val))).foldl
        (fun acc e => acc + e.2.2) 0 : ℕ) : ℚ) := by
  intro wsQ
  rw [foldl_add_eq_foldr_add, zero_add]
  dsimp only [wsQ]
  unfold pairWeightSum
  induction ws with
  | nil => simp
  | cons hd tl ih =>
    have htl : ∀ e ∈ tl, e.1 < n ∧ e.2.1 < n := fun e he => hws e (List.mem_cons_of_mem _ he)
    have hattach : (hd :: tl).attach.map (fun x : { e // e ∈ hd :: tl } =>
        ((⟨x.1.1, (hws x.1 x.2).1⟩ : Fin n), (⟨x.1.2.1, (hws x.1 x.2).2⟩ : Fin n), (x.1.2.2 : ℚ))) =
      ((⟨hd.1, (hws hd List.mem_cons_self).1⟩ : Fin n),
       (⟨hd.2.1, (hws hd List.mem_cons_self).2⟩ : Fin n), (hd.2.2 : ℚ)) ::
      tl.attach.map (fun x : { e // e ∈ tl } =>
        ((⟨x.1.1, (htl x.1 x.2).1⟩ : Fin n), (⟨x.1.2.1, (htl x.1 x.2).2⟩ : Fin n), (x.1.2.2 : ℚ))) := by
      simp [List.attach_cons, List.map_map, Function.comp_def]
    rw [hattach]
    have hcond :
        ((⟨hd.1, (hws hd List.mem_cons_self).1⟩ : Fin n) = u ∧ (⟨hd.2.1, (hws hd List.mem_cons_self).2⟩ : Fin n) = v) ∨
        ((⟨hd.1, (hws hd List.mem_cons_self).1⟩ : Fin n) = v ∧ (⟨hd.2.1, (hws hd List.mem_cons_self).2⟩ : Fin n) = u) ↔
        (hd.1 = u.val ∧ hd.2.1 = v.val) ∨ (hd.1 = v.val ∧ hd.2.1 = u.val) := by
      simp [Fin.ext_iff]
    simp only [List.filter_cons]
    by_cases h : (hd.1 = u.val ∧ hd.2.1 = v.val) ∨ (hd.1 = v.val ∧ hd.2.1 = u.val)
    · have h' : ((⟨hd.1, (hws hd List.mem_cons_self).1⟩ : Fin n) = u ∧
          (⟨hd.2.1, (hws hd List.mem_cons_self).2⟩ : Fin n) = v) ∨
          ((⟨hd.1, (hws hd List.mem_cons_self).1⟩ : Fin n) = v ∧
          (⟨hd.2.1, (hws hd List.mem_cons_self).2⟩ : Fin n) = u) := hcond.mpr h
      simp only [decide_eq_true h, decide_eq_true h', ↓reduceIte, List.foldr_cons, ih htl]
      push_cast; ring
    · have h' : ¬(((⟨hd.1, (hws hd List.mem_cons_self).1⟩ : Fin n) = u ∧
          (⟨hd.2.1, (hws hd List.mem_cons_self).2⟩ : Fin n) = v) ∨
          ((⟨hd.1, (hws hd List.mem_cons_self).1⟩ : Fin n) = v ∧
          (⟨hd.2.1, (hws hd List.mem_cons_self).2⟩ : Fin n) = u)) := mt hcond.mp h
      simp only [decide_eq_false h, decide_eq_false h', ↓reduceIte, Bool.false_eq_true]
      exact ih htl

private lemma coalesceWeights_eq_coalesceInstance (y : TriangularWeightedHeisenbergInstance)
    (ws : List (ℕ × ℕ × ℕ))
    (hws : ∀ e ∈ ws, e.1 < y.sites.length ∧ e.2.1 < y.sites.length)
    (hyw : y.weights = ws.attach.map fun ⟨e, he⟩ =>
      (⟨e.1, (hws e he).1⟩, ⟨e.2.1, (hws e he).2⟩, (e.2.2 : ℚ))) :
    let yc := coalesceInstance y
    let cw := sec8CoalesceWeights y.sites.length ws
    ∃ hlen : cw.length = yc.weights.length,
    ∀ i (hi : i < cw.length),
      cw[i].1 = (yc.weights[i]'(hlen ▸ hi)).1.val ∧
      cw[i].2.1 = (yc.weights[i]'(hlen ▸ hi)).2.1.val ∧
      ((cw[i].2.2 : ℕ) : ℚ) = (yc.weights[i]'(hlen ▸ hi)).2.2 ∧
      0 < cw[i].2.2 := by
  intro yc cw
  have hmap_eq : cw.map (fun e => (e.1, e.2.1, (e.2.2 : ℚ))) =
      yc.weights.map (fun e => (e.1.val, e.2.1.val, e.2.2)) := by
    unfold cw sec8CoalesceWeights yc coalesceInstance orderedPairs
    simp only [List.map_flatMap, List.map_filterMap, List.filterMap_flatMap]
    have hfr : ∀ n, (List.finRange n).map Fin.val = List.range n := fun n => by
      apply List.ext_getElem (by simp)
      intro i hi _; simp
    rw [← hfr y.sites.length, List.flatMap_map]
    refine congrArg List.flatten (List.map_congr_left fun u _ => ?_)
    rw [List.filter_map, List.filterMap_map, List.filterMap_map]
    refine List.filterMap_congr fun v _ => ?_
    dsimp only [Function.comp_apply]
    have hp := pairWeightSum_eq_nat_sum ws hws u v
    dsimp only at hp
    rw [hyw, hp]
    set w := (ws.filter fun e => decide ((e.1 = u.val ∧ e.2.1 = v.val) ∨ (e.1 = v.val ∧ e.2.1 = u.val))).foldl
      (fun acc e => acc + e.2.2) 0
    by_cases hw : 0 < w
    · have hwQ : (0 : ℚ) < (w : ℚ) := by exact_mod_cast hw
      simp [hw, hwQ]
    · have hwQ : ¬((0 : ℚ) < (w : ℚ)) := fun h => hw (by exact_mod_cast h)
      simp [hw, hwQ]
  have hlen : cw.length = yc.weights.length := by
    have h := congrArg List.length hmap_eq
    simpa [List.length_map] using h
  refine ⟨hlen, fun i hi => ?_⟩
  have hi' : i < yc.weights.length := hlen ▸ hi
  have hget : (cw.map fun e => (e.1, e.2.1, (e.2.2 : ℚ)))[i]'(by rw [List.length_map]; exact hi) =
      (yc.weights.map fun e => (e.1.val, e.2.1.val, e.2.2))[i]'(by rw [List.length_map]; exact hi') := by
    have h1 := congrArg (fun l => l[i]?) hmap_eq
    rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hi),
        List.getElem?_eq_getElem (by rw [List.length_map]; exact hi')] at h1
    exact Option.some.inj h1
  simp only [List.getElem_map, Prod.mk.injEq] at hget
  have hpos : 0 < cw[i].2.2 := by
    have hposQ : (0 : ℚ) < (yc.weights[i]'hi').2.2 := yc.weights_pos _ (List.getElem_mem hi')
    rw [← hget.2.2] at hposQ
    exact_mod_cast hposQ
  exact ⟨hget.1, hget.2.1, hget.2.2, hpos⟩

set_option backward.isDefEq.respectTransparency false in
/-- Exact relation between Piddock's `TriangularWeightedHeisenbergInstance.ham` (`∑ w_e • heisenberg`)
    and `PathEncoding.H_source_weighted` (`∑ w_e • spinDot`) for `sourceGraphOfRaw`:
    `groundEnergy y.ham = 4 * groundEnergy (H_source_weighted ...)`! -/
theorem sourceGraphOfRaw_groundEnergy_eq
    (sites : List Point) (weights : List (ℕ × ℕ × ℕ))
    (hnd : sites.Nodup)
    (hws : ∀ e ∈ weights, e.1 < sites.length ∧ e.2.1 < sites.length ∧ 0 < e.2.2 ∧
      ∀ (hu : e.1 < sites.length) (hv : e.2.1 < sites.length),
        triAdj (sites[e.1]'hu) (sites[e.2.1]'hv))
    (y : TriangularWeightedHeisenbergInstance)
    (hys : y.sites = sites)
    (hyw : y.weights = weights.attach.map fun ⟨e, he⟩ =>
      (⟨e.1, hys ▸ (hws e he).1⟩, ⟨e.2.1, hys ▸ (hws e he).2.1⟩, (e.2.2 : ℚ))) :
    let G := sourceGraphOfRaw sites weights hnd hws
    let src_u : Fin G.edges.length → Fin sites.length := fun e =>
      ⟨G.edges[e.val].1, by
        have hv := G.edges_valid G.edges[e.val] (List.getElem_mem e.isLt)
        have hlen : G.sites.length = sites.length := (compressPoints_spec sites).1
        omega⟩
    let src_v : Fin G.edges.length → Fin sites.length := fun e =>
      ⟨G.edges[e.val].2.1, by
        have hv := G.edges_valid G.edges[e.val] (List.getElem_mem e.isLt)
        have hlen : G.sites.length = sites.length := (compressPoints_spec sites).1
        omega⟩
    let k : Fin G.edges.length → ℕ := fun e => G.edges[e.val].2.2
    groundEnergy y.ham = 4 * groundEnergy (H_source_weighted sites.length G.edges.length src_u src_v k) := by
  subst hys
  intro G src_u src_v k
  rw [← coalesceInstance_groundEnergy y, ← groundEnergy_four_smul]
  set yc := coalesceInstance y
  have hlen_yc : yc.sites.length = y.sites.length := (coalesceInstance_spec y).1
  have hcw := coalesceWeights_eq_coalesceInstance y weights (fun e he => ⟨(hws e he).1, (hws e he).2.1⟩) hyw
  dsimp only at hcw
  obtain ⟨hcw_len, hcw_get⟩ := hcw
  have hGe_eq : G.edges = sec8CoalesceWeights y.sites.length weights := rfl
  have hm_eq : G.edges.length = yc.weights.length := hGe_eq ▸ hcw_len
  refine groundEnergy_eq_of_cast hlen_yc yc.ham
    ((4 : ℂ) • H_source_weighted y.sites.length G.edges.length src_u src_v k) fun r c => ?_
  unfold TriangularWeightedHeisenbergInstance.ham H_source_weighted
  rw [Finset.smul_sum, Matrix.sum_apply, mat_list_map_sum_apply, ← sum_fin_eq_list_sum]
  refine fin_sum_eq_of_eq (by rw [List.length_map, hm_eq]) _ _ fun i => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, List.getElem_map]
  have hi_lt : i.val < G.edges.length := by rw [hm_eq]; simpa [List.length_map] using i.isLt
  have hg := hcw_get i.val (hGe_eq ▸ hi_lt)
  have hu : (yc.weights[i.val]'(by simpa [List.length_map] using i.isLt)).1.val = (src_u ⟨i.val, hi_lt⟩).val := (hg.1).symm
  have hv : (yc.weights[i.val]'(by simpa [List.length_map] using i.isLt)).2.1.val = (src_v ⟨i.val, hi_lt⟩).val := (hg.2.1).symm
  have hw : (((yc.weights[i.val]'(by simpa [List.length_map] using i.isLt)).2.2 : ℝ) : ℂ) = ((k ⟨i.val, hi_lt⟩ : ℝ) : ℂ) := by
    have hq : ((k ⟨i.val, hi_lt⟩ : ℕ) : ℚ) = (yc.weights[i.val]'(by simpa [List.length_map] using i.isLt)).2.2 := hg.2.2.1
    rw [← hq]; norm_cast
  have hheis : heisenberg yc.sites.length (yc.weights[i.val]'(by simpa [List.length_map] using i.isLt)).1
        (yc.weights[i.val]'(by simpa [List.length_map] using i.isLt)).2.1 r c =
      (4 : ℂ) * spinDot y.sites.length (src_u ⟨i.val, hi_lt⟩) (src_v ⟨i.val, hi_lt⟩)
        ⟨r.val, by rw [← hlen_yc]; exact r.isLt⟩ ⟨c.val, by rw [← hlen_yc]; exact c.isLt⟩ := by
    have haux : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (u v : Fin n₁) (r c : Fin (2 ^ n₁)),
        heisenberg n₁ u v r c =
        heisenberg n₂ ⟨u.val, h ▸ u.isLt⟩ ⟨v.val, h ▸ v.isLt⟩
          ⟨r.val, by rw [← h]; exact r.isLt⟩ ⟨c.val, by rw [← h]; exact c.isLt⟩ := by
      intro n₁ n₂ h u v r c; subst h; rfl
    rw [haux hlen_yc]
    have hu' : (⟨(yc.weights[i.val]'(by simpa [List.length_map] using i.isLt)).1.val,
        by rw [← hlen_yc]; exact (yc.weights[i.val]'(by simpa [List.length_map] using i.isLt)).1.isLt⟩ : Fin y.sites.length) =
        src_u ⟨i.val, hi_lt⟩ := Fin.ext hu
    have hv' : (⟨(yc.weights[i.val]'(by simpa [List.length_map] using i.isLt)).2.1.val,
        by rw [← hlen_yc]; exact (yc.weights[i.val]'(by simpa [List.length_map] using i.isLt)).2.1.isLt⟩ : Fin y.sites.length) =
        src_v ⟨i.val, hi_lt⟩ := Fin.ext hv
    rw [hu', hv', ← four_smul_spinDot]
    simp [Matrix.smul_apply, smul_eq_mul]
  rw [hw, hheis]
  ring

/-! ## Section 2: Exact `DWNetwork` Realization of `embedNetwork G q t h` -/

/-- Prefix sum of diamond counts before wire `w` in an `EmbeddedNetwork`. -/
def wireDiamondOffset (net : EmbeddedNetwork) (w : ℕ) : ℕ :=
  ((net.wires.take w).map fun wr => wr.diamonds.length).sum

lemma wireDiamondOffset_zero (net : EmbeddedNetwork) : wireDiamondOffset net 0 = 0 := by
  simp [wireDiamondOffset]

lemma wireDiamondOffset_succ (net : EmbeddedNetwork) {w : ℕ} (hw : w < net.wires.length) :
    wireDiamondOffset net (w + 1) = wireDiamondOffset net w + net.wires[w].diamonds.length := by
  unfold wireDiamondOffset
  rw [List.take_add_one, List.getElem?_eq_getElem hw, Option.toList_some, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]

lemma wireDiamondOffset_add_lt (net : EmbeddedNetwork) {w d : ℕ}
    (hw : w < net.wires.length) (hd : d < net.wires[w].diamonds.length) :
    wireDiamondOffset net w + d < net.totalDiamonds := by
  have h1 : wireDiamondOffset net w + d < wireDiamondOffset net (w + 1) := by
    rw [wireDiamondOffset_succ net hw]; omega
  have h2 : wireDiamondOffset net (w + 1) ≤ net.totalDiamonds := by
    unfold wireDiamondOffset EmbeddedNetwork.totalDiamonds
    have hsplit : net.wires = net.wires.take (w + 1) ++ net.wires.drop (w + 1) :=
      (List.take_append_drop (w + 1) net.wires).symm
    conv_rhs => rw [hsplit]
    rw [List.map_append, List.sum_append]
    omega
  omega

lemma wireDiamondOffset_lt_of_lt (net : EmbeddedNetwork) {w₁ w₂ : ℕ}
    (h12 : w₁ < w₂) (hw₂ : w₂ ≤ net.wires.length) :
    wireDiamondOffset net w₁ + net.wires[w₁].diamonds.length ≤ wireDiamondOffset net w₂ := by
  rw [← wireDiamondOffset_succ net (by omega)]
  induction w₂ with
  | zero => omega
  | succ k ih =>
    by_cases h : w₁ + 1 = k + 1
    · rw [h]
    · have hk : k < net.wires.length := by omega
      rw [wireDiamondOffset_succ net hk]
      have := ih (by omega) (by omega)
      omega

/-- Exact flat index in `net.allAddrs` of a diamond slot `(w, d, slot)`. -/
def wireSlotIdx (net : EmbeddedNetwork) (w d : ℕ) (slot : Fin 4) : ℕ :=
  net.centers.length + 4 * (wireDiamondOffset net w + d) + slot.val

lemma wireSlotIdx_lt (net : EmbeddedNetwork) {w d : ℕ} (slot : Fin 4)
    (hw : w < net.wires.length) (hd : d < net.wires[w].diamonds.length) :
    wireSlotIdx net w d slot < net.allSites.length := by
  rw [net.allSites_length_eq]
  have hlt := wireDiamondOffset_add_lt net hw hd
  have hs := slot.isLt
  unfold wireSlotIdx
  omega

lemma wireSlotIdx_inj (net : EmbeddedNetwork) {w₁ w₂ d₁ d₂ : ℕ} {s₁ s₂ : Fin 4}
    (hw₁ : w₁ < net.wires.length) (hd₁ : d₁ < net.wires[w₁].diamonds.length)
    (hw₂ : w₂ < net.wires.length) (hd₂ : d₂ < net.wires[w₂].diamonds.length)
    (heq : wireSlotIdx net w₁ d₁ s₁ = wireSlotIdx net w₂ d₂ s₂) :
    w₁ = w₂ ∧ d₁ = d₂ ∧ s₁ = s₂ := by
  unfold wireSlotIdx at heq
  have hs1 := s₁.isLt; have hs2 := s₂.isLt
  have hslot : s₁ = s₂ := Fin.ext (by omega)
  have hdiv : wireDiamondOffset net w₁ + d₁ = wireDiamondOffset net w₂ + d₂ := by omega
  have hw : w₁ = w₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := wireDiamondOffset_lt_of_lt net hlt (by omega); omega
    · have := wireDiamondOffset_lt_of_lt net hgt (by omega); omega
  subst hw
  exact ⟨rfl, by omega, hslot⟩

lemma allAddrs_getElem_center (net : EmbeddedNetwork) {c : ℕ} (hc : c < net.centers.length) :
    net.allAddrs[c]'(by unfold EmbeddedNetwork.allAddrs; rw [List.length_append, List.length_map, List.length_range]; omega) =
      SiteAddr.center c := by
  unfold EmbeddedNetwork.allAddrs
  rw [List.getElem_append_left (by simp [hc])]
  simp

private lemma wireAddrs_length (w len : ℕ) : (wireAddrs w len).length = 4 * len := by
  unfold wireAddrs
  rw [List.length_flatMap]
  have hmap : ((List.range len).map fun d =>
      ([SiteAddr.wire w d ⟨0, by omega⟩, SiteAddr.wire w d ⟨1, by omega⟩,
        SiteAddr.wire w d ⟨2, by omega⟩, SiteAddr.wire w d ⟨3, by omega⟩] : List SiteAddr).length) =
      List.replicate len 4 := by
    apply List.ext_getElem (by simp)
    intro i _ _; simp
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]

private lemma wireAddrs_getElem (w len d : ℕ) (hd : d < len) (slot : Fin 4) :
    (wireAddrs w len)[4 * d + slot.val]'(by rw [wireAddrs_length]; have := slot.isLt; omega) =
      SiteAddr.wire w d slot := by
  have hgen : ∀ (n off : ℕ),
      ((List.range n).flatMap fun k =>
        [SiteAddr.wire w (off + k) ⟨0, by omega⟩, SiteAddr.wire w (off + k) ⟨1, by omega⟩,
         SiteAddr.wire w (off + k) ⟨2, by omega⟩, SiteAddr.wire w (off + k) ⟨3, by omega⟩]).length = 4 * n ∧
      ∀ (k : ℕ) (hk : k < n) (sl : Fin 4),
        (((List.range n).flatMap fun j =>
          [SiteAddr.wire w (off + j) ⟨0, by omega⟩, SiteAddr.wire w (off + j) ⟨1, by omega⟩,
           SiteAddr.wire w (off + j) ⟨2, by omega⟩, SiteAddr.wire w (off + j) ⟨3, by omega⟩])[4 * k + sl.val]'(by
          have h4 : (((List.range n).flatMap fun j =>
            [SiteAddr.wire w (off + j) ⟨0, by omega⟩, SiteAddr.wire w (off + j) ⟨1, by omega⟩,
             SiteAddr.wire w (off + j) ⟨2, by omega⟩, SiteAddr.wire w (off + j) ⟨3, by omega⟩]).length) = 4 * n := by
            rw [List.length_flatMap]
            have hm : ((List.range n).map fun j =>
              ([SiteAddr.wire w (off + j) ⟨0, by omega⟩, SiteAddr.wire w (off + j) ⟨1, by omega⟩,
                SiteAddr.wire w (off + j) ⟨2, by omega⟩, SiteAddr.wire w (off + j) ⟨3, by omega⟩] : List SiteAddr).length) =
              List.replicate n 4 := List.ext_getElem (by simp) (fun i _ _ => by simp)
            rw [hm, List.sum_replicate, smul_eq_mul, mul_comm]
          have := sl.isLt; omega)) = SiteAddr.wire w (off + k) sl := by
    intro n
    induction n with
    | zero => intro off; exact ⟨by simp, fun k hk => by omega⟩
    | succ m ih =>
      intro off
      have hlen_m : (((List.range (m + 1)).flatMap fun j =>
          [SiteAddr.wire w (off + j) ⟨0, by omega⟩, SiteAddr.wire w (off + j) ⟨1, by omega⟩,
           SiteAddr.wire w (off + j) ⟨2, by omega⟩, SiteAddr.wire w (off + j) ⟨3, by omega⟩]).length) = 4 * (m + 1) := by
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.length_append]
        have hrec := (ih (off + 1)).1
        have hcongr : (List.range m).flatMap (fun x =>
            [SiteAddr.wire w (off + (x + 1)) ⟨0, by omega⟩, SiteAddr.wire w (off + (x + 1)) ⟨1, by omega⟩,
             SiteAddr.wire w (off + (x + 1)) ⟨2, by omega⟩, SiteAddr.wire w (off + (x + 1)) ⟨3, by omega⟩]) =
            (List.range m).flatMap (fun x =>
            [SiteAddr.wire w (off + 1 + x) ⟨0, by omega⟩, SiteAddr.wire w (off + 1 + x) ⟨1, by omega⟩,
             SiteAddr.wire w (off + 1 + x) ⟨2, by omega⟩, SiteAddr.wire w (off + 1 + x) ⟨3, by omega⟩]) := by
          refine List.flatMap_congr fun x _ => by simp only [Nat.add_assoc, Nat.add_comm 1 x]
        change 4 + ((List.range m).flatMap (fun x =>
            [SiteAddr.wire w (off + (x + 1)) ⟨0, by omega⟩, SiteAddr.wire w (off + (x + 1)) ⟨1, by omega⟩,
             SiteAddr.wire w (off + (x + 1)) ⟨2, by omega⟩, SiteAddr.wire w (off + (x + 1)) ⟨3, by omega⟩])).length = _
        rw [hcongr, hrec]; omega
      refine ⟨hlen_m, fun k hk sl => ?_⟩
      cases k with
      | zero =>
        simp only [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.mul_zero, Nat.zero_add]
        rw [List.getElem_append_left (by simp)]
        fin_cases sl <;> rfl
      | succ k' =>
        have hstep : 4 * (k' + 1) + sl.val = 4 + (4 * k' + sl.val) := by omega
        simp only [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        rw [List.getElem_append_right (by simp; omega)]
        have hsub : 4 * (k' + 1) + sl.val - 4 = 4 * k' + sl.val := by omega
        have hcongr : (List.range m).flatMap (fun x =>
            [SiteAddr.wire w (off + (x + 1)) ⟨0, by omega⟩, SiteAddr.wire w (off + (x + 1)) ⟨1, by omega⟩,
             SiteAddr.wire w (off + (x + 1)) ⟨2, by omega⟩, SiteAddr.wire w (off + (x + 1)) ⟨3, by omega⟩]) =
            (List.range m).flatMap (fun x =>
            [SiteAddr.wire w (off + 1 + x) ⟨0, by omega⟩, SiteAddr.wire w (off + 1 + x) ⟨1, by omega⟩,
             SiteAddr.wire w (off + 1 + x) ⟨2, by omega⟩, SiteAddr.wire w (off + 1 + x) ⟨3, by omega⟩]) := by
          refine List.flatMap_congr fun x _ => by simp only [Nat.add_assoc, Nat.add_comm 1 x]
        have hrec := (ih (off + 1)).2 k' (by omega) sl
        have hget : ((List.range m).flatMap (fun x =>
            [SiteAddr.wire w (off + (x + 1)) ⟨0, by omega⟩, SiteAddr.wire w (off + (x + 1)) ⟨1, by omega⟩,
             SiteAddr.wire w (off + (x + 1)) ⟨2, by omega⟩, SiteAddr.wire w (off + (x + 1)) ⟨3, by omega⟩]))[4 * k' + sl.val]'(by
          rw [hcongr, (ih (off + 1)).1]; have := sl.isLt; omega) = SiteAddr.wire w (off + (k' + 1)) sl := by
          simpa only [hcongr, Nat.add_assoc, Nat.add_comm 1 k'] using hrec
        simpa [hsub] using hget
  simpa [wireAddrs] using (hgen len 0).2 d hd slot

lemma allAddrs_getElem_wire (net : EmbeddedNetwork) {w d : ℕ} (slot : Fin 4)
    (hw : w < net.wires.length) (hd : d < net.wires[w].diamonds.length) :
    net.allAddrs[wireSlotIdx net w d slot]'(by
      have hlen : net.allAddrs.length = net.allSites.length := by
        rw [net.allSites_eq_map_allAddrs, List.length_map]
      rw [hlen]; exact wireSlotIdx_lt net slot hw hd) = SiteAddr.wire w d slot := by
  unfold EmbeddedNetwork.allAddrs wireSlotIdx
  rw [List.getElem_append_right (by simp only [List.length_map, List.length_range]; omega)]
  have hsub : net.centers.length + 4 * (wireDiamondOffset net w + d) + slot.val -
      ((List.range net.centers.length).map SiteAddr.center).length =
      4 * wireDiamondOffset net w + (4 * d + slot.val) := by
    simp only [List.length_map, List.length_range]; omega
  -- Decompose `List.range net.wires.length` at `w`:
  have hrange : List.range net.wires.length = List.range w ++ (w :: (List.range (net.wires.length - w - 1)).map (· + (w + 1))) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      have hi_lt : i < net.wires.length := by simpa using hi1
      by_cases hiw : i < w
      · rw [List.getElem_append_left (by simp [hiw])]; simp
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases heq : i = w
        · subst heq; simp
        · have hsub1 : i - (List.range w).length = (i - w - 1) + 1 := by simp; omega
          simp only [hsub1, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
          omega
  let f : ℕ → List SiteAddr := fun k =>
    wireAddrs k (net.wires.getD k ⟨0, 0, .path, []⟩).diamonds.length
  have hpref_len : ((List.range w).flatMap f).length = 4 * wireDiamondOffset net w := by
    rw [List.length_flatMap]
    have hmap : ((List.range w).map fun k => (f k).length) =
        ((net.wires.take w).map fun wr => 4 * wr.diamonds.length) := by
      apply List.ext_getElem (by simp; omega)
      intro k hk1 hk2
      have hk_lt : k < w := by simpa using hk1
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, f, wireAddrs_length]
      have hget : net.wires.getD k ⟨0, 0, .path, []⟩ = net.wires[k]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [hget]
    rw [hmap]
    unfold wireDiamondOffset
    have hsum4 : ∀ l : List ℕ, (l.map (4 * ·)).sum = 4 * l.sum := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih => simp [ih, mul_add]
    simpa [List.map_map, Function.comp_def] using hsum4 ((net.wires.take w).map fun wr => wr.diamonds.length)
  have hgetw : net.wires.getD w ⟨0, 0, .path, []⟩ = net.wires[w]'hw := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw, Option.getD_some]
  have hlen_f : ((List.range net.wires.length).flatMap f).length = 4 * net.totalDiamonds := by
    have hlen := net.allSites_length_eq
    rw [net.allSites_eq_map_allAddrs, List.length_map] at hlen
    unfold EmbeddedNetwork.allAddrs at hlen
    rw [List.length_append, List.length_map, List.length_range] at hlen
    change net.centers.length + ((List.range net.wires.length).flatMap f).length =
      net.centers.length + 4 * net.totalDiamonds at hlen
    omega
  have hidx_eq : ((List.range net.wires.length).flatMap f)[4 * wireDiamondOffset net w + (4 * d + slot.val)]'(by
      have hlt := wireDiamondOffset_add_lt net hw hd
      have hs := slot.isLt; omega) = SiteAddr.wire w d slot := by
    have hsplit : (List.range net.wires.length).flatMap f =
        ((List.range w).flatMap f) ++ (f w ++ ((List.range (net.wires.length - w - 1)).map (· + (w + 1))).flatMap f) := by
      conv_lhs => rw [hrange]
      rw [List.flatMap_append, List.flatMap_cons]
    have hfw_len : (f w).length = 4 * net.wires[w].diamonds.length := by
      dsimp only [f]; rw [hgetw, wireAddrs_length]
    have h1 : (((List.range w).flatMap f) ++ (f w ++ ((List.range (net.wires.length - w - 1)).map (· + (w + 1))).flatMap f))[
        4 * wireDiamondOffset net w + (4 * d + slot.val)]'(by
          rw [← hsplit]
          have hlt := wireDiamondOffset_add_lt net hw hd; have hs := slot.isLt; omega) =
        (f w)[4 * d + slot.val]'(by rw [hfw_len]; have := slot.isLt; omega) := by
      rw [List.getElem_append_right (by rw [hpref_len]; omega)]
      have hsub2 : 4 * wireDiamondOffset net w + (4 * d + slot.val) - ((List.range w).flatMap f).length =
          4 * d + slot.val := by rw [hpref_len]; omega
      simp only [hsub2]
      rw [List.getElem_append_left (by rw [hfw_len]; have := slot.isLt; omega)]
    calc ((List.range net.wires.length).flatMap f)[4 * wireDiamondOffset net w + (4 * d + slot.val)]'_
        = (f w)[4 * d + slot.val]'(by rw [hfw_len]; have := slot.isLt; omega) := by
            simpa only [hsplit] using h1
      _ = SiteAddr.wire w d slot := by
            have hfw_eq : f w = wireAddrs w net.wires[w].diamonds.length := by
              dsimp only [f]; rw [hgetw]
            simpa only [hfw_eq] using wireAddrs_getElem w net.wires[w].diamonds.length d hd slot
  simpa only [hsub] using hidx_eq

/-- Exact `DWNetwork` structure associated with `net := embedNetwork G q t h`
    (with `extEdges = []`, `numWires = net.wires.length`, and exact flat site indices in `net.allSites`). -/
def dwNetworkOfEmbedded (G : SourceGraph) {q t h : ℕ}
    (hq : 12 + G.maxWeight ≤ q) (ht : 12 ≤ t) (hh : 3 * h ≤ t - 2) :
    DWNetwork (embedNetwork G q t h).allSites.length :=
  let net := embedNetwork G q t h
  have hlen_ge : ∀ w : Fin net.wires.length, 4 ≤ net.wires[w.val].diamonds.length := by
    intro w
    have hmap : net.wires = (coarseEdges G q).map (embedCoarseEdge (coarseCenters G q) q t h) := rfl
    have hlen_w : net.wires.length = (coarseEdges G q).length := by rw [hmap, List.length_map]
    have hget : net.wires[w.val] = embedCoarseEdge (coarseCenters G q) q t h ((coarseEdges G q)[w.val]'(hlen_w ▸ w.isLt)) := by
      simp [hmap]
    rw [hget]
    simp only [embedCoarseEdge, List.length_map]
    rw [wireBlocks_length ht (wireExtraBlocks_le ht hh _)]
    omega
  have hcent_lt : ∀ w : Fin net.wires.length,
      net.wires[w.val].u < net.centers.length ∧ net.wires[w.val].v < net.centers.length := by
    intro w
    have hmap : net.wires = (coarseEdges G q).map (embedCoarseEdge (coarseCenters G q) q t h) := rfl
    have hlen_w : net.wires.length = (coarseEdges G q).length := by rw [hmap, List.length_map]
    have hget : net.wires[w.val] = embedCoarseEdge (coarseCenters G q) q t h ((coarseEdges G q)[w.val]'(hlen_w ▸ w.isLt)) := by
      simp [hmap]
    have hval := coarseEdges_valid G hq ((coarseEdges G q)[w.val]'(hlen_w ▸ w.isLt)) (List.getElem_mem _)
    have hcl : net.centers.length = (coarseCenters G q).length := by
      simp [net, embedNetwork]
    have hu : (embedCoarseEdge (coarseCenters G q) q t h ((coarseEdges G q)[w.val]'(hlen_w ▸ w.isLt))).u =
        ((coarseEdges G q)[w.val]'(hlen_w ▸ w.isLt)).u := rfl
    have hv : (embedCoarseEdge (coarseCenters G q) q t h ((coarseEdges G q)[w.val]'(hlen_w ▸ w.isLt))).v =
        ((coarseEdges G q)[w.val]'(hlen_w ▸ w.isLt)).v := rfl
    rw [hget, hu, hv, hcl]; exact ⟨hval.1, hval.2.1⟩
  have hcl_le : net.centers.length ≤ net.allSites.length := by
    rw [net.allSites_length_eq]; omega
  { numWires := net.wires.length
    len := fun w => net.wires[w.val].diamonds.length
    len_ge_four := hlen_ge
    leftEnd := fun w => ⟨net.wires[w.val].u, lt_of_lt_of_le (hcent_lt w).1 hcl_le⟩
    rightEnd := fun w => ⟨net.wires[w.val].v, lt_of_lt_of_le (hcent_lt w).2 hcl_le⟩
    diagA := fun w d => ⟨wireSlotIdx net w.val d.val ⟨1, by omega⟩, wireSlotIdx_lt net _ w.isLt d.isLt⟩
    diagB := fun w d => ⟨wireSlotIdx net w.val d.val ⟨2, by omega⟩, wireSlotIdx_lt net _ w.isLt d.isLt⟩
    tipC := fun w d => ⟨wireSlotIdx net w.val d.val ⟨0, by omega⟩, wireSlotIdx_lt net _ w.isLt d.isLt⟩
    tipD := fun w d => ⟨wireSlotIdx net w.val d.val ⟨3, by omega⟩, wireSlotIdx_lt net _ w.isLt d.isLt⟩
    diamond_inj := by
      rintro ⟨⟨w₁, d₁⟩, s₁⟩ ⟨⟨w₂, d₂⟩, s₂⟩ heq
      -- Map DWNetwork slot `(0=A, 1=B, 2=C, 3=D)` bijectively to LatticeDiamond slot `(1=A, 2=B, 0=C, 3=D)`:
      let toLat : Fin 4 → Fin 4
        | ⟨0, _⟩ => ⟨1, by omega⟩
        | ⟨1, _⟩ => ⟨2, by omega⟩
        | ⟨2, _⟩ => ⟨0, by omega⟩
        | ⟨3, _⟩ => ⟨3, by omega⟩
      have htoLat_inj : Function.Injective toLat := by intro a b h; fin_cases a <;> fin_cases b <;> simp [toLat] at h ⊢
      have hval : wireSlotIdx net w₁.val d₁.val (toLat s₁) = wireSlotIdx net w₂.val d₂.val (toLat s₂) := by
        have h := congrArg Fin.val heq
        fin_cases s₁ <;> fin_cases s₂ <;> exact h
      obtain ⟨hw, hd, hs⟩ := wireSlotIdx_inj net w₁.isLt d₁.isLt w₂.isLt d₂.isLt hval
      have hw' : w₁ = w₂ := Fin.ext hw
      subst hw'
      have hd' : d₁ = d₂ := Fin.ext hd
      subst hd'
      exact Prod.ext rfl (htoLat_inj hs)
    leftEnd_ne_diamond := fun w w' d slot heq => by
      have h := congrArg Fin.val heq
      have hlt := (hcent_lt w).1
      fin_cases slot <;> dsimp [wireSlotIdx] at h <;> omega
    rightEnd_ne_diamond := fun w w' d slot heq => by
      have h := congrArg Fin.val heq
      have hlt := (hcent_lt w).2
      fin_cases slot <;> dsimp [wireSlotIdx] at h <;> omega
    extEdges := []
    extEdges_ne := fun _ h => by simp at h
    extEdges_disjoint := fun _ h => by simp at h }

private lemma dwNetworkOfEmbedded_groundEnergy_eq (G : SourceGraph)
    {q₁ t₁ h₁ q₂ t₂ h₂ : ℕ} (hq : q₁ = q₂) (ht : t₁ = t₂) (hh : h₁ = h₂)
    (hq₁ : 12 + G.maxWeight ≤ q₁) (ht₁ : 12 ≤ t₁) (hh₁ : 3 * h₁ ≤ t₁ - 2)
    (hq₂ : 12 + G.maxWeight ≤ q₂) (ht₂ : 12 ≤ t₂) (hh₂ : 3 * h₂ ≤ t₂ - 2) :
    groundEnergy (dwNetworkOfEmbedded G hq₁ ht₁ hh₁).ham =
    groundEnergy (dwNetworkOfEmbedded G hq₂ ht₂ hh₂).ham := by
  subst hq; subst ht; subst hh; rfl

set_option maxHeartbeats 800000 in
/-- **Exact Hamiltonian Match (`embeddedNetwork_heisenbergHam_eq`)**:
    The induced triangular-lattice Heisenberg Hamiltonian of `embedNetwork G q t h` equals
    EXACTLY `4 • (dwNetworkOfEmbedded G hq ht hh).ham`, so
    `groundEnergy G_net.heisenbergHam = 4 * groundEnergy (dwNetworkOfEmbedded G hq ht hh).ham`! -/
theorem embeddedNetwork_heisenbergHam_eq (G : SourceGraph) {q t h : ℕ}
    (hq : 12 + G.maxWeight ≤ q) (ht : 12 ≤ t) (hh : 3 * h ≤ t - 2) :
    let net := embedNetwork G q t h
    let hspec := embedNetwork_spec G hq ht hh
    let G_net : InducedTriangularGraph := ⟨net.allSites, hspec.1⟩
    let dwNet := dwNetworkOfEmbedded G hq ht hh
    G_net.heisenbergHam = (4 : ℂ) • dwNet.ham ∧
    groundEnergy G_net.heisenbergHam = 4 * groundEnergy dwNet.ham := by
  intro net hspec G_net dwNet
  have hmap : net.allSites = net.allAddrs.map (siteOfAddr net) := net.allSites_eq_map_allAddrs
  have hlen_addrs : net.allAddrs.length = net.allSites.length := by rw [hmap, List.length_map]
  have hnd_addrs : net.allAddrs.Nodup := net.allAddrs_nodup
  have hne_end : ∀ w : Fin net.wires.length, net.wires[w.val].u ≠ net.wires[w.val].v := by
    intro w
    have hmapW : net.wires = (coarseEdges G q).map (embedCoarseEdge (coarseCenters G q) q t h) := rfl
    have hlenW : net.wires.length = (coarseEdges G q).length := by rw [hmapW, List.length_map]
    have hval := coarseEdges_valid G hq ((coarseEdges G q)[w.val]'(hlenW ▸ w.isLt)) (List.getElem_mem _)
    have hget : net.wires[w.val] = embedCoarseEdge (coarseCenters G q) q t h ((coarseEdges G q)[w.val]'(hlenW ▸ w.isLt)) := by
      simp [hmapW]
    rw [hget]; exact hval.2.2.1
  -- Build the explicit canonical unordered edge list for `dwNet` (every pair `(a, b)` with `a < b`):
  let mkPair (a b : Fin net.allSites.length) : Fin net.allSites.length × Fin net.allSites.length :=
    if a.val < b.val then (a, b) else (b, a)
  have hspin_mk : ∀ a b : Fin net.allSites.length,
      spinDot net.allSites.length (mkPair a b).1 (mkPair a b).2 = spinDot net.allSites.length a b := by
    intro a b; unfold mkPair; split_ifs; rfl; exact spinDot_comm _ b a
  -- Enumerate the 5 intra-diamond edges per `δ : dwNet.DIdx` and `len w + 1` connectors per `w`:
  let diagEdgeOf (δ : dwNet.DIdx) : Fin 5 → Fin net.allSites.length × Fin net.allSites.length
    | ⟨0, _⟩ => mkPair (dwNet.diagA δ.1 δ.2) (dwNet.diagB δ.1 δ.2)
    | ⟨1, _⟩ => mkPair (dwNet.diagA δ.1 δ.2) (dwNet.tipC δ.1 δ.2)
    | ⟨2, _⟩ => mkPair (dwNet.diagB δ.1 δ.2) (dwNet.tipC δ.1 δ.2)
    | ⟨3, _⟩ => mkPair (dwNet.diagA δ.1 δ.2) (dwNet.tipD δ.1 δ.2)
    | ⟨4, _⟩ => mkPair (dwNet.diagB δ.1 δ.2) (dwNet.tipD δ.1 δ.2)
  let connEdgeOf (p : Σ w : Fin dwNet.numWires, Fin (dwNet.len w + 1)) :
      Fin net.allSites.length × Fin net.allSites.length :=
    mkPair (dwNet.connLeft p.1 p.2) (dwNet.connRight p.1 p.2)
  let allEdge : ((dwNet.DIdx × Fin 5) ⊕ (Σ w : Fin dwNet.numWires, Fin (dwNet.len w + 1))) →
      Fin net.allSites.length × Fin net.allSites.length
    | .inl (δ, k) => diagEdgeOf δ k
    | .inr p => connEdgeOf p
  -- Helper: evaluate `net.allAddrs[i]` for any center or wire index
  have haddr_c : ∀ (c : ℕ) (hc : c < net.centers.length),
      net.allAddrs[c]'(by rw [hlen_addrs, net.allSites_length_eq]; omega) = .center c :=
    fun c hc => allAddrs_getElem_center net hc
  have haddr_w : ∀ (w d : ℕ) (sl : Fin 4) (hw : w < net.wires.length) (hd : d < net.wires[w].diamonds.length),
      net.allAddrs[wireSlotIdx net w d sl]'(by rw [hlen_addrs]; exact wireSlotIdx_lt net sl hw hd) =
        .wire w d sl :=
    fun w d sl hw hd => allAddrs_getElem_wire net sl hw hd
  -- Helper: endpoint center bounds for every wire `w`
  have hcent_uv : ∀ w : Fin net.wires.length,
      net.wires[w.val].u < net.centers.length ∧ net.wires[w.val].v < net.centers.length := by
    intro w
    have hmapW : net.wires = (coarseEdges G q).map (embedCoarseEdge (coarseCenters G q) q t h) := rfl
    have hlenW : net.wires.length = (coarseEdges G q).length := by rw [hmapW, List.length_map]
    have hval := coarseEdges_valid G hq ((coarseEdges G q)[w.val]'(hlenW ▸ w.isLt)) (List.getElem_mem _)
    have hget : net.wires[w.val] = embedCoarseEdge (coarseCenters G q) q t h ((coarseEdges G q)[w.val]'(hlenW ▸ w.isLt)) := by
      simp [hmapW]
    have hcl : net.centers.length = (coarseCenters G q).length := by simp [net, embedNetwork]
    rw [hget, hcl]; exact ⟨hval.1, hval.2.1⟩
  -- Helper: clean definitional bridges for `dwNet` fields
  have hlen_ge4 : ∀ w : Fin dwNet.numWires, 4 ≤ net.wires[w.val].diamonds.length :=
    fun w => dwNet.len_ge_four w
  have hleft_val : ∀ w : Fin dwNet.numWires, (dwNet.leftEnd w).val = net.wires[w.val].u := fun _ => rfl
  have hright_val : ∀ w : Fin dwNet.numWires, (dwNet.rightEnd w).val = net.wires[w.val].v := fun _ => rfl
  -- Helper: endpoint membership in `G_net.edges` without dependent-motive rewrites
  have hmem_G : ∀ a b : Fin net.allSites.length, a.val < b.val →
      abstractAdj net (net.allAddrs[a.val]'(hlen_addrs.symm ▸ a.isLt))
        (net.allAddrs[b.val]'(hlen_addrs.symm ▸ b.isLt)) →
      ((a, b) : Fin G_net.numQubits × Fin G_net.numQubits) ∈ G_net.edges := by
    intro a b hab hadj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, (hspec.2.1 a.val b.val a.isLt b.isLt).mpr ?_⟩
    unfold EmbeddedNetwork.intendedAdj
    rw [List.getElem?_eq_getElem (hlen_addrs.symm ▸ a.isLt), List.getElem?_eq_getElem (hlen_addrs.symm ▸ b.isLt)]
    exact hadj
  -- Helper: compute exact pair `allEdge x = (a, b)` for each case cleanly
  have hall_pair : ∀ x : ((dwNet.DIdx × Fin 5) ⊕ (Σ w : Fin dwNet.numWires, Fin (dwNet.len w + 1))),
      (match x with
       | .inl (⟨w, d⟩, ⟨0, _⟩) =>
           allEdge x = (⟨wireSlotIdx net w.val d.val ⟨1, by omega⟩, wireSlotIdx_lt net _ w.isLt d.isLt⟩,
                        ⟨wireSlotIdx net w.val d.val ⟨2, by omega⟩, wireSlotIdx_lt net _ w.isLt d.isLt⟩)
       | .inl (⟨w, d⟩, ⟨1, _⟩) =>
           allEdge x = (⟨wireSlotIdx net w.val d.val ⟨0, by omega⟩, wireSlotIdx_lt net _ w.isLt d.isLt⟩,
                        ⟨wireSlotIdx net w.val d.val ⟨1, by omega⟩, wireSlotIdx_lt net _ w.isLt d.isLt⟩)
       | .inl (⟨w, d⟩, ⟨2, _⟩) =>
           allEdge x = (⟨wireSlotIdx net w.val d.val ⟨0, by omega⟩, wireSlotIdx_lt net _ w.isLt d.isLt⟩,
                        ⟨wireSlotIdx net w.val d.val ⟨2, by omega⟩, wireSlotIdx_lt net _ w.isLt d.isLt⟩)
       | .inl (⟨w, d⟩, ⟨3, _⟩) =>
           allEdge x = (⟨wireSlotIdx net w.val d.val ⟨1, by omega⟩, wireSlotIdx_lt net _ w.isLt d.isLt⟩,
                        ⟨wireSlotIdx net w.val d.val ⟨3, by omega⟩, wireSlotIdx_lt net _ w.isLt d.isLt⟩)
       | .inl (⟨w, d⟩, ⟨4, _⟩) =>
           allEdge x = (⟨wireSlotIdx net w.val d.val ⟨2, by omega⟩, wireSlotIdx_lt net _ w.isLt d.isLt⟩,
                        ⟨wireSlotIdx net w.val d.val ⟨3, by omega⟩, wireSlotIdx_lt net _ w.isLt d.isLt⟩)
       | .inr ⟨w, j⟩ =>
           if hj0 : j.val = 0 then
             allEdge x = (dwNet.leftEnd w,
               ⟨wireSlotIdx net w.val 0 ⟨0, by omega⟩, wireSlotIdx_lt net _ w.isLt (by have := hlen_ge4 w; omega)⟩)
           else if hlt : j.val < net.wires[w.val].diamonds.length then
             allEdge x = (⟨wireSlotIdx net w.val (j.val - 1) ⟨3, by omega⟩, wireSlotIdx_lt net _ w.isLt (by omega)⟩,
               ⟨wireSlotIdx net w.val j.val ⟨0, by omega⟩, wireSlotIdx_lt net _ w.isLt hlt⟩)
           else
             allEdge x = (dwNet.rightEnd w,
               ⟨wireSlotIdx net w.val (net.wires[w.val].diamonds.length - 1) ⟨3, by omega⟩,
                 wireSlotIdx_lt net _ w.isLt (by have := hlen_ge4 w; omega)⟩)) := by
    intro x
    rcases x with ⟨⟨w, d⟩, ⟨k, hk⟩⟩ | ⟨w, j⟩
    · interval_cases k <;>
        (dsimp only [allEdge, diagEdgeOf, mkPair, dwNet, dwNetworkOfEmbedded];
         split_ifs with h <;> first | (apply Prod.ext <;> apply Fin.ext <;> rfl) | (dsimp [wireSlotIdx] at h; omega))
    · have hj_lt : j.val < net.wires[w.val].diamonds.length + 1 := j.isLt
      have hlen4 := hlen_ge4 w
      dsimp only [allEdge, connEdgeOf, mkPair, DWNetwork.connLeft, DWNetwork.connRight]
      by_cases hj0 : j.val = 0
      · have hlt : j.val < dwNet.len w := by change j.val < net.wires[w.val].diamonds.length; omega
        have huc := (hcent_uv w).1
        have hlv := hleft_val w
        rw [dite_eq_left hj0, dite_eq_left hlt, dite_eq_left hj0]
        have hcmp : (dwNet.leftEnd w).val < (dwNet.tipC w ⟨j.val, hlt⟩).val := by
          have htip : (dwNet.tipC w ⟨j.val, hlt⟩).val = wireSlotIdx net w.val j.val ⟨0, by omega⟩ := rfl
          rw [hlv, htip]; dsimp [wireSlotIdx]; omega
        rw [ite_eq_left hcmp]
        apply Prod.ext <;> apply Fin.ext
        · rfl
        · change wireSlotIdx net w.val j.val ⟨0, by omega⟩ = wireSlotIdx net w.val 0 ⟨0, by omega⟩
          rw [hj0]
      · rw [dite_eq_right hj0, dite_eq_right hj0]
        by_cases hlt : j.val < net.wires[w.val].diamonds.length
        · have hlt' : j.val < dwNet.len w := hlt
          rw [dite_eq_left hlt', dite_eq_left hlt]
          have hcmp : (dwNet.tipD w ⟨j.val - 1, by change j.val - 1 < net.wires[w.val].diamonds.length; omega⟩).val <
              (dwNet.tipC w ⟨j.val, hlt'⟩).val := by
            change wireSlotIdx net w.val (j.val - 1) ⟨3, by omega⟩ < wireSlotIdx net w.val j.val ⟨0, by omega⟩
            dsimp [wireSlotIdx]; omega
          rw [ite_eq_left hcmp]
          apply Prod.ext <;> apply Fin.ext <;> rfl
        · have hj_eq : j.val = (net.wires[w.val]'w.isLt).diamonds.length :=
            Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hlt) hj_lt
          have hlt' : ¬ j.val < dwNet.len w := hlt
          have hj_pred : j.val - 1 < dwNet.len w := by
            change j.val - 1 < (net.wires[w.val]'w.isLt).diamonds.length
            rw [hj_eq]
            exact Nat.sub_lt (lt_of_lt_of_le (by decide : 0 < 4) hlen4) Nat.one_pos
          have hvc := (hcent_uv w).2
          have hrv := hright_val w
          rw [dite_eq_right hlt', dite_eq_right hlt]
          have hcmp : ¬ (dwNet.tipD w ⟨j.val - 1, hj_pred⟩).val < (dwNet.rightEnd w).val := by
            have htip : (dwNet.tipD w ⟨j.val - 1, hj_pred⟩).val =
                wireSlotIdx net w.val (j.val - 1) ⟨3, by omega⟩ := rfl
            rw [htip, hrv]; dsimp [wireSlotIdx]; omega
          rw [ite_eq_right hcmp]
          apply Prod.ext <;> apply Fin.ext
          · rfl
          · change wireSlotIdx net w.val (j.val - 1) ⟨3, by omega⟩ =
              wireSlotIdx net w.val ((net.wires[w.val]'w.isLt).diamonds.length - 1) ⟨3, by omega⟩
            rw [hj_eq]
  -- Show `allEdge` maps bijectively onto `G_net.edges`:
  have hall_mem : ∀ x, allEdge x ∈ G_net.edges := by
    intro x
    have hp := hall_pair x
    rcases x with ⟨⟨w, d⟩, ⟨k, hk⟩⟩ | ⟨w, j⟩
    · interval_cases k
      · rw [hp]; refine hmem_G _ _ (by dsimp [wireSlotIdx]; omega) ?_
        rw [haddr_w w.val d.val ⟨1, by omega⟩ w.isLt d.isLt, haddr_w w.val d.val ⟨2, by omega⟩ w.isLt d.isLt]
        exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      · rw [hp]; refine hmem_G _ _ (by dsimp [wireSlotIdx]; omega) ?_
        rw [haddr_w w.val d.val ⟨0, by omega⟩ w.isLt d.isLt, haddr_w w.val d.val ⟨1, by omega⟩ w.isLt d.isLt]
        exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      · rw [hp]; refine hmem_G _ _ (by dsimp [wireSlotIdx]; omega) ?_
        rw [haddr_w w.val d.val ⟨0, by omega⟩ w.isLt d.isLt, haddr_w w.val d.val ⟨2, by omega⟩ w.isLt d.isLt]
        exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      · rw [hp]; refine hmem_G _ _ (by dsimp [wireSlotIdx]; omega) ?_
        rw [haddr_w w.val d.val ⟨1, by omega⟩ w.isLt d.isLt, haddr_w w.val d.val ⟨3, by omega⟩ w.isLt d.isLt]
        exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      · rw [hp]; refine hmem_G _ _ (by dsimp [wireSlotIdx]; omega) ?_
        rw [haddr_w w.val d.val ⟨2, by omega⟩ w.isLt d.isLt, haddr_w w.val d.val ⟨3, by omega⟩ w.isLt d.isLt]
        exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · have hlen4 := hlen_ge4 w
      dsimp only at hp
      by_cases hj0 : j.val = 0
      · rw [dite_eq_left hj0] at hp; rw [hp]
        have huc := (hcent_uv w).1
        have hlv := hleft_val w
        have hd0 : 0 < net.wires[w.val].diamonds.length := by omega
        refine hmem_G _ _ (by rw [hlv]; dsimp [wireSlotIdx]; omega) ?_
        simp only [hlv]
        rw [haddr_c _ huc, haddr_w w.val 0 ⟨0, by omega⟩ w.isLt hd0]
        exact ⟨w.isLt, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · rw [dite_eq_right hj0] at hp
        by_cases hlt : j.val < net.wires[w.val].diamonds.length
        · rw [dite_eq_left hlt] at hp; rw [hp]
          refine hmem_G _ _ (by dsimp [wireSlotIdx]; omega) ?_
          rw [haddr_w w.val (j.val - 1) ⟨3, by omega⟩ w.isLt (by omega),
              haddr_w w.val j.val ⟨0, by omega⟩ w.isLt hlt]
          exact ⟨rfl, Or.inr (Or.inl ⟨by omega, rfl, rfl⟩)⟩
        · rw [dite_eq_right hlt] at hp; rw [hp]
          have hvc := (hcent_uv w).2
          have hrv := hright_val w
          have hdlast : net.wires[w.val].diamonds.length - 1 < net.wires[w.val].diamonds.length := by omega
          refine hmem_G _ _ (by rw [hrv]; dsimp [wireSlotIdx]; omega) ?_
          simp only [hrv]
          rw [haddr_c _ hvc, haddr_w w.val (net.wires[w.val].diamonds.length - 1) ⟨3, by omega⟩ w.isLt hdlast]
          exact ⟨w.isLt, Or.inr ⟨rfl, by omega, rfl⟩⟩
  -- Every pair `(a, b) ∈ G_net.edges` has a unique preimage under `allEdge`!
  have hall_inj : Function.Injective allEdge := by
    let addrOfPair : Fin net.allSites.length × Fin net.allSites.length → SiteAddr × SiteAddr :=
      fun p => (net.allAddrs[p.1.val]'(hlen_addrs.symm ▸ p.1.isLt),
                net.allAddrs[p.2.val]'(hlen_addrs.symm ▸ p.2.isLt))
    have hpair_addr : ∀ x : ((dwNet.DIdx × Fin 5) ⊕ (Σ w : Fin dwNet.numWires, Fin (dwNet.len w + 1))),
        match x with
        | .inl (⟨w, d⟩, ⟨0, _⟩) =>
            addrOfPair (allEdge x) = (.wire w.val d.val ⟨1, by omega⟩, .wire w.val d.val ⟨2, by omega⟩)
        | .inl (⟨w, d⟩, ⟨1, _⟩) =>
            addrOfPair (allEdge x) = (.wire w.val d.val ⟨0, by omega⟩, .wire w.val d.val ⟨1, by omega⟩)
        | .inl (⟨w, d⟩, ⟨2, _⟩) =>
            addrOfPair (allEdge x) = (.wire w.val d.val ⟨0, by omega⟩, .wire w.val d.val ⟨2, by omega⟩)
        | .inl (⟨w, d⟩, ⟨3, _⟩) =>
            addrOfPair (allEdge x) = (.wire w.val d.val ⟨1, by omega⟩, .wire w.val d.val ⟨3, by omega⟩)
        | .inl (⟨w, d⟩, ⟨4, _⟩) =>
            addrOfPair (allEdge x) = (.wire w.val d.val ⟨2, by omega⟩, .wire w.val d.val ⟨3, by omega⟩)
        | .inr ⟨w, j⟩ =>
            addrOfPair (allEdge x) =
            if j.val = 0 then (.center net.wires[w.val].u, .wire w.val 0 ⟨0, by omega⟩)
            else if j.val < net.wires[w.val].diamonds.length then
              (.wire w.val (j.val - 1) ⟨3, by omega⟩, .wire w.val j.val ⟨0, by omega⟩)
            else (.center net.wires[w.val].v, .wire w.val (net.wires[w.val].diamonds.length - 1) ⟨3, by omega⟩) := by
      intro x
      have hp := hall_pair x
      rcases x with ⟨⟨w, d⟩, ⟨k, hk⟩⟩ | ⟨w, j⟩
      · interval_cases k <;>
        · rw [hp]; dsimp only [addrOfPair]
          rw [haddr_w w.val d.val _ w.isLt d.isLt, haddr_w w.val d.val _ w.isLt d.isLt]
      · have hlen4 := hlen_ge4 w
        dsimp only at hp ⊢
        by_cases hj0 : j.val = 0
        · rw [dite_eq_left hj0] at hp; rw [hp, ite_eq_left hj0]
          have huc := (hcent_uv w).1
          have hlv := hleft_val w
          have hd0 : 0 < net.wires[w.val].diamonds.length := by omega
          dsimp only [addrOfPair]; simp only [hlv]
          rw [haddr_c _ huc, haddr_w w.val 0 ⟨0, by omega⟩ w.isLt hd0]
        · rw [dite_eq_right hj0] at hp; rw [ite_eq_right hj0]
          by_cases hlt : j.val < net.wires[w.val].diamonds.length
          · rw [dite_eq_left hlt] at hp; rw [hp, ite_eq_left hlt]
            dsimp only [addrOfPair]
            rw [haddr_w w.val (j.val - 1) ⟨3, by omega⟩ w.isLt (by omega),
                haddr_w w.val j.val ⟨0, by omega⟩ w.isLt hlt]
          · rw [dite_eq_right hlt] at hp; rw [hp, ite_eq_right hlt]
            have hvc := (hcent_uv w).2
            have hrv := hright_val w
            have hdlast : net.wires[w.val].diamonds.length - 1 < net.wires[w.val].diamonds.length := by omega
            dsimp only [addrOfPair]; simp only [hrv]
            rw [haddr_c _ hvc, haddr_w w.val (net.wires[w.val].diamonds.length - 1) ⟨3, by omega⟩ w.isLt hdlast]
    intro x₁ x₂ heq
    have hEqA : addrOfPair (allEdge x₁) = addrOfPair (allEdge x₂) := congrArg addrOfPair heq
    rcases x₁ with ⟨⟨w₁, d₁⟩, ⟨k₁, hk₁⟩⟩ | ⟨w₁, j₁⟩ <;>
    rcases x₂ with ⟨⟨w₂, d₂⟩, ⟨k₂, hk₂⟩⟩ | ⟨w₂, j₂⟩
    · have h1 := hpair_addr (.inl (⟨w₁, d₁⟩, ⟨k₁, hk₁⟩))
      have h2 := hpair_addr (.inl (⟨w₂, d₂⟩, ⟨k₂, hk₂⟩))
      interval_cases k₁ <;> interval_cases k₂ <;>
      · simp only [h1, h2, Prod.mk.injEq, SiteAddr.wire.injEq] at hEqA
        first
        | (rcases hEqA with ⟨⟨hw, hd, hs1⟩, _⟩; have := congrArg Fin.val hs1; simp at this)
        | (rcases hEqA with ⟨_, ⟨_, _, hs2⟩⟩; have := congrArg Fin.val hs2; simp at this)
        | (rcases hEqA with ⟨⟨hw, hd, _⟩, _⟩;
           have hw' : w₁ = w₂ := Fin.ext hw; subst hw';
           have hd' : d₁ = d₂ := Fin.ext hd; subst hd'; rfl)
    · have h1 := hpair_addr (.inl (⟨w₁, d₁⟩, ⟨k₁, hk₁⟩))
      have h2 := hpair_addr (.inr ⟨w₂, j₂⟩)
      exfalso
      interval_cases k₁ <;>
      · rw [h1, h2] at hEqA
        split_ifs at hEqA
        · simp at hEqA
        · simp only [Prod.mk.injEq, SiteAddr.wire.injEq] at hEqA
          rcases hEqA with ⟨⟨_, _, hs1⟩, ⟨_, _, hs2⟩⟩
          have := congrArg Fin.val hs1; simp at this
        · simp at hEqA
    · have h1 := hpair_addr (.inr ⟨w₁, j₁⟩)
      have h2 := hpair_addr (.inl (⟨w₂, d₂⟩, ⟨k₂, hk₂⟩))
      exfalso
      interval_cases k₂ <;>
      · rw [h1, h2] at hEqA
        split_ifs at hEqA
        · simp at hEqA
        · simp only [Prod.mk.injEq, SiteAddr.wire.injEq] at hEqA
          rcases hEqA with ⟨⟨_, _, hs1⟩, ⟨_, _, hs2⟩⟩
          have := congrArg Fin.val hs1; simp at this
        · simp at hEqA
    · have h1 := hpair_addr (.inr ⟨w₁, j₁⟩)
      have h2 := hpair_addr (.inr ⟨w₂, j₂⟩)
      have hj1_lt_s : j₁.val < (net.wires[w₁.val]'w₁.isLt).diamonds.length + 1 := j₁.isLt
      have hj2_lt_s : j₂.val < (net.wires[w₂.val]'w₂.isLt).diamonds.length + 1 := j₂.isLt
      have hlen1 := hlen_ge4 w₁
      simp only [h1, h2] at hEqA
      by_cases hj1_0 : j₁.val = 0
      · simp only [hj1_0, ↓reduceIte] at hEqA
        by_cases hj2_0 : j₂.val = 0
        · simp only [hj2_0, ↓reduceIte, Prod.mk.injEq, SiteAddr.center.injEq, SiteAddr.wire.injEq] at hEqA
          have hw' : w₁ = w₂ := Fin.ext hEqA.2.1; subst hw'
          exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (hj1_0.trans hj2_0.symm))))
        · simp only [hj2_0, ↓reduceIte] at hEqA
          by_cases hj2_lt : j₂.val < net.wires[w₂.val].diamonds.length
          · simp only [hj2_lt, ↓reduceIte] at hEqA; simp at hEqA
          · simp only [hj2_lt, ↓reduceIte, Prod.mk.injEq, SiteAddr.center.injEq, SiteAddr.wire.injEq] at hEqA
            have hs := congrArg Fin.val hEqA.2.2.2; simp at hs
      · simp only [hj1_0, ↓reduceIte] at hEqA
        by_cases hj1_lt : j₁.val < net.wires[w₁.val].diamonds.length
        · simp only [hj1_lt, ↓reduceIte] at hEqA
          by_cases hj2_0 : j₂.val = 0
          · simp only [hj2_0, ↓reduceIte] at hEqA; simp at hEqA
          · simp only [hj2_0, ↓reduceIte] at hEqA
            by_cases hj2_lt : j₂.val < net.wires[w₂.val].diamonds.length
            · simp only [hj2_lt, ↓reduceIte, Prod.mk.injEq, SiteAddr.wire.injEq] at hEqA
              have hw' : w₁ = w₂ := Fin.ext hEqA.2.1; subst hw'
              exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hEqA.2.2.1)))
            · simp only [hj2_lt, ↓reduceIte] at hEqA; simp at hEqA
        · simp only [hj1_lt, ↓reduceIte] at hEqA
          by_cases hj2_0 : j₂.val = 0
          · simp only [hj2_0, ↓reduceIte, Prod.mk.injEq, SiteAddr.center.injEq, SiteAddr.wire.injEq] at hEqA
            have hs := congrArg Fin.val hEqA.2.2.2; simp at hs
          · simp only [hj2_0, ↓reduceIte] at hEqA
            by_cases hj2_lt : j₂.val < net.wires[w₂.val].diamonds.length
            · simp only [hj2_lt, ↓reduceIte] at hEqA; simp at hEqA
            · simp only [hj2_lt, ↓reduceIte, Prod.mk.injEq, SiteAddr.center.injEq, SiteAddr.wire.injEq] at hEqA
              have hw' : w₁ = w₂ := Fin.ext hEqA.2.1; subst hw'
              have hj1_eq : j₁.val = (net.wires[w₁.val]'w₁.isLt).diamonds.length :=
                Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hj1_lt) hj1_lt_s
              have hj2_eq : j₂.val = (net.wires[w₁.val]'w₁.isLt).diamonds.length :=
                Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hj2_lt) hj2_lt_s
              exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (hj1_eq.trans hj2_eq.symm))))
  -- Surjectivity of `allEdge` onto `G_net.edges`:
  have hall_surj : ∀ p ∈ G_net.edges, ∃ x, allEdge x = p := by
    intro ⟨a, b⟩ hab
    simp only [G_net, InducedTriangularGraph.edges, Finset.mem_filter, Finset.mem_univ, true_and] at hab
    obtain ⟨hlt_ab, hadj⟩ := hab
    have hia : a.val < net.allAddrs.length := hlen_addrs.symm ▸ a.isLt
    have hib : b.val < net.allAddrs.length := hlen_addrs.symm ▸ b.isLt
    have habs : abstractAdj net (net.allAddrs[a.val]'hia) (net.allAddrs[b.val]'hib) := by
      have h := (hspec.2.1 a.val b.val a.isLt b.isLt).mp hadj
      unfold EmbeddedNetwork.intendedAdj at h
      rwa [List.getElem?_eq_getElem hia, List.getElem?_eq_getElem hib] at h
    have hinjA := List.nodup_iff_injective_getElem.mp hnd_addrs
    have hidx_c : ∀ (i : Fin net.allSites.length) (c : ℕ),
        net.allAddrs[i.val]'(hlen_addrs.symm ▸ i.isLt) = .center c → i.val = c := by
      intro i c hi
      have hmem : SiteAddr.center c ∈ net.allAddrs := by rw [← hi]; exact List.getElem_mem (hlen_addrs.symm ▸ i.isLt)
      have hc : c < net.centers.length := (net.mem_allAddrs_iff _).mp hmem
      have h2 := haddr_c c hc
      have hf := hinjA (a₁ := ⟨i.val, hlen_addrs.symm ▸ i.isLt⟩)
        (a₂ := ⟨c, by rw [hlen_addrs, net.allSites_length_eq]; omega⟩) (hi.trans h2.symm)
      exact congrArg Fin.val hf
    have hidx_w : ∀ (i : Fin net.allSites.length) (w d : ℕ) (sl : Fin 4),
        net.allAddrs[i.val]'(hlen_addrs.symm ▸ i.isLt) = .wire w d sl →
        ∃ (hw : w < net.wires.length) (hd : d < net.wires[w].diamonds.length),
          i.val = wireSlotIdx net w d sl := by
      intro i w d sl hi
      have hmem : SiteAddr.wire w d sl ∈ net.allAddrs := by rw [← hi]; exact List.getElem_mem (hlen_addrs.symm ▸ i.isLt)
      rcases (net.mem_allAddrs_iff _).mp hmem with ⟨hw, hd⟩
      have h2 := haddr_w w d sl hw hd
      have hf := hinjA (a₁ := ⟨i.val, hlen_addrs.symm ▸ i.isLt⟩)
        (a₂ := ⟨wireSlotIdx net w d sl, by rw [hlen_addrs]; exact wireSlotIdx_lt net sl hw hd⟩) (hi.trans h2.symm)
      exact ⟨hw, hd, congrArg Fin.val hf⟩
    cases ha : net.allAddrs[a.val]'hia with
    | center c =>
      cases hb : net.allAddrs[b.val]'hib with
      | center c' => rw [ha, hb] at habs; exact absurd habs id
      | wire w d sl =>
        rw [ha, hb] at habs
        obtain ⟨hw, (⟨rfl, rfl, hsl0⟩ | ⟨rfl, hdlast, hsl3⟩)⟩ := habs
        · obtain ⟨_, hd, hbv⟩ := hidx_w b w 0 sl hb
          have hav := hidx_c a net.wires[w].u ha
          have hsl : sl = ⟨0, by omega⟩ := Fin.ext hsl0
          let wF : Fin dwNet.numWires := ⟨w, hw⟩
          let jF : Fin (dwNet.len wF + 1) := ⟨0, Nat.zero_lt_succ _⟩
          refine ⟨.inr ⟨wF, jF⟩, ?_⟩
          have hp := hall_pair (.inr ⟨wF, jF⟩)
          dsimp only at hp
          rw [dite_eq_left (rfl : jF.val = 0)] at hp
          rw [hp]
          apply Prod.ext <;> apply Fin.ext
          · exact (hleft_val wF).trans hav.symm
          · exact (hbv.trans (by rw [hsl])).symm
        · obtain ⟨_, hd, hbv⟩ := hidx_w b w d sl hb
          have hav := hidx_c a net.wires[w].v ha
          have hsl : sl = ⟨3, by omega⟩ := Fin.ext hsl3
          let wF : Fin dwNet.numWires := ⟨w, hw⟩
          let jF : Fin (dwNet.len wF + 1) := ⟨(net.wires[w]'hw).diamonds.length, Nat.lt_succ_self _⟩
          have hlen4 := hlen_ge4 wF
          have hj_ne0 : jF.val ≠ 0 := by change (net.wires[w]'hw).diamonds.length ≠ 0; omega
          have hj_nlt : ¬ jF.val < net.wires[wF.val].diamonds.length := Nat.lt_irrefl _
          refine ⟨.inr ⟨wF, jF⟩, ?_⟩
          have hp := hall_pair (.inr ⟨wF, jF⟩)
          dsimp only at hp
          simp only [hj_ne0, hj_nlt, ↓reduceDIte] at hp
          rw [hp]
          have hd_eq : (net.wires[w]'hw).diamonds.length - 1 = d := by omega
          apply Prod.ext <;> apply Fin.ext
          · exact (hright_val wF).trans hav.symm
          · dsimp only
            rw [hbv, hsl, ← hd_eq]
    | wire w₁ d₁ s₁ =>
      cases hb : net.allAddrs[b.val]'hib with
      | center c =>
        -- Impossible since `a < b` and centers have index `< net.centers.length ≤ wireSlotIdx`!
        obtain ⟨_, _, hav⟩ := hidx_w a w₁ d₁ s₁ ha
        have hbv := hidx_c b c hb
        have hmem_b : SiteAddr.center c ∈ net.allAddrs := by rw [← hb]; exact List.getElem_mem hib
        have hc : c < net.centers.length := (net.mem_allAddrs_iff _).mp hmem_b
        dsimp [wireSlotIdx] at hav; omega
      | wire w₂ d₂ s₂ =>
        rw [ha, hb] at habs
        obtain ⟨hw₁, hd₁, hav⟩ := hidx_w a w₁ d₁ s₁ ha
        obtain ⟨hw₂, hd₂, hbv⟩ := hidx_w b w₂ d₂ s₂ hb
        obtain ⟨rfl, (⟨rfl, hslot⟩ | ⟨hd2, hs1, hs2⟩ | ⟨hd1, hs1, hs2⟩)⟩ := habs
        · -- Intra-diamond edge: `a < b` forces `s₁.val < s₂.val`!
          have hs_lt : s₁.val < s₂.val := by dsimp [wireSlotIdx] at hav hbv; omega
          let wF : Fin dwNet.numWires := ⟨w₁, hw₁⟩
          let dF : Fin (dwNet.len wF) := ⟨d₁, hd₁⟩
          fin_cases s₁ <;> fin_cases s₂ <;> simp [diamondSlotAdj] at hslot hs_lt
          · refine ⟨.inl (⟨wF, dF⟩, ⟨1, by omega⟩), ?_⟩
            have hp := hall_pair (.inl (⟨wF, dF⟩, ⟨1, by omega⟩)); dsimp only at hp; rw [hp]
            apply Prod.ext <;> apply Fin.ext <;> simp [hav, hbv, wF, dF]
          · refine ⟨.inl (⟨wF, dF⟩, ⟨2, by omega⟩), ?_⟩
            have hp := hall_pair (.inl (⟨wF, dF⟩, ⟨2, by omega⟩)); dsimp only at hp; rw [hp]
            apply Prod.ext <;> apply Fin.ext <;> simp [hav, hbv, wF, dF]
          · refine ⟨.inl (⟨wF, dF⟩, ⟨0, by omega⟩), ?_⟩
            have hp := hall_pair (.inl (⟨wF, dF⟩, ⟨0, by omega⟩)); dsimp only at hp; rw [hp]
            apply Prod.ext <;> apply Fin.ext <;> simp [hav, hbv, wF, dF]
          · refine ⟨.inl (⟨wF, dF⟩, ⟨3, by omega⟩), ?_⟩
            have hp := hall_pair (.inl (⟨wF, dF⟩, ⟨3, by omega⟩)); dsimp only at hp; rw [hp]
            apply Prod.ext <;> apply Fin.ext <;> simp [hav, hbv, wF, dF]
          · refine ⟨.inl (⟨wF, dF⟩, ⟨4, by omega⟩), ?_⟩
            have hp := hall_pair (.inl (⟨wF, dF⟩, ⟨4, by omega⟩)); dsimp only at hp; rw [hp]
            apply Prod.ext <;> apply Fin.ext <;> simp [hav, hbv, wF, dF]
        · -- Inter-diamond connector `d₂ = d₁ + 1`!
          let wF : Fin dwNet.numWires := ⟨w₁, hw₁⟩
          let jF : Fin (dwNet.len wF + 1) := ⟨d₂, Nat.lt_succ_of_lt hd₂⟩
          have hj_ne0 : jF.val ≠ 0 := by change d₂ ≠ 0; omega
          have hj_lt : jF.val < net.wires[wF.val].diamonds.length := hd₂
          refine ⟨.inr ⟨wF, jF⟩, ?_⟩
          have hp := hall_pair (.inr ⟨wF, jF⟩)
          dsimp only at hp
          simp only [hj_ne0, hj_lt, ↓reduceDIte] at hp
          rw [hp]
          have hs1' : s₁ = ⟨3, by omega⟩ := Fin.ext hs1
          have hs2' : s₂ = ⟨0, by omega⟩ := Fin.ext hs2
          have hd1_eq : d₂ - 1 = d₁ := by omega
          apply Prod.ext <;> apply Fin.ext
          · dsimp only
            rw [hav, hs1', hd1_eq]
          · dsimp only
            rw [hbv, hs2']
        · -- Impossible: `d₁ = d₂ + 1` implies `a.val > b.val`, contradicting `a.val < b.val`!
          dsimp [wireSlotIdx] at hav hbv; omega
  -- Assemble the matrix equality `G_net.heisenbergHam = 4 • dwNet.ham`:
  have hham : G_net.heisenbergHam = (4 : ℂ) • dwNet.ham := by
    unfold InducedTriangularGraph.heisenbergHam
    have hbij : ∑ e ∈ G_net.edges, heisenberg net.allSites.length e.1 e.2 =
        ∑ x : ((dwNet.DIdx × Fin 5) ⊕ (Σ w : Fin dwNet.numWires, Fin (dwNet.len w + 1))),
          heisenberg net.allSites.length (allEdge x).1 (allEdge x).2 := by
      symm
      exact Finset.sum_bij (fun x _ => allEdge x) (fun x _ => hall_mem x)
        (fun x₁ _ x₂ _ h => hall_inj h) (fun p hp => by obtain ⟨x, rfl⟩ := hall_surj p hp; exact ⟨x, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    change ∑ e ∈ G_net.edges, heisenberg net.allSites.length e.1 e.2 = (4 : ℂ) • dwNet.ham
    rw [hbij, Fintype.sum_sum_type, Fintype.sum_prod_type]
    conv_lhs => rhs; rw [Fintype.sum_sigma]
    simp_rw [← four_smul_spinDot, ← Finset.smul_sum]
    rw [← smul_add]
    refine congrArg ((4 : ℂ) • ·) ?_
    unfold DWNetwork.ham DWNetwork.diamondHam DWNetwork.wireConnHam DWNetwork.extHam
    have hext0 : (dwNet.extEdges.map fun e => spinDot net.allSites.length e.1 e.2).sum = 0 := rfl
    rw [hext0, add_zero]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun δ _ => ?_
      rw [Fin.sum_univ_five]
      simp only [allEdge, diagEdgeOf, hspin_mk]
      abel
    · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [allEdge, connEdgeOf, hspin_mk]
      rfl
  refine ⟨hham, ?_⟩
  have hge : groundEnergy G_net.heisenbergHam = groundEnergy ((4 : ℂ) • dwNet.ham) :=
    groundEnergy_eq_of_cast rfl _ _ (fun i j => congrFun (congrFun hham i) j)
  rw [hge, groundEnergy_four_smul]

/-! ## Section 3: Exact Coarse Effective Hamiltonian ↔ `PathEncoding.H_centers` Bridge -/

/-- Flat `(u, v, kindCode)` list of coarse edges emitted by Stage 1 (`dwEmbedFn`) and read by Stage 2. -/
def coarseEdgesFlat (G : SourceGraph) (q : ℕ) : List (ℕ × ℕ × ℕ) :=
  (coarseEdges G q).map fun e => (e.u, e.v, wireKindCode e.kind)

private lemma centerDeg_coarseEdgesFlat_le_three (G : SourceGraph) {q : ℕ} (hq : 12 + G.maxWeight ≤ q) (v : ℕ) :
    centerDeg (coarseEdgesFlat G q) v ≤ 3 := by
  have hce : centerDeg (coarseEdgesFlat G q) v =
      (Finset.univ.filter fun i : Fin (coarseEdges G q).length =>
        (coarseEdges G q)[i.val].u = v ∨ (coarseEdges G q)[i.val].v = v).card := by
    unfold centerDeg coarseEdgesFlat
    rw [List.filter_map, List.length_map]
    have hmap_idx : coarseEdges G q = (List.finRange (coarseEdges G q).length).map fun i => (coarseEdges G q)[i.val] :=
      (List.map_getElem_finRange _).symm
    conv_lhs => rw [hmap_idx, List.filter_map, List.length_map]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1; ext i; simp [Function.comp_def]
  rw [hce]
  exact coarse_degree_le_three G hq v

/-- Effective center-qubit Heisenberg Hamiltonian `∑_{e ∈ coarseEdges G q} J_e • spinDot N e.u e.v`
    built from the 11 isolated pair couplings `(pathEs, pathEt, linkEs, linkEt, contEs, contEt)`. -/
noncomputable def coarseEffectiveHam (G : SourceGraph) (q : ℕ)
    (pathEs pathEt : ℕ → ℕ → ℝ) (linkEs linkEt contEs contEt : ℝ) :
    Matrix (Fin (2 ^ (G.sites.length * tileSize q))) (Fin (2 ^ (G.sites.length * tileSize q))) ℂ :=
  let N := G.sites.length * tileSize q
  let edges := coarseEdgesFlat G q
  (edges.map fun e =>
    let J_e : ℝ :=
      if e.2.2 = 0 then pathEt (centerDeg edges e.1) (centerDeg edges e.2.1) -
          pathEs (centerDeg edges e.1) (centerDeg edges e.2.1)
      else if e.2.2 = 1 then linkEt - linkEs
      else contEt - contEs
    if h : e.1 < N ∧ e.2.1 < N then
      ((J_e : ℝ) : ℂ) • spinDot N ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩
    else 0).sum

private lemma embedOp_sum_local {k n : ℕ} {ι : Type*} (S : Fin k ↪ Fin n) (s : Finset ι)
    (f : ι → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    embedOp S (∑ i ∈ s, f i) = ∑ i ∈ s, embedOp S (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [embedOp_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, embedOp_add, ih, Finset.sum_insert ha]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Exact identity between `coarseEffectiveHam` and `PathEncoding.H_centers`, together with
    `F_sum_exact = 4 * E_paths_shift` and `F_min` uniform lower bound! -/
theorem coarseEffectiveHam_eq_H_centers (G : SourceGraph) {q : ℕ} (hq : 12 + G.maxWeight ≤ q)
    (pathEs pathEt : ℕ → ℕ → ℝ) (linkEs linkEt contEs contEt : ℝ) :
    let nS := G.sites.length
    let s := 6 * q - 5
    have hs : 2 ≤ s := by dsimp [s]; omega
    let edges := coarseEdgesFlat G q
    let F_out : Fin nS → Fin (s - 1) → ℝ := fun b i =>
      let u := outerIdx q b.val i.val
      let v := outerIdx q b.val (i.val + 1)
      pathEs (centerDeg edges u) (centerDeg edges v) - pathEt (centerDeg edges u) (centerDeg edges v)
    let F_in : Fin nS → Fin (s - 2) → ℝ := fun b j =>
      let u := innerIdx q b.val j.val
      let v := innerIdx q b.val (j.val + 1)
      pathEs (centerDeg edges u) (centerDeg edges v) - pathEt (centerDeg edges u) (centerDeg edges v)
    let J_val : ℝ := linkEt - linkEs
    let W_val : ℝ := contEt - contEs
    let src_u : Fin G.edges.length → Fin nS := fun e =>
      ⟨G.edges[e.val].1, by have := G.edges_valid G.edges[e.val] (List.getElem_mem e.isLt); omega⟩
    let src_v : Fin G.edges.length → Fin nS := fun e =>
      ⟨G.edges[e.val].2.1, by have := G.edges_valid G.edges[e.val] (List.getElem_mem e.isLt); omega⟩
    let k_wt : Fin G.edges.length → ℕ := fun e => G.edges[e.val].2.2
    ∃ (edgeOf : Fin G.totalWeight → Fin G.edges.length)
      (pos_u pos_v : Fin G.totalWeight → Fin s),
      (∀ e : Fin G.edges.length, (Finset.univ.filter fun c : Fin G.totalWeight => edgeOf c = e).card = k_wt e) ∧
      groundEnergy (coarseEffectiveHam G q pathEs pathEt linkEs linkEt contEs contEt) =
        groundEnergy (H_centers s hs nS G.totalWeight F_out F_in J_val W_val
          (fun c => src_u (edgeOf c)) (fun c => src_v (edgeOf c)) pos_u pos_v) ∧
      ((edges.filter fun e => e.2.2 == 0).map fun e =>
        pathEs (centerDeg edges e.1) (centerDeg edges e.2.1) -
        pathEt (centerDeg edges e.1) (centerDeg edges e.2.1)).sum =
        4 * E_paths_shift s nS F_out F_in ∧
      (∀ (b : Fin nS) (i : Fin (s - 1)),
              1 ≤ centerDeg edges (outerIdx q b.val i.val) ∧ centerDeg edges (outerIdx q b.val i.val) ≤ 3 ∧
              1 ≤ centerDeg edges (outerIdx q b.val (i.val + 1)) ∧ centerDeg edges (outerIdx q b.val (i.val + 1)) ≤ 3) ∧
      (∀ (b : Fin nS) (j : Fin (s - 2)),
              1 ≤ centerDeg edges (innerIdx q b.val j.val) ∧ centerDeg edges (innerIdx q b.val j.val) ≤ 3 ∧
              1 ≤ centerDeg edges (innerIdx q b.val (j.val + 1)) ∧ centerDeg edges (innerIdx q b.val (j.val + 1)) ≤ 3) := by
  intro nS s hs edges F_out F_in J_val W_val src_u src_v k_wt
  have hq12 : 12 ≤ q := by omega
  have hts : tileSize q = 2 * s - 1 := by unfold tileSize; dsimp [s]; omega
  have hN_eq : nS * tileSize q = (2 * s - 1) * nS := by rw [hts, mul_comm]
  have hol : outerLen q = s := rfl
  have hil : innerLen q = s - 1 := by unfold innerLen; dsimp [s]; omega
  -- Helper: flat index of `tileOuterSite` / `tileInnerSite` equals `outerIdx` / `innerIdx`!
  have houter_val : ∀ (b : Fin nS) (i : Fin s),
      (tileOuterSite s hs nS b i).val = outerIdx q b.val i.val := fun b i => by
    change (2 * s - 1) * b.val + i.val = b.val * tileSize q + i.val
    rw [hts]; ring
  have hinner_val : ∀ (b : Fin nS) (j : Fin (s - 1)),
      (tileInnerSite s hs nS b j).val = innerIdx q b.val j.val := fun b j => by
    change (2 * s - 1) * b.val + (s + j.val) = b.val * tileSize q + outerLen q + j.val
    rw [hts, hol]; ring
  -- Build contact index arrays from `G.edges.flatMap (sourceEdgeContacts G q)`:
  let mkRecs (e : Fin G.edges.length) : List (Fin G.edges.length × Fin s × Fin s) :=
    let eRec := G.edges[e.val]
    let uPt := G.sites.getD eRec.1 (0, 0)
    let vPt := G.sites.getD eRec.2.1 (0, 0)
    let d := triDirOf uPt vPt
    let dOpp := LatticeEmbedding.oppDir d
    (List.range eRec.2.2).attach.map fun ⟨idx, hidx⟩ =>
      have hidx_lt : idx < eRec.2.2 := List.mem_range.mp hidx
      have hmw : eRec.2.2 ≤ G.maxWeight := by
        unfold SourceGraph.maxWeight
        have hmem : eRec ∈ G.edges := List.getElem_mem e.isLt
        have hle : ∀ (l : List (ℕ × ℕ × ℕ)) (init : ℕ),
            init ≤ l.foldl (fun acc x => max acc x.2.2) init ∧
            ∀ x ∈ l, x.2.2 ≤ l.foldl (fun acc y => max acc y.2.2) init := by
          intro l
          induction l with
          | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
          | cons a tl ih =>
            intro init
            have h1 := ih (max init a.2.2)
            exact ⟨le_trans (le_max_left _ _) h1.1, fun x hx => by
              rcases List.mem_cons.mp hx with rfl | htl
              · exact le_trans (le_max_right _ _) h1.1
              · exact h1.2 x htl⟩
        exact (hle G.edges 0).2 eRec hmem
      have hd5 : d.val ≤ 5 := by have := d.isLt; omega
      have hdOpp5 : dOpp.val ≤ 5 := by have := dOpp.isLt; omega
      have hdq : d.val * q ≤ 5 * q := Nat.mul_le_mul_right q hd5
      have hdOq : dOpp.val * q ≤ 5 * q := Nat.mul_le_mul_right q hdOpp5
      (e,
       ⟨d.val * q + (6 + idx) - 5, by dsimp [s]; omega⟩,
       ⟨dOpp.val * q + (q - (6 + idx)) - 5, by dsimp [s]; omega⟩)
  let contactRecs : List (Fin G.edges.length × Fin s × Fin s) :=
    (List.finRange G.edges.length).flatMap mkRecs
  have hmkRecs_len : ∀ e, (mkRecs e).length = G.edges[e.val].2.2 := fun e => by
    simp [mkRecs]
  have hmkRecs_fst : ∀ e r, r ∈ mkRecs e → r.1 = e := fun e r hr => by
    dsimp only [mkRecs] at hr
    rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; rfl
  have hcr_len : contactRecs.length = G.totalWeight := by
    dsimp only [contactRecs, SourceGraph.totalWeight]
    rw [List.length_flatMap]
    have hmap : ((List.finRange G.edges.length).map fun e => (mkRecs e).length) =
        G.edges.map fun e => e.2.2 := by
      apply List.ext_getElem (by simp)
      intro i _ _; simp [hmkRecs_len]
    exact congrArg List.sum hmap
  let edgeOf : Fin G.totalWeight → Fin G.edges.length := fun c => (contactRecs[c.val]'(hcr_len.symm ▸ c.isLt)).1
  let pos_u : Fin G.totalWeight → Fin s := fun c => (contactRecs[c.val]'(hcr_len.symm ▸ c.isLt)).2.1
  let pos_v : Fin G.totalWeight → Fin s := fun c => (contactRecs[c.val]'(hcr_len.symm ▸ c.isLt)).2.2
  -- Verify `edgeOf` fiber cardinalities equal `k_wt e`:
  have hcount : ∀ e : Fin G.edges.length,
      (Finset.univ.filter fun c : Fin G.totalWeight => edgeOf c = e).card = k_wt e := by
    intro e
    have hcard_eq : (Finset.univ.filter fun c : Fin G.totalWeight => edgeOf c = e).card =
        (contactRecs.filter fun r => decide (r.1 = e)).length := by
      have h1 : (contactRecs.filter fun r => decide (r.1 = e)).length =
          ((List.finRange contactRecs.length).filter fun i => decide (contactRecs[i.val].1 = e)).length := by
        have hmap_idx : contactRecs = (List.finRange contactRecs.length).map fun i => contactRecs[i.val] :=
          (List.map_getElem_finRange contactRecs).symm
        conv_lhs => rw [hmap_idx, List.filter_map, List.length_map]
        rfl
      rw [h1]
      have hfin : (Finset.univ.filter fun c : Fin G.totalWeight => edgeOf c = e).card =
          (Finset.univ.filter fun i : Fin contactRecs.length => contactRecs[i.val].1 = e).card := by
        refine Finset.card_bij (fun c _ => (⟨c.val, hcr_len.symm ▸ c.isLt⟩ : Fin contactRecs.length))
          (fun c hc => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; exact hc)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i hi => ⟨⟨i.val, hcr_len ▸ i.isLt⟩, by simpa using hi, Fin.ext rfl⟩)
      rw [hfin]
      have hnd_fr : (List.finRange contactRecs.length).Nodup := List.nodup_finRange _
      rw [← List.toFinset_card_of_nodup (hnd_fr.filter _)]
      congr 1; ext i; simp
    rw [hcard_eq]
    dsimp only [contactRecs]
    rw [List.filter_flatMap, List.length_flatMap]
    have hmap_f : ((List.finRange G.edges.length).map fun e' =>
        ((mkRecs e').filter fun r => decide (r.1 = e)).length) =
        (List.finRange G.edges.length).map fun e' => if e' = e then k_wt e else 0 := by
      refine List.map_congr_left fun e' _ => ?_
      by_cases hee : e' = e
      · subst hee
        have hall : ∀ r ∈ mkRecs e', decide (r.1 = e') = true := fun r hr => by
          simp [hmkRecs_fst e' r hr]
        rw [List.filter_eq_self.mpr hall, hmkRecs_len]; simp [k_wt]
      · have hnone : ∀ r ∈ mkRecs e', decide (r.1 = e) = false := fun r hr => by
          simp [hmkRecs_fst e' r hr, hee]
        rw [List.filter_eq_nil_iff.mpr (fun r hr => by simp [hnone r hr])]; simp [hee]
    change (((List.finRange G.edges.length).map fun e' =>
        ((mkRecs e').filter fun r => decide (r.1 = e)).length).sum) = k_wt e
    rw [hmap_f, ← sum_fin_eq_list_sum]
    have hsum_eq : ∑ i : Fin ((List.finRange G.edges.length).map fun e' => if e' = e then k_wt e else 0).length,
        ((List.finRange G.edges.length).map fun e' => if e' = e then k_wt e else 0)[i.val] =
        ∑ j : Fin G.edges.length, if j = e then k_wt e else 0 := by
      refine fin_sum_eq_of_eq (by simp) _ _ fun i => by simp
    rw [hsum_eq]; simp
  -- Verify `coarseEdgesFlat G q` matches the three blocks (tile paths, tile links, contacts):
  have hcont_map : (G.edges.flatMap (sourceEdgeContacts G q)).map (fun e => (e.u, e.v, wireKindCode e.kind)) =
      contactRecs.map fun r => (outerIdx q (src_u r.1).val r.2.1.val, outerIdx q (src_v r.1).val r.2.2.val, 2) := by
    have hGe_fr : G.edges = (List.finRange G.edges.length).map fun e => G.edges[e.val] :=
      (List.map_getElem_finRange G.edges).symm
    conv_lhs => rw [hGe_fr]
    rw [List.flatMap_map, List.map_flatMap]
    dsimp only [contactRecs]
    rw [List.map_flatMap]
    refine List.flatMap_congr fun e _ => ?_
    unfold sourceEdgeContacts
    rw [List.map_map, List.map_map]
    have hrange_att : List.range G.edges[e.val].2.2 = (List.range G.edges[e.val].2.2).attach.map Subtype.val := by
      simp
    conv_lhs => rw [hrange_att, List.map_map]
    refine List.map_congr_left fun ⟨idx, hidx⟩ _ => rfl
  -- Degree bounds `1 ≤ centerDeg ≤ 3` for all path endpoints:
  have hdeg_le3 : ∀ v, centerDeg edges v ≤ 3 := fun v => by
    have hce : centerDeg edges v =
        (Finset.univ.filter fun i : Fin (coarseEdges G q).length =>
          (coarseEdges G q)[i.val].u = v ∨ (coarseEdges G q)[i.val].v = v).card := by
      unfold centerDeg edges coarseEdgesFlat
      rw [List.filter_map, List.length_map]
      have hmap_idx : coarseEdges G q = (List.finRange (coarseEdges G q).length).map fun i => (coarseEdges G q)[i.val] :=
        (List.map_getElem_finRange _).symm
      conv_lhs => rw [hmap_idx, List.filter_map, List.length_map]
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext i; simp [Function.comp_def]
    rw [hce]
    exact coarse_degree_le_three G hq v
  have hdeg_pos_of_mem : ∀ e ∈ edges, 1 ≤ centerDeg edges e.1 ∧ 1 ≤ centerDeg edges e.2.1 := by
    intro e he
    constructor
    · unfold centerDeg
      exact List.length_pos_iff_exists_mem.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp⟩⟩
    · unfold centerDeg
      exact List.length_pos_iff_exists_mem.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp⟩⟩
  have hpath_mem_out : ∀ (b : Fin nS) (i : Fin (s - 1)),
      (outerIdx q b.val i.val, outerIdx q b.val (i.val + 1), 0) ∈ edges := fun b i => by
    unfold edges coarseEdgesFlat coarseEdges
    rw [List.mem_map]
    refine ⟨⟨outerIdx q b.val i.val, outerIdx q b.val (i.val + 1), .path⟩, ?_, rfl⟩
    rw [List.mem_append]; left
    rw [List.mem_flatMap]
    refine ⟨b.val, List.mem_range.mpr b.isLt, ?_⟩
    unfold tileInternalEdges
    rw [List.mem_append, List.mem_append]; left; left
    rw [List.mem_map]; exact ⟨i.val, List.mem_range.mpr (by rw [hol]; exact i.isLt), rfl⟩
  have hpath_mem_in : ∀ (b : Fin nS) (j : Fin (s - 2)),
      (innerIdx q b.val j.val, innerIdx q b.val (j.val + 1), 0) ∈ edges := fun b j => by
    unfold edges coarseEdgesFlat coarseEdges
    rw [List.mem_map]
    refine ⟨⟨innerIdx q b.val j.val, innerIdx q b.val (j.val + 1), .path⟩, ?_, rfl⟩
    rw [List.mem_append]; left
    rw [List.mem_flatMap]
    refine ⟨b.val, List.mem_range.mpr b.isLt, ?_⟩
    unfold tileInternalEdges
    rw [List.mem_append, List.mem_append]; left; right
    rw [List.mem_map]; exact ⟨j.val, List.mem_range.mpr (by rw [hil]; exact j.isLt), rfl⟩
  -- Prove `F_sum_exact = 4 * E_paths_shift`:
  have hFsum_eq : ((edges.filter fun e => e.2.2 == 0).map fun e =>
      pathEs (centerDeg edges e.1) (centerDeg edges e.2.1) -
      pathEt (centerDeg edges e.1) (centerDeg edges e.2.1)).sum =
      4 * E_paths_shift s nS F_out F_in := by
    have hfilt : edges.filter (fun e => e.2.2 == 0) =
        (List.range nS).flatMap fun vIdx =>
          ((List.range (s - 1)).map fun i => (outerIdx q vIdx i, outerIdx q vIdx (i + 1), 0)) ++
          ((List.range (s - 2)).map fun j => (innerIdx q vIdx j, innerIdx q vIdx (j + 1), 0)) := by
      unfold edges coarseEdgesFlat coarseEdges
      rw [List.map_append, List.filter_append]
      have hcont0 : (((G.edges.flatMap (sourceEdgeContacts G q)).map fun e => (e.u, e.v, wireKindCode e.kind)).filter
          fun e => e.2.2 == 0) = [] := by
        rw [hcont_map, List.filter_eq_nil_iff]
        intro e he; rcases List.mem_map.mp he with ⟨_, _, rfl⟩; simp
      rw [hcont0, List.append_nil, List.map_flatMap, List.filter_flatMap]
      refine List.flatMap_congr fun vIdx _ => ?_
      unfold tileInternalEdges
      simp [wireKindCode, hol, hil, List.map_append, List.filter_append, List.map_map, Function.comp_def]
      have h1 : ∀ (l : List ℕ) (g : ℕ → ℕ × ℕ),
          (l.map fun i => (g i).1).length = l.length := fun _ _ => List.length_map _
      have hf0 : ∀ (l : List ℕ) (f : ℕ → ℕ × ℕ),
          (l.map fun i => ((f i).1, (f i).2, 0)).filter (fun e => e.2.2 == 0) =
          l.map fun i => ((f i).1, (f i).2, 0) := fun l f => by
        rw [List.filter_eq_self]; intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; simp
      have hs2_eq : s - 1 - 1 = s - 2 := by omega
      rw [hs2_eq]
      rw [hf0 (List.range (s - 1)) (fun i => (outerIdx q vIdx i, outerIdx q vIdx (i + 1))),
          hf0 (List.range (s - 2)) (fun j => (innerIdx q vIdx j, innerIdx q vIdx (j + 1)))]
    rw [hfilt, List.map_flatMap]
    have hsum_flat : ∀ (l : List ℕ) (g : ℕ → List ℝ), (l.flatMap g).sum = (l.map fun x => (g x).sum).sum := by
      intro l g; induction l with
      | nil => simp
      | cons a tl ih => simp [List.sum_append, ih]
    have hsum_range : ∀ (m : ℕ) (f : ℕ → ℝ), ((List.range m).map f).sum = ∑ i : Fin m, f i.val := by
      intro m f
      rw [← sum_fin_eq_list_sum ((List.range m).map f)]
      exact fin_sum_eq_of_eq (by simp) _ _ fun i => by simp
    rw [hsum_flat]
    unfold E_paths_shift E_tile_shift
    rw [Finset.mul_sum, ← hsum_range nS (fun vIdx => 4 * ((∑ i : Fin (s - 1),
        (pathEs (centerDeg edges (outerIdx q vIdx i.val)) (centerDeg edges (outerIdx q vIdx (i.val + 1))) -
         pathEt (centerDeg edges (outerIdx q vIdx i.val)) (centerDeg edges (outerIdx q vIdx (i.val + 1)))) / 4) +
      ∑ j : Fin (s - 2),
        (pathEs (centerDeg edges (innerIdx q vIdx j.val)) (centerDeg edges (innerIdx q vIdx (j.val + 1))) -
         pathEt (centerDeg edges (innerIdx q vIdx j.val)) (centerDeg edges (innerIdx q vIdx (j.val + 1)))) / 4))]
    congr 1
    refine List.map_congr_left fun vIdx hv => ?_
    have hv' : vIdx < nS := List.mem_range.mp hv
    rw [List.map_append, List.sum_append, List.map_map, List.map_map,
      hsum_range (s - 1), hsum_range (s - 2)]
    dsimp only [Function.comp_def, F_out, F_in]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
  -- Helper for `embedOp` on `H_path` and `spinDot`:
  have hspin_cast : ∀ (a b : Fin (nS * tileSize q)) (r c : Fin (2 ^ (nS * tileSize q))),
      spinDot (nS * tileSize q) a b r c =
      spinDot ((2 * s - 1) * nS) ⟨a.val, hN_eq ▸ a.isLt⟩ ⟨b.val, hN_eq ▸ b.isLt⟩
        ⟨r.val, by rw [← hN_eq]; exact r.isLt⟩ ⟨c.val, by rw [← hN_eq]; exact c.isLt⟩ := by
    have haux : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (a b : Fin n₁) (r c : Fin (2 ^ n₁)),
        spinDot n₁ a b r c =
        spinDot n₂ ⟨a.val, h ▸ a.isLt⟩ ⟨b.val, h ▸ b.isLt⟩
          ⟨r.val, by rw [← h]; exact r.isLt⟩ ⟨c.val, by rw [← h]; exact c.isLt⟩ := by
      intro n₁ n₂ h a b r c; subst h; rfl
    exact fun a b r c => haux hN_eq a b r c
  -- Exact `groundEnergy` equality via `groundEnergy_eq_of_cast`:
  have hGE_eq : groundEnergy (coarseEffectiveHam G q pathEs pathEt linkEs linkEt contEs contEt) =
      groundEnergy (H_centers s hs nS G.totalWeight F_out F_in J_val W_val
        (fun c => src_u (edgeOf c)) (fun c => src_v (edgeOf c)) pos_u pos_v) := by
    refine groundEnergy_eq_of_cast hN_eq _ _ fun r c => ?_
    set r' : Fin (2 ^ ((2 * s - 1) * nS)) := ⟨r.val, by rw [← hN_eq]; exact r.isLt⟩
    set c' : Fin (2 ^ ((2 * s - 1) * nS)) := ⟨c.val, by rw [← hN_eq]; exact c.isLt⟩
    have hmat_sum : ∀ (l : List (Matrix (Fin (2 ^ (nS * tileSize q))) (Fin (2 ^ (nS * tileSize q))) ℂ)),
        l.sum r c = (l.map fun M => M r c).sum := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih => simp [Matrix.add_apply, ih]
    have hsum_flatC : ∀ (l : List ℕ) (g : ℕ → List ℂ),
        (l.flatMap g).sum = (l.map fun x => (g x).sum).sum := by
      intro l g; induction l with
      | nil => simp
      | cons a tl ih => simp [List.sum_append, ih]
    have hsum_rangeC : ∀ (m : ℕ) (f : ℕ → ℂ), ((List.range m).map f).sum = ∑ i : Fin m, f i.val := by
      intro m f
      rw [← sum_fin_eq_list_sum ((List.range m).map f)]
      exact fin_sum_eq_of_eq (by simp) _ _ fun i => by simp
    -- Unfold `coarseEffectiveHam` and split along `coarseEdges = tileInternal ++ contacts`:
    let sd (a b : Fin (nS * tileSize q)) : ℂ := spinDot (nS * tileSize q) a b r c
    let sd' (a b : Fin ((2 * s - 1) * nS)) : ℂ := spinDot ((2 * s - 1) * nS) a b r' c'
    have hsd_cast : ∀ a b : Fin (nS * tileSize q),
        sd a b = sd' ⟨a.val, hN_eq ▸ a.isLt⟩ ⟨b.val, hN_eq ▸ b.isLt⟩ := fun a b => hspin_cast a b r c
    have hsd'_comm : ∀ a b : Fin ((2 * s - 1) * nS), sd' a b = sd' b a := fun a b => by
      dsimp only [sd']; rw [spinDot_comm]
    unfold coarseEffectiveHam
    dsimp only
    rw [mat_list_map_sum_apply]
    simp_rw [mat_dite_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    change ((coarseEdgesFlat G q).map fun e =>
      if h : e.1 < nS * tileSize q ∧ e.2.1 < nS * tileSize q then
        (((if e.2.2 = 0 then pathEt (centerDeg edges e.1) (centerDeg edges e.2.1) -
              pathEs (centerDeg edges e.1) (centerDeg edges e.2.1)
           else if e.2.2 = 1 then linkEt - linkEs else contEt - contEs : ℝ) : ℂ) *
          sd ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩) else 0).sum = _
    unfold coarseEdgesFlat coarseEdges
    rw [List.map_append, List.map_append, List.sum_append]
    -- Part A: tile-internal edges (outer paths + inner paths + link)
    let rhsA : ℂ := (H_paths_all s hs nS F_out F_in + H_links_all s hs nS J_val) r' c'
    have hpartA : ((((List.range nS).flatMap (tileInternalEdges q)).map fun e => (e.u, e.v, wireKindCode e.kind)).map fun e =>
        if h : e.1 < nS * tileSize q ∧ e.2.1 < nS * tileSize q then
          (((if e.2.2 = 0 then pathEt (centerDeg edges e.1) (centerDeg edges e.2.1) -
                pathEs (centerDeg edges e.1) (centerDeg edges e.2.1)
             else if e.2.2 = 1 then linkEt - linkEs else contEt - contEs : ℝ) : ℂ) *
            sd ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩) else 0).sum = rhsA := by
      rw [List.map_flatMap, List.map_flatMap, hsum_flatC, hsum_rangeC nS]
      have hrhsA : rhsA = ∑ b : Fin nS,
          ((embedOp (blockEmb (2 * s - 1) nS b) (H_tile_path s hs (F_out b) (F_in b))) r' c' +
            (((J_val : ℝ) : ℂ) * sd' (tileOuterSite s hs nS b ⟨0, by omega⟩) (tileInnerSite s hs nS b ⟨0, by omega⟩))) := by
        dsimp only [rhsA, H_paths_all, H_links_all, sd']
        rw [Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Matrix.smul_apply, smul_eq_mul]
      rw [hrhsA]
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold tileInternalEdges
      rw [List.map_append, List.map_append, List.map_append, List.map_append,
        List.sum_append, List.sum_append]
      -- Simplify each of the 3 pieces for tile `b`:
      have htile_paths : (embedOp (blockEmb (2 * s - 1) nS b) (H_tile_path s hs (F_out b) (F_in b))) r' c' =
          (∑ i : Fin (s - 1), (((-F_out b i : ℝ) : ℂ) *
            sd' (tileOuterSite s hs nS b ⟨i.val, by omega⟩)
              (tileOuterSite s hs nS b ⟨i.val + 1, by omega⟩))) +
          (∑ j : Fin (s - 2), (((-F_in b j : ℝ) : ℂ) *
            sd' (tileInnerSite s hs nS b ⟨j.val, by omega⟩)
              (tileInnerSite s hs nS b ⟨j.val + 1, by omega⟩))) := by
        unfold H_tile_path H_path
        rw [embedOp_add]
        simp_rw [embedOp_sum_local, embedOp_smul, embedOp_spinDot]
        simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rfl
      rw [add_assoc, htile_paths, add_assoc]
      congr 1
      · -- Outer path of tile `b`:
        rw [List.map_map, List.map_map, hol, hsum_rangeC (s - 1)]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [Function.comp_def, wireKindCode]
        have hu_lt : outerIdx q b.val i.val < nS * tileSize q := by
          rw [hN_eq, ← houter_val b ⟨i.val, by omega⟩]; exact (tileOuterSite s hs nS b ⟨i.val, by omega⟩).isLt
        have hv_lt : outerIdx q b.val (i.val + 1) < nS * tileSize q := by
          rw [hN_eq, ← houter_val b ⟨i.val + 1, by omega⟩]; exact (tileOuterSite s hs nS b ⟨i.val + 1, by omega⟩).isLt
        rw [dite_eq_left ⟨hu_lt, hv_lt⟩]
        simp only [↓reduceIte]
        rw [hsd_cast]
        have h1 : (⟨outerIdx q b.val i.val, hN_eq ▸ hu_lt⟩ : Fin ((2 * s - 1) * nS)) =
            tileOuterSite s hs nS b ⟨i.val, by omega⟩ := Fin.ext (houter_val b ⟨i.val, by omega⟩).symm
        have h2 : (⟨outerIdx q b.val (i.val + 1), hN_eq ▸ hv_lt⟩ : Fin ((2 * s - 1) * nS)) =
            tileOuterSite s hs nS b ⟨i.val + 1, by omega⟩ := Fin.ext (houter_val b ⟨i.val + 1, by omega⟩).symm
        rw [h1, h2]
        congr 1; dsimp [F_out]; push_cast; ring
      · congr 1
        · -- Inner path of tile `b`:
          have hs2_eq : s - 1 - 1 = s - 2 := by omega
          rw [List.map_map, List.map_map, hil, hs2_eq, hsum_rangeC (s - 2)]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [Function.comp_def, wireKindCode]
          have hu_lt : innerIdx q b.val j.val < nS * tileSize q := by
            rw [hN_eq, ← hinner_val b ⟨j.val, by omega⟩]; exact (tileInnerSite s hs nS b ⟨j.val, by omega⟩).isLt
          have hv_lt : innerIdx q b.val (j.val + 1) < nS * tileSize q := by
            rw [hN_eq, ← hinner_val b ⟨j.val + 1, by omega⟩]; exact (tileInnerSite s hs nS b ⟨j.val + 1, by omega⟩).isLt
          rw [dite_eq_left ⟨hu_lt, hv_lt⟩]
          simp only [↓reduceIte]
          rw [hsd_cast]
          have h1 : (⟨innerIdx q b.val j.val, hN_eq ▸ hu_lt⟩ : Fin ((2 * s - 1) * nS)) =
              tileInnerSite s hs nS b ⟨j.val, by omega⟩ := Fin.ext (hinner_val b ⟨j.val, by omega⟩).symm
          have h2 : (⟨innerIdx q b.val (j.val + 1), hN_eq ▸ hv_lt⟩ : Fin ((2 * s - 1) * nS)) =
              tileInnerSite s hs nS b ⟨j.val + 1, by omega⟩ := Fin.ext (hinner_val b ⟨j.val + 1, by omega⟩).symm
          rw [h1, h2]
          congr 1; dsimp [F_in]; push_cast; ring
        · -- Orange link of tile `b` (`innerIdx 0` to `outerIdx 0`, symmetric via `hsd'_comm`!):
          simp only [List.map_singleton, List.sum_singleton, wireKindCode]
          have hu_lt : innerIdx q b.val 0 < nS * tileSize q := by
            rw [hN_eq, ← hinner_val b ⟨0, by omega⟩]; exact (tileInnerSite s hs nS b ⟨0, by omega⟩).isLt
          have hv_lt : outerIdx q b.val 0 < nS * tileSize q := by
            rw [hN_eq, ← houter_val b ⟨0, by omega⟩]; exact (tileOuterSite s hs nS b ⟨0, by omega⟩).isLt
          rw [dite_eq_left ⟨hu_lt, hv_lt⟩]
          simp only [one_ne_zero, ↓reduceIte]
          rw [hsd_cast]
          have h1 : (⟨innerIdx q b.val 0, hN_eq ▸ hu_lt⟩ : Fin ((2 * s - 1) * nS)) =
              tileInnerSite s hs nS b ⟨0, by omega⟩ := Fin.ext (hinner_val b ⟨0, by omega⟩).symm
          have h2 : (⟨outerIdx q b.val 0, hN_eq ▸ hv_lt⟩ : Fin ((2 * s - 1) * nS)) =
              tileOuterSite s hs nS b ⟨0, by omega⟩ := Fin.ext (houter_val b ⟨0, by omega⟩).symm
          rw [h1, h2, hsd'_comm]
    -- Part B: contact edges
    have hpartB : ((((G.edges.flatMap (sourceEdgeContacts G q)).map fun e => (e.u, e.v, wireKindCode e.kind)).map fun e =>
        if h : e.1 < nS * tileSize q ∧ e.2.1 < nS * tileSize q then
          (((if e.2.2 = 0 then pathEt (centerDeg edges e.1) (centerDeg edges e.2.1) -
                pathEs (centerDeg edges e.1) (centerDeg edges e.2.1)
             else if e.2.2 = 1 then linkEt - linkEs else contEt - contEs : ℝ) : ℂ) *
            sd ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩) else 0).sum) =
        (H_contact_all s hs nS G.totalWeight W_val (fun x => src_u (edgeOf x)) (fun x => src_v (edgeOf x)) pos_u pos_v) r' c' := by
      rw [hcont_map, List.map_map]
      rw [← sum_fin_eq_list_sum]
      unfold H_contact_all
      rw [Matrix.sum_apply]
      refine fin_sum_eq_of_eq (by rw [List.length_map, hcr_len]) _ _ fun x => ?_
      have hx_lt : x.val < G.totalWeight := by rw [← hcr_len]; simpa [List.length_map] using x.isLt
      simp only [List.getElem_map, Function.comp_def]
      have hu_lt : outerIdx q (src_u (edgeOf ⟨x.val, hx_lt⟩)).val (pos_u ⟨x.val, hx_lt⟩).val < nS * tileSize q :=
        calc outerIdx q (src_u (edgeOf ⟨x.val, hx_lt⟩)).val (pos_u ⟨x.val, hx_lt⟩).val
            = (tileOuterSite s hs nS (src_u (edgeOf ⟨x.val, hx_lt⟩)) (pos_u ⟨x.val, hx_lt⟩)).val := (houter_val _ _).symm
          _ < (2 * s - 1) * nS := (tileOuterSite s hs nS _ _).isLt
          _ = nS * tileSize q := hN_eq.symm
      have hv_lt : outerIdx q (src_v (edgeOf ⟨x.val, hx_lt⟩)).val (pos_v ⟨x.val, hx_lt⟩).val < nS * tileSize q :=
        calc outerIdx q (src_v (edgeOf ⟨x.val, hx_lt⟩)).val (pos_v ⟨x.val, hx_lt⟩).val
            = (tileOuterSite s hs nS (src_v (edgeOf ⟨x.val, hx_lt⟩)) (pos_v ⟨x.val, hx_lt⟩)).val := (houter_val _ _).symm
          _ < (2 * s - 1) * nS := (tileOuterSite s hs nS _ _).isLt
          _ = nS * tileSize q := hN_eq.symm
      change (if h : outerIdx q (src_u (edgeOf ⟨x.val, hx_lt⟩)).val (pos_u ⟨x.val, hx_lt⟩).val < nS * tileSize q ∧
          outerIdx q (src_v (edgeOf ⟨x.val, hx_lt⟩)).val (pos_v ⟨x.val, hx_lt⟩).val < nS * tileSize q then _ else 0) = _
      rw [dite_eq_left ⟨hu_lt, hv_lt⟩]
      simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
      rw [hsd_cast]
      have h1 : (⟨outerIdx q (src_u (edgeOf ⟨x.val, hx_lt⟩)).val (pos_u ⟨x.val, hx_lt⟩).val, hN_eq ▸ hu_lt⟩ : Fin ((2 * s - 1) * nS)) =
          tileOuterSite s hs nS (src_u (edgeOf ⟨x.val, hx_lt⟩)) (pos_u ⟨x.val, hx_lt⟩) := Fin.ext (houter_val _ _).symm
      have h2 : (⟨outerIdx q (src_v (edgeOf ⟨x.val, hx_lt⟩)).val (pos_v ⟨x.val, hx_lt⟩).val, hN_eq ▸ hv_lt⟩ : Fin ((2 * s - 1) * nS)) =
          tileOuterSite s hs nS (src_v (edgeOf ⟨x.val, hx_lt⟩)) (pos_v ⟨x.val, hx_lt⟩) := Fin.ext (houter_val _ _).symm
      rw [h1, h2]
    rw [hpartA, hpartB, ← Matrix.add_apply]
    rfl
  refine ⟨edgeOf, pos_u, pos_v, hcount, hGE_eq, hFsum_eq, ?_, ?_⟩
  · intro b i
    have h1 := hdeg_pos_of_mem _ (hpath_mem_out b i)
    exact ⟨h1.1, hdeg_le3 _, h1.2, hdeg_le3 _⟩
  · intro b j
    have h1 := hdeg_pos_of_mem _ (hpath_mem_in b j)
    exact ⟨h1.1, hdeg_le3 _, h1.2, hdeg_le3 _⟩

/-! ## Section 4: End-to-End 4-Stage `PolyTimeComputable` Pipeline & Analytical Soundness Bridge -/

/-- **End-to-End 4-Stage Degree-3 Diamond-Wires Reduction (`dwReduceFn`)**:
    Composes Stage 1 (`dwEmbedFn`), Stage 2A (`dwJobsStageFn`), Stage 2B (`dwRunStageFn`),
    and Stage 3 (`routingStage3Fn`) to map raw weighted triangular-lattice Heisenberg instances
    to unary-encoded unit-weight degree-3 induced triangular-lattice instances. -/
def dwReduceFn (params : DWCompileParams) (C_w D_w C_ab D_ab : ℕ)
    (c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv : ℕ) : Str → Str :=
  routingStage3Fn ∘
    dwRunStageFn c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv ∘
    dwJobsStageFn c_t_g c_t0_g k_cut ∘
    dwEmbedFn params C_w D_w C_ab D_ab

/-- **Unconditional Polynomial-Time Computability (`dwReduceFn_polyTimeComputable`)**:
    For EVERY choice of compile-time parameters, `dwReduceFn` is genuinely
    `QAlgorithms.Complexity.PolyTimeComputable` (`Turing.TM2ComputableInPolyTime`)! -/
theorem dwReduceFn_polyTimeComputable (params : DWCompileParams) (C_w D_w C_ab D_ab : ℕ)
    (c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv : ℕ) :
    PolyTimeComputable
      (dwReduceFn params C_w D_w C_ab D_ab c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv) :=
  polyTimeComputable_comp
    (polyTimeComputable_comp
      (polyTimeComputable_comp
        (dwEmbedFn_polyTimeComputable params C_w D_w C_ab D_ab)
        (dwJobsStageFn_polyTimeComputable c_t_g c_t0_g k_cut))
      (dwRunStageFn_polyTimeComputable c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv))
    routingStage3Fn_polyTimeComputable

private lemma nat_log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right h

/-- Guard inequality: `dwParamT params N K_tot ≤ dwGuardT (params.c_t + 1) (max 12 (params.c_t * 2 + params.c_t0)) bOut`
    whenever `N ≤ bOut` and `K_tot ≤ 3 * bOut`! -/
lemma dwParamT_le_dwGuardT (params : DWCompileParams) {N K_tot bOut : ℕ}
    (hN : N ≤ bOut) (hK : K_tot ≤ 3 * bOut) :
    dwParamT params N K_tot ≤ dwGuardT (params.c_t + 1) (max 12 (params.c_t * 2 + params.c_t0)) bOut := by
  unfold dwParamT dwGuardT
  have hsum : N + K_tot + 2 ≤ 4 * (bOut + 2) := by omega
  have hlog : Nat.log2 (N + K_tot + 2) ≤ Nat.log2 (bOut + 2) + 2 := by
    calc Nat.log2 (N + K_tot + 2)
        ≤ Nat.log2 (4 * (bOut + 2)) := nat_log2_mono hsum
      _ = Nat.log2 (bOut + 2) + 2 := by
          have h2 : 4 * (bOut + 2) = 2 * (2 * (bOut + 2)) := by ring
          rw [h2, Nat.log2_two_mul (by omega), Nat.log2_two_mul (by omega)]
  have hmul : params.c_t * (Nat.log2 (N + K_tot + 2) + 1) ≤
      params.c_t * (Nat.log2 (bOut + 2) + 1) + params.c_t * 2 := by
    calc params.c_t * (Nat.log2 (N + K_tot + 2) + 1)
        ≤ params.c_t * ((Nat.log2 (bOut + 2) + 1) + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = params.c_t * (Nat.log2 (bOut + 2) + 1) + params.c_t * 2 := Nat.mul_add _ _ _
  have hle1 : params.c_t * (Nat.log2 (bOut + 2) + 1) ≤ (params.c_t + 1) * (Nat.log2 (bOut + 2) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- **Exact Syntactic Output Theorem (`dwReduceFn_on_raw_eq`)**:
    Composes Stages 1, 2A, 2B, and 3 on ANY well-formed polynomial-capped input to show
    exact string equality with `encodeRawTriInstance ⟨shiftPointsToNat net.allSites, ...⟩`! -/
theorem dwReduceFn_on_raw_eq (params : DWCompileParams) (C_w D_w C_ab D_ab : ℕ)
    (c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv : ℕ)
    (hg : 1 ≤ g_inv)
    (hctg : params.c_t + 1 ≤ c_t_g)
    (hct0g : max 12 (params.c_t * 2 + params.c_t0) ≤ c_t0_g)
    (sites : List Point) (weights : List (ℕ × ℕ × ℕ)) (α β : ℤ)
    (hnS : 1 ≤ sites.length)
    (hnd : sites.Nodup)
    (hws : ∀ e ∈ weights, e.1 < sites.length ∧ e.2.1 < sites.length ∧ 0 < e.2.2 ∧
      ∀ (hu : e.1 < sites.length) (hv : e.2.1 < sites.length),
        triAdj (sites[e.1]'hu) (sites[e.2.1]'hv))
    (hwcap : ((sec8CoalesceWeights sites.length weights).foldl (fun acc e => max acc e.2.2) 1) ≤
      C_w * (sites.length + weights.length + 1) ^ D_w)
    (haZ_cap : zEnc α ≤ C_ab * (sites.length + 1) ^ D_ab)
    (hbZ_cap : zEnc β ≤ C_ab * (sites.length + 1) ^ D_ab) :
    let G := sourceGraphOfRaw sites weights hnd hws
    let q := 12 + G.maxWeight
    let N := sites.length * tileSize q
    let t := dwParamT params N G.totalWeight
    let h := dwParamH params t
    let net := embedNetwork G q t h
    let B_acc := dwParamBAcc c_B c_B0 N (zEnc α) (zEnc β)
    let B_denom := dwParamBDenom c_den c_den0 N
    let out := dwEvalNet sites.length q t h α β (coarseEdgesFlat G q) k_cut B_acc g_inv B_denom
    dwReduceFn params C_w D_w C_ab D_ab c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv
      (encNatList ([sites.length, weights.length, zEnc α, zEnc β] ++
        (sites.flatMap fun p => [zEnc p.1, zEnc p.2]) ++
        (weights.flatMap fun e => [e.1, e.2.1, e.2.2]))) =
      encodeRawTriInstance ⟨shiftPointsToNat net.allSites, out.aSign, out.aNum, out.bSign, out.bNum, out.denom⟩ := by
  intro G q N t h net B_acc B_denom out
  obtain ⟨hS1, hq, ht, hh, _, hpts_len, hpts_bd, hα_le, hβ_le⟩ :=
    dwEmbedFn_spec params C_w D_w C_ab D_ab sites weights α β hnS hnd hws hwcap haZ_cap hbZ_cap
  change 12 + G.maxWeight ≤ q at hq
  change 12 ≤ t at ht
  change 3 * h ≤ t - 2 at hh
  set bIn := dwEmbedBudget sites.length q t net.allSites.length (zEnc α) (zEnc β)
  change net.allSites.length ≤ bIn at hpts_len
  have hspec := embedNetwork_spec G hq ht hh
  dsimp only at hspec
  have hN_le : N ≤ bIn := by
    have h1 : N ≤ net.allSites.length := by
      have hlen : net.allSites.length = G.sites.length * (12 * q - 11) + 4 * net.totalDiamonds :=
        hspec.2.2.2.2.2.1
      have hts : tileSize q = 12 * q - 11 := rfl
      have hGs : G.sites.length = sites.length := (compressPoints_spec sites).1
      have hN_def : N = sites.length * tileSize q := rfl
      rw [hN_def, hts, ← hGs]; omega
    exact le_trans h1 hpts_len
  -- Bound `G.totalWeight ≤ 3 * N` and `(coarseEdgesFlat G q).length ≤ 3 * N`:
  have hE_valid : ∀ e ∈ coarseEdgesFlat G q,
      e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3 := by
    intro e he
    rcases List.mem_map.mp he with ⟨ce, hce, rfl⟩
    have hv := coarseEdges_valid G hq ce hce
    have hcl : (coarseCenters G q).length = N := by
      have hGs : G.sites.length = sites.length := (compressPoints_spec sites).1
      rw [coarseCenters_length, hGs]; rfl
    refine ⟨hcl ▸ hv.1, hcl ▸ hv.2.1, hv.2.2.1, by cases ce.kind <;> simp [wireKindCode]⟩
  have hdeg : ∀ v < N, centerDeg (coarseEdgesFlat G q) v ≤ 3 := fun v _ => by
    have hce : centerDeg (coarseEdgesFlat G q) v =
        (Finset.univ.filter fun i : Fin (coarseEdges G q).length =>
          (coarseEdges G q)[i.val].u = v ∨ (coarseEdges G q)[i.val].v = v).card := by
      unfold centerDeg coarseEdgesFlat
      rw [List.filter_map, List.length_map]
      have hmap_idx : coarseEdges G q = (List.finRange (coarseEdges G q).length).map fun i => (coarseEdges G q)[i.val] :=
        (List.map_getElem_finRange _).symm
      conv_lhs => rw [hmap_idx, List.filter_map, List.length_map]
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext i; simp [Function.comp_def]
    rw [hce]
    exact coarse_degree_le_three G hq v
  have hE_le : (coarseEdgesFlat G q).length ≤ 3 * N := by
    have hsum : (coarseEdgesFlat G q).length ≤ ∑ v ∈ Finset.range N, centerDeg (coarseEdgesFlat G q) v := by
      have hle_per : ∀ (es : List (ℕ × ℕ × ℕ)),
          (∀ e ∈ es, e.1 < N) → es.length ≤ ∑ v ∈ Finset.range N, (es.filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length := by
        intro es hes
        induction es with
        | nil => simp
        | cons a tl ih =>
          have ha : a.1 < N := hes a List.mem_cons_self
          have htl := ih (fun e he => hes e (List.mem_cons_of_mem _ he))
          simp only [List.length_cons, List.filter_cons]
          have hstep : ∑ v ∈ Finset.range N,
              (if decide (a.1 = v ∨ a.2.1 = v) = true then a :: tl.filter (fun e => decide (e.1 = v ∨ e.2.1 = v))
               else tl.filter (fun e => decide (e.1 = v ∨ e.2.1 = v))).length ≥
              1 + ∑ v ∈ Finset.range N, (tl.filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length := by
            have hpoint : ∀ v ∈ Finset.range N,
                (if decide (a.1 = v ∨ a.2.1 = v) = true then a :: tl.filter (fun e => decide (e.1 = v ∨ e.2.1 = v))
                 else tl.filter (fun e => decide (e.1 = v ∨ e.2.1 = v))).length =
                (if a.1 = v ∨ a.2.1 = v then 1 else 0) +
                  (tl.filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length := fun v _ => by
              split_ifs with h1 h2 <;> simp_all; omega
            rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]
            have h1 : 1 ≤ ∑ v ∈ Finset.range N, if a.1 = v ∨ a.2.1 = v then 1 else 0 := by
              have hm : a.1 ∈ Finset.range N := Finset.mem_range.mpr ha
              calc 1 = (if a.1 = a.1 ∨ a.2.1 = a.1 then 1 else 0) := by simp
                _ ≤ ∑ v ∈ Finset.range N, if a.1 = v ∨ a.2.1 = v then 1 else 0 :=
                    Finset.single_le_sum (f := fun v => if a.1 = v ∨ a.2.1 = v then 1 else 0)
                      (fun _ _ => Nat.zero_le _) hm
            omega
          omega
      exact hle_per (coarseEdgesFlat G q) (fun e he => (hE_valid e he).1)
    calc (coarseEdgesFlat G q).length
        ≤ ∑ v ∈ Finset.range N, centerDeg (coarseEdgesFlat G q) v := hsum
      _ ≤ ∑ _v ∈ Finset.range N, 3 := Finset.sum_le_sum fun v hv => hdeg v (Finset.mem_range.mp hv)
      _ = 3 * N := by simp [mul_comm]
  have hK_le : G.totalWeight ≤ 3 * bIn := by
    have hlen_ce : (coarseEdgesFlat G q).length = G.sites.length * (12 * q - 12) + G.totalWeight := by
      unfold coarseEdgesFlat; rw [List.length_map, coarseEdges_length G (by omega)]
    omega
  have ht_guard : t ≤ dwGuardT c_t_g c_t0_g bIn := by
    have h1 := dwParamT_le_dwGuardT params hN_le hK_le
    have h2 : dwGuardT (params.c_t + 1) (max 12 (params.c_t * 2 + params.c_t0)) bIn ≤
        dwGuardT c_t_g c_t0_g bIn := by
      unfold dwGuardT
      have := Nat.mul_le_mul_right (Nat.log2 (bIn + 2) + 1) hctg
      omega
    exact le_trans h1 h2
  have hpack_eq : packDWEmbedPayload sites.length q t h (zEnc α) (zEnc β) (coarseEdges G q) net.allSites =
      [sites.length, q, t, h, zEnc α, zEnc β, N, (coarseEdgesFlat G q).length, net.allSites.length] ++
      ((coarseEdgesFlat G q).flatMap fun e => [e.1, e.2.1, e.2.2]) ++
      (net.allSites.flatMap fun p => [zEnc p.1, zEnc p.2]) := by
    unfold packDWEmbedPayload coarseEdgesFlat
    simp only [List.length_map, List.flatMap_map]
    rfl
  obtain ⟨bJobs, payloadJobs, hS2A, hS2B, ha_le, hb_le, hd_le, hn_le, hpts_fin⟩ :=
    dwRunStageRaw_comp_dwJobsStageRaw (c_t_g := c_t_g) (c_t0_g := c_t0_g) (k_cut := k_cut)
      (c_B := c_B) (c_B0 := c_B0) (c_den := c_den) (c_den0 := c_den0) (g_inv := g_inv)
      (bIn := bIn) (nS := sites.length) (q := q) (t := t) (h := h) (α := α) (β := β)
      (edges := coarseEdgesFlat G q) (pts := net.allSites)
      hg hnS (by omega) ht (by omega) ht_guard hN_le hE_le hpts_len hα_le hβ_le hE_valid hdeg hpts_bd
  -- Compose all 4 string-level stages:
  unfold dwReduceFn
  simp only [Function.comp_apply]
  rw [hS1, hpack_eq]
  unfold dwJobsStageFn liftBudgetListFn
  rw [decBudgetList_encBudgetList]
  dsimp only
  rw [hS2A]
  unfold dwRunStageFn liftBudgetListFn
  rw [decBudgetList_encBudgetList]
  dsimp only
  rw [hS2B]
  unfold routingStage3Fn
  rw [decBudgetList_encBudgetList]
  exact stage3Spec_packStage3Payload _ out.aSign out.aNum out.bSign out.bNum out.denom net.allSites
    ha_le hb_le hd_le hn_le hpts_fin

/-- **Analytical Bridge Interface (`DWAnalyticalBridge`)**:
    Captures the exact quantitative output of `NetworkAdditivity.lean` (Sections 4–6 of
    the paper) needed to make `dwReduceFn` an unconditional YES/NO QMA-hardness reduction.
    Will be discharged unconditionally by `NetworkAdditivity.lean` with ZERO sorry/axioms. -/
structure DWAnalyticalBridge where
  params : DWCompileParams
  c_t_g : ℕ
  c_t0_g : ℕ
  k_cut : ℕ
  c_B : ℕ
  c_B0 : ℕ
  c_den : ℕ
  c_den0 : ℕ
  g_inv : ℕ
  hg : 1 ≤ g_inv
  hctg : params.c_t + 1 ≤ c_t_g
  hct0g : max 12 (params.c_t * 2 + params.c_t0) ≤ c_t0_g
  /-- For every valid source graph `G` (`|V(G)| ≥ 1`) and integer thresholds `α, β` with `α + 4 ≤ β`,
      all 11 isolated pair energies, `CompSpectralSpec` bounds, PathEncoding perturbation hierarchy,
      network additivity error, and rounding accuracy hold simultaneously! -/
  network_sound : ∀ (G : SourceGraph) (hnS : 1 ≤ G.sites.length) (α β : ℤ) (hgap4 : α + 4 ≤ β),
    let q := 12 + G.maxWeight
    let N := G.sites.length * tileSize q
    let s := 6 * q - 5
    let t := dwParamT params N G.totalWeight
    let h := dwParamH params t
    let L := 8 * t + 2
    let edges := coarseEdgesFlat G q
    let lenEdges := attachWireLens L h edges
    let B_acc := dwParamBAcc c_B c_B0 N (zEnc α) (zEnc β)
    let B_denom := dwParamBDenom c_den c_den0 N
    have hq : 12 + G.maxWeight ≤ q := le_rfl
    have ht : 12 ≤ t := dwParamT_ge_twelve params N G.totalWeight
    have hh : 3 * h ≤ t - 2 := three_mul_dwParamH_le params ht
    have hvalid_e : ∀ e ∈ edges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3 := by
      intro e he
      rcases List.mem_map.mp he with ⟨ce, hce, rfl⟩
      have hv := coarseEdges_valid G hq ce hce
      have hcl : (coarseCenters G q).length = N := by
        rw [coarseCenters_length]; rfl
      exact ⟨hcl ▸ hv.1, hcl ▸ hv.2.1, hv.2.2.1, by cases ce.kind <;> simp [wireKindCode]⟩
    have hvalid_len : ∀ e ∈ lenEdges, e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2 := by
      intro e he
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      exact ⟨(hvalid_e e0 he0).2.2.1, (wireLenOfKind_bounds L h e0.2.2 (by dsimp [L]; omega)).1⟩
    ∃ (pathEs pathEt : ℕ → ℕ → ℝ) (linkEs linkEt contEs contEt : ℝ)
      (z_star E0_star : ℕ → ℝ) (z_sub E0_sub : List ℕ → ℕ → ℝ),
      -- (1) Pair coupling signs & positivity
      (∀ d1 d2, 1 ≤ d1 → d1 ≤ 3 → 1 ≤ d2 → d2 ≤ 3 → pathEt d1 d2 < pathEs d1 d2) ∧
      linkEs < linkEt ∧
      contEs < contEt ∧
      -- (2) `CompSpectralSpec` for all 11 pair types, `N` stars, and all connected Möbius subsets
      (∀ d1 d2, 1 ≤ d1 → d1 ≤ 3 → 1 ≤ d2 → d2 ≤ 3 →
        CompSpectralSpec 2 (pairSegs (8 * t + 3) d1 d2 ((8 * t + 2) / 2))
          (pairSegs_valid (by omega) (by omega)) g_inv
          (min (pathEs d1 d2) (pathEt d1 d2)) ((pathEs d1 d2 + 3 * pathEt d1 d2) / 4)) ∧
      CompSpectralSpec 2 (pairSegs (8 * t + 2 + 2 * h) 2 2 ((8 * t + 2) / 2))
        (pairSegs_valid (by omega) (by omega)) g_inv
        (min linkEs linkEt) ((linkEs + 3 * linkEt) / 4) ∧
      CompSpectralSpec 2 (pairSegs (8 * t + 2 + 3 * h) 3 3 ((8 * t + 2) / 2))
        (pairSegs_valid (by omega) (by omega)) g_inv
        (min contEs contEt) ((contEs + 3 * contEt) / 4) ∧
      (∀ v < N,
        CompSpectralSpec 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid_len)
          g_inv (E0_star v) (z_star v)) ∧
      (∀ S ∈ enumConnectedSubsets lenEdges k_cut, ∀ mask < 2 ^ S.length,
        let verts := subsetVerts lenEdges S
        CompSpectralSpec verts.length (subsetSegs lenEdges verts (subseqByMask S mask))
          (subsetSegs_valid hvalid_len) g_inv (E0_sub S mask) (z_sub S mask)) ∧
      -- (3) Section 3 PathEncoding scale separation (`F_min ≫ J ≫ W`)
      (let F_min := Finset.univ.inf' Finset.univ_nonempty fun p : Fin 3 × Fin 3 =>
          pathEs (p.1.val + 1) (p.2.val + 1) - pathEt (p.1.val + 1) (p.2.val + 1)
       let J_val := linkEt - linkEs
       let W_val := contEt - contEs
       let Λ := lambdaScale s W_val
       let g₁ := F_min / (4 * (s : ℝ) ^ 4)
       let v₁ := (3 / 4 : ℝ) * ((G.sites.length : ℝ) * J_val + (G.totalWeight : ℝ) * W_val)
       let g₂ := 3 * J_val / (2 * (s : ℝ) * ((s : ℝ) - 1))
       let v₂ := (3 / 4 : ℝ) * ((G.totalWeight : ℝ) * W_val)
       2 * v₁ < g₁ ∧ 2 * v₂ < g₂ ∧
       v₁ ^ 2 / (g₁ - 2 * v₁) + v₂ ^ 2 / (g₂ - 2 * v₂) ≤ Λ / 16) ∧
      -- (4) Network additivity ground-energy approximation (`lem:wire` + Möbius shift `z0_mobius`)
      (let connSubsets := enumConnectedSubsets lenEdges k_cut
       let z0_mobius : ℝ :=
         ((List.range N).map z_star).sum +
         (connSubsets.map fun S =>
           ((List.range (2 ^ S.length)).map fun mask =>
             (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
               z_sub S mask).sum).sum
       let W_val := contEt - contEs
       let Λ := lambdaScale s W_val
       |groundEnergy (dwNetworkOfEmbedded G hq ht hh).ham - z0_mobius -
          groundEnergy (coarseEffectiveHam G q pathEs pathEt linkEs linkEt contEs contEt)| ≤ Λ / 16) ∧
      -- (5) Rounding & evaluation precision dominates `Λ / 4` (for `4 * a_hat`, `4 * b_hat`)
      (let connSubsets := enumConnectedSubsets lenEdges k_cut
       let W_val := contEt - contEs
       let Λ := lambdaScale s W_val
       ((N : ℝ) + (connSubsets.length : ℝ) * (2 : ℝ) ^ k_cut +
         2 * ((edges.filter fun e => e.2.2 == 0).length : ℝ) +
         2 * (G.sites.length : ℝ) + max |(α : ℝ) + 1| |(β : ℝ) - 1|) * (2 : ℝ)⁻¹ ^ B_acc +
         1 / (2 : ℝ) ^ B_denom ≤ Λ / 4)

set_option maxHeartbeats 800000 in
/-- **Master Soundness & Degree-3 Completeness Theorem (`dwReduceFn_sound_of_analytical`)**:
    Given `B : DWAnalyticalBridge`, `dwReduceFn` maps ANY well-formed polynomial-capped
    `TriangularWeightedHeisenbergInstance` `(sites, weights, α, β)` with `1 ≤ sites.length` and
    `α + 4 ≤ β` to `encodeRawTriInstance outInst` where:
    1. `outInst.sites` is duplicate-free with **maximum degree ≤ 3**, `0 < outInst.denom`, and `α_out < β_out`,
    2. YES completeness: `groundEnergy y.ham ≤ α → groundEnergy G_out.heisenbergHam ≤ α_out`,
    3. NO soundness: `β ≤ groundEnergy y.ham → β_out ≤ groundEnergy G_out.heisenbergHam`! -/
theorem dwReduceFn_sound_of_analytical (B : DWAnalyticalBridge) (C_w D_w C_ab D_ab : ℕ)
    (sites : List Point) (weights : List (ℕ × ℕ × ℕ)) (α β : ℤ)
    (hnS : 1 ≤ sites.length)
    (hnd : sites.Nodup)
    (hws : ∀ e ∈ weights, e.1 < sites.length ∧ e.2.1 < sites.length ∧ 0 < e.2.2 ∧
      ∀ (hu : e.1 < sites.length) (hv : e.2.1 < sites.length),
        triAdj (sites[e.1]'hu) (sites[e.2.1]'hv))
    (hgap4 : α + 4 ≤ β)
    (y : TriangularWeightedHeisenbergInstance)
    (hys : y.sites = sites)
    (hyw : y.weights = weights.attach.map fun ⟨e, he⟩ =>
      (⟨e.1, hys ▸ (hws e he).1⟩, ⟨e.2.1, hys ▸ (hws e he).2.1⟩, (e.2.2 : ℚ)))
    (hwcap : ((sec8CoalesceWeights sites.length weights).foldl (fun acc e => max acc e.2.2) 1) ≤
      C_w * (sites.length + weights.length + 1) ^ D_w)
    (haZ_cap : zEnc α ≤ C_ab * (sites.length + 1) ^ D_ab)
    (hbZ_cap : zEnc β ≤ C_ab * (sites.length + 1) ^ D_ab) :
    let raw := [sites.length, weights.length, zEnc α, zEnc β] ++
      (sites.flatMap fun p => [zEnc p.1, zEnc p.2]) ++
      (weights.flatMap fun e => [e.1, e.2.1, e.2.2])
    let outStr := dwReduceFn B.params C_w D_w C_ab D_ab
      B.c_t_g B.c_t0_g B.k_cut B.c_B B.c_B0 B.c_den B.c_den0 B.g_inv (encNatList raw)
    ∃ (outInst : RawTriInstance) (hnd_out : (rawSitesToPoints outInst.sites).Nodup),
      let G_out : InducedTriangularGraph := ⟨rawSitesToPoints outInst.sites, hnd_out⟩
      outStr = encodeRawTriInstance outInst ∧
      (∀ i : Fin G_out.numQubits, G_out.deg i ≤ 3) ∧
      0 < outInst.denom ∧
      signedRatR outInst.aSign outInst.aNum outInst.denom <
        signedRatR outInst.bSign outInst.bNum outInst.denom ∧
      (groundEnergy y.ham ≤ (α : ℝ) →
        groundEnergy G_out.heisenbergHam ≤ signedRatR outInst.aSign outInst.aNum outInst.denom) ∧
      ((β : ℝ) ≤ groundEnergy y.ham →
        signedRatR outInst.bSign outInst.bNum outInst.denom ≤ groundEnergy G_out.heisenbergHam) := by
  intro raw outStr
  set G := sourceGraphOfRaw sites weights hnd hws
  have hGs_len : G.sites.length = sites.length := (compressPoints_spec sites).1
  set q := 12 + G.maxWeight
  set N := sites.length * tileSize q
  set s := 6 * q - 5
  set t := dwParamT B.params N G.totalWeight
  set h := dwParamH B.params t
  set L := 8 * t + 2
  set net := embedNetwork G q t h
  set B_acc := dwParamBAcc B.c_B B.c_B0 N (zEnc α) (zEnc β)
  set B_denom := dwParamBDenom B.c_den B.c_den0 N
  set out := dwEvalNet sites.length q t h α β (coarseEdgesFlat G q) B.k_cut B_acc B.g_inv B_denom
  have hq : 12 + G.maxWeight ≤ q := le_rfl
  have hq2 : 2 ≤ q := by omega
  have hs2 : 2 ≤ s := by dsimp [s]; omega
  have ht : 12 ≤ t := dwParamT_ge_twelve B.params N G.totalWeight
  have hh : 3 * h ≤ t - 2 := three_mul_dwParamH_le B.params ht
  -- 1. Syntactic output string & shifted degree-3 graph
  have hout_str : outStr = encodeRawTriInstance
      ⟨shiftPointsToNat net.allSites, out.aSign, out.aNum, out.bSign, out.bNum, out.denom⟩ :=
    dwReduceFn_on_raw_eq B.params C_w D_w C_ab D_ab B.c_t_g B.c_t0_g B.k_cut B.c_B B.c_B0
      B.c_den B.c_den0 B.g_inv B.hg B.hctg B.hct0g sites weights α β hnS hnd hws hwcap haZ_cap hbZ_cap
  have hspec := embedNetwork_spec G hq ht hh
  obtain ⟨hnd_out, hlen_out, _, hdeg_eq, hGE_shift⟩ := shiftPointsToNat_graph_spec net.allSites hspec.1
  let outInst : RawTriInstance :=
    ⟨shiftPointsToNat net.allSites, out.aSign, out.aNum, out.bSign, out.bNum, out.denom⟩
  let G_out : InducedTriangularGraph := ⟨rawSitesToPoints outInst.sites, hnd_out⟩
  have hdeg3_out : ∀ i : Fin G_out.numQubits, G_out.deg i ≤ 3 := fun i => by
    rw [hdeg_eq i]
    exact hspec.2.2.1 _
  have hGE_phys : groundEnergy G_out.heisenbergHam = 4 * groundEnergy (dwNetworkOfEmbedded G hq ht hh).ham := by
    rw [hGE_shift]
    exact (embeddedNetwork_heisenbergHam_eq G hq ht hh).2
  -- 2. Instantiate `B.network_sound`
  have hq_def : 12 + G.maxWeight = q := rfl
  have hN_eq_G : G.sites.length * tileSize (12 + G.maxWeight) = N := by rw [hGs_len]
  have hN_eq_Gq : G.sites.length * tileSize q = N := by rw [hGs_len]
  have ht_eq : dwParamT B.params (G.sites.length * tileSize (12 + G.maxWeight)) G.totalWeight = t := by
    rw [hN_eq_G]
  have ht_eq_q : dwParamT B.params (G.sites.length * tileSize q) G.totalWeight = t := by
    rw [hN_eq_Gq]
  have hh_eq : dwParamH B.params (dwParamT B.params (G.sites.length * tileSize (12 + G.maxWeight)) G.totalWeight) = h := by
    rw [ht_eq]
  have hh_eq_q : dwParamH B.params (dwParamT B.params (G.sites.length * tileSize q) G.totalWeight) = h := by
    rw [ht_eq_q]
  obtain ⟨pathEs, pathEt, linkEs, linkEt, contEs, contEt, z_star, E0_star, z_sub, E0_sub,
    hpath_lt, hlink_lt, hcont_lt, hpath_sp, hlink_sp, hcont_sp, hstar_sp, hsub_sp,
    hscale, hnet_err, hprec_err⟩ := B.network_sound G (by omega) α β hgap4
  dsimp only at hpath_sp hlink_sp hcont_sp hstar_sp hsub_sp hscale hnet_err hprec_err
  -- Rewrite `G.sites.length * tileSize (12 + G.maxWeight) → N` (and `t, h, q`) cleanly:
  have hpath_sp' : ∀ d1 d2, 1 ≤ d1 → d1 ≤ 3 → 1 ≤ d2 → d2 ≤ 3 →
      CompSpectralSpec 2 (pairSegs (8 * t + 3) d1 d2 ((8 * t + 2) / 2))
        (pairSegs_valid (by omega) (by omega)) B.g_inv
        (min (pathEs d1 d2) (pathEt d1 d2)) ((pathEs d1 d2 + 3 * pathEt d1 d2) / 4) := by
    intro d1 d2 h1 h2 h3 h4
    have hsp := hpath_sp d1 d2 h1 h2 h3 h4
    simpa only [hq_def, ht_eq_q] using hsp
  have hlink_sp' : CompSpectralSpec 2 (pairSegs (8 * t + 2 + 2 * h) 2 2 ((8 * t + 2) / 2))
      (pairSegs_valid (by omega) (by omega)) B.g_inv
      (min linkEs linkEt) ((linkEs + 3 * linkEt) / 4) := by
    simpa only [hq_def, ht_eq_q, hh_eq_q] using hlink_sp
  have hcont_sp' : CompSpectralSpec 2 (pairSegs (8 * t + 2 + 3 * h) 3 3 ((8 * t + 2) / 2))
      (pairSegs_valid (by omega) (by omega)) B.g_inv
      (min contEs contEt) ((contEs + 3 * contEt) / 4) := by
    simpa only [hq_def, ht_eq_q, hh_eq_q] using hcont_sp
  have hstar_sp' : ∀ v < sites.length * tileSize q,
      CompSpectralSpec 1 (subsetSegs (attachWireLens (8 * t + 2) h (coarseEdgesFlat G q)) [v] [])
        (subsetSegs_valid (by
          intro e he; rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
          rcases List.mem_map.mp he0 with ⟨ce, hce, rfl⟩
          exact ⟨(coarseEdges_valid G hq ce hce).2.2.1, (wireLenOfKind_bounds (8 * t + 2) h _ (by omega)).1⟩))
        B.g_inv (E0_star v) (z_star v) := by
    intro v hv
    have hsp := hstar_sp v (by rw [hN_eq_G]; exact hv)
    simpa only [hq_def, ht_eq_q, hh_eq_q] using hsp
  have hsub_sp' : ∀ S ∈ enumConnectedSubsets (attachWireLens (8 * t + 2) h (coarseEdgesFlat G q)) B.k_cut,
      ∀ mask < 2 ^ S.length,
        let lenEdges := attachWireLens (8 * t + 2) h (coarseEdgesFlat G q)
        let verts := subsetVerts lenEdges S
        CompSpectralSpec verts.length (subsetSegs lenEdges verts (subseqByMask S mask))
          (subsetSegs_valid (by
            intro e he; rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
            rcases List.mem_map.mp he0 with ⟨ce, hce, rfl⟩
            exact ⟨(coarseEdges_valid G hq ce hce).2.2.1, (wireLenOfKind_bounds (8 * t + 2) h _ (by omega)).1⟩))
          B.g_inv (E0_sub S mask) (z_sub S mask) := by
    intro S hS mask hm
    have hsp := hsub_sp S (by simpa only [hq_def, ht_eq_q, hh_eq_q] using hS) mask hm
    simpa only [hq_def, ht_eq_q, hh_eq_q] using hsp
  have hnet_err' : |groundEnergy (dwNetworkOfEmbedded G hq ht hh).ham -
      (((List.range N).map z_star).sum +
        ((enumConnectedSubsets (attachWireLens L h (coarseEdgesFlat G q)) B.k_cut).map fun S =>
          ((List.range (2 ^ S.length)).map fun mask =>
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
              z_sub S mask).sum).sum) -
      groundEnergy (coarseEffectiveHam G q pathEs pathEt linkEs linkEt contEs contEt)| ≤
      lambdaScale s (contEt - contEs) / 16 := by
    rw [dwNetworkOfEmbedded_groundEnergy_eq G hq_def.symm ht_eq.symm hh_eq.symm hq ht hh
          le_rfl (dwParamT_ge_twelve B.params _ G.totalWeight)
          (three_mul_dwParamH_le B.params (dwParamT_ge_twelve B.params _ G.totalWeight))]
    simpa only [hq_def, hN_eq_Gq, ht_eq_q, hh_eq_q] using hnet_err
  have hprec_err' : ((N : ℝ) + ((enumConnectedSubsets (attachWireLens L h (coarseEdgesFlat G q)) B.k_cut).length : ℝ) *
        (2 : ℝ) ^ B.k_cut +
      2 * (((coarseEdgesFlat G q).filter fun e => e.2.2 == 0).length : ℝ) +
      2 * (sites.length : ℝ) + max |(α : ℝ) + 1| |(β : ℝ) - 1|) * (2 : ℝ)⁻¹ ^ B_acc +
      1 / (2 : ℝ) ^ B_denom ≤ lambdaScale s (contEt - contEs) / 4 := by
    simpa only [hq_def, hN_eq_Gq, ht_eq_q, hh_eq_q, hGs_len] using hprec_err
  -- 3. PathEncoding error bound (`section3_encoding_bound_weighted`) + coarse-effective bridge
  obtain ⟨edgeOf, pos_u, pos_v, hcount, hcoarse_eq, hFsum_eq, hdeg_out, hdeg_in⟩ :=
    coarseEffectiveHam_eq_H_centers G hq pathEs pathEt linkEs linkEt contEs contEt
  set edges := coarseEdgesFlat G q
  let F_out : Fin G.sites.length → Fin (s - 1) → ℝ := fun b i =>
    pathEs (centerDeg edges (outerIdx q b.val i.val)) (centerDeg edges (outerIdx q b.val (i.val + 1))) -
    pathEt (centerDeg edges (outerIdx q b.val i.val)) (centerDeg edges (outerIdx q b.val (i.val + 1)))
  let F_in : Fin G.sites.length → Fin (s - 2) → ℝ := fun b j =>
    pathEs (centerDeg edges (innerIdx q b.val j.val)) (centerDeg edges (innerIdx q b.val (j.val + 1))) -
    pathEt (centerDeg edges (innerIdx q b.val j.val)) (centerDeg edges (innerIdx q b.val (j.val + 1)))
  let F_min : ℝ := Finset.univ.inf' Finset.univ_nonempty fun p : Fin 3 × Fin 3 =>
    pathEs (p.1.val + 1) (p.2.val + 1) - pathEt (p.1.val + 1) (p.2.val + 1)
  have hF_min_pos : 0 < F_min := by
    obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun p : Fin 3 × Fin 3 => pathEs (p.1.val + 1) (p.2.val + 1) - pathEt (p.1.val + 1) (p.2.val + 1))
    change 0 < Finset.univ.inf' Finset.univ_nonempty
      (fun p : Fin 3 × Fin 3 => pathEs (p.1.val + 1) (p.2.val + 1) - pathEt (p.1.val + 1) (p.2.val + 1))
    rw [hp]
    have hlt := hpath_lt (p.1.val + 1) (p.2.val + 1) (by omega) (by omega) (by omega) (by omega)
    linarith
  have hF_out_ge : ∀ b i, F_min ≤ F_out b i := fun b i => by
    have hd := hdeg_out b i
    let p : Fin 3 × Fin 3 :=
      (⟨centerDeg edges (outerIdx q b.val i.val) - 1, by omega⟩,
       ⟨centerDeg edges (outerIdx q b.val (i.val + 1)) - 1, by omega⟩)
    have hle := Finset.inf'_le (s := Finset.univ)
      (f := fun p : Fin 3 × Fin 3 => pathEs (p.1.val + 1) (p.2.val + 1) - pathEt (p.1.val + 1) (p.2.val + 1))
      (Finset.mem_univ p)
    have h1 : p.1.val + 1 = centerDeg edges (outerIdx q b.val i.val) := by dsimp [p]; omega
    have h2 : p.2.val + 1 = centerDeg edges (outerIdx q b.val (i.val + 1)) := by dsimp [p]; omega
    rw [h1, h2] at hle; exact hle
  have hF_in_ge : ∀ b j, F_min ≤ F_in b j := fun b j => by
    have hd := hdeg_in b j
    let p : Fin 3 × Fin 3 :=
      (⟨centerDeg edges (innerIdx q b.val j.val) - 1, by omega⟩,
       ⟨centerDeg edges (innerIdx q b.val (j.val + 1)) - 1, by omega⟩)
    have hle := Finset.inf'_le (s := Finset.univ)
      (f := fun p : Fin 3 × Fin 3 => pathEs (p.1.val + 1) (p.2.val + 1) - pathEt (p.1.val + 1) (p.2.val + 1))
      (Finset.mem_univ p)
    have h1 : p.1.val + 1 = centerDeg edges (innerIdx q b.val j.val) := by dsimp [p]; omega
    have h2 : p.2.val + 1 = centerDeg edges (innerIdx q b.val (j.val + 1)) := by dsimp [p]; omega
    rw [h1, h2] at hle; exact hle
  let src_u : Fin G.edges.length → Fin G.sites.length := fun e =>
    ⟨G.edges[e.val].1, by have := G.edges_valid G.edges[e.val] (List.getElem_mem e.isLt); omega⟩
  let src_v : Fin G.edges.length → Fin G.sites.length := fun e =>
    ⟨G.edges[e.val].2.1, by have := G.edges_valid G.edges[e.val] (List.getElem_mem e.isLt); omega⟩
  let k_wt : Fin G.edges.length → ℕ := fun e => G.edges[e.val].2.2
  have hsrc_ne : ∀ e : Fin G.edges.length, src_u e ≠ src_v e := fun e heq => by
    have hv := G.edges_valid G.edges[e.val] (List.getElem_mem e.isLt)
    have := congrArg Fin.val heq; dsimp [src_u, src_v] at this; omega
  have hJ_pos : 0 < linkEt - linkEs := by linarith
  have hW_pos : 0 < contEt - contEs := by linarith
  have hΛ_pos : 0 < lambdaScale s (contEt - contEs) := lambdaScale_pos (by omega) hW_pos
  have hsec3 := section3_encoding_bound_weighted s hs2 G.sites.length G.edges.length G.totalWeight
    F_out F_in F_min (linkEt - linkEs) (contEt - contEs)
    hF_min_pos hF_out_ge hF_in_ge hJ_pos hW_pos src_u src_v hsrc_ne k_wt edgeOf hcount
    pos_u pos_v hscale.1 hscale.2.1
  -- Bridge `H_source_weighted` on `G.sites.length` to `sites.length` and `groundEnergy y.ham`:
  have hsrc_ge : groundEnergy y.ham = 4 * groundEnergy (H_source_weighted G.sites.length G.edges.length src_u src_v k_wt) := by
    have h1 := sourceGraphOfRaw_groundEnergy_eq sites weights hnd hws y hys hyw
    dsimp only at h1
    rw [h1]
    refine congrArg (4 * ·) (groundEnergy_eq_of_cast hGs_len.symm _ _ fun r c => ?_)
    unfold H_source_weighted
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine congrArg (((k_wt e : ℝ) : ℂ) * ·) ?_
    have haux : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (a b : Fin n₁) (r c : Fin (2 ^ n₁)),
        spinDot n₁ a b r c =
        spinDot n₂ ⟨a.val, h ▸ a.isLt⟩ ⟨b.val, h ▸ b.isLt⟩
          ⟨r.val, by rw [← h]; exact r.isLt⟩ ⟨c.val, by rw [← h]; exact c.isLt⟩ := by
      intro n₁ n₂ h a b r c; subst h; rfl
    exact haux hGs_len.symm _ _ r c
  -- 4. Instantiate `DWEvalSpec.dwEvalNet_error_bound`
  have he_valid_s : ∀ e ∈ edges, e.1 < sites.length * tileSize q ∧ e.2.1 < sites.length * tileSize q ∧
      e.1 ≠ e.2.1 ∧ e.2.2 < 3 := by
    intro e he
    rcases List.mem_map.mp he with ⟨ce, hce, rfl⟩
    have hv := coarseEdges_valid G hq ce hce
    have hcl : (coarseCenters G q).length = sites.length * tileSize q := by
      rw [coarseCenters_length, hGs_len]; rfl
    exact ⟨hcl ▸ hv.1, hcl ▸ hv.2.1, hv.2.2.1, by cases ce.kind <;> simp [wireKindCode]⟩
  have hdeg3_e : ∀ v, centerDeg edges v ≤ 3 :=
    fun v => centerDeg_coarseEdgesFlat_le_three G hq v
  have hdw_err := dwEvalNet_error_bound sites.length q t h B.k_cut B_acc B.g_inv B_denom α β edges
    hq2 ht B.hg he_valid_s hdeg3_e pathEs pathEt
    (fun d1 d2 h1 h2 h3 h4 => (hpath_lt d1 d2 h1 h2 h3 h4).le) hpath_sp'
    linkEs linkEt hlink_lt.le hlink_sp'
    contEs contEt hcont_lt.le hcont_sp'
    z_star E0_star hstar_sp' z_sub E0_sub hsub_sp'
  dsimp only at hdw_err
  obtain ⟨hden_eq, ha_err_raw, hb_err_raw⟩ := hdw_err
  -- 5. Combine `NetworkAdditivity` + `PathEncoding` + `dwEvalNet_error_bound` into `section3_decision_thresholds`!
  set lenEdges := attachWireLens L h edges
  set connSubsets := enumConnectedSubsets lenEdges B.k_cut
  set z0_mobius : ℝ :=
    ((List.range N).map z_star).sum +
    (connSubsets.map fun S =>
      ((List.range (2 ^ S.length)).map fun mask =>
        (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
          z_sub S mask).sum).sum
  set F_sum_exact : ℝ :=
    ((edges.filter fun e => e.2.2 == 0).map fun e =>
      pathEs (centerDeg edges e.1) (centerDeg edges e.2.1) -
      pathEt (centerDeg edges e.1) (centerDeg edges e.2.1)).sum
  set Λ : ℝ := lambdaScale s (contEt - contEs)
  set z'_exact : ℝ := z0_mobius - F_sum_exact / 4 - (sites.length : ℝ) * (linkEt - linkEs) * ((s : ℝ) + 2) / (4 * (s : ℝ))
  have hE_comb : |groundEnergy (dwNetworkOfEmbedded G hq ht hh).ham - z'_exact -
      Λ * groundEnergy (H_source_weighted G.sites.length G.edges.length src_u src_v k_wt)| ≤ Λ / 8 := by
    have hFsum_eq' : F_sum_exact = 4 * E_paths_shift s G.sites.length F_out F_in := hFsum_eq
    have hGs_lenR : (G.sites.length : ℝ) = (sites.length : ℝ) := congrArg Nat.cast hGs_len
    have hz'_eq : z'_exact = z0_mobius + (-E_paths_shift s G.sites.length F_out F_in -
        (G.sites.length : ℝ) * (linkEt - linkEs) * ((s : ℝ) + 2) / (4 * (s : ℝ))) := by
      dsimp only [z'_exact]
      rw [hFsum_eq', hGs_lenR]; ring
    have hsplit : groundEnergy (dwNetworkOfEmbedded G hq ht hh).ham - z'_exact -
          Λ * groundEnergy (H_source_weighted G.sites.length G.edges.length src_u src_v k_wt) =
        (groundEnergy (dwNetworkOfEmbedded G hq ht hh).ham - z0_mobius -
          groundEnergy (coarseEffectiveHam G q pathEs pathEt linkEs linkEt contEs contEt)) +
        (groundEnergy (H_centers s hs2 G.sites.length G.totalWeight F_out F_in (linkEt - linkEs) (contEt - contEs)
          (fun c => src_u (edgeOf c)) (fun c => src_v (edgeOf c)) pos_u pos_v) -
          (-E_paths_shift s G.sites.length F_out F_in -
            (G.sites.length : ℝ) * (linkEt - linkEs) * ((s : ℝ) + 2) / (4 * (s : ℝ))) -
          Λ * groundEnergy (H_source_weighted G.sites.length G.edges.length src_u src_v k_wt)) := by
      rw [hz'_eq, hcoarse_eq]; ring
    rw [hsplit]
    have h1 : |groundEnergy (dwNetworkOfEmbedded G hq ht hh).ham - z0_mobius -
        groundEnergy (coarseEffectiveHam G q pathEs pathEt linkEs linkEt contEs contEt)| ≤ Λ / 16 := hnet_err'
    have h2 : |groundEnergy (H_centers s hs2 G.sites.length G.totalWeight F_out F_in (linkEt - linkEs) (contEt - contEs)
        (fun c => src_u (edgeOf c)) (fun c => src_v (edgeOf c)) pos_u pos_v) -
        (-E_paths_shift s G.sites.length F_out F_in -
          (G.sites.length : ℝ) * (linkEt - linkEs) * ((s : ℝ) + 2) / (4 * (s : ℝ))) -
        Λ * groundEnergy (H_source_weighted G.sites.length G.edges.length src_u src_v k_wt)| ≤ Λ / 16 :=
      le_trans hsec3 hscale.2.2
    have htri := abs_add_le
      (groundEnergy (dwNetworkOfEmbedded G hq ht hh).ham - z0_mobius -
        groundEnergy (coarseEffectiveHam G q pathEs pathEt linkEs linkEt contEs contEt))
      (groundEnergy (H_centers s hs2 G.sites.length G.totalWeight F_out F_in (linkEt - linkEs) (contEt - contEs)
        (fun c => src_u (edgeOf c)) (fun c => src_v (edgeOf c)) pos_u pos_v) -
        (-E_paths_shift s G.sites.length F_out F_in -
          (G.sites.length : ℝ) * (linkEt - linkEs) * ((s : ℝ) + 2) / (4 * (s : ℝ))) -
        Λ * groundEnergy (H_source_weighted G.sites.length G.edges.length src_u src_v k_wt))
    linarith only [h1, h2, htri]
  have ha_hat : |signedRatR out.aSign out.aNum out.denom / 4 - (z'_exact + Λ * ((α : ℝ) / 4 + 1 / 4))| ≤ Λ / 16 := by
    have hrew : signedRatR out.aSign out.aNum out.denom / 4 - (z'_exact + Λ * ((α : ℝ) / 4 + 1 / 4)) =
        (signedRatR out.aSign out.aNum out.denom - (4 * z'_exact + Λ * ((α : ℝ) + 1))) / 4 := by ring
    rw [hrew, abs_div, show |(4 : ℝ)| = 4 by norm_num, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have hle_max : |(α : ℝ) + 1| ≤ max |(α : ℝ) + 1| |(β : ℝ) - 1| := le_max_left _ _
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ B_acc := by positivity
    have hmul : ((N : ℝ) + (connSubsets.length : ℝ) * (2 : ℝ) ^ B.k_cut +
        2 * ((edges.filter fun e => e.2.2 == 0).length : ℝ) +
        2 * (sites.length : ℝ) + |(α : ℝ) + 1|) * (2 : ℝ)⁻¹ ^ B_acc ≤
        ((N : ℝ) + (connSubsets.length : ℝ) * (2 : ℝ) ^ B.k_cut +
        2 * ((edges.filter fun e => e.2.2 == 0).length : ℝ) +
        2 * (sites.length : ℝ) + max |(α : ℝ) + 1| |(β : ℝ) - 1|) * (2 : ℝ)⁻¹ ^ B_acc :=
      mul_le_mul_of_nonneg_right (by linarith only [hle_max]) hpow_nn
    linarith only [ha_err_raw, hmul, hprec_err']
  have hb_hat : |signedRatR out.bSign out.bNum out.denom / 4 - (z'_exact + Λ * ((β : ℝ) / 4 - 1 / 4))| ≤ Λ / 16 := by
    have hrew : signedRatR out.bSign out.bNum out.denom / 4 - (z'_exact + Λ * ((β : ℝ) / 4 - 1 / 4)) =
        (signedRatR out.bSign out.bNum out.denom - (4 * z'_exact + Λ * ((β : ℝ) - 1))) / 4 := by ring
    rw [hrew, abs_div, show |(4 : ℝ)| = 4 by norm_num, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have hle_max : |(β : ℝ) - 1| ≤ max |(α : ℝ) + 1| |(β : ℝ) - 1| := le_max_right _ _
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ B_acc := by positivity
    have hmul : ((N : ℝ) + (connSubsets.length : ℝ) * (2 : ℝ) ^ B.k_cut +
        2 * ((edges.filter fun e => e.2.2 == 0).length : ℝ) +
        2 * (sites.length : ℝ) + |(β : ℝ) - 1|) * (2 : ℝ)⁻¹ ^ B_acc ≤
        ((N : ℝ) + (connSubsets.length : ℝ) * (2 : ℝ) ^ B.k_cut +
        2 * ((edges.filter fun e => e.2.2 == 0).length : ℝ) +
        2 * (sites.length : ℝ) + max |(α : ℝ) + 1| |(β : ℝ) - 1|) * (2 : ℝ)⁻¹ ^ B_acc :=
      mul_le_mul_of_nonneg_right (by linarith only [hle_max]) hpow_nn
    linarith only [hb_err_raw, hmul, hprec_err']
  have hgap_r : (1 : ℝ) ≤ (β : ℝ) / 4 - (α : ℝ) / 4 := by
    have h4 : (α : ℝ) + 4 ≤ (β : ℝ) := by exact_mod_cast hgap4
    linarith
  have hdec := section3_decision_thresholds hΛ_pos hE_comb hgap_r ha_hat hb_hat
  refine ⟨outInst, hnd_out, hout_str, hdeg3_out, by dsimp [outInst]; rw [hden_eq]; positivity, ?_, ?_, ?_⟩
  · have h := hdec.2.2.2
    dsimp only [outInst]
    linarith
  · intro hYES
    have hsrc_yes : groundEnergy (H_source_weighted G.sites.length G.edges.length src_u src_v k_wt) ≤ (α : ℝ) / 4 := by
      linarith [hsrc_ge]
    have h1 := (hdec.1 hsrc_yes).2
    rw [hGE_phys]
    dsimp only [outInst]
    linarith
  · intro hNO
    have hsrc_no : (β : ℝ) / 4 ≤ groundEnergy (H_source_weighted G.sites.length G.edges.length src_u src_v k_wt) := by
      linarith [hsrc_ge]
    have h1 := (hdec.2.1 hsrc_no).2
    rw [hGE_phys]
    dsimp only [outInst]
    linarith

end QMC.DiamondWires.DWPipeline
