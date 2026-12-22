import QMC.DiamondWires.Section6MultiWire

/-!
# Section 6.5: Möbius Energy-Shift Truncation, Low-Energy Means & Master Additivity Theorem

Formalizes Section 6.5 of the paper on top of `QMC.DiamondWires.Section6MultiWire`:
1. `enumConnectedSubsets_length_le_deg3`: linear/polynomial bound
   `(enumConnectedSubsets lenEdges k).length ≤ N * (3 * (6 * k) ^ k)` on max-degree-3 graphs
   (matching `DWAnalyticalBridge` Clause (5)).
2. `mobiusCoeff_eq_subseqByMask_sum`: exact bijection between `Finset.powerset` Möbius sums
   and `List.range (2 ^ S.length)` / `subseqByMask S mask` sums.
3. Exact `energyShift` & low-cluster mean splitting across disjoint subgraphs and isolated
   Kramers-doublet stars (`subsetSegs_split_two_intact_trace`, `energyShift_subsetSegs_disjoint_add`,
   `cut_verts_exact_deg_spectrum`, `kronSum_lowMean_add_exact_deg`).
4. `energyShift_mobius_tail_bound`: cluster cumulant tail bound
   `∑_{|T| > P.k_cut} |mobiusCoeff z0 T| ≤ ρ^L * exp(-20 * L)` via
   `scalarNetOfCut_log_cluster_tail_bound`, `log_cluster_tail_bound_of_approx`, and
   `energyShift_cluster_tail_bound`.
5. `section6_master_groundEnergy_approx`: Master Section 6 theorem exporting exact `CompSpectralSpec`
   for all isolated stars and connected Möbius subsets, `enumConnectedSubsets` count bound, exact
   `+(M : ℝ) / 4` diamond-shift cancellation, and the full physical ground-energy approximation
   `|((M_full : ℝ) / 4 + hermGroundEnergy hH_full) - z0_mobius - hermGroundEnergy hH_heis_full| ≤ ρ^L * exp(-c_fin * L)`
   matching `DWAnalyticalBridge` verbatim.

- ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace QMC.DiamondWires.Section6Mobius

open Matrix BigOperators Finset Filter Topology
open scoped Matrix Kronecker
open QMC.Spin QMC.Reduction QMC.Preconditions.BDL QMC.QMA.SpectralApprox
open QMC.DiamondWires QMC.DiamondWires.OpenChainGap QMC.DiamondWires.OpenChainCert
open QMC.DiamondWires.TransferBuffer QMC.DiamondWires.LoopExpansion
open QMC.DiamondWires.StarJoining QMC.DiamondWires.TransferParity
open QMC.DiamondWires.PauliCluster QMC.DiamondWires.NetworkContraction
open QMC.DiamondWires.WireTrotter
open QMC.DiamondWires.DWCompEval QMC.DiamondWires.DWEvalPure QMC.DiamondWires.DWEvalSpec
open QMC.DiamondWires.Section6Core QMC.DiamondWires.Section6MultiWire

noncomputable section

/-! ## Section 1: Combinatorial & Linear-Count Helpers -/

/-- Canonical intact edge-index list associated with a `Finset (Fin mE)`. -/
def intactOfFinset (mE : ℕ) (U : Finset (Fin mE)) : List ℕ :=
  ((List.finRange mE).filter fun e => decide (e ∈ U)).map Fin.val

lemma intactOfFinset_contains {mE : ℕ} (U : Finset (Fin mE)) (e : Fin mE) :
    (intactOfFinset mE U).contains e.val = decide (e ∈ U) := by
  unfold intactOfFinset
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨e', he', hval⟩
    have heq : e' = e := Fin.ext hval
    subst heq
    exact (List.mem_filter.mp he').2
  · intro hmem
    exact ⟨e, List.mem_filter.mpr ⟨List.mem_finRange e, hmem⟩, rfl⟩

lemma intactOfFinset_contains_nat {mE : ℕ} (U : Finset (Fin mE)) {k : ℕ} (hk : k < mE) :
    (intactOfFinset mE U).contains k = decide ((⟨k, hk⟩ : Fin mE) ∈ U) :=
  intactOfFinset_contains U ⟨k, hk⟩

lemma subsetSegs_congr_intact {lenEdges : List (ℕ × ℕ × ℕ)} {verts intact₁ intact₂ : List ℕ}
    (h : ∀ k < lenEdges.length, intact₁.contains k = intact₂.contains k) :
    subsetSegs lenEdges verts intact₁ = subsetSegs lenEdges verts intact₂ := by
  rw [subsetSegs_eq_flatMap, subsetSegs_eq_flatMap]
  exact List.flatMap_congr fun k hk => by
    unfold subsetEdgeSegs; rw [h k (List.mem_range.mp hk)]

lemma intactOfFinset_edgeListToFinset_contains {lenEdges : List (ℕ × ℕ × ℕ)} {T : List ℕ}
    {k : ℕ} (hk : k < lenEdges.length) :
    (intactOfFinset lenEdges.length (edgeListToFinset lenEdges T)).contains k = T.contains k := by
  rw [intactOfFinset_contains_nat _ hk]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.contains_iff_mem]
  simp [edgeListToFinset]

lemma intactOfFinset_univ_contains {mE k : ℕ} (hk : k < mE) :
    (intactOfFinset mE Finset.univ).contains k = (List.range mE).contains k := by
  rw [intactOfFinset_contains_nat _ hk]
  simp [Finset.mem_univ, List.mem_range, hk]

lemma intactOfFinset_empty (mE : ℕ) : intactOfFinset mE ∅ = [] := by
  unfold intactOfFinset; simp

/-- **Bounded-Degree Connected Edge-Subset Count (`enumConnectedSubsets_length_le_deg3`)**:
    For any simple max-degree-3 graph `(N, lenEdges)` on `Fin N`, the enumerated connected
    edge subsets of size `≤ k` satisfy `(enumConnectedSubsets lenEdges k).length ≤ N * (3 * (6 * k) ^ k)`. -/
theorem enumConnectedSubsets_length_le_deg3 {N : ℕ} (lenEdges : List (ℕ × ℕ × ℕ))
    (hvalid : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1)
    (hdeg : ∀ v : Fin N, Fintype.card (Inc
      (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩ : Fin N))
      (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩ : Fin N)) v) ≤ 3)
    (k : ℕ) :
    (enumConnectedSubsets lenEdges k).length ≤ N * (3 * (6 * k) ^ k) := by
  classical
  let src : Fin lenEdges.length → Fin N := fun e =>
    ⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩
  let dst : Fin lenEdges.length → Fin N := fun e =>
    ⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩
  let epFin : Fin lenEdges.length → Finset (Fin N) := fun e => {src e, dst e}
  have hep_ne : ∀ e : Fin lenEdges.length, (epFin e).Nonempty := fun e => ⟨src e, by simp [epFin]⟩
  have hep_card : ∀ e : Fin lenEdges.length, (epFin e).card ≤ 2 := fun e => by
    exact le_trans (Finset.card_insert_le _ _) (by simp)
  have hep_deg : ∀ v : Fin N, (Finset.univ.filter fun e : Fin lenEdges.length => v ∈ epFin e).card ≤ 3 := fun v => by
    let f : {e : Fin lenEdges.length // v ∈ epFin e} → Inc src dst v := fun ⟨e, he⟩ =>
      if h : src e = v then ⟨(e, false), h⟩
      else ⟨(e, true), by
        have hmem : v = src e ∨ v = dst e := by simpa [epFin] using he
        rcases hmem with rfl | rfl
        · exact absurd rfl h
        · rfl⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hfeq
      have he_eq : e₁ = e₂ := by
        have hval := congrArg (fun p : Inc src dst v => p.1.1) hfeq
        by_cases h1 : src e₁ = v <;> by_cases h2 : src e₂ = v <;> simpa [f, h1, h2] using hval
      exact Subtype.ext he_eq
    have hcard_le := Fintype.card_le_of_injective f hf_inj
    rw [Fintype.card_subtype] at hcard_le
    exact le_trans hcard_le (hdeg v)
  have hdisj_iff : ∀ A B : Finset (Fin lenEdges.length),
      Disjoint (A.biUnion epFin) (B.biUnion epFin) ↔
      Disjoint (A.biUnion (edgeEndpoints lenEdges)) (B.biUnion (edgeEndpoints lenEdges)) := fun A B => by
    rw [Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · intro h v hvA hvB
      rcases Finset.mem_biUnion.mp hvA with ⟨eA, heA, hveA⟩
      rcases Finset.mem_biUnion.mp hvB with ⟨eB, heB, hveB⟩
      have hv_lt : v < N := by
        simp only [edgeEndpoints, Finset.mem_insert, Finset.mem_singleton] at hveA
        rcases hveA with rfl | rfl
        · exact (hvalid _ (List.getElem_mem eA.isLt)).1
        · exact (hvalid _ (List.getElem_mem eA.isLt)).2.1
      refine h (a := ⟨v, hv_lt⟩) ?_ ?_
      · refine Finset.mem_biUnion.mpr ⟨eA, heA, ?_⟩
        simp only [edgeEndpoints, Finset.mem_insert, Finset.mem_singleton] at hveA
        simp only [epFin, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, src, dst]
        exact hveA
      · refine Finset.mem_biUnion.mpr ⟨eB, heB, ?_⟩
        simp only [edgeEndpoints, Finset.mem_insert, Finset.mem_singleton] at hveB
        simp only [epFin, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, src, dst]
        exact hveB
    · intro h v hvA hvB
      rcases Finset.mem_biUnion.mp hvA with ⟨eA, heA, hveA⟩
      rcases Finset.mem_biUnion.mp hvB with ⟨eB, heB, hveB⟩
      refine h (a := v.val) ?_ ?_
      · refine Finset.mem_biUnion.mpr ⟨eA, heA, ?_⟩
        simp only [epFin, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, src, dst] at hveA
        simp only [edgeEndpoints, Finset.mem_insert, Finset.mem_singleton]
        exact hveA
      · refine Finset.mem_biUnion.mpr ⟨eB, heB, ?_⟩
        simp only [epFin, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, src, dst] at hveB
        simp only [edgeEndpoints, Finset.mem_insert, Finset.mem_singleton]
        exact hveB
  have hconn_iff : ∀ F : Finset (Fin lenEdges.length),
      EdgeSetConnected (edgeEndpoints lenEdges) F → EdgeSetConnected epFin F := fun F hF =>
    ⟨hF.1, fun S₁ hS1 S₂ hS2 h1 h2 hU hdisj => hF.2 S₁ hS1 S₂ hS2 h1 h2 hU ((hdisj_iff S₁ S₂).mp hdisj)⟩
  obtain ⟨hnd, hinj, hprop, _⟩ := DWEvalPure.enumConnectedSubsets_spec lenEdges k
  let target : Finset (Finset (Fin lenEdges.length)) :=
    Finset.univ.filter fun F => EdgeSetConnected epFin F ∧ F.card ≤ k
  have hsub : (enumConnectedSubsets lenEdges k).toFinset.image (edgeListToFinset lenEdges) ⊆ target := by
    intro F hF
    rcases Finset.mem_image.mp hF with ⟨S, hS, rfl⟩
    have hSm : S ∈ enumConnectedSubsets lenEdges k := List.mem_toFinset.mp hS
    obtain ⟨_, hcard, hconn⟩ := hprop S hSm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconn_iff _ hconn, hcard⟩
  have hcard_list : (enumConnectedSubsets lenEdges k).length ≤ target.card := by
    calc (enumConnectedSubsets lenEdges k).length
        = (enumConnectedSubsets lenEdges k).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ = ((enumConnectedSubsets lenEdges k).toFinset.image (edgeListToFinset lenEdges)).card := by
            rw [Finset.card_image_of_injOn]
            intro S₁ hS1 S₂ hS2 heq
            exact hinj S₁ (List.mem_toFinset.mp hS1) S₂ (List.mem_toFinset.mp hS2) heq
      _ ≤ target.card := Finset.card_le_card hsub
  have hbd := (PauliCluster.card_connected_edge_subsets_le epFin hep_ne hep_card (by omega : 1 ≤ 3) hep_deg k).2
  rw [Fintype.card_fin] at hbd
  exact le_trans hcard_list (by simpa only [target, show 2 * 3 * k = 6 * k by ring] using hbd)

/-- Exact correspondence between `mobiusCoeff f (edgeListToFinset lenEdges S)` and the
    `List.range (2 ^ S.length)` / `subseqByMask S mask` alternating sum. -/
lemma mobiusCoeff_eq_subseqByMask_sum {lenEdges : List (ℕ × ℕ × ℕ)} {S : List ℕ}
    (hnd : S.Nodup) (hlt : ∀ e ∈ S, e < lenEdges.length)
    (f : Finset (Fin lenEdges.length) → ℝ) :
    mobiusCoeff f (edgeListToFinset lenEdges S) =
      ((List.range (2 ^ S.length)).map fun mask =>
        (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
          f (edgeListToFinset lenEdges (subseqByMask S mask))).sum := by
  have hpair : ∀ n : ℕ, ∀ g : ℕ → ℝ,
      ((List.range (2 * n)).map g).sum =
      ((List.range n).map fun j => g (2 * j) + g (2 * j + 1)).sum := by
    intro n g
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [h2, List.range_succ, List.map_append, List.sum_append,
        List.range_succ, List.map_append, List.sum_append, ih,
        List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring
  induction S generalizing f with
  | nil =>
    have hempty : edgeListToFinset lenEdges [] = ∅ := by ext e; simp [edgeListToFinset]
    simp [mobiusCoeff, subseqByMask, subseqByMask.go, hempty]
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ha : a < lenEdges.length := hlt a List.mem_cons_self
    have hrest : ∀ e ∈ rest, e < lenEdges.length := fun e he => hlt e (List.mem_cons_of_mem _ he)
    let ea : Fin lenEdges.length := ⟨a, ha⟩
    let Frest := edgeListToFinset lenEdges rest
    have hea_not : ea ∉ Frest := by
      simp only [Frest, edgeListToFinset, Finset.mem_filter, Finset.mem_univ, true_and, ea]
      exact hnd.1
    have hF_ins : edgeListToFinset lenEdges (a :: rest) = insert ea Frest := by
      ext e; simp only [edgeListToFinset, Frest, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, List.mem_cons, ea, Fin.ext_iff]
    have hpow : 2 ^ (a :: rest).length = 2 * 2 ^ rest.length := by
      simp only [List.length_cons, pow_succ]; ring
    -- Split RHS via `hpair`
    rw [hpow, hpair (2 ^ rest.length)]
    have hterm : ∀ j : ℕ,
        (if ((a :: rest).length - (subseqByMask (a :: rest) (2 * j)).length) % 2 = 0 then (1 : ℝ) else -1) *
            f (edgeListToFinset lenEdges (subseqByMask (a :: rest) (2 * j))) +
        (if ((a :: rest).length - (subseqByMask (a :: rest) (2 * j + 1)).length) % 2 = 0 then (1 : ℝ) else -1) *
            f (edgeListToFinset lenEdges (subseqByMask (a :: rest) (2 * j + 1))) =
        -((if (rest.length - (subseqByMask rest j).length) % 2 = 0 then (1 : ℝ) else -1) *
            f (edgeListToFinset lenEdges (subseqByMask rest j))) +
        (if (rest.length - (subseqByMask rest j).length) % 2 = 0 then (1 : ℝ) else -1) *
            f (insert ea (edgeListToFinset lenEdges (subseqByMask rest j))) := fun j => by
      have hev : subseqByMask (a :: rest) (2 * j) = subseqByMask rest j := by
        unfold subseqByMask; simp only [subseqByMask.go]
        have hm : (2 * j) % 2 = 0 := by omega
        have hd : (2 * j) / 2 = j := by omega
        simp [hm, hd]
      have hod : subseqByMask (a :: rest) (2 * j + 1) = a :: subseqByMask rest j := by
        unfold subseqByMask; simp only [subseqByMask.go]
        have hm : (2 * j + 1) % 2 = 1 := by omega
        have hd : (2 * j + 1) / 2 = j := by omega
        simp [hm, hd]
      have hins_j : edgeListToFinset lenEdges (a :: subseqByMask rest j) =
          insert ea (edgeListToFinset lenEdges (subseqByMask rest j)) := by
        ext e; simp only [edgeListToFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, List.mem_cons, ea, Fin.ext_iff]
      rw [hev, hod, hins_j]
      have hle := subseqByMask_length_le rest j
      simp only [List.length_cons]
      have h1 : rest.length + 1 - (subseqByMask rest j).length = (rest.length - (subseqByMask rest j).length) + 1 := by omega
      have h2 : rest.length + 1 - ((subseqByMask rest j).length + 1) = rest.length - (subseqByMask rest j).length := by omega
      simp only [h1, h2]
      by_cases hp : (rest.length - (subseqByMask rest j).length) % 2 = 0
      · have hp1 : ((rest.length - (subseqByMask rest j).length) + 1) % 2 ≠ 0 := by omega
        simp [hp, hp1]
      · have hp1 : ((rest.length - (subseqByMask rest j).length) + 1) % 2 = 0 := by omega
        simp [hp, hp1]
    have hmap_sum : ∀ (l : List ℕ) (g₁ g₂ : ℕ → ℝ),
        (l.map fun j => g₁ j + g₂ j).sum = (l.map g₁).sum + (l.map g₂).sum := by
      intro l g₁ g₂; induction l with
      | nil => simp
      | cons x xs ihs => simp only [List.map_cons, List.sum_cons, ihs]; ring
    have hmap_neg : ∀ (l : List ℕ) (g : ℕ → ℝ), (l.map fun j => -g j).sum = -(l.map g).sum := by
      intro l g; induction l with
      | nil => simp
      | cons x xs ihs => simp only [List.map_cons, List.sum_cons, ihs]; ring
    have hrhs : ((List.range (2 ^ rest.length)).map fun j =>
          (if ((a :: rest).length - (subseqByMask (a :: rest) (2 * j)).length) % 2 = 0 then (1 : ℝ) else -1) *
            f (edgeListToFinset lenEdges (subseqByMask (a :: rest) (2 * j))) +
          (if ((a :: rest).length - (subseqByMask (a :: rest) (2 * j + 1)).length) % 2 = 0 then (1 : ℝ) else -1) *
            f (edgeListToFinset lenEdges (subseqByMask (a :: rest) (2 * j + 1)))).sum =
        -mobiusCoeff f Frest + mobiusCoeff (fun U => f (insert ea U)) Frest := by
      have hcongr : ((List.range (2 ^ rest.length)).map fun j =>
            (if ((a :: rest).length - (subseqByMask (a :: rest) (2 * j)).length) % 2 = 0 then (1 : ℝ) else -1) *
              f (edgeListToFinset lenEdges (subseqByMask (a :: rest) (2 * j))) +
            (if ((a :: rest).length - (subseqByMask (a :: rest) (2 * j + 1)).length) % 2 = 0 then (1 : ℝ) else -1) *
              f (edgeListToFinset lenEdges (subseqByMask (a :: rest) (2 * j + 1)))) =
          ((List.range (2 ^ rest.length)).map fun j =>
            -((if (rest.length - (subseqByMask rest j).length) % 2 = 0 then (1 : ℝ) else -1) *
                f (edgeListToFinset lenEdges (subseqByMask rest j))) +
              (if (rest.length - (subseqByMask rest j).length) % 2 = 0 then (1 : ℝ) else -1) *
                f (insert ea (edgeListToFinset lenEdges (subseqByMask rest j)))) :=
        List.map_congr_left fun j _ => hterm j
      rw [hcongr, hmap_sum, hmap_neg, ← ih hnd.2 hrest f, ← ih hnd.2 hrest (fun U => f (insert ea U))]
    rw [hrhs, hF_ins]
    -- Split LHS `mobiusCoeff f (insert ea Frest)` over `Frest.powerset` vs `image (insert ea)`!
    unfold mobiusCoeff
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · rw [Finset.card_insert_of_notMem hea_not]
      have hs1 : ∑ U ∈ Frest.powerset, (-1 : ℝ) ^ (Frest.card + 1 - U.card) * f U =
          -∑ U ∈ Frest.powerset, (-1 : ℝ) ^ (Frest.card - U.card) * f U := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun U hU => ?_
        have hle : U.card ≤ Frest.card := Finset.card_le_card (Finset.mem_powerset.mp hU)
        have hsub : Frest.card + 1 - U.card = (Frest.card - U.card) + 1 := by omega
        rw [hsub, pow_succ]; ring
      have hs2 : ∑ U ∈ Frest.powerset, (-1 : ℝ) ^ (Frest.card + 1 - (insert ea U).card) * f (insert ea U) =
          ∑ U ∈ Frest.powerset, (-1 : ℝ) ^ (Frest.card - U.card) * f (insert ea U) := by
        refine Finset.sum_congr rfl fun U hU => ?_
        have hnotU : ea ∉ U := fun hm => hea_not (Finset.mem_powerset.mp hU hm)
        rw [Finset.card_insert_of_notMem hnotU]
        have hsub : Frest.card + 1 - (U.card + 1) = Frest.card - U.card := by omega
        rw [hsub]
      rw [hs1, hs2]
    · intro U₁ hU1 U₂ hU2 heq
      have h1 : ea ∉ U₁ := fun hm => hea_not (Finset.mem_powerset.mp hU1 hm)
      have h2 : ea ∉ U₂ := fun hm => hea_not (Finset.mem_powerset.mp hU2 hm)
      have := congrArg (fun X => X.erase ea) heq
      simpa only [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro X hX1 hX2
      rcases Finset.mem_image.mp hX2 with ⟨U, _, rfl⟩
      exact hea_not (Finset.mem_powerset.mp hX1 (Finset.mem_insert_self ea U))

/-! ## Section 2: `energyShift` Disjoint Splitting, All-Cut Kramers Spectrum & Low-Mean Additivity -/

private lemma idxOf?_append_left_of_mem {α : Type*} [BEq α] [LawfulBEq α]
    (l₁ l₂ : List α) {x : α} (hx : x ∈ l₁) :
    (l₁ ++ l₂).idxOf? x = l₁.idxOf? x := by
  induction l₁ with
  | nil => simp at hx
  | cons a rest ih =>
    simp only [List.cons_append, List.idxOf?, List.findIdx?_cons]
    by_cases hax : a == x
    · simp [hax]
    · simp only [hax, Bool.false_eq_true, ↓reduceIte]
      have hne : x ≠ a := fun h => hax (by subst h; simp)
      have hx' : x ∈ rest := (List.mem_cons.mp hx).resolve_left hne
      have hrec := ih hx'
      simp only [List.idxOf?] at hrec
      rw [hrec]

private lemma idxOf?_append_right_of_not_mem {α : Type*} [BEq α] [LawfulBEq α]
    (l₁ l₂ : List α) {x : α} (hx : x ∉ l₁) :
    (l₁ ++ l₂).idxOf? x = (l₂.idxOf? x).map (l₁.length + ·) := by
  induction l₁ with
  | nil => simp [List.idxOf?]
  | cons a rest ih =>
    have hne : a ≠ x := fun h => hx (by subst h; exact List.mem_cons_self)
    have hax : (a == x) = false := beq_false_of_ne hne
    have hnr : x ∉ rest := fun h => hx (List.mem_cons_of_mem _ h)
    simp only [List.cons_append, List.idxOf?, List.findIdx?_cons, hax, Bool.false_eq_true, ↓reduceIte,
      List.length_cons]
    have hrec := ih hnr
    simp only [List.idxOf?] at hrec
    rw [hrec, Option.map_map]
    congr 1; funext k; dsimp; omega

private lemma idxOf?_eq_none_of_not_mem {α : Type*} [BEq α] [LawfulBEq α]
    (l : List α) {x : α} (hx : x ∉ l) : l.idxOf? x = none := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have hne : a ≠ x := fun h => hx (by subst h; exact List.mem_cons_self)
    have hax : (a == x) = false := beq_false_of_ne hne
    have hnr : x ∉ rest := fun h => hx (List.mem_cons_of_mem _ h)
    simp only [List.idxOf?, List.findIdx?_cons, hax, Bool.false_eq_true, ↓reduceIte]
    have hrec := ih hnr
    simp only [List.idxOf?] at hrec
    rw [hrec]; rfl

private lemma list_perm_flatMap_aux {α β : Type*} (l : List α) (f g : α → List β)
    (h : ∀ x ∈ l, (f x).Perm (g x)) :
    (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    exact (h a List.mem_cons_self).append (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private lemma list_flatMap_append_perm_aux {α β : Type*} (l : List α) (f g : α → List β) :
    (l.flatMap fun x => f x ++ g x).Perm (l.flatMap f ++ l.flatMap g) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    have h1 : (f a ++ g a ++ (rest.flatMap fun x => f x ++ g x)).Perm
        (f a ++ g a ++ (rest.flatMap f ++ rest.flatMap g)) := ih.append_left _
    have h2 : (f a ++ g a ++ (rest.flatMap f ++ rest.flatMap g)).Perm
        (f a ++ rest.flatMap f ++ (g a ++ rest.flatMap g)) := by
      have ha1 : f a ++ g a ++ (rest.flatMap f ++ rest.flatMap g) =
          f a ++ (g a ++ rest.flatMap f) ++ rest.flatMap g := by simp [List.append_assoc]
      have ha2 : f a ++ rest.flatMap f ++ (g a ++ rest.flatMap g) =
          f a ++ (rest.flatMap f ++ g a) ++ rest.flatMap g := by simp [List.append_assoc]
      rw [ha1, ha2]
      exact (List.Perm.append_left _ List.perm_append_comm).append_right _
    exact h1.trans h2

open Classical in
/-- Spectral sum identity for `kronSum H₁ H₂`:
    `∑ k, f (h12.eigenvalues k) = ∑ i, ∑ j, f (hH₁.eigenvalues i + hH₂.eigenvalues j)`. -/
lemma kronSum_spectral_sum {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {H₁ : Matrix ι₁ ι₁ ℂ} {H₂ : Matrix ι₂ ι₂ ℂ}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) (f : ℝ → ℝ) :
    ∑ k : ι₁ × ι₂, f ((kronSum_isHermitian hH₁ hH₂).eigenvalues k) =
      ∑ i : ι₁, ∑ j : ι₂, f (hH₁.eigenvalues i + hH₂.eigenvalues j) := by
  let h12 := kronSum_isHermitian hH₁ hH₂
  let U₁ : Matrix ι₁ ι₁ ℂ := hH₁.eigenvectorUnitary.1
  let U₂ : Matrix ι₂ ι₂ ℂ := hH₂.eigenvectorUnitary.1
  have hU₁1 : U₁ * U₁ᴴ = 1 := Unitary.coe_mul_star_self hH₁.eigenvectorUnitary
  have hU₁2 : U₁ᴴ * U₁ = 1 := Unitary.coe_star_mul_self hH₁.eigenvectorUnitary
  have hU₂1 : U₂ * U₂ᴴ = 1 := Unitary.coe_mul_star_self hH₂.eigenvectorUnitary
  have hU₂2 : U₂ᴴ * U₂ = 1 := Unitary.coe_star_mul_self hH₂.eigenvectorUnitary
  let U : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ := U₁ ⊗ₖ U₂
  have hU1 : U * Uᴴ = 1 := by
    dsimp only [U]; rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU₁1, hU₂1, Matrix.one_kronecker_one]
  have hU2 : Uᴴ * U = 1 := by
    dsimp only [U]; rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU₁2, hU₂2, Matrix.one_kronecker_one]
  let d : ι₁ × ι₂ → ℝ := fun p => hH₁.eigenvalues p.1 + hH₂.eigenvalues p.2
  let D : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ := Matrix.diagonal fun p => ((d p : ℝ) : ℂ)
  have hD_herm : D.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]; ext a b; simp [D, Matrix.diagonal_apply]
  have hconj : U * D * Uᴴ = kronSum H₁ H₂ := by
    have hsp1 : H₁ = U₁ * Matrix.diagonal (fun i => ((hH₁.eigenvalues i : ℝ) : ℂ)) * U₁ᴴ := herm_spectral_decomp hH₁
    have hsp2 : H₂ = U₂ * Matrix.diagonal (fun j => ((hH₂.eigenvalues j : ℝ) : ℂ)) * U₂ᴴ := herm_spectral_decomp hH₂
    have h1_1 : (1 : Matrix ι₁ ι₁ ℂ) = U₁ * 1 * U₁ᴴ := by rw [Matrix.mul_one, hU₁1]
    have h1_2 : (1 : Matrix ι₂ ι₂ ℂ) = U₂ * 1 * U₂ᴴ := by rw [Matrix.mul_one, hU₂1]
    have hD_split : D = Matrix.diagonal (fun i => ((hH₁.eigenvalues i : ℝ) : ℂ)) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) +
        (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ Matrix.diagonal (fun j => ((hH₂.eigenvalues j : ℝ) : ℂ)) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [D, d, Matrix.diagonal_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
    rw [hD_split, Matrix.mul_add, Matrix.add_mul]
    dsimp only [U]; rw [Matrix.conjTranspose_kronecker]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    rw [← hsp1, ← hsp2, ← h1_1, ← h1_2]
    rfl
  have htr := (WireTrotter.hermFunGen_trace_conj_unitary hD_herm h12 U hU1 hU2 hconj f).1
  have hD_eig : hermFunGen hD_herm f = Matrix.diagonal (fun p => ((f (d p) : ℝ) : ℂ)) := by
    set UD := hD_herm.eigenvectorUnitary.1
    have hUD1 : UD * UDᴴ = 1 := Unitary.coe_mul_star_self _
    have hcol : ∀ k a, ((d a : ℝ) : ℂ) * UD a k = ((hD_herm.eigenvalues k : ℝ) : ℂ) * UD a k := fun k a => by
      have hmul := congrFun (hD_herm.mulVec_eigenvectorBasis k) a
      simp only [D, Matrix.mulVec_diagonal, Pi.smul_apply] at hmul
      exact hmul
    have hmul_eq : Matrix.diagonal (fun a => ((f (d a) : ℝ) : ℂ)) * UD =
        UD * Matrix.diagonal (fun k => ((f (hD_herm.eigenvalues k) : ℝ) : ℂ)) := by
      ext a k; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h0 : UD a k = 0
      · simp [h0]
      · have heq : d a = hD_herm.eigenvalues k := by
          have hsub : (((d a : ℝ) : ℂ) - ((hD_herm.eigenvalues k : ℝ) : ℂ)) * UD a k = 0 := by
            linear_combination hcol k a
          exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right h0))
        rw [heq]; ring
    unfold hermFunGen
    calc UD * Matrix.diagonal (fun k => ((f (hD_herm.eigenvalues k) : ℝ) : ℂ)) * UDᴴ
        = (Matrix.diagonal (fun a => ((f (d a) : ℝ) : ℂ)) * UD) * UDᴴ := by rw [← hmul_eq]
      _ = Matrix.diagonal (fun a => ((f (d a) : ℝ) : ℂ)) := by rw [Matrix.mul_assoc, hUD1, Matrix.mul_one]
  rw [hermFunGen_trace, hD_eig, Matrix.trace_diagonal, ← Complex.ofReal_sum, ← Complex.ofReal_sum] at htr
  exact (Complex.ofReal_inj.mp htr).trans (Fintype.sum_prod_type _)

private lemma subsetSegs_split_two_intact_perm (lenEdges : List (ℕ × ℕ × ℕ))
    {verts₁ verts₂ intact₁ intact₂ : List ℕ}
    (hdisj : ∀ v ∈ verts₁, v ∉ verts₂)
    (h1_in : ∀ (k : ℕ) (hk : k < lenEdges.length), intact₁.contains k = true →
      (lenEdges[k]'hk).1 ∈ verts₁ ∧ (lenEdges[k]'hk).2.1 ∈ verts₁)
    (h2_in : ∀ (k : ℕ) (hk : k < lenEdges.length), intact₂.contains k = true →
      (lenEdges[k]'hk).1 ∈ verts₂ ∧ (lenEdges[k]'hk).2.1 ∈ verts₂) :
    (subsetSegs lenEdges (verts₁ ++ verts₂) (intact₁ ++ intact₂)).Perm
      (subsetSegs lenEdges verts₁ intact₁ ++ (subsetSegs lenEdges verts₂ intact₂).map (shiftWireSeg verts₁.length)) := by
  set p₁ := verts₁.length
  rw [subsetSegs_eq_flatMap, subsetSegs_eq_flatMap, subsetSegs_eq_flatMap]
  have hper_k : ∀ k ∈ List.range lenEdges.length,
      (subsetEdgeSegs lenEdges (verts₁ ++ verts₂) (intact₁ ++ intact₂) k).Perm
        (subsetEdgeSegs lenEdges verts₁ intact₁ k ++
          (subsetEdgeSegs lenEdges verts₂ intact₂ k).map (shiftWireSeg p₁)) := by
    intro k hk
    have hk_lt : k < lenEdges.length := List.mem_range.mp hk
    have hget : lenEdges.getD k (0, 0, 0) = lenEdges[k]'hk_lt := by
      simp [List.getD_eq_getElem?_getD, hk_lt]
    unfold subsetEdgeSegs
    dsimp only
    rw [hget]
    set e := lenEdges[k]'hk_lt
    have hcont : (intact₁ ++ intact₂).contains k = (intact₁.contains k || intact₂.contains k) := by
      rw [Bool.eq_iff_iff]; simp
    rw [hcont]
    by_cases h1 : intact₁.contains k = true
    · have he1 : e.1 ∈ verts₁ ∧ e.2.1 ∈ verts₁ := h1_in k hk_lt h1
      have h2 : intact₂.contains k = false := by
        by_contra h2t
        have h2t' : intact₂.contains k = true := by cases hc : intact₂.contains k <;> simp_all
        exact hdisj e.1 he1.1 (h2_in k hk_lt h2t').1
      simp only [h1, h2, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
      rw [idxOf?_append_left_of_mem verts₁ verts₂ he1.1,
        idxOf?_append_left_of_mem verts₁ verts₂ he1.2,
        idxOf?_eq_none_of_not_mem verts₂ (hdisj e.1 he1.1),
        idxOf?_eq_none_of_not_mem verts₂ (hdisj e.2.1 he1.2)]
      simp
    · have h1f : intact₁.contains k = false := by cases hc : intact₁.contains k <;> simp_all
      by_cases h2 : intact₂.contains k = true
      · have he2 : e.1 ∈ verts₂ ∧ e.2.1 ∈ verts₂ := h2_in k hk_lt h2
        have hnot1 : e.1 ∉ verts₁ := fun h => hdisj e.1 h he2.1
        have hnot2 : e.2.1 ∉ verts₁ := fun h => hdisj e.2.1 h he2.2
        simp only [h1f, h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        rw [idxOf?_append_right_of_not_mem verts₁ verts₂ hnot1,
          idxOf?_append_right_of_not_mem verts₁ verts₂ hnot2,
          idxOf?_eq_none_of_not_mem verts₁ hnot1,
          idxOf?_eq_none_of_not_mem verts₁ hnot2]
        cases hix1 : verts₂.idxOf? e.1 <;> cases hix2 : verts₂.idxOf? e.2.1 <;>
          simp [shiftWireSeg, p₁]
      · have h2f : intact₂.contains k = false := by cases hc : intact₂.contains k <;> simp_all
        simp only [h1f, h2f, Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.map_append]
        by_cases he1 : e.1 ∈ verts₁ <;> by_cases he2 : e.2.1 ∈ verts₁
        · rw [idxOf?_append_left_of_mem verts₁ verts₂ he1, idxOf?_append_left_of_mem verts₁ verts₂ he2,
            idxOf?_eq_none_of_not_mem verts₂ (hdisj _ he1), idxOf?_eq_none_of_not_mem verts₂ (hdisj _ he2)]
          simp
        · rw [idxOf?_append_left_of_mem verts₁ verts₂ he1, idxOf?_append_right_of_not_mem verts₁ verts₂ he2,
            idxOf?_eq_none_of_not_mem verts₂ (hdisj _ he1), idxOf?_eq_none_of_not_mem verts₁ he2]
          cases verts₂.idxOf? e.2.1 <;> simp [shiftWireSeg, p₁]
        · rw [idxOf?_append_right_of_not_mem verts₁ verts₂ he1, idxOf?_append_left_of_mem verts₁ verts₂ he2,
            idxOf?_eq_none_of_not_mem verts₁ he1, idxOf?_eq_none_of_not_mem verts₂ (hdisj _ he2)]
          cases verts₂.idxOf? e.1 with
          | none => simp [p₁]
          | some i =>
            simp only [Option.map_some, List.map_cons, List.map_nil, shiftWireSeg,
              List.nil_append, List.append_nil, List.cons_append]
            exact (List.perm_append_singleton _ _).symm
        · rw [idxOf?_append_right_of_not_mem verts₁ verts₂ he1, idxOf?_append_right_of_not_mem verts₁ verts₂ he2,
            idxOf?_eq_none_of_not_mem verts₁ he1, idxOf?_eq_none_of_not_mem verts₁ he2]
          cases verts₂.idxOf? e.1 <;> cases verts₂.idxOf? e.2.1 <;> simp [shiftWireSeg, p₁]
  have hp1 := list_perm_flatMap_aux (List.range lenEdges.length) _ _ hper_k
  have hp2 := list_flatMap_append_perm_aux (List.range lenEdges.length)
    (subsetEdgeSegs lenEdges verts₁ intact₁)
    (fun k => (subsetEdgeSegs lenEdges verts₂ intact₂ k).map (shiftWireSeg p₁))
  have heq3 : (List.range lenEdges.length).flatMap (subsetEdgeSegs lenEdges verts₁ intact₁) ++
        (List.range lenEdges.length).flatMap (fun k => (subsetEdgeSegs lenEdges verts₂ intact₂ k).map (shiftWireSeg p₁)) =
      (List.range lenEdges.length).flatMap (subsetEdgeSegs lenEdges verts₁ intact₁) ++
        ((List.range lenEdges.length).flatMap (subsetEdgeSegs lenEdges verts₂ intact₂)).map (shiftWireSeg p₁) := by
    congr 1; exact (List.map_flatMap ..).symm
  exact hp1.trans (heq3 ▸ hp2)

open Classical in
/-- Generalization of `WireTrotter.subsetSegs_split_disjoint` to TWO disjoint vertex blocks
    `verts₁, verts₂` with independent intact edge sets `intact₁` (staying inside `verts₁`) and
    `intact₂` (staying inside `verts₂`). -/
theorem subsetSegs_split_two_intact_trace (lenEdges : List (ℕ × ℕ × ℕ))
    {verts₁ verts₂ intact₁ intact₂ : List ℕ}
    (hdisj : ∀ v ∈ verts₁, v ∉ verts₂)
    (hvalid : ∀ e ∈ lenEdges, e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2)
    (h1_in : ∀ (k : ℕ) (hk : k < lenEdges.length), intact₁.contains k = true →
      (lenEdges[k]'hk).1 ∈ verts₁ ∧ (lenEdges[k]'hk).2.1 ∈ verts₁)
    (h2_in : ∀ (k : ℕ) (hk : k < lenEdges.length), intact₂.contains k = true →
      (lenEdges[k]'hk).1 ∈ verts₂ ∧ (lenEdges[k]'hk).2.1 ∈ verts₂) :
    let segs := subsetSegs lenEdges (verts₁ ++ verts₂) (intact₁ ++ intact₂)
    let segs₁ := subsetSegs lenEdges verts₁ intact₁
    let segs₂ := subsetSegs lenEdges verts₂ intact₂
    have hv : ValidSegs (verts₁ ++ verts₂).length segs := subsetSegs_valid hvalid
    have hv₁ : ValidSegs verts₁.length segs₁ := subsetSegs_valid hvalid
    have hv₂ : ValidSegs verts₂.length segs₂ := subsetSegs_valid hvalid
    let hH := segsActHam_isHermitian (verts₁ ++ verts₂).length segs hv
    let hH₁ := segsActHam_isHermitian verts₁.length segs₁ hv₁
    let hH₂ := segsActHam_isHermitian verts₂.length segs₂ hv₂
    ∀ t : ℝ, partFn hH t = partFn hH₁ t * partFn hH₂ t := by
  intro segs segs₁ segs₂ hv hv₁ hv₂ hH hH₁ hH₂ t
  set p₁ := verts₁.length
  set p₂ := verts₂.length
  have hperm_segs : segs.Perm (segs₁ ++ segs₂.map (shiftWireSeg p₁)) :=
    subsetSegs_split_two_intact_perm lenEdges hdisj h1_in h2_in
  have hlen_app : (verts₁ ++ verts₂).length = p₁ + p₂ := List.length_append
  have hv_mid : ValidSegs (verts₁ ++ verts₂).length (segs₁ ++ segs₂.map (shiftWireSeg p₁)) :=
    fun s hs => hv s (hperm_segs.symm.subset hs)
  have hv_p12 : ValidSegs (p₁ + p₂) (segs₁ ++ segs₂.map (shiftWireSeg p₁)) := by
    intro s hs; rcases List.mem_append.mp hs with h1 | h2
    · have h := hv₁ s h1; cases s with
      | full u v l => exact ⟨by omega, by omega, h.2.2.1, h.2.2.2⟩
      | half u l => exact ⟨by omega, h.2⟩
    · exact validSegs_shiftWireSeg hv₂ s h2
  obtain ⟨U_p, hUp1, hUp2, hUpH, _⟩ := segs_perm_unitary (p := (verts₁ ++ verts₂).length) hperm_segs hv
  obtain ⟨U_s, hUs1, hUs2, hUsH⟩ := segs_append_disjoint_split (p₁ := p₁) (p₂ := p₂) segs₁ segs₂ hv₁ hv₂
  have hcast_eq : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂) (l : List WireSeg) (h1 : ValidSegs q₁ l) (h2 : ValidSegs q₂ l),
      ∃ V : Matrix (Fin (2 ^ q₂) × (Fin (segsTotalDiamonds l) → CellIdx))
                   (Fin (2 ^ q₁) × (Fin (segsTotalDiamonds l) → CellIdx)) ℂ,
        V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * segsActHam q₁ l h1 * Vᴴ = segsActHam q₂ l h2 := by
    intro q₁ q₂ hq l h1 h2; subst hq; exact ⟨1, by simp, by simp, by simp⟩
  obtain ⟨V, hV1, hV2, hVH⟩ := hcast_eq hlen_app (segs₁ ++ segs₂.map (shiftWireSeg p₁)) hv_mid hv_p12
  let U := U_s * V * U_p
  have hU1 : U * Uᴴ = 1 := by
    dsimp only [U]; rw [conjTranspose_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U_p U_pᴴ, hUp1, Matrix.one_mul, ← Matrix.mul_assoc V Vᴴ, hV1, Matrix.one_mul, hUs1]
  have hU2 : Uᴴ * U = 1 := by
    dsimp only [U]; rw [conjTranspose_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U_sᴴ U_s, hUs2, Matrix.one_mul, ← Matrix.mul_assoc Vᴴ V, hV2, Matrix.one_mul, hUp2]
  have hUH : U * segsActHam (verts₁ ++ verts₂).length segs hv * Uᴴ =
      kronSum (segsActHam p₁ segs₁ hv₁) (segsActHam p₂ segs₂ hv₂) := by
    dsimp only [U]; rw [conjTranspose_mul, conjTranspose_mul]
    calc U_s * V * U_p * segsActHam (verts₁ ++ verts₂).length segs hv * (U_pᴴ * (Vᴴ * U_sᴴ))
        = U_s * (V * (U_p * segsActHam (verts₁ ++ verts₂).length segs hv * U_pᴴ) * Vᴴ) * U_sᴴ := by simp only [Matrix.mul_assoc]
      _ = U_s * (V * segsActHam (verts₁ ++ verts₂).length (segs₁ ++ segs₂.map (shiftWireSeg p₁)) hv_mid * Vᴴ) * U_sᴴ := by rw [hUpH]
      _ = U_s * segsActHam (p₁ + p₂) (segs₁ ++ segs₂.map (shiftWireSeg p₁)) hv_p12 * U_sᴴ := by rw [hVH]
      _ = kronSum (segsActHam p₁ segs₁ hv₁) (segsActHam p₂ segs₂ hv₂) := hUsH
  let h12 := kronSum_isHermitian hH₁ hH₂
  have htr := (WireTrotter.hermFunGen_trace_conj_unitary hH h12 U hU1 hU2 hUH (fun x => Real.exp (-t * x))).1
  rw [hermFunGen_trace, hermFunGen_trace] at htr
  have hre : ∑ i, Real.exp (-t * hH.eigenvalues i) = ∑ k, Real.exp (-t * h12.eigenvalues k) :=
    Complex.ofReal_inj.mp (by simpa only [Complex.ofReal_sum] using htr.symm)
  unfold partFn
  exact hre.trans ((kronSum_spectral_sum hH₁ hH₂ (fun x => Real.exp (-t * x))).trans
    (by simp_rw [mul_add, Real.exp_add, ← Finset.mul_sum, ← Finset.sum_mul]))

lemma energyShift_of_partFn_mul {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {H : Matrix ι ι ℂ} {H₁ : Matrix ι₁ ι₁ ℂ} {H₂ : Matrix ι₂ ι₂ ℂ}
    (hH : H.IsHermitian) (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) {B : ℝ}
    (hmul : ∀ t : ℝ, partFn hH t = partFn hH₁ t * partFn hH₂ t) :
    energyShift hH B = energyShift hH₁ B + energyShift hH₂ B := by
  unfold energyShift
  rw [hmul B, hmul (2 * B), mul_div_mul_comm,
    Real.log_mul (div_pos (partFn_pos hH₁ B) (partFn_pos hH₁ (2 * B))).ne'
      (div_pos (partFn_pos hH₂ B) (partFn_pos hH₂ (2 * B))).ne',
    mul_add]

open Classical in
lemma energyShift_subsetSegs_perm_verts (lenEdges : List (ℕ × ℕ × ℕ)) (intact : List ℕ)
    {verts₁ verts₂ : List ℕ} (hnd₁ : verts₁.Nodup) (hnd₂ : verts₂.Nodup)
    (hperm : verts₁.Perm verts₂)
    (hvalid : ∀ e ∈ lenEdges, e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2) (B : ℝ) :
    energyShift (segsActHam_isHermitian verts₁.length (subsetSegs lenEdges verts₁ intact) (subsetSegs_valid hvalid)) B =
    energyShift (segsActHam_isHermitian verts₂.length (subsetSegs lenEdges verts₂ intact) (subsetSegs_valid hvalid)) B := by
  obtain ⟨U, hU1, hU2, hUH⟩ := subsetSegs_perm_verts lenEdges intact hnd₁ hnd₂ hperm hvalid
  let hH₁ := segsActHam_isHermitian verts₁.length (subsetSegs lenEdges verts₁ intact) (subsetSegs_valid hvalid)
  let hH₂ := segsActHam_isHermitian verts₂.length (subsetSegs lenEdges verts₂ intact) (subsetSegs_valid hvalid)
  have hZ : ∀ t : ℝ, partFn hH₁ t = partFn hH₂ t := fun t => by
    have htr := (WireTrotter.hermFunGen_trace_conj_unitary hH₁ hH₂ U hU1 hU2 hUH (fun x => Real.exp (-t * x))).1
    rw [hermFunGen_trace, hermFunGen_trace] at htr
    exact Complex.ofReal_inj.mp (by simpa only [partFn, Complex.ofReal_sum] using htr.symm)
  unfold energyShift; rw [hZ B, hZ (2 * B)]

open Classical in
lemma energyShift_subsetSegs_split_disjoint (lenEdges : List (ℕ × ℕ × ℕ)) (intact : List ℕ)
    {verts₁ verts₂ : List ℕ} (hdisj : ∀ v ∈ verts₁, v ∉ verts₂)
    (hvalid : ∀ e ∈ lenEdges, e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2)
    (havoid : ∀ (k : ℕ) (hk : k < lenEdges.length), intact.contains k = true →
      (lenEdges[k]'hk).1 ∉ verts₂ ∧ (lenEdges[k]'hk).2.1 ∉ verts₂) (B : ℝ) :
    energyShift (segsActHam_isHermitian (verts₁ ++ verts₂).length (subsetSegs lenEdges (verts₁ ++ verts₂) intact) (subsetSegs_valid hvalid)) B =
    energyShift (segsActHam_isHermitian verts₁.length (subsetSegs lenEdges verts₁ intact) (subsetSegs_valid hvalid)) B +
    energyShift (segsActHam_isHermitian verts₂.length (subsetSegs lenEdges verts₂ []) (subsetSegs_valid hvalid)) B := by
  obtain ⟨_, U, hU1, hU2, hUH⟩ := subsetSegs_split_disjoint lenEdges intact hdisj hvalid havoid
  let hH := segsActHam_isHermitian (verts₁ ++ verts₂).length (subsetSegs lenEdges (verts₁ ++ verts₂) intact) (subsetSegs_valid hvalid)
  let hH₁ := segsActHam_isHermitian verts₁.length (subsetSegs lenEdges verts₁ intact) (subsetSegs_valid hvalid)
  let hH₂ := segsActHam_isHermitian verts₂.length (subsetSegs lenEdges verts₂ []) (subsetSegs_valid hvalid)
  let h12 := kronSum_isHermitian hH₁ hH₂
  refine energyShift_of_partFn_mul hH hH₁ hH₂ fun t => ?_
  have htr := (WireTrotter.hermFunGen_trace_conj_unitary hH h12 U hU1 hU2 hUH (fun x => Real.exp (-t * x))).1
  rw [hermFunGen_trace, hermFunGen_trace] at htr
  have hre : ∑ i, Real.exp (-t * hH.eigenvalues i) = ∑ k, Real.exp (-t * h12.eigenvalues k) :=
    Complex.ofReal_inj.mp (by simpa only [Complex.ofReal_sum] using htr.symm)
  unfold partFn
  exact hre.trans ((kronSum_spectral_sum hH₁ hH₂ (fun x => Real.exp (-t * x))).trans
    (by simp_rw [mul_add, Real.exp_add, ← Finset.mul_sum, ← Finset.sum_mul]))

open Classical in
lemma energyShift_subsetSegs_cut_stars (lenEdges : List (ℕ × ℕ × ℕ))
    (verts : List ℕ) (hnd : verts.Nodup)
    (hvalid : ∀ e ∈ lenEdges, e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2) (B : ℝ) :
    energyShift (segsActHam_isHermitian verts.length (subsetSegs lenEdges verts []) (subsetSegs_valid hvalid)) B =
    (verts.map fun v =>
      energyShift (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid)) B).sum := by
  induction verts with
  | nil =>
    have hZ : ∀ t : ℝ,
        partFn (segsActHam_isHermitian 0 (subsetSegs lenEdges [] []) (subsetSegs_valid hvalid)) t = 1 := fun t => by
      have htr := (subsetSegs_cut_split_stars lenEdges [] List.nodup_nil hvalid).2.2 t
      have hre : (hermExp (segsActHam_isHermitian 0 (subsetSegs lenEdges [] []) (subsetSegs_valid hvalid)) t).trace =
          (partFn (segsActHam_isHermitian 0 (subsetSegs lenEdges [] []) (subsetSegs_valid hvalid)) t : ℂ) := by
        unfold hermExp partFn; rw [hermFunGen_trace, Complex.ofReal_sum]
      rw [hre] at htr; simpa using Complex.ofReal_injective (by simpa using htr)
    simp [energyShift, hZ B, hZ (2 * B)]
  | cons v rest ih =>
    rw [List.nodup_cons] at hnd
    have hsp := energyShift_subsetSegs_split_disjoint lenEdges [] (verts₁ := [v]) (verts₂ := rest)
      (fun u hu => by rcases List.mem_singleton.mp hu with rfl; exact hnd.1) hvalid
      (fun _ _ hc => by simp at hc) B
    simpa only [List.singleton_append, List.map_cons, List.sum_cons, ih hnd.2] using hsp

open Classical in
/-- Exact disconnected additivity of `z₀(U) := energyShift (List.range N, intactOfFinset U) B`:
    whenever `A` and `B` have disjoint endpoint sets, `z₀(A ∪ B) + z₀(∅) = z₀(A) + z₀(B)`. -/
lemma energyShift_subsetSegs_disjoint_add {N : ℕ} (lenEdges : List (ℕ × ℕ × ℕ))
    (hvalid : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2) (B : ℝ) :
    have hv2 : ∀ e ∈ lenEdges, e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2 := fun e he => (hvalid e he).2.2
    let z0 : Finset (Fin lenEdges.length) → ℝ := fun U =>
      energyShift (segsActHam_isHermitian (List.range N).length
        (subsetSegs lenEdges (List.range N) (intactOfFinset lenEdges.length U))
        (subsetSegs_valid hv2)) B
    ∀ A C : Finset (Fin lenEdges.length),
      Disjoint (A.biUnion (edgeEndpoints lenEdges)) (C.biUnion (edgeEndpoints lenEdges)) →
      z0 (A ∪ C) + z0 ∅ = z0 A + z0 C := by
  intro hv2 z0 A C hdisj
  let vA : List ℕ := (List.range N).filter fun v => decide (v ∈ A.biUnion (edgeEndpoints lenEdges))
  let vC : List ℕ := (List.range N).filter fun v => decide (v ∈ C.biUnion (edgeEndpoints lenEdges))
  let vR : List ℕ := (List.range N).filter fun v =>
    decide (v ∉ A.biUnion (edgeEndpoints lenEdges) ∧ v ∉ C.biUnion (edgeEndpoints lenEdges))
  have hndA : vA.Nodup := List.nodup_range.filter _
  have hndC : vC.Nodup := List.nodup_range.filter _
  have hndR : vR.Nodup := List.nodup_range.filter _
  have hdAC : ∀ v ∈ vA, v ∉ vC := fun v hvA hvC => by
    have h1 : v ∈ A.biUnion (edgeEndpoints lenEdges) := by simpa [vA] using (List.mem_filter.mp hvA).2
    have h2 : v ∈ C.biUnion (edgeEndpoints lenEdges) := by simpa [vC] using (List.mem_filter.mp hvC).2
    exact Finset.disjoint_left.mp hdisj h1 h2
  have hdAR : ∀ v ∈ vA, v ∉ vR := fun v hvA hvR => by
    have h1 : v ∈ A.biUnion (edgeEndpoints lenEdges) := by simpa [vA] using (List.mem_filter.mp hvA).2
    have h2 : v ∉ A.biUnion (edgeEndpoints lenEdges) ∧ v ∉ C.biUnion (edgeEndpoints lenEdges) := by
      simpa [vR] using (List.mem_filter.mp hvR).2
    exact h2.1 h1
  have hdCR : ∀ v ∈ vC, v ∉ vR := fun v hvC hvR => by
    have h1 : v ∈ C.biUnion (edgeEndpoints lenEdges) := by simpa [vC] using (List.mem_filter.mp hvC).2
    have h2 : v ∉ A.biUnion (edgeEndpoints lenEdges) ∧ v ∉ C.biUnion (edgeEndpoints lenEdges) := by
      simpa [vR] using (List.mem_filter.mp hvR).2
    exact h2.2 h1
  have hdACR : ∀ v ∈ vA ++ vC, v ∉ vR := fun v hv => by
    rcases List.mem_append.mp hv with h1 | h2
    · exact hdAR v h1
    · exact hdCR v h2
  have hndAC : (vA ++ vC).Nodup := List.nodup_append.mpr ⟨hndA, hndC, fun a ha b hb hab => hdAC a ha (hab ▸ hb)⟩
  have hndAll : (vA ++ vC ++ vR).Nodup := List.nodup_append.mpr ⟨hndAC, hndR, fun a ha b hb hab => hdACR a ha (hab ▸ hb)⟩
  have hperm : (List.range N).Perm (vA ++ vC ++ vR) := by
    refine (List.perm_ext_iff_of_nodup List.nodup_range hndAll).mpr fun v => ?_
    simp only [List.mem_append, List.mem_filter, List.mem_range, vA, vC, vR, decide_eq_true_eq]
    constructor
    · intro hv
      by_cases h1 : v ∈ A.biUnion (edgeEndpoints lenEdges)
      · exact Or.inl (Or.inl ⟨hv, h1⟩)
      · by_cases h2 : v ∈ C.biUnion (edgeEndpoints lenEdges)
        · exact Or.inl (Or.inr ⟨hv, h2⟩)
        · exact Or.inr ⟨hv, h1, h2⟩
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
  have hA_in : ∀ (k : ℕ) (hk : k < lenEdges.length), (intactOfFinset lenEdges.length A).contains k = true →
      (lenEdges[k]'hk).1 ∈ vA ∧ (lenEdges[k]'hk).2.1 ∈ vA := fun k hk hc => by
    rw [intactOfFinset_contains_nat A hk, decide_eq_true_eq] at hc
    have hv := hvalid _ (List.getElem_mem hk)
    refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hv.1, ?_⟩,
      List.mem_filter.mpr ⟨List.mem_range.mpr hv.2.1, ?_⟩⟩ <;>
    · rw [decide_eq_true_eq]; exact Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, hc, by simp [edgeEndpoints]⟩
  have hC_in : ∀ (k : ℕ) (hk : k < lenEdges.length), (intactOfFinset lenEdges.length C).contains k = true →
      (lenEdges[k]'hk).1 ∈ vC ∧ (lenEdges[k]'hk).2.1 ∈ vC := fun k hk hc => by
    rw [intactOfFinset_contains_nat C hk, decide_eq_true_eq] at hc
    have hv := hvalid _ (List.getElem_mem hk)
    refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hv.1, ?_⟩,
      List.mem_filter.mpr ⟨List.mem_range.mpr hv.2.1, ?_⟩⟩ <;>
    · rw [decide_eq_true_eq]; exact Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, hc, by simp [edgeEndpoints]⟩
  -- Helper: compute `z0 U` for any `U` decomposed across `(vA, U_A) ++ (vC, U_C) ++ (vR, [])`
  have hsplit_all : ∀ (U UA UC : Finset (Fin lenEdges.length)),
      (∀ k < lenEdges.length, (intactOfFinset lenEdges.length U).contains k =
        (intactOfFinset lenEdges.length UA ++ intactOfFinset lenEdges.length UC).contains k) →
      (∀ (k : ℕ) (hk : k < lenEdges.length), (intactOfFinset lenEdges.length UA).contains k = true →
        (lenEdges[k]'hk).1 ∈ vA ∧ (lenEdges[k]'hk).2.1 ∈ vA) →
      (∀ (k : ℕ) (hk : k < lenEdges.length), (intactOfFinset lenEdges.length UC).contains k = true →
        (lenEdges[k]'hk).1 ∈ vC ∧ (lenEdges[k]'hk).2.1 ∈ vC) →
      z0 U =
        energyShift (segsActHam_isHermitian vA.length (subsetSegs lenEdges vA (intactOfFinset lenEdges.length UA)) (subsetSegs_valid hv2)) B +
        energyShift (segsActHam_isHermitian vC.length (subsetSegs lenEdges vC (intactOfFinset lenEdges.length UC)) (subsetSegs_valid hv2)) B +
        energyShift (segsActHam_isHermitian vR.length (subsetSegs lenEdges vR []) (subsetSegs_valid hv2)) B := by
    intro U UA UC hcongr hUA hUC
    have hperm_eq := energyShift_subsetSegs_perm_verts lenEdges (intactOfFinset lenEdges.length U)
      List.nodup_range hndAll hperm hv2 B
    have hsegs_eq : subsetSegs lenEdges (vA ++ vC ++ vR) (intactOfFinset lenEdges.length U) =
        subsetSegs lenEdges (vA ++ vC ++ vR) (intactOfFinset lenEdges.length UA ++ intactOfFinset lenEdges.length UC) :=
      subsetSegs_congr_intact hcongr
    have hcongr_z : energyShift (segsActHam_isHermitian (vA ++ vC ++ vR).length
          (subsetSegs lenEdges (vA ++ vC ++ vR) (intactOfFinset lenEdges.length U)) (subsetSegs_valid hv2)) B =
        energyShift (segsActHam_isHermitian (vA ++ vC ++ vR).length
          (subsetSegs lenEdges (vA ++ vC ++ vR) (intactOfFinset lenEdges.length UA ++ intactOfFinset lenEdges.length UC))
          (subsetSegs_valid hv2)) B := by
      have hgen : ∀ (l₁ l₂ : List WireSeg) (hl : l₁ = l₂) (h1 : ValidSegs (vA ++ vC ++ vR).length l₁)
          (h2 : ValidSegs (vA ++ vC ++ vR).length l₂),
          energyShift (segsActHam_isHermitian (vA ++ vC ++ vR).length l₁ h1) B =
          energyShift (segsActHam_isHermitian (vA ++ vC ++ vR).length l₂ h2) B := by
        rintro _ _ rfl _ _; rfl
      exact hgen _ _ hsegs_eq _ _
    have hsp1 := energyShift_subsetSegs_split_disjoint lenEdges
      (intactOfFinset lenEdges.length UA ++ intactOfFinset lenEdges.length UC)
      (verts₁ := vA ++ vC) (verts₂ := vR) hdACR hv2
      (fun k hk hc => by
        have hor : (intactOfFinset lenEdges.length UA).contains k = true ∨
            (intactOfFinset lenEdges.length UC).contains k = true := by
          simpa [List.contains_iff_mem] using hc
        rcases hor with h | h
        · obtain ⟨h1, h2⟩ := hUA k hk h
          exact ⟨hdAR _ h1, hdAR _ h2⟩
        · obtain ⟨h1, h2⟩ := hUC k hk h
          exact ⟨hdCR _ h1, hdCR _ h2⟩) B
    have hsp2 := energyShift_of_partFn_mul _ _ _ (B := B)
      (subsetSegs_split_two_intact_trace lenEdges hdAC hv2 hUA hUC)
    calc z0 U = energyShift (segsActHam_isHermitian (vA ++ vC ++ vR).length
            (subsetSegs lenEdges (vA ++ vC ++ vR) (intactOfFinset lenEdges.length U)) (subsetSegs_valid hv2)) B := hperm_eq
      _ = energyShift (segsActHam_isHermitian (vA ++ vC ++ vR).length
            (subsetSegs lenEdges (vA ++ vC ++ vR) (intactOfFinset lenEdges.length UA ++ intactOfFinset lenEdges.length UC))
            (subsetSegs_valid hv2)) B := hcongr_z
      _ = _ := by rw [hsp1, hsp2]
  have hE_in : ∀ (k : ℕ) (hk : k < lenEdges.length), (intactOfFinset lenEdges.length ∅).contains k = true →
      (lenEdges[k]'hk).1 ∈ vA ∧ (lenEdges[k]'hk).2.1 ∈ vA := fun k hk hc => by
    rw [intactOfFinset_empty] at hc; simp at hc
  have hE_inC : ∀ (k : ℕ) (hk : k < lenEdges.length), (intactOfFinset lenEdges.length ∅).contains k = true →
      (lenEdges[k]'hk).1 ∈ vC ∧ (lenEdges[k]'hk).2.1 ∈ vC := fun k hk hc => by
    rw [intactOfFinset_empty] at hc; simp at hc
  have hAC := hsplit_all (A ∪ C) A C (fun k hk => by
    rw [Bool.eq_iff_iff, intactOfFinset_contains_nat (A ∪ C) hk, decide_eq_true_eq, Finset.mem_union,
      List.contains_iff_mem, List.mem_append, ← List.contains_iff_mem, ← List.contains_iff_mem,
      intactOfFinset_contains_nat A hk, intactOfFinset_contains_nat C hk, decide_eq_true_eq, decide_eq_true_eq]) hA_in hC_in
  have h00 := hsplit_all ∅ ∅ ∅ (fun k hk => by simp [intactOfFinset_empty]) hE_in hE_inC
  have hA0 := hsplit_all A A ∅ (fun k hk => by simp [intactOfFinset_empty]) hA_in hE_inC
  have h0C := hsplit_all C ∅ C (fun k hk => by simp [intactOfFinset_empty]) hE_in hC_in
  linarith only [hAC, h00, hA0, h0C]

open Classical in
/-- Adding two exact-degeneracy gapped Hamiltonians via `kronSum` preserves exact degeneracy and gap. -/
lemma kronSum_exact_deg_step {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {H₁ : Matrix ι₁ ι₁ ℂ} {H₂ : Matrix ι₂ ι₂ ℂ}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    {E₁ E₂ g : ℝ} {d₁ d₂ : ℕ} (hg : 0 < g)
    (hcard₁ : (Finset.univ.filter fun i => hH₁.eigenvalues i = E₁).card = d₁)
    (hdich₁ : ∀ i, hH₁.eigenvalues i = E₁ ∨ E₁ + g ≤ hH₁.eigenvalues i)
    (hcard₂ : (Finset.univ.filter fun j => hH₂.eigenvalues j = E₂).card = d₂)
    (hdich₂ : ∀ j, hH₂.eigenvalues j = E₂ ∨ E₂ + g ≤ hH₂.eigenvalues j) :
    let h12 := kronSum_isHermitian hH₁ hH₂
    (Finset.univ.filter fun k => h12.eigenvalues k = E₁ + E₂).card = d₁ * d₂ ∧
    (∀ k, h12.eigenvalues k = E₁ + E₂ ∨ E₁ + E₂ + g ≤ h12.eigenvalues k) := by
  intro h12
  refine ⟨?_, ?_⟩
  · have hsum := kronSum_spectral_sum hH₁ hH₂ (fun x => if x = E₁ + E₂ then 1 else 0)
    have hlhs : ∑ k : ι₁ × ι₂, (if h12.eigenvalues k = E₁ + E₂ then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun k => h12.eigenvalues k = E₁ + E₂).card : ℝ) := by
      simp
    have hrhs : ∑ i : ι₁, ∑ j : ι₂, (if hH₁.eigenvalues i + hH₂.eigenvalues j = E₁ + E₂ then (1 : ℝ) else 0) =
        ((d₁ * d₂ : ℕ) : ℝ) := by
      have hterm : ∀ i j,
          (if hH₁.eigenvalues i + hH₂.eigenvalues j = E₁ + E₂ then (1 : ℝ) else 0) =
          (if hH₁.eigenvalues i = E₁ then 1 else 0) * (if hH₂.eigenvalues j = E₂ then 1 else 0) := fun i j => by
        rcases hdich₁ i with h1 | h1 <;> rcases hdich₂ j with h2 | h2
        · simp [h1, h2]
        · have hne : hH₁.eigenvalues i + hH₂.eigenvalues j ≠ E₁ + E₂ := by linarith only [h1, h2, hg]
          have hne2 : hH₂.eigenvalues j ≠ E₂ := by linarith only [h2, hg]
          simp [hne, hne2]
        · have hne : hH₁.eigenvalues i + hH₂.eigenvalues j ≠ E₁ + E₂ := by linarith only [h1, h2, hg]
          have hne1 : hH₁.eigenvalues i ≠ E₁ := by linarith only [h1, hg]
          simp [hne, hne1]
        · have hne : hH₁.eigenvalues i + hH₂.eigenvalues j ≠ E₁ + E₂ := by linarith only [h1, h2, hg]
          have hne1 : hH₁.eigenvalues i ≠ E₁ := by linarith only [h1, hg]
          simp [hne, hne1]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      have hsum1 : ∑ i : ι₁, (if hH₁.eigenvalues i = E₁ then (1 : ℝ) else 0) = (d₁ : ℝ) := by simp [hcard₁]
      have hsum2 : ∑ j : ι₂, (if hH₂.eigenvalues j = E₂ then (1 : ℝ) else 0) = (d₂ : ℝ) := by simp [hcard₂]
      rw [hsum1, hsum2]; push_cast; rfl
    exact Nat.cast_injective (hlhs.symm.trans (hsum.trans hrhs))
  · intro k
    let f_bad : ℝ → ℝ := fun x => if x ≠ E₁ + E₂ ∧ x < E₁ + E₂ + g then 1 else 0
    have h0 : ∑ p, f_bad (h12.eigenvalues p) = 0 := by
      rw [kronSum_spectral_sum hH₁ hH₂ f_bad]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      dsimp only [f_bad]
      rcases hdich₁ i with h1 | h1 <;> rcases hdich₂ j with h2 | h2
      · simp [h1, h2]
      · split_ifs with hc
        · linarith only [hc.2, h1, h2]
        · rfl
      · split_ifs with hc
        · linarith only [hc.2, h1, h2]
        · rfl
      · split_ifs with hc
        · linarith only [hc.2, h1, h2, hg]
        · rfl
    have hle0 : f_bad (h12.eigenvalues k) ≤ 0 := by
      have h1 := Finset.single_le_sum (f := fun p => f_bad (h12.eigenvalues p))
        (fun p _ => by dsimp only [f_bad]; split_ifs <;> norm_num) (Finset.mem_univ k)
      linarith only [h1, h0]
    by_contra hnot; push Not at hnot
    have h1 : f_bad (h12.eigenvalues k) = 1 := by dsimp only [f_bad]; simp [hnot]
    linarith only [h1, hle0]

open Classical in
/-- Exact low-energy mean additivity for `kronSum H₁ H₂` when `H₁` has rank-`d₁` low cluster in
    `[E₁, E₁ + W]` (`W < g_inv_r / 2 ≤ g / 2`) and `H₂` has exact rank-`d₂` ground energy `E₂` with gap `g`. -/
lemma kronSum_lowMean_add_exact_deg {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {H₁ : Matrix ι₁ ι₁ ℂ} {H₂ : Matrix ι₂ ι₂ ℂ}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    {W g g_inv_r E₂ : ℝ} {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hg_inv : 0 < g_inv_r) (hg_le : g_inv_r ≤ g) (hW_lt : W < g_inv_r / 2)
    (hcard₁ : (Finset.univ.filter fun i => hH₁.eigenvalues i ≤ hermGroundEnergy hH₁ + W).card = d₁)
    (hdich₁ : ∀ i, hH₁.eigenvalues i ≤ hermGroundEnergy hH₁ + W ∨ hermGroundEnergy hH₁ + g ≤ hH₁.eigenvalues i)
    (hcard₂ : (Finset.univ.filter fun j => hH₂.eigenvalues j = E₂).card = d₂)
    (hdich₂ : ∀ j, hH₂.eigenvalues j = E₂ ∨ E₂ + g ≤ hH₂.eigenvalues j) :
    let h12 := kronSum_isHermitian hH₁ hH₂
    let P12 := hermFunGen h12 (fun lam => if lam < hermGroundEnergy h12 + g_inv_r / 2 then 1 else 0)
    let P1 := hermFunGen hH₁ (fun lam => if lam < hermGroundEnergy hH₁ + g_inv_r / 2 then 1 else 0)
    ((P12 * kronSum H₁ H₂).trace).re / ((d₁ * d₂ : ℕ) : ℝ) =
      ((P1 * H₁).trace).re / (d₁ : ℝ) + E₂ := by
  intro h12 P12 P1
  set E₁ := hermGroundEnergy hH₁
  have hE₂ : hermGroundEnergy hH₂ = E₂ := by
    have hne : (Finset.univ.filter fun j => hH₂.eigenvalues j = E₂).Nonempty :=
      Finset.card_pos.mp (by rw [hcard₂]; exact hd₂)
    obtain ⟨j₀, hj₀⟩ := hne
    have hle : hermGroundEnergy hH₂ ≤ E₂ :=
      (Finset.mem_filter.mp hj₀).2 ▸ hermGroundEnergy_le_eigenvalues hH₂ j₀
    obtain ⟨j₁, hj₁⟩ := exists_eigenvalue_eq_matGroundEnergy_gen hH₂
    have hge : E₂ ≤ hermGroundEnergy hH₂ := by
      rw [← matGroundEnergy_eq_hermGroundEnergy_local hH₂, ← hj₁]
      rcases hdich₂ j₁ with h | h <;> linarith only [h, hg_inv, hg_le]
    exact le_antisymm hle hge
  have hE12 : hermGroundEnergy h12 = E₁ + E₂ := by
    rw [hermGroundEnergy_kronSum hH₁ hH₂, hE₂]
  have htr12 : ((P12 * kronSum H₁ H₂).trace).re =
      ∑ k : ι₁ × ι₂, (if h12.eigenvalues k < E₁ + E₂ + g_inv_r / 2 then 1 else 0) * h12.eigenvalues k := by
    have hmul : P12 * kronSum H₁ H₂ =
        hermFunGen h12 (fun lam => (if lam < E₁ + E₂ + g_inv_r / 2 then 1 else 0) * lam) := by
      dsimp only [P12]; rw [hE12]; conv_lhs => arg 2; rw [← hermFunGen_id h12]
      rw [hermFunGen_mul]; rfl
    rw [hmul, hermFunGen_trace_re]
  have htr1 : ((P1 * H₁).trace).re =
      ∑ i : ι₁, (if hH₁.eigenvalues i < E₁ + g_inv_r / 2 then 1 else 0) * hH₁.eigenvalues i := by
    have hmul : P1 * H₁ = hermFunGen hH₁ (fun lam => (if lam < E₁ + g_inv_r / 2 then 1 else 0) * lam) := by
      dsimp only [P1]; conv_lhs => arg 2; rw [← hermFunGen_id hH₁]
      rw [hermFunGen_mul]; rfl
    rw [hmul, hermFunGen_trace_re]
  rw [htr12, htr1, kronSum_spectral_sum hH₁ hH₂ (fun lam => (if lam < E₁ + E₂ + g_inv_r / 2 then 1 else 0) * lam)]
  have hterm : ∀ i j,
      (if hH₁.eigenvalues i + hH₂.eigenvalues j < E₁ + E₂ + g_inv_r / 2 then (1 : ℝ) else 0) *
        (hH₁.eigenvalues i + hH₂.eigenvalues j) =
      (if hH₂.eigenvalues j = E₂ then (1 : ℝ) else 0) *
        ((if hH₁.eigenvalues i < E₁ + g_inv_r / 2 then (1 : ℝ) else 0) * hH₁.eigenvalues i +
         (if hH₁.eigenvalues i ≤ E₁ + W then (1 : ℝ) else 0) * E₂) := fun i j => by
    have hge1 : E₁ ≤ hH₁.eigenvalues i := hermGroundEnergy_le_eigenvalues hH₁ i
    rcases hdich₂ j with h2 | h2
    · rcases hdich₁ i with h1 | h1
      · have hlt1 : hH₁.eigenvalues i < E₁ + g_inv_r / 2 := by linarith only [h1, hW_lt]
        have hlt12 : hH₁.eigenvalues i + E₂ < E₁ + E₂ + g_inv_r / 2 := by linarith only [h1, hW_lt]
        simp [h2, h1, hlt1, hlt12]
      · have hnl1 : ¬ hH₁.eigenvalues i < E₁ + g_inv_r / 2 := fun h => by linarith only [h, h1, hg_le, hg_inv]
        have hnw1 : ¬ hH₁.eigenvalues i ≤ E₁ + W := fun h => by linarith only [h, h1, hW_lt, hg_le, hg_inv]
        have hnl12 : ¬ hH₁.eigenvalues i + E₂ < E₁ + E₂ + g_inv_r / 2 := fun h => by linarith only [h, h1, hg_le, hg_inv]
        simp [h2, hnl1, hnw1, hnl12]
    · have hne2 : hH₂.eigenvalues j ≠ E₂ := by linarith only [h2, hg_le, hg_inv]
      have hnl12 : ¬ hH₁.eigenvalues i + hH₂.eigenvalues j < E₁ + E₂ + g_inv_r / 2 := fun h => by linarith only [h, hge1, h2, hg_le, hg_inv]
      simp [hne2, hnl12]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum2 : ∑ j : ι₂, (if hH₂.eigenvalues j = E₂ then (1 : ℝ) else 0) = (d₂ : ℝ) := by
    simp [hcard₂]
  have hsum1 : ∑ i : ι₁, (if hH₁.eigenvalues i ≤ E₁ + W then (1 : ℝ) else 0) = (d₁ : ℝ) := by
    simp [hcard₁]
  rw [hsum2, hsum1]
  set S₁ := ∑ i : ι₁, (if hH₁.eigenvalues i < E₁ + g_inv_r / 2 then (1 : ℝ) else 0) * hH₁.eigenvalues i
  have hd1_ne : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁.ne'
  have hd2_ne : (d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₂.ne'
  push_cast; field_simp [hd1_ne, hd2_ne]

open Classical in
/-- Polymorphic transport of low-energy mean across unitary equivalences `H_r ~ H_vo ~ kronSum H₁ H₂`
    when `H₁` has rank-`d₁` low cluster and `H₂` has exact rank-`d₂` ground energy `E₂`. -/
private lemma lowMean_transport_kronSum {ι_r ι_vo ι₁ ι₂ : Type}
    [Fintype ι_r] [DecidableEq ι_r] [Nonempty ι_r]
    [Fintype ι_vo] [DecidableEq ι_vo] [Nonempty ι_vo]
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {H_r : Matrix ι_r ι_r ℂ} {H_vo : Matrix ι_vo ι_vo ℂ}
    {H₁ : Matrix ι₁ ι₁ ℂ} {H₂ : Matrix ι₂ ι₂ ℂ}
    (hH_r : H_r.IsHermitian) (hH_vo : H_vo.IsHermitian)
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (U_p : Matrix ι_vo ι_r ℂ) (hUp1 : U_p * U_pᴴ = 1) (hUp2 : U_pᴴ * U_p = 1) (hUpH : U_p * H_r * U_pᴴ = H_vo)
    (U_s : Matrix (ι₁ × ι₂) ι_vo ℂ) (hUs1 : U_s * U_sᴴ = 1) (hUs2 : U_sᴴ * U_s = 1) (hUsH : U_s * H_vo * U_sᴴ = kronSum H₁ H₂)
    {W g g_inv_r E₂ : ℝ} {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hg_inv : 0 < g_inv_r) (hg_le : g_inv_r ≤ g) (hW_lt : W < g_inv_r / 2)
    (hcard₁ : (Finset.univ.filter fun i => hH₁.eigenvalues i ≤ hermGroundEnergy hH₁ + W).card = d₁)
    (hdich₁ : ∀ i, hH₁.eigenvalues i ≤ hermGroundEnergy hH₁ + W ∨ hermGroundEnergy hH₁ + g ≤ hH₁.eigenvalues i)
    (hcard₂ : (Finset.univ.filter fun j => hH₂.eigenvalues j = E₂).card = d₂)
    (hdich₂ : ∀ j, hH₂.eigenvalues j = E₂ ∨ E₂ + g ≤ hH₂.eigenvalues j) :
    ((hermFunGen hH_r (fun lam => if lam < hermGroundEnergy hH_r + g_inv_r / 2 then 1 else 0) * H_r).trace).re /
      ((d₁ * d₂ : ℕ) : ℝ) =
    ((hermFunGen hH₁ (fun lam => if lam < hermGroundEnergy hH₁ + g_inv_r / 2 then 1 else 0) * H₁).trace).re /
      (d₁ : ℝ) + E₂ := by
  have hmean_u : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
      [Fintype β] [DecidableEq β] [Nonempty β]
      {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
      (U : Matrix β α ℂ), U * Uᴴ = 1 → Uᴴ * U = 1 → U * A * Uᴴ = B →
      ((hermFunGen hA (fun lam => if lam < hermGroundEnergy hA + g_inv_r / 2 then 1 else 0) * A).trace).re =
      ((hermFunGen hB (fun lam => if lam < hermGroundEnergy hB + g_inv_r / 2 then 1 else 0) * B).trace).re := by
    intro α β _ _ _ _ _ _ A B hA hB U hU1 hU2 hUH
    have hE := WireTrotter.hermGroundEnergy_conj_unitary hA hB U hU1 hU2 hUH
    have hm1 : hermFunGen hA (fun lam => if lam < hermGroundEnergy hA + g_inv_r / 2 then 1 else 0) * A =
        hermFunGen hA (fun lam => (if lam < hermGroundEnergy hA + g_inv_r / 2 then 1 else 0) * lam) := by
      conv_lhs => arg 2; rw [← hermFunGen_id hA]
      rw [hermFunGen_mul]; rfl
    have hm2 : hermFunGen hB (fun lam => if lam < hermGroundEnergy hB + g_inv_r / 2 then 1 else 0) * B =
        hermFunGen hB (fun lam => (if lam < hermGroundEnergy hA + g_inv_r / 2 then 1 else 0) * lam) := by
      rw [hE]
      conv_lhs => arg 2; rw [← hermFunGen_id hB]
      rw [hermFunGen_mul]; rfl
    rw [hm1, hm2, hermFunGen_trace_re, hermFunGen_trace_re]
    have htr := (WireTrotter.hermFunGen_trace_conj_unitary hA hB U hU1 hU2 hUH
      (fun lam => (if lam < hermGroundEnergy hA + g_inv_r / 2 then 1 else 0) * lam)).1
    rw [hermFunGen_trace, hermFunGen_trace] at htr
    exact Complex.ofReal_inj.mp (by simpa only [Complex.ofReal_sum] using htr.symm)
  rw [hmean_u hH_r hH_vo U_p hUp1 hUp2 hUpH,
    hmean_u hH_vo (kronSum_isHermitian hH₁ hH₂) U_s hUs1 hUs2 hUsH]
  exact kronSum_lowMean_add_exact_deg hH₁ hH₂ hd₁ hd₂ hg_inv hg_le hW_lt hcard₁ hdich₁ hcard₂ hdich₂

open Classical in
/-- Every all-cut `subsetSegs lenEdges verts []` (`verts.Nodup`, `verts ⊆ range N`) has exact
    ground degeneracy `2 ^ verts.length` at `(verts.map E0_star).sum` and universal gap `P.g_net`! -/
lemma cut_verts_exact_deg_spectrum {h : BaseTraceHyp} (P : Sec6Params h)
    {C_Lsub : ℝ} (hCL_ge : P.C_Lg ≤ C_Lsub)
    (hsub_spec : ∀ {N : ℕ} (hN : 1 ≤ N) (lenEdges : List (ℕ × ℕ × ℕ)) (L : ℕ)
      (hL_C : C_Lsub * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ))
      (hvalid : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ L ≤ e.2.2 ∧ e.2.2 ≤ 2 * L)
      (_hdeg : ∀ v : Fin N, Fintype.card (Inc
        (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩ : Fin N))
        (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩ : Fin N)) v) ≤ 3)
      (verts : List ℕ) (_hnd : verts.Nodup) (_hsub : ∀ v ∈ verts, v < N)
      (intact : List ℕ)
      (_havoid : ∀ (k : ℕ) (hk : k < lenEdges.length), intact.contains k = true →
        (lenEdges[k]'hk).1 ∈ verts ∧ (lenEdges[k]'hk).2.1 ∈ verts),
        let segs := subsetSegs lenEdges verts intact
        have hval_segs : ValidSegs verts.length segs :=
          subsetSegs_valid (validSegs2_of_hvalid P hCL_ge hN hL_C hvalid)
        let hH := segsActHam_isHermitian verts.length segs hval_segs
        let E₀ := hermGroundEnergy hH
        let W := 64 * Real.exp (-P.c_g * (L : ℝ))
        let P_low := hermFunGen hH (fun lam => if lam < E₀ + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then 1 else 0)
        let z_bar := ((P_low * segsActHam verts.length segs hval_segs).trace).re / ((2 ^ verts.length : ℕ) : ℝ)
        let shift := (segsTotalDiamonds segs : ℝ) / 4
        W ≤ (1 : ℝ) / (8 * (P.g_inv : ℝ)) ∧
        (Finset.univ.filter fun i => hH.eigenvalues i ≤ E₀ + W).card = 2 ^ verts.length ∧
        (∀ i, hH.eigenvalues i ≤ E₀ + W ∨ E₀ + P.g_net ≤ hH.eigenvalues i) ∧
        CompSpectralSpec verts.length segs hval_segs P.g_inv (E₀ + shift) (z_bar + shift))
    {N : ℕ} (hN : 1 ≤ N) (lenEdges : List (ℕ × ℕ × ℕ)) (L : ℕ)
    (hL_C : C_Lsub * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ))
    (hvalid : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ L ≤ e.2.2 ∧ e.2.2 ≤ 2 * L)
    (hdeg : ∀ v : Fin N, Fintype.card (Inc
      (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩ : Fin N))
      (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩ : Fin N)) v) ≤ 3)
    (verts : List ℕ) (hnd : verts.Nodup) (hsub : ∀ v ∈ verts, v < N) :
    have hv2 : ∀ e ∈ lenEdges, e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2 := validSegs2_of_hvalid P hCL_ge hN hL_C hvalid
    let hH := segsActHam_isHermitian verts.length (subsetSegs lenEdges verts []) (subsetSegs_valid hv2)
    let E_star : ℕ → ℝ := fun v =>
      hermGroundEnergy (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hv2))
    (Finset.univ.filter fun i => hH.eigenvalues i = (verts.map E_star).sum).card = 2 ^ verts.length ∧
    (∀ i, hH.eigenvalues i = (verts.map E_star).sum ∨ (verts.map E_star).sum + P.g_net ≤ hH.eigenvalues i) := by
  intro hv2 hH E_star
  induction verts with
  | nil =>
    have hnil : subsetSegs lenEdges [] [] = [] := by
      unfold subsetSegs; rw [List.flatMap_eq_nil_iff]; intro k _; simp [List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hE0 : hermGroundEnergy (segsActHam_isHermitian 0 (subsetSegs lenEdges [] []) (subsetSegs_valid hv2)) = 0 := by
      simpa using (subsetSegs_cut_split_stars lenEdges [] List.nodup_nil hv2).2.1
    have hcard_univ : Fintype.card (Fin (2 ^ 0) × (Fin (segsTotalDiamonds (subsetSegs lenEdges [] [])) → CellIdx)) = 1 := by
      have hM0 : segsTotalDiamonds (subsetSegs lenEdges [] []) = 0 := by rw [hnil]; rfl
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, hM0]; rfl
    have hval0 : ∀ i, (segsActHam_isHermitian 0 (subsetSegs lenEdges [] []) (subsetSegs_valid hv2)).eigenvalues i = 0 := by
      obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_matGroundEnergy_gen
        (segsActHam_isHermitian 0 (subsetSegs lenEdges [] []) (subsetSegs_valid hv2))
      have hi₀_eq : (segsActHam_isHermitian 0 (subsetSegs lenEdges [] []) (subsetSegs_valid hv2)).eigenvalues i₀ = 0 :=
        hi₀.trans ((matGroundEnergy_eq_hermGroundEnergy_local _).trans hE0)
      have hsubsing : Subsingleton (Fin (2 ^ 0) × (Fin (segsTotalDiamonds (subsetSegs lenEdges [] [])) → CellIdx)) :=
        Fintype.card_le_one_iff_subsingleton.mp (by omega)
      intro i; rw [Subsingleton.elim i i₀]; exact hi₀_eq
    simp only [List.length_nil, pow_zero, List.map_nil, List.sum_nil]
    refine ⟨?_, fun i => Or.inl (hval0 i)⟩
    have hall : (Finset.univ.filter fun i => (segsActHam_isHermitian 0 (subsetSegs lenEdges [] []) (subsetSegs_valid hv2)).eigenvalues i = 0) =
        Finset.univ := by
      ext i; simp [hval0 i]
    rw [hall, Finset.card_univ, hcard_univ]
  | cons v rest ih =>
    rw [List.nodup_cons] at hnd
    have hv_lt : v < N := hsub v List.mem_cons_self
    have hrest_lt : ∀ w ∈ rest, w < N := fun w hw => hsub w (List.mem_cons_of_mem _ hw)
    obtain ⟨hrcard, hrdich⟩ := ih hnd.2 hrest_lt
    -- Kramers exact 2-fold degeneracy for `[v]`
    have hstar_gap := hsub_spec hN lenEdges L hL_C hvalid hdeg [v] (List.nodup_singleton v)
      (fun w hw => by rcases List.mem_singleton.mp hw with rfl; exact hv_lt) [] (fun _ _ hc => by simp at hc)
    have hkr := segsActHam_kramers_ground_mult_ge_two (subsetSegs lenEdges [v] []) (subsetSegs_valid hv2)
    obtain ⟨hv_card, hv_dich⟩ := kramers_deg2_of_lowCluster
      (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hv2))
      (by positivity : 0 ≤ 64 * Real.exp (-P.c_g * (L : ℝ))) hkr hstar_gap.2.1 hstar_gap.2.2.1
    -- Split `[v] ++ rest` via `subsetSegs_split_disjoint`
    obtain ⟨_, U, hU1, hU2, hUH⟩ := subsetSegs_split_disjoint lenEdges [] (verts₁ := [v]) (verts₂ := rest)
      (fun w hw => by rcases List.mem_singleton.mp hw with rfl; exact hnd.1) hv2 (fun _ _ hc => by simp at hc)
    have hks := kronSum_exact_deg_step
      (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hv2))
      (segsActHam_isHermitian rest.length (subsetSegs lenEdges rest []) (subsetSegs_valid hv2))
      P.hg_net hv_card hv_dich hrcard hrdich
    -- Transport exact-degeneracy & gap back across unitary `U`!
    let hH_vr := segsActHam_isHermitian ([v] ++ rest).length (subsetSegs lenEdges ([v] ++ rest) []) (subsetSegs_valid hv2)
    let h12 := kronSum_isHermitian
      (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hv2))
      (segsActHam_isHermitian rest.length (subsetSegs lenEdges rest []) (subsetSegs_valid hv2))
    have hsum_eq : ∀ f : ℝ → ℝ, ∑ i, f (hH_vr.eigenvalues i) = ∑ j, f (h12.eigenvalues j) := fun f => by
      have htr := (WireTrotter.hermFunGen_trace_conj_unitary hH_vr h12 U hU1 hU2 hUH f).1
      rw [hermFunGen_trace, hermFunGen_trace] at htr
      exact Complex.ofReal_inj.mp (by simpa only [Complex.ofReal_sum] using htr.symm)
    set Etot := E_star v + (rest.map E_star).sum
    have hks2 : ∀ j, h12.eigenvalues j = Etot ∨ Etot + P.g_net ≤ h12.eigenvalues j := hks.2
    have hcard_vr : (Finset.univ.filter fun i => hH_vr.eigenvalues i = Etot).card = 2 * 2 ^ rest.length := by
      have h1 := hsum_eq (fun x => if x = Etot then 1 else 0)
      simp only [Finset.sum_boole] at h1
      have hnat : (Finset.univ.filter fun i => hH_vr.eigenvalues i = Etot).card =
          (Finset.univ.filter fun j => h12.eigenvalues j = Etot).card := Nat.cast_injective h1
      exact hnat.trans hks.1
    have hdich_vr : ∀ i, hH_vr.eigenvalues i = Etot ∨ Etot + P.g_net ≤ hH_vr.eigenvalues i := fun i => by
      let f_bad : ℝ → ℝ := fun x => if x ≠ Etot ∧ x < Etot + P.g_net then 1 else 0
      have h0 : ∑ k, f_bad (hH_vr.eigenvalues k) = 0 := by
        rw [hsum_eq f_bad]
        refine Finset.sum_eq_zero fun j _ => ?_
        dsimp only [f_bad]
        rcases hks2 j with h1 | h2
        · simp [h1]
        · split_ifs with hc
          · linarith only [hc.2, h2]
          · rfl
      have hle0 : f_bad (hH_vr.eigenvalues i) ≤ 0 := by
        have h1 := Finset.single_le_sum (f := fun k => f_bad (hH_vr.eigenvalues k))
          (fun k _ => by dsimp only [f_bad]; split_ifs <;> norm_num) (Finset.mem_univ i)
        linarith only [h1, h0]
      by_contra hnot; push Not at hnot
      have h1 : f_bad (hH_vr.eigenvalues i) = 1 := by dsimp only [f_bad]; simp [hnot]
      linarith only [h1, hle0]
    simpa only [List.singleton_append, List.length_cons, pow_succ, mul_comm (2 ^ rest.length) 2,
      List.map_cons, List.sum_cons, Etot] using And.intro hcard_vr hdich_vr

/-! ## Section 3: Möbius Cluster Tail Bound (`energyShift_mobius_tail_bound`) -/

/-- Telescopic product bound: if `∀ v, ‖f v - 1‖ ≤ r` and `|ι| * r ≤ 1 / 4`, then
    `‖∏ v, f v - 1‖ ≤ 2 * |ι| * r`. -/
private lemma norm_prod_sub_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℂ) {r : ℝ} (hr : 0 ≤ r) (hbd : ∀ v : ι, ‖f v - 1‖ ≤ r)
    (hsm : (Fintype.card ι : ℝ) * r ≤ 1 / 4) :
    ‖(∏ v : ι, f v) - 1‖ ≤ 2 * (Fintype.card ι : ℝ) * r := by
  have hgen : ∀ s : Finset ι, (s.card : ℝ) * r ≤ 1 / 4 →
      ‖(∏ v ∈ s, f v) - 1‖ ≤ (1 + r) ^ s.card - 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hcard
      have hcs : (s.card : ℝ) * r ≤ 1 / 4 := by
        rw [Finset.card_insert_of_notMem ha] at hcard; push_cast at hcard; nlinarith only [hcard, hr]
      have hih := ih hcs
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
      have hsplit : f a * (∏ v ∈ s, f v) - 1 =
          (f a - 1) * (∏ v ∈ s, f v) + ((∏ v ∈ s, f v) - 1) := by ring
      rw [hsplit]
      have hprod_le : ‖∏ v ∈ s, f v‖ ≤ (1 + r) ^ s.card := by
        have htri := norm_sub_norm_le (∏ v ∈ s, f v) (1 : ℂ)
        have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
        linarith only [htri, h1, hih]
      calc ‖(f a - 1) * (∏ v ∈ s, f v) + ((∏ v ∈ s, f v) - 1)‖
          ≤ ‖f a - 1‖ * ‖∏ v ∈ s, f v‖ + ‖(∏ v ∈ s, f v) - 1‖ :=
            le_trans (norm_add_le _ _) (by rw [norm_mul])
        _ ≤ r * (1 + r) ^ s.card + ((1 + r) ^ s.card - 1) :=
            add_le_add (mul_le_mul (hbd a) hprod_le (norm_nonneg _) hr) hih
        _ = (1 + r) ^ s.card * (1 + r) - 1 := by ring
  have h1 := hgen Finset.univ (by simpa using hsm)
  rw [Finset.card_univ] at h1
  have h2 : (1 + r) ^ Fintype.card ι - 1 ≤ 2 * ((Fintype.card ι : ℝ) * r) := by
    have hexp : (1 + r) ^ Fintype.card ι ≤ Real.exp ((Fintype.card ι : ℝ) * r) := by
      calc (1 + r) ^ Fintype.card ι ≤ (Real.exp r) ^ Fintype.card ι :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp r]) _
        _ = Real.exp ((Fintype.card ι : ℝ) * r) := (Real.exp_nat_mul r _).symm
    set u := (Fintype.card ι : ℝ) * r
    have hu_nn : 0 ≤ u := by positivity
    have hq := Real.exp_bound (x := u) (by rw [abs_of_nonneg hu_nn]; linarith only [hsm]) (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      pow_zero, pow_one, div_one, zero_add] at hq
    norm_num at hq
    have hub := (abs_le.mp hq).2
    nlinarith only [hexp, hub, hu_nn, hsm]
  linarith only [h1, h2]

private lemma mobiusCoeff_const_add_local {E : Type*} [DecidableEq E]
    (c : ℝ) (f : Finset E → ℝ) {T : Finset E} (hT : T ≠ ∅) :
    mobiusCoeff (fun U => c + f U) T = mobiusCoeff f T := by
  have hconst : mobiusCoeff (fun _ : Finset E => c) T = 0 := by
    let g : Finset E → ℝ := fun S => if S = ∅ then c else 0
    have hsum : ∀ R : Finset E, c = ∑ S ∈ R.powerset, g S := fun R => by
      rw [Finset.sum_eq_single (∅ : Finset E)]
      · simp [g]
      · intro S _ hS; simp [g, hS]
      · intro hm; exact absurd (Finset.empty_mem_powerset R) hm
    have h := mobius_coeff_eq (fun _ => c) g hsum T
    rw [← h]; simp [g, hT]
  unfold mobiusCoeff at hconst ⊢
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hconst, zero_add]

open Classical in
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Möbius Energy-Shift Cluster Tail Bound (`energyShift_mobius_tail_bound`, Section 6.5)**:
    For every max-degree-3 graph `(N, lenEdges)` (`N ≥ 1`, `m_e ∈ [L, 2 L]`,
    `L ≥ C_L_tail * (log (N + 2) + 1)`), the sum of `|mobiusCoeff z₀ T|` over all edge subsets `T`
    of size `> P.k_cut` is bounded by `P.rhoB L hL2 ^ L * exp(-20 * L)`. -/
theorem energyShift_mobius_tail_bound {h : BaseTraceHyp} (P : Sec6Params h) :
    ∃ (C_L_tail : ℝ) (hCL_ge : max P.C_Lg (24 * (P.K_ξ : ℝ) * ((P.S.a_star0 : ℝ) + 2)) ≤ C_L_tail),
      ∀ {N : ℕ} (hN : 1 ≤ N) (lenEdges : List (ℕ × ℕ × ℕ)) (L : ℕ)
        (hL_C : C_L_tail * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ))
        (hvalid : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ L ≤ e.2.2 ∧ e.2.2 ≤ 2 * L)
        (_hdeg : ∀ v : Fin N, Fintype.card (Inc
          (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩ : Fin N))
          (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩ : Fin N)) v) ≤ 3),
          have hL2 : 2 ≤ L := by
            have hlog : 0 ≤ Real.log ((N : ℝ) + 2) :=
              Real.log_nonneg (by have hNr : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN; linarith only [hNr])
            have hCL2 : (2 : ℝ) ≤ C_L_tail :=
              le_trans (by have hnn : (0 : ℝ) ≤ (P.S.a_star0 : ℝ) := Nat.cast_nonneg _; linarith only [hnn, P.hCLg_ge])
                (le_trans (le_max_left _ _) hCL_ge)
            exact_mod_cast (by nlinarith only [hL_C, hlog, hCL2] : (2 : ℝ) ≤ (L : ℝ))
          have hv2 : ∀ e ∈ lenEdges, e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2 :=
            validSegs2_of_hvalid P (le_trans (le_max_left _ _) hCL_ge) hN hL_C hvalid
          let z0 : Finset (Fin lenEdges.length) → ℝ := fun U =>
            energyShift (segsActHam_isHermitian (List.range N).length
              (subsetSegs lenEdges (List.range N) (intactOfFinset lenEdges.length U))
              (subsetSegs_valid hv2)) (P.B L)
          ∑ T ∈ (Finset.univ : Finset (Finset (Fin lenEdges.length))).filter (fun T => P.k_cut < T.card),
            |mobiusCoeff z0 T| ≤ P.rhoB L hL2 ^ L * Real.exp (-20 * (L : ℝ)) := by
  have h2CB : 1 ≤ 2 * P.C_B := by linarith [P.C_B_ge_8]
  have hK12 : (12 : ℝ) ≤ (P.K_ξ : ℝ) := by exact_mod_cast P.hK_ξ
  have hK_pos : (0 : ℝ) < (P.K_ξ : ℝ) := by linarith only [hK12]
  obtain ⟨c_tm_a, C_tm_a, L_w0, hc_tm_a, hC_tm_a, hLw0_24K, hwire⟩ := wireRemainder_with_halfLen P
  obtain ⟨c_loc, C_loc, a_loc0, _ha_loc0_S, hc_loc, hC_loc, hloc⟩ :=
    localStar_allQVal_bounds P.S (2 * (P.K_ξ : ℝ) * (2 * P.C_B)) (by nlinarith only [h2CB, hK12])
      c_tm_a C_tm_a hc_tm_a hC_tm_a
  let C_L_q : ℝ := (Real.log (3072 * P.C₀ + 2) + 2) / (P.c₀ / 8)
  let C_L_loc : ℝ := 2 * (P.K_ξ : ℝ) * ((Real.log (16 * C_loc + 2) + 2) / c_loc + 1)
  let C_L_base : ℝ := max (max P.C_Lg (24 * (P.K_ξ : ℝ) * ((P.S.a_star0 : ℝ) + 2)))
    (max (max (L_w0 : ℝ) (P.L_odd_B : ℝ)) (max ((P.K_ξ : ℝ) * ((a_loc0 : ℝ) + 2)) 10))
  let C_L_tail : ℝ := max C_L_base (max C_L_q C_L_loc)
  have hCL_ge : max P.C_Lg (24 * (P.K_ξ : ℝ) * ((P.S.a_star0 : ℝ) + 2)) ≤ C_L_tail :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨C_L_tail, hCL_ge, ?_⟩
  intro N hN lenEdges L hL_C hvalid hdeg hL2 hv2 z0
  have hlogN_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by have hNr : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN; linarith only [hNr])
  have hCL_nn : 0 ≤ C_L_tail := le_trans (by positivity) (le_trans (le_max_right _ _) hCL_ge)
  have hL_ge_CL : C_L_tail ≤ (L : ℝ) := by nlinarith only [hL_C, hlogN_nn, hCL_nn]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL_w0 : L_w0 ≤ L := by
    have h1 : (L_w0 : ℝ) ≤ (L : ℝ) :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))) hL_ge_CL
    exact_mod_cast h1
  have hL_oddB : P.L_odd_B ≤ L := by
    have h1 : (P.L_odd_B : ℝ) ≤ (L : ℝ) :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))) hL_ge_CL
    exact_mod_cast h1
  have hL_10 : 10 ≤ L := by
    have h1 : (10 : ℝ) ≤ (L : ℝ) :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))) hL_ge_CL
    exact_mod_cast h1
  let mE := lenEdges.length
  let src : Fin mE → Fin N := fun e => ⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩
  let dst : Fin mE → Fin N := fun e => ⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩
  let mLen : Fin mE → ℕ := fun e => (lenEdges[e.val]'e.isLt).2.2
  let a := L / P.K_ξ
  let bL : Fin mE → ℕ := fun e => cutHalfLen (mLen e) true - a
  let bR : Fin mE → ℕ := fun e => cutHalfLen (mLen e) false - a
  have haS : P.S.a_star0 ≤ a := by
    have hr : 24 * (P.K_ξ : ℝ) * ((P.S.a_star0 : ℝ) + 2) ≤ (L : ℝ) :=
      le_trans (le_trans (le_max_right _ _) hCL_ge) hL_ge_CL
    have hnat : 24 * P.K_ξ * (P.S.a_star0 + 2) ≤ L := by
      have : ((24 * P.K_ξ * (P.S.a_star0 + 2) : ℕ) : ℝ) ≤ (L : ℝ) := by push_cast; linarith only [hr]
      exact_mod_cast this
    dsimp [a]; exact (Nat.le_div_iff_mul_le (by have := P.hK_ξ; omega)).mpr (by nlinarith [P.hK_ξ, P.S.ha_star0])
  have ha1 : 1 ≤ a := le_trans (by have := P.S.ha_star0; omega) haS
  have ha_loc0 : a_loc0 ≤ a := by
    have hr : (P.K_ξ : ℝ) * ((a_loc0 : ℝ) + 2) ≤ (L : ℝ) :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))) hL_ge_CL
    have hnat : P.K_ξ * a_loc0 ≤ L := by
      have hr2 : ((P.K_ξ * a_loc0 : ℕ) : ℝ) ≤ (L : ℝ) := by push_cast; nlinarith only [hr, hK_pos]
      exact_mod_cast hr2
    dsimp [a]; exact (Nat.le_div_iff_mul_le (by have := P.hK_ξ; omega)).mpr (by rw [mul_comm]; exact hnat)
  have ha_ge_half : (L : ℝ) / (2 * (P.K_ξ : ℝ)) ≤ (a : ℝ) := by
    have hL24K : 24 * P.K_ξ ≤ L := le_trans hLw0_24K hL_w0
    have hnat : L ≤ 2 * P.K_ξ * a := by
      have hdiv := Nat.div_add_mod L P.K_ξ
      have hmod := Nat.mod_lt L (by have := P.hK_ξ; omega : 0 < P.K_ξ)
      dsimp [a] at ha1 ⊢; nlinarith
    have hr : (L : ℝ) ≤ 2 * (P.K_ξ : ℝ) * (a : ℝ) := by exact_mod_cast hnat
    rw [div_le_iff₀ (by positivity)]; linarith only [hr]
  have ha_le_L : (a : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.div_le_self L P.K_ξ
  have ha_le12 : a ≤ L / 12 := by dsimp [a]; exact Nat.div_le_div_left P.hK_ξ (by omega : 0 < 12)
  have hL24 : 288 ≤ L := le_trans (by have := P.hK_ξ; omega : 288 ≤ 24 * P.K_ξ) (le_trans hLw0_24K hL_w0)
  have hvalid_a : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ 2 * a + 2 ≤ e.2.2 := fun e he => by
    have hv := hvalid e he; exact ⟨hv.1, hv.2.1, hv.2.2.1, by omega⟩
  have hmE_le : (mE : ℝ) ≤ 2 * (N : ℝ) := by
    have hsum := sum_card_inc_eq_two_mul src dst
    have h3N : ∑ v : Fin N, Fintype.card (Inc src dst v) ≤ 3 * N := by
      calc ∑ v : Fin N, Fintype.card (Inc src dst v)
          ≤ ∑ _v : Fin N, 3 := Finset.sum_le_sum fun v _ => hdeg v
        _ = 3 * N := by simp [mul_comm]
    exact_mod_cast (by omega : mE ≤ 2 * N)
  have hB_pos : 0 < P.B L := by unfold Sec6Params.B; have := P.C_B_ge_8; nlinarith only [this, hL_pos]
  have hB_ge80 : (80 : ℝ) ≤ P.B L := by
    unfold Sec6Params.B; have hL10r : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_10
    nlinarith only [P.C_B_ge_8, hL10r]
  -- Define `z0_bool x` and `S_fn t x` for `x : Fin mE → Bool`
  let U_of : (Fin mE → Bool) → Finset (Fin mE) := fun x => Finset.univ.filter fun e => x e = true
  have hval_x : ∀ x : Fin mE → Bool,
      ValidSegs N (subsetSegs lenEdges (List.range N) (intactOfFinset mE (U_of x))) := fun x => by
    simpa [List.length_range] using
      subsetSegs_valid (edges := lenEdges) (verts := List.range N) (intact := intactOfFinset mE (U_of x)) hv2
  let hH_x : ∀ x : Fin mE → Bool,
      (segsActHam N (subsetSegs lenEdges (List.range N) (intactOfFinset mE (U_of x))) (hval_x x)).IsHermitian :=
    fun x => segsActHam_isHermitian N _ (hval_x x)
  let z0_bool : (Fin mE → Bool) → ℝ := fun x => energyShift (hH_x x) (P.B L)
  let S_fn : ℝ → (Fin mE → Bool) → ℝ := fun t x =>
    Real.exp (t * graphRefOffset h src dst mLen hdeg x) * partFn (hH_x x) t / (2 ^ N : ℝ)
  have hS_pos : ∀ (t : ℝ) (x : Fin mE → Bool), 0 < S_fn t x := fun t x => by
    dsimp only [S_fn]; exact div_pos (mul_pos (Real.exp_pos _) (partFn_pos _ t)) (by positivity)
  have hz0_agree : ∀ U : Finset (Fin mE), z0 U = z0_bool (fun e => decide (e ∈ U)) := fun U => by
    have hU : U_of (fun e => decide (e ∈ U)) = U := by ext e; simp [U_of]
    dsimp only [z0, z0_bool]
    have hgen : ∀ (k : ℕ) (hk : k = N) (W : Finset (Fin mE)) (hW : W = U)
        (h1 : ValidSegs k (subsetSegs lenEdges (List.range N) (intactOfFinset mE U)))
        (h2 : ValidSegs N (subsetSegs lenEdges (List.range N) (intactOfFinset mE W))),
        energyShift (segsActHam_isHermitian k _ h1) (P.B L) =
        energyShift (segsActHam_isHermitian N _ h2) (P.B L) := by
      rintro _ rfl _ rfl _ _; rfl
    exact hgen (List.range N).length (List.length_range) (U_of fun e => decide (e ∈ U)) hU _ _
  -- Affine decomposition of `z0_bool x` in terms of `log S_B` and `log S_{2B}`
  let a₀ : ℝ := (∑ v : Fin N, starCenterOffset h (Fintype.card (Inc src dst v)) (hdeg v)) +
    ∑ e : Fin mE, ((mLen e : ℝ) * bulkEnergy h + 2 * boundaryEnergy h)
  let a_e : Fin mE → ℝ := fun _ => -2 * boundaryEnergy h
  have href_aff : ∀ x : Fin mE → Bool,
      graphRefOffset h src dst mLen hdeg x = a₀ + ∑ e : Fin mE, a_e e * (if x e then (1 : ℝ) else 0) := fun x => by
    unfold graphRefOffset; dsimp only [a₀, a_e]
    rw [add_assoc, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun e _ => by cases x e <;> simp)
  have hz0_decomp : ∀ x : Fin mE → Bool,
      z0_bool x = a₀ + (∑ e : Fin mE, a_e e * (if x e then (1 : ℝ) else 0)) +
        (Real.log (S_fn (P.B L) x) - Real.log (S_fn (2 * P.B L) x)) / P.B L := fun x => by
    rw [← href_aff x]
    set E_x := graphRefOffset h src dst mLen hdeg x
    have hlog_t : ∀ t : ℝ, Real.log (S_fn t x) = t * E_x + Real.log (partFn (hH_x x) t) - Real.log (2 ^ N : ℝ) := fun t => by
      dsimp only [S_fn]
      rw [Real.log_div (mul_pos (Real.exp_pos _) (partFn_pos _ t)).ne' (by positivity),
        Real.log_mul (Real.exp_pos _).ne' (partFn_pos _ t).ne', Real.log_exp]
    rw [hlog_t (P.B L), hlog_t (2 * P.B L)]
    dsimp only [z0_bool]; unfold energyShift
    rw [Real.log_div (partFn_pos _ _).ne' (partFn_pos _ _).ne']
    field_simp [hB_pos.ne']; ring
  -- Smallness of `δ₀` and `2 * q_param`
  set δ₀ := 3 * P.C₀ * Real.exp (-P.c₀ * ((L : ℝ) / 4))
  set q_param := 8 * (Fintype.card (Fin mE) : ℝ) * (4 : ℝ) ^ 2 * δ₀
  have h2q_exp : 2 * q_param ≤ Real.exp (-(P.c₀ / 8) * (L : ℝ)) := by
    have hL_q : C_L_q * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (by linarith only [hlogN_nn])) hL_C
    have hlog1 : 0 ≤ Real.log (3072 * P.C₀ + 2) := Real.log_nonneg (by linarith only [P.hC₀])
    have hcL : Real.log (3072 * P.C₀ + 2) + Real.log ((N : ℝ) + 2) ≤ (P.c₀ / 8) * (L : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hL_q (by have := P.hc₀; positivity : 0 ≤ P.c₀ / 8)
      dsimp only [C_L_q] at h1
      rw [← mul_assoc, mul_div_cancel₀ _ (by have := P.hc₀; positivity : P.c₀ / 8 ≠ 0)] at h1
      nlinarith only [h1, hlog1, hlogN_nn]
    have hexp : (3072 * P.C₀ + 2) * ((N : ℝ) + 2) ≤ Real.exp ((P.c₀ / 8) * (L : ℝ)) := by
      have he := Real.exp_le_exp.mpr hcL
      rwa [Real.exp_add, Real.exp_log (by linarith only [P.hC₀]), Real.exp_log (by positivity)] at he
    have hcoef : 2 * q_param ≤ (3072 * P.C₀ + 2) * ((N : ℝ) + 2) * Real.exp (-P.c₀ * ((L : ℝ) / 4)) := by
      dsimp only [q_param, δ₀]; rw [Fintype.card_fin]
      have h1 : 2 * (8 * (mE : ℝ) * 4 ^ 2 * (3 * P.C₀)) ≤ (3072 * P.C₀ + 2) * ((N : ℝ) + 2) := by
        have hnn : 0 ≤ P.C₀ := P.hC₀.le; nlinarith only [hmE_le, hN_pos, hnn]
      have hrew : 2 * (8 * (mE : ℝ) * 4 ^ 2 * (3 * P.C₀ * Real.exp (-P.c₀ * ((L : ℝ) / 4)))) =
          (2 * (8 * (mE : ℝ) * 4 ^ 2 * (3 * P.C₀))) * Real.exp (-P.c₀ * ((L : ℝ) / 4)) := by ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    calc 2 * q_param
        ≤ Real.exp ((P.c₀ / 8) * (L : ℝ)) * Real.exp (-P.c₀ * ((L : ℝ) / 4)) :=
          le_trans hcoef (mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le)
      _ = Real.exp (-(P.c₀ / 8) * (L : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have h2q_half : 2 * q_param ≤ 1 / 2 := by
    have hL_q : C_L_q * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (by linarith only [hlogN_nn])) hL_C
    have hlog1 : 0 ≤ Real.log (3072 * P.C₀ + 2) := Real.log_nonneg (by linarith only [P.hC₀])
    have hcL : Real.log 2 ≤ (P.c₀ / 8) * (L : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hL_q (by have := P.hc₀; positivity : 0 ≤ P.c₀ / 8)
      dsimp only [C_L_q] at h1
      rw [← mul_assoc, mul_div_cancel₀ _ (by have := P.hc₀; positivity : P.c₀ / 8 ≠ 0)] at h1
      have hlog2 : Real.log 2 ≤ 2 := by
        have h2e : (2 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith only [this]
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr h2e
      nlinarith only [h1, hlog1, hlogN_nn, hlog2]
    have hinv : Real.exp (-(P.c₀ / 8) * (L : ℝ)) ≤ 1 / 2 := by
      rw [one_div, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith only [hcL])
    exact le_trans h2q_exp hinv
  have hNεloc : (N : ℝ) * (C_loc * Real.exp (-c_loc * (a : ℝ))) ≤ 1 / 4 := by
    have hL_loc : C_L_loc * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (by linarith only [hlogN_nn])) hL_C
    have hlogc : 0 ≤ Real.log (16 * C_loc + 2) := Real.log_nonneg (by linarith only [hC_loc])
    have hagt : ((Real.log (16 * C_loc + 2) + 2) / c_loc) * (Real.log ((N : ℝ) + 2) + 1) ≤ (a : ℝ) := by
      have hdiv : C_L_loc / (2 * (P.K_ξ : ℝ)) * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) / (2 * (P.K_ξ : ℝ)) := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hL_loc (by positivity)
      have hsimp : C_L_loc / (2 * (P.K_ξ : ℝ)) = (Real.log (16 * C_loc + 2) + 2) / c_loc + 1 := by
        dsimp only [C_L_loc]; field_simp [hK_pos.ne']
      rw [hsimp] at hdiv
      have hge1 : 0 ≤ 1 * (Real.log ((N : ℝ) + 2) + 1) := by linarith only [hlogN_nn]
      linarith only [hdiv, ha_ge_half, hge1]
    have hca : Real.log (16 * C_loc + 2) + Real.log ((N : ℝ) + 2) ≤ c_loc * (a : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hagt hc_loc.le
      rw [← mul_assoc, mul_div_cancel₀ _ hc_loc.ne'] at hmul
      nlinarith only [hmul, hlogc, hlogN_nn]
    have hexp : (16 * C_loc + 2) * ((N : ℝ) + 2) ≤ Real.exp (c_loc * (a : ℝ)) := by
      have he := Real.exp_le_exp.mpr hca
      rwa [Real.exp_add, Real.exp_log (by linarith only [hC_loc]), Real.exp_log (by positivity)] at he
    have hprod : 4 * (N : ℝ) * C_loc ≤ Real.exp (c_loc * (a : ℝ)) := by
      have h1 : 4 * (N : ℝ) * C_loc ≤ (16 * C_loc + 2) * ((N : ℝ) + 2) := by nlinarith only [hC_loc, hN_pos]
      linarith only [h1, hexp]
    rw [neg_mul, Real.exp_neg]
    have hpos := Real.exp_pos (c_loc * (a : ℝ))
    have hmul := mul_le_mul_of_nonneg_right hprod (inv_pos.mpr hpos).le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul
    linarith only [hmul]
  -- Prove the `log S_fn t` cluster tail bound for `t ∈ {P.B L, 2 * P.B L}`!
  set B_tail := (2 * q_param) ^ (P.k_cut + 1) / (1 - 2 * q_param)
  have hS_tail : ∀ t : ℝ, (L : ℝ) / (2 * P.C_B) ≤ t → t ≤ 2 * P.C_B * (L : ℝ) →
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin mE))).filter (fun T => P.k_cut < T.card),
        |mobiusCoeff (fun U => Real.log (S_fn t (fun e => decide (e ∈ U)))) T| ≤ B_tail := by
    intro t ht_lo ht_hi
    have ht_nn : 0 ≤ t := le_trans (div_nonneg hL_pos.le (by positivity)) ht_lo
    refine NetworkContraction.log_cluster_tail_bound_of_approx (S_fn t) (hS_pos t) P.k_cut fun ε hε => ?_
    -- For every mask `x`, get convergence of the normalized tensor contraction to `2^N * S_fn t x`!
    have hconv_x : ∀ x : Fin mE → Bool,
        Tendsto (fun s : ℕ =>
          NetworkContraction.contractNet src dst
            (fun v => ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
              gpVec (starPiece (Inc src dst v) a ha1) (localStarPauliOf P.S (hdeg v) a haS 0) s t)
            (normGraphWireMat h bL bR x s t))
          atTop (nhds (((2 ^ N : ℝ) * S_fn t x : ℝ) : ℂ)) := fun x => by
      have hint : ∀ e : Fin mE, (intactOfFinset mE (U_of x)).contains e.val = x e := fun e => by
        rw [intactOfFinset_contains]; simp [U_of]
      obtain ⟨V, hV1, hV2, htend⟩ :=
        coordActHam_equiv_and_tendsto P.S lenEdges a haS hvalid_a hdeg x (intactOfFinset mE (U_of x)) hint
      set H_coord := V * segsActHam N _ _ * Vᴴ
      set H_sh := H_coord - ((graphRefOffset h src dst mLen hdeg x : ℝ) : ℂ) • 1
      have hHc : H_coord.IsHermitian := by
        dsimp only [H_coord]
        rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          (hH_x x).eq, Matrix.mul_assoc]
      have hHsh : H_sh.IsHermitian := by
        dsimp only [H_sh]
        rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hHc.eq,
          RCLike.star_def, Complex.conj_ofReal]
      have h0 := (htend hHc hHsh ht_nn).1 0
      have htr_eq : ((pauliStr N 0 ⊗ₖ (1 : Matrix _ _ ℂ)) * hermExp hHsh t).trace =
          (((2 ^ N : ℝ) * S_fn t x : ℝ) : ℂ) := by
        rw [pauliStr_zero, Matrix.one_kronecker_one, Matrix.one_mul,
          PauliCluster.hermExp_sub_scalar hHc (graphRefOffset h src dst mLen hdeg x) t hHsh,
          Matrix.trace_smul, smul_eq_mul]
        have htr_c := (WireTrotter.hermFunGen_trace_conj_unitary (hH_x x) hHc V hV1 hV2 rfl
          (fun lam => Real.exp (-t * lam))).1
        change (hermExp hHc t).trace = (hermExp (hH_x x) t).trace at htr_c
        have htr_re : (hermExp (hH_x x) t).trace = (partFn (hH_x x) t : ℂ) := by
          unfold hermExp partFn; rw [hermFunGen_trace, Complex.ofReal_sum]
        rw [htr_c, htr_re, ← Complex.ofReal_mul]
        congr 1; dsimp only [S_fn]; field_simp [(by positivity : (2 ^ N : ℝ) ≠ 0)]
      rwa [htr_eq] at h0
    let η : ℝ := (2 ^ N : ℝ) * (ε / 4)
    have hη_pos : 0 < η := by positivity
    have hev_conv : ∀ᶠ s : ℕ in atTop, ∀ x : Fin mE → Bool,
        ‖NetworkContraction.contractNet src dst
          (fun v => ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
            gpVec (starPiece (Inc src dst v) a ha1) (localStarPauliOf P.S (hdeg v) a haS 0) s t)
          (normGraphWireMat h bL bR x s t) - (((2 ^ N : ℝ) * S_fn t x : ℝ) : ℂ)‖ < η :=
      Filter.eventually_all.mpr fun x => by
        have h := Metric.tendsto_atTop.mp (hconv_x x) η hη_pos
        rw [Filter.eventually_atTop]
        obtain ⟨N0, hN0⟩ := h
        exact ⟨N0, fun s hs => by simpa [Complex.dist_eq] using hN0 s hs⟩
    have hev_w := hwire mLen L ((L + 1) / 2) hL_w0 (fun e => (hvalid _ (List.getElem_mem e.isLt)).2.2.2)
      (by omega) (by omega) t ht_lo (by linarith only [ht_hi, show (0 : ℝ) ≤ 2 * P.C_B * (L : ℝ) by positivity])
    have hev_loc : ∀ᶠ s : ℕ in atTop, ∀ v : Fin N,
        let T1v := ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
          gpVec (starPiece (Inc src dst v) a ha1) (localStarPauliOf P.S (hdeg v) a haS 0) s t
        let w1 := Real.exp (t * boundaryEnergy h) • ((normTransferMat h s t) ^ a *ᵥ StarJoining.freeVec s)
        vecNormC T1v ≤ 4 ∧
        (∀ q1 : HistIdx s → ℝ, vecNormSqR q1 = 1 →
          (∀ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 → R.det = 1 → histRotMat s R *ᵥ q1 = q1) →
          vecNormR (w1 - q1) ≤ C_tm_a * Real.exp (-c_tm_a * (a : ℝ)) →
          ‖allQVal T1v q1 - 2‖ ≤ 2 * (C_loc * Real.exp (-c_loc * (a : ℝ)))) := by
      refine Filter.eventually_all.mpr fun v => ?_
      have ha_t_lo : (a : ℝ) / (2 * (P.K_ξ : ℝ) * (2 * P.C_B)) ≤ t := by
        have h1 : (a : ℝ) / (2 * (P.K_ξ : ℝ) * (2 * P.C_B)) ≤ (L : ℝ) / (2 * P.C_B) := by
          rw [div_le_div_iff₀ (by positivity) (by linarith only [h2CB])]
          have hmul : (a : ℝ) * (2 * P.C_B) ≤ (L : ℝ) * (2 * P.C_B) := mul_le_mul_of_nonneg_right ha_le_L (by linarith only [h2CB])
          have h2K : (L : ℝ) * (2 * P.C_B) ≤ (L : ℝ) * (2 * (P.K_ξ : ℝ) * (2 * P.C_B)) :=
            mul_le_mul_of_nonneg_left (by nlinarith only [hK12, h2CB]) hL_pos.le
          linarith only [hmul, h2K]
        exact le_trans h1 ht_lo
      have ha_t_hi : t ≤ (2 * (P.K_ξ : ℝ) * (2 * P.C_B)) * (a : ℝ) := by
        have h1 := (div_le_iff₀ (by positivity : 0 < 2 * (P.K_ξ : ℝ))).mp ha_ge_half
        nlinarith only [ht_hi, h1, h2CB]
      filter_upwards [hloc (hdeg v) a ha_loc0 t ha_t_lo ha_t_hi] with s hs
      exact ⟨(hs.1 0).1, fun q1 hq1 hso3 hw1 => (hs.2.1 q1 hq1 hso3 hw1).1⟩
    obtain ⟨s, hs_conv, hs_w, hs_loc⟩ := (hev_conv.and (hev_w.and hev_loc)).exists
    obtain ⟨q, hq_sq, _, hq_so3, hw_a, _, _, hDcut_bd, hDint_bd, _, _⟩ := hs_w
    set A := normTransferMat h s t
    let D_cut : Fin mE → Matrix (HistIdx s) (HistIdx s) ℝ := fun e =>
      NetworkContraction.outerR
        (Real.exp (t * boundaryEnergy h) • (A ^ bL e *ᵥ StarJoining.freeVec s))
        (Real.exp (t * boundaryEnergy h) • (A ^ bR e *ᵥ StarJoining.freeVec s)) -
        NetworkContraction.outerR q q
    let D_intact : Fin mE → Matrix (HistIdx s) (HistIdx s) ℝ := fun e =>
      A ^ (bL e + bR e) - NetworkContraction.outerR q q
    let T1 : ∀ v : Fin N, (Inc src dst v → HistIdx s) → ℂ := fun v =>
      ((Real.exp (t * starLocalOffset h (Fintype.card (Inc src dst v)) (hdeg v) a) : ℝ) : ℂ) •
        gpVec (starPiece (Inc src dst v) a ha1) (localStarPauliOf P.S (hdeg v) a haS 0) s t
    let c_v : Fin N → ℂ := fun v => (allQVal (T1 v) q)⁻¹
    let Tnorm : ∀ v : Fin N, (Inc src dst v → HistIdx s) → ℂ := fun v => c_v v • T1 v
    have hεloc_14 : C_loc * Real.exp (-c_loc * (a : ℝ)) ≤ 1 / 4 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hnn : 0 ≤ C_loc * Real.exp (-c_loc * (a : ℝ)) := by positivity
      nlinarith only [hNεloc, hN1, hnn]
    have hc_ne : ∀ v : Fin N, allQVal (T1 v) q ≠ 0 := fun v => by
      have hqbd := (hs_loc v).2 q hq_sq hq_so3 hw_a
      have hge : (3 / 2 : ℝ) ≤ ‖allQVal (T1 v) q‖ := by
        have htri := norm_sub_norm_le (2 : ℂ) (allQVal (T1 v) q)
        rw [norm_sub_rev] at htri; have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        linarith only [htri, h2, hqbd, hεloc_14]
      exact norm_ne_zero_iff.mp (by linarith only [hge])
    have hc_inv_le : ∀ v : Fin N, ‖c_v v‖ ≤ 1 := fun v => by
      have hqbd := (hs_loc v).2 q hq_sq hq_so3 hw_a
      have hge : (1 : ℝ) ≤ ‖allQVal (T1 v) q‖ := by
        have htri := norm_sub_norm_le (2 : ℂ) (allQVal (T1 v) q)
        rw [norm_sub_rev] at htri; have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        linarith only [htri, h2, hqbd, hεloc_14]
      dsimp only [c_v]; rw [norm_inv]; exact inv_le_one_of_one_le₀ hge
    -- Scalar-net Möbius tail bound via `scalarNetOfCut_log_cluster_tail_bound`!
    obtain ⟨hSc_pos, hSc_tail⟩ := NetworkContraction.scalarNetOfCut_log_cluster_tail_bound
      src dst Tnorm q hq_sq D_cut D_intact (by norm_num : (1 : ℝ) ≤ 4) (by have := P.hC₀; positivity)
      (fun v => by dsimp only [Tnorm, c_v]; rw [NetworkContraction.allQVal_smul, inv_mul_cancel₀ (hc_ne v)])
      (fun v => by
        dsimp only [Tnorm]; rw [NetworkContraction.vecNormC_smul]
        calc ‖c_v v‖ * vecNormC (T1 v) ≤ 1 * 4 := mul_le_mul (hc_inv_le v) (hs_loc v).1 (NetworkContraction.vecNormC_nonneg _) zero_le_one
          _ = 4 := one_mul 4)
      hDcut_bd hDint_bd (by linarith only [h2q_half])
    -- Product `w = ∏ v, (allQVal (T1 v) q / 2)` satisfies `‖w - 1‖ ≤ 1/2`, `(w⁻¹).re > 0`, `|(w⁻¹).im / (w⁻¹).re| ≤ 1`!
    let w : ℂ := ∏ v : Fin N, (allQVal (T1 v) q / 2)
    have hw_sub : ‖w - 1‖ ≤ 1 / 2 := by
      have hbd_v : ∀ v : Fin N, ‖allQVal (T1 v) q / 2 - 1‖ ≤ C_loc * Real.exp (-c_loc * (a : ℝ)) := fun v => by
        have h1 : allQVal (T1 v) q / 2 - 1 = (allQVal (T1 v) q - 2) / 2 := by ring
        rw [h1, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
        linarith only [(hs_loc v).2 q hq_sq hq_so3 hw_a]
      have hprod := norm_prod_sub_one_le (fun v : Fin N => allQVal (T1 v) q / 2)
        (by positivity) hbd_v (by simpa only [Fintype.card_fin] using hNεloc)
      rw [Fintype.card_fin] at hprod; linarith only [hprod, hNεloc]
    have hw_re_ge : 1 / 2 ≤ w.re := by
      have h1 : |w.re - 1| ≤ 1 / 2 := le_trans (by simpa using Complex.abs_re_le_norm (w - 1)) hw_sub
      linarith [(abs_le.mp h1).1]
    have hw_im_le : |w.im| ≤ 1 / 2 := le_trans (by simpa using Complex.abs_im_le_norm (w - 1)) hw_sub
    have hw_nsq_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr (fun h0 => by rw [h0] at hw_re_ge; norm_num at hw_re_ge)
    have hwinv_re_pos : 0 < (w⁻¹).re := by
      rw [Complex.inv_re]; exact div_pos (by linarith only [hw_re_ge]) hw_nsq_pos
    have hwinv_ratio : |(w⁻¹).im / (w⁻¹).re| ≤ 1 := by
      have hw_re_pos : 0 < w.re := by linarith only [hw_re_ge]
      rw [Complex.inv_im, Complex.inv_re, div_div_div_cancel_right₀ hw_nsq_pos.ne', abs_div, abs_neg,
        abs_of_pos hw_re_pos]
      exact (div_le_one hw_re_pos).mpr (le_trans hw_im_le hw_re_ge)
    -- Define `S' x := ((w⁻¹).re)⁻¹ * scalarNetOfCut src dst Tnorm q D_cut D_intact x`!
    let S' : (Fin mE → Bool) → ℝ := fun x =>
      ((w⁻¹).re)⁻¹ * NetworkContraction.scalarNetOfCut src dst Tnorm q D_cut D_intact x
    refine ⟨S', fun x => ?_, fun x => mul_pos (inv_pos.mpr hwinv_re_pos) (hSc_pos x).1, ?_⟩
    · -- Show `|S_fn t x - S' x| < ε`!
      have hwire_eq : NetworkContraction.wireMatrixOfCut q D_cut D_intact x = normGraphWireMat h bL bR x s t := by
        funext e; rw [NetworkContraction.wireMatrixOfCut_eq_ite]
        dsimp only [D_cut, D_intact, A]; unfold normGraphWireMat; cases x e <;> simp
      have hprod_cv : (∏ v : Fin N, c_v v) = w⁻¹ * ((2 ^ N : ℂ)⁻¹) := by
        have hw_eq : w = (∏ v : Fin N, allQVal (T1 v) q) * ((2 ^ N : ℂ)⁻¹) := by
          dsimp only [w]; simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [inv_pow]
        dsimp only [c_v]; rw [hw_eq, mul_inv, inv_inv, Finset.prod_inv_distrib]
        have h2ne : (2 ^ N : ℂ) ≠ 0 := pow_ne_zero N (by norm_num)
        field_simp [h2ne]
      set Zx := NetworkContraction.contractNet src dst T1 (normGraphWireMat h bL bR x s t)
      have hSc_eq : NetworkContraction.scalarNetOfCut src dst Tnorm q D_cut D_intact x =
          (w⁻¹).re * (Zx / (2 ^ N : ℂ)).re - (w⁻¹).im * (Zx / (2 ^ N : ℂ)).im := by
        unfold NetworkContraction.scalarNetOfCut
        rw [hwire_eq, contractNet_smul_all src dst c_v T1, hprod_cv]
        have hmul_eq : w⁻¹ * (2 ^ N : ℂ)⁻¹ * Zx = w⁻¹ * (Zx / (2 ^ N : ℂ)) := by rw [div_eq_mul_inv]; ring
        rw [hmul_eq, Complex.mul_re]
      have hS'_eq : S' x = (Zx / (2 ^ N : ℂ)).re - ((w⁻¹).im / (w⁻¹).re) * (Zx / (2 ^ N : ℂ)).im := by
        dsimp only [S']; rw [hSc_eq, mul_sub, ← mul_assoc, inv_mul_cancel₀ hwinv_re_pos.ne', one_mul,
          ← mul_assoc, inv_mul_eq_div]
      have hdiff_c : ‖Zx / (2 ^ N : ℂ) - (S_fn t x : ℂ)‖ < ε / 4 := by
        have h2pos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
        have hrew : Zx / (2 ^ N : ℂ) - (S_fn t x : ℂ) =
            (Zx - (((2 ^ N : ℝ) * S_fn t x : ℝ) : ℂ)) / ((2 ^ N : ℝ) : ℂ) := by
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr h2pos.ne']
        rw [hrew, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2pos, div_lt_iff₀ h2pos]
        have hcv := hs_conv x
        dsimp only [η] at hcv
        linarith only [hcv]
      have hre_bd : |(Zx / (2 ^ N : ℂ)).re - S_fn t x| ≤ ‖Zx / (2 ^ N : ℂ) - (S_fn t x : ℂ)‖ := by
        simpa using Complex.abs_re_le_norm (Zx / (2 ^ N : ℂ) - (S_fn t x : ℂ))
      have him_bd : |(Zx / (2 ^ N : ℂ)).im| ≤ ‖Zx / (2 ^ N : ℂ) - (S_fn t x : ℂ)‖ := by
        simpa using Complex.abs_im_le_norm (Zx / (2 ^ N : ℂ) - (S_fn t x : ℂ))
      rw [hS'_eq]
      have htri : S_fn t x - ((Zx / (2 ^ N : ℂ)).re - ((w⁻¹).im / (w⁻¹).re) * (Zx / (2 ^ N : ℂ)).im) =
          -((Zx / (2 ^ N : ℂ)).re - S_fn t x) + ((w⁻¹).im / (w⁻¹).re) * (Zx / (2 ^ N : ℂ)).im := by ring
      rw [htri]
      calc |-((Zx / (2 ^ N : ℂ)).re - S_fn t x) + ((w⁻¹).im / (w⁻¹).re) * (Zx / (2 ^ N : ℂ)).im|
          ≤ |((Zx / (2 ^ N : ℂ)).re - S_fn t x)| + |(w⁻¹).im / (w⁻¹).re| * |(Zx / (2 ^ N : ℂ)).im| := by
            simpa only [abs_neg, abs_mul] using
              abs_add_le (-((Zx / (2 ^ N : ℂ)).re - S_fn t x)) (((w⁻¹).im / (w⁻¹).re) * (Zx / (2 ^ N : ℂ)).im)
        _ ≤ ‖Zx / (2 ^ N : ℂ) - (S_fn t x : ℂ)‖ + 1 * ‖Zx / (2 ^ N : ℂ) - (S_fn t x : ℂ)‖ :=
            add_le_add hre_bd (mul_le_mul hwinv_ratio him_bd (abs_nonneg _) zero_le_one)
        _ < ε := by linarith only [hdiff_c, hε]
    · -- Möbius tail of `log ∘ S'` equals Möbius tail of `log ∘ scalarNetOfCut`!
      have hcongr : ∑ T ∈ (Finset.univ : Finset (Finset (Fin mE))).filter (fun T => P.k_cut < T.card),
            |mobiusCoeff (fun U => Real.log (S' (fun e => decide (e ∈ U)))) T| =
          ∑ T ∈ (Finset.univ : Finset (Finset (Fin mE))).filter (fun T => P.k_cut < T.card),
            |mobiusCoeff (fun U => Real.log (NetworkContraction.scalarNetOfCut src dst Tnorm q D_cut D_intact
              (fun e => decide (e ∈ U)))) T| := by
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTne : T ≠ ∅ := Finset.nonempty_iff_ne_empty.mp
          (Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_filter.mp hT).2))
        have hfun : (fun U : Finset (Fin mE) => Real.log (S' (fun e => decide (e ∈ U)))) =
            fun U => Real.log (((w⁻¹).re)⁻¹) +
              Real.log (NetworkContraction.scalarNetOfCut src dst Tnorm q D_cut D_intact (fun e => decide (e ∈ U))) := by
          funext U; dsimp only [S']
          exact Real.log_mul (inv_pos.mpr hwinv_re_pos).ne' (hSc_pos _).1.ne'
        rw [hfun, mobiusCoeff_const_add_local _ _ hTne]
      rw [hcongr]
      exact hSc_tail P.k_cut
  -- Combine `t = B` and `t = 2 B` via `energyShift_cluster_tail_bound`!
  have htB_lo : (L : ℝ) / (2 * P.C_B) ≤ P.B L := by
    unfold Sec6Params.B; rw [div_le_iff₀ (by positivity)]
    have hcb := P.C_B_ge_8; have h1 : (1 : ℝ) ≤ 2 * P.C_B ^ 2 := by nlinarith only [hcb]
    nlinarith only [h1, hL_pos]
  have htB_hi : P.B L ≤ 2 * P.C_B * (L : ℝ) := by unfold Sec6Params.B; have := P.C_B_ge_8; nlinarith only [this, hL_pos]
  have ht2B_lo : (L : ℝ) / (2 * P.C_B) ≤ 2 * P.B L := by linarith only [htB_lo, hB_pos]
  have ht2B_hi : 2 * P.B L ≤ 2 * P.C_B * (L : ℝ) := by unfold Sec6Params.B; linarith only [hL_pos]
  have htail := NetworkContraction.energyShift_cluster_tail_bound z0_bool (S_fn (P.B L)) (S_fn (2 * P.B L))
    a₀ a_e hB_pos hz0_decomp P.hk_cut (hS_tail (P.B L) htB_lo htB_hi) (hS_tail (2 * P.B L) ht2B_lo ht2B_hi)
  have hcongr_z0 : (fun U => z0_bool (fun e => decide (e ∈ U))) = z0 := funext fun U => (hz0_agree U).symm
  rw [hcongr_z0] at htail
  -- Bound `(B_tail + B_tail) / P.B L ≤ P.rhoB L hL2 ^ L * exp(-20 * L)` using `P.hk_cut_tail`!
  have hρ_lo : P.r_minus ≤ P.rhoB L hL2 := (P.hodd_B L hL_oddB).1
  have hrm_lt1 : P.r_minus < 1 := lt_trans P.hr_lt P.hr_plus
  have habs_log_rm : |Real.log P.r_minus| = -Real.log P.r_minus := abs_of_neg (Real.log_neg P.hr_minus hrm_lt1)
  have hrminus_pow_le_ρ : Real.exp (-|Real.log P.r_minus| * (L : ℝ)) ≤ P.rhoB L hL2 ^ L := by
    rw [habs_log_rm, neg_neg]
    calc Real.exp (Real.log P.r_minus * (L : ℝ)) = P.r_minus ^ L := by
          rw [← Real.rpow_def_of_pos P.hr_minus, Real.rpow_natCast]
      _ ≤ P.rhoB L hL2 ^ L := pow_le_pow_left₀ P.hr_minus.le hρ_lo L
  have hBtail_le : (B_tail + B_tail) / P.B L ≤ P.rhoB L hL2 ^ L * Real.exp (-20 * (L : ℝ)) := by
    have hpow_le : (2 * q_param) ^ (P.k_cut + 1) ≤ Real.exp (-((P.k_cut + 1 : ℕ) : ℝ) * (P.c₀ / 8) * (L : ℝ)) := by
      calc (2 * q_param) ^ (P.k_cut + 1)
          ≤ (Real.exp (-(P.c₀ / 8) * (L : ℝ))) ^ (P.k_cut + 1) :=
            pow_le_pow_left₀ (by have := P.hC₀; positivity) h2q_exp _
        _ = Real.exp (-((P.k_cut + 1 : ℕ) : ℝ) * (P.c₀ / 8) * (L : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_cut : Real.exp (-((P.k_cut + 1 : ℕ) : ℝ) * (P.c₀ / 8) * (L : ℝ)) ≤
        P.rhoB L hL2 ^ L * Real.exp (-20 * (L : ℝ)) := by
      have h1 : Real.exp (-((P.k_cut + 1 : ℕ) : ℝ) * (P.c₀ / 8) * (L : ℝ)) ≤
          Real.exp (-|Real.log P.r_minus| * (L : ℝ)) * Real.exp (-20 * (L : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith only [P.hk_cut_tail, abs_nonneg (Real.log P.r_minus), hL_pos])
      exact le_trans h1 (mul_le_mul_of_nonneg_right hrminus_pow_le_ρ (Real.exp_pos _).le)
    have hden_ge : (1 / 2 : ℝ) ≤ 1 - 2 * q_param := by linarith only [h2q_half]
    have hB_le : B_tail ≤ 2 * (2 * q_param) ^ (P.k_cut + 1) := by
      dsimp only [B_tail]
      rw [div_le_iff₀ (by linarith only [hden_ge])]
      nlinarith only [hden_ge, pow_nonneg (by have := P.hC₀; positivity : 0 ≤ 2 * q_param) (P.k_cut + 1)]
    have hdiv_le : (B_tail + B_tail) / P.B L ≤ (2 * q_param) ^ (P.k_cut + 1) := by
      rw [div_le_iff₀ hB_pos]
      have hnn := pow_nonneg (by have := P.hC₀; positivity : 0 ≤ 2 * q_param) (P.k_cut + 1)
      nlinarith only [hB_le, hB_ge80, hnn]
    exact le_trans hdiv_le (le_trans hpow_le hexp_cut)
  exact le_trans htail hBtail_le

/-! ## Section 4: Master Section 6 Theorem (`section6_master_groundEnergy_approx`) -/

open Classical in
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Master Section 6 Ground-Energy Additivity, Möbius Truncation & `CompSpectralSpec` Theorem
    (`section6_master_groundEnergy_approx`, Sections 6.1–6.5)**:
    Given `P : Sec6Params h` and `H_pair : PairCouplingHyp h P`, produces explicit universal
    constants `c_fin > 0` and `C_L_fin ≥ max P.C_Lg (24 * P.K_ξ * (P.S.a_star0 + 2))` such that
    for EVERY max-degree-3 graph `(N, lenEdges)` (`N ≥ 1`, `m_e ∈ [L, 2 L]`,
    `L ≥ C_L_fin * (log (N + 2) + 1)`) and EVERY `halfLen` with `L ≤ 2 * halfLen ≤ 2 * L`:
    there exist exact physical star & connected-subset low-energy parameters
    `(z_star, E0_star, z_sub, E0_sub)` such that:
    1. Every isolated star `subsetSegs lenEdges [v] []` (`v < N`) satisfies
       `CompSpectralSpec 1 _ _ P.g_inv (E0_star v) (z_star v)`,
    2. Every connected subset `S ∈ enumConnectedSubsets lenEdges P.k_cut` and every `mask < 2 ^ S.length`
       satisfies `CompSpectralSpec (subsetVerts lenEdges S).length _ _ P.g_inv (E0_sub S mask) (z_sub S mask)`,
    3. `(enumConnectedSubsets lenEdges P.k_cut).length ≤ N * (3 * (6 * P.k_cut) ^ P.k_cut)`,
    4. Letting `z0_mobius` be the exact `DWAnalyticalBridge` Möbius formula built from `(z_star, z_sub)`
       and `H_heis_full := ∑_e J_e • spinDot N (src e) (dst e)`, the physical active-sector ground energy
       `(M_full : ℝ) / 4 + hermGroundEnergy hH_full` satisfies:
       `|((M_full : ℝ) / 4 + hermGroundEnergy hH_full) - z0_mobius - hermGroundEnergy hH_heis_full| ≤ P.rhoB L hL2 ^ L * Real.exp (-c_fin * (L : ℝ))`! -/
theorem section6_master_groundEnergy_approx {h : BaseTraceHyp}
    (P : Sec6Params h) (H_pair : PairCouplingHyp h P) :
    ∃ (c_fin C_L_fin : ℝ) (_hc_fin : 0 < c_fin)
      (hCL_ge : max P.C_Lg (24 * (P.K_ξ : ℝ) * ((P.S.a_star0 : ℝ) + 2)) ≤ C_L_fin),
      ∀ {N : ℕ} (hN : 1 ≤ N) (lenEdges : List (ℕ × ℕ × ℕ)) (L halfLen : ℕ)
        (hL_C : C_L_fin * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ))
        (hvalid : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ L ≤ e.2.2 ∧ e.2.2 ≤ 2 * L)
        (_hdeg : ∀ v : Fin N, Fintype.card (Inc
          (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩ : Fin N))
          (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩ : Fin N)) v) ≤ 3)
        (_hh_lo : L ≤ 2 * halfLen) (_hh_hi : 2 * halfLen ≤ 2 * L),
          let mE := lenEdges.length
          let src : Fin mE → Fin N := fun e => ⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩
          let dst : Fin mE → Fin N := fun e => ⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩
          have hL2 : 2 ≤ L := by
            have hlog : 0 ≤ Real.log ((N : ℝ) + 2) :=
              Real.log_nonneg (by have hNr : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN; linarith only [hNr])
            have hCL2 : (2 : ℝ) ≤ C_L_fin :=
              le_trans (by have hnn : (0 : ℝ) ≤ (P.S.a_star0 : ℝ) := Nat.cast_nonneg _; linarith only [hnn, P.hCLg_ge])
                (le_trans (le_max_left _ _) hCL_ge)
            exact_mod_cast (by nlinarith only [hL_C, hlog, hCL2] : (2 : ℝ) ≤ (L : ℝ))
          have hv2 : ∀ e ∈ lenEdges, e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2 :=
            validSegs2_of_hvalid P (le_trans (le_max_left _ _) hCL_ge) hN hL_C hvalid
          let segs_full := subsetSegs lenEdges (List.range N) (List.range mE)
          have hval_full : ValidSegs N segs_full := by
            simpa [List.length_range] using subsetSegs_valid (edges := lenEdges)
              (verts := List.range N) (intact := List.range mE) hv2
          let hH_full := segsActHam_isHermitian N segs_full hval_full
          let J_edge : Fin mE → ℝ := fun e =>
            H_pair.E_t (lenEdges[e.val]'e.isLt).2.2 (Fintype.card (Inc src dst (src e)))
              (Fintype.card (Inc src dst (dst e))) halfLen -
            H_pair.E_s (lenEdges[e.val]'e.isLt).2.2 (Fintype.card (Inc src dst (src e)))
              (Fintype.card (Inc src dst (dst e))) halfLen
          let H_heis_full : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
            ∑ e : Fin mE, ((J_edge e : ℝ) : ℂ) • spinDot N (src e) (dst e)
          have hH_heis_full : H_heis_full.IsHermitian := by
            dsimp only [H_heis_full]
            rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [conjTranspose_smul, (spinDot_isHermitian N (src e) (dst e)).eq,
              RCLike.star_def, Complex.conj_ofReal]
          ∃ (z_star E0_star : ℕ → ℝ) (z_sub E0_sub : List ℕ → ℕ → ℝ),
            (∀ v < N,
              CompSpectralSpec 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hv2)
                P.g_inv (E0_star v) (z_star v)) ∧
            (∀ S ∈ enumConnectedSubsets lenEdges P.k_cut, ∀ mask < 2 ^ S.length,
              let verts := subsetVerts lenEdges S
              CompSpectralSpec verts.length (subsetSegs lenEdges verts (subseqByMask S mask))
                (subsetSegs_valid hv2) P.g_inv (E0_sub S mask) (z_sub S mask)) ∧
            (enumConnectedSubsets lenEdges P.k_cut).length ≤ N * (3 * (6 * P.k_cut) ^ P.k_cut) ∧
            (let connSubsets := enumConnectedSubsets lenEdges P.k_cut
             let z0_mobius : ℝ :=
               ((List.range N).map z_star).sum +
               (connSubsets.map fun S =>
                 ((List.range (2 ^ S.length)).map fun mask =>
                   (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
                     z_sub S mask).sum).sum
             |(((segsTotalDiamonds segs_full : ℝ) / 4) + hermGroundEnergy hH_full) -
               z0_mobius - hermGroundEnergy hH_heis_full| ≤
               P.rhoB L hL2 ^ L * Real.exp (-c_fin * (L : ℝ))) := by
  obtain ⟨c_add, C_L_mw, hc_add, hCLmw_ge, hmw⟩ :=
    multiwire_linearizedOp_and_groundEnergy_approx P H_pair
  obtain ⟨C_L_tail, hCLtail_ge, htail⟩ := energyShift_mobius_tail_bound P
  obtain ⟨C_Lsub, hCLsub_ge, hsub_spec⟩ := subset_uniform_gap_and_compSpectralSpec P
  let c_raw : ℝ := min c_add 20
  have hc_raw : 0 < c_raw := lt_min hc_add (by norm_num)
  let c_fin : ℝ := c_raw / 2
  have hc_fin : 0 < c_fin := by positivity
  let M_comb : ℝ := 4 + 2 * (3 * (6 * (P.k_cut : ℝ)) ^ P.k_cut) * (2 : ℝ) ^ P.k_cut
  have hM_comb : 4 ≤ M_comb := by
    have hnn : 0 ≤ 2 * (3 * (6 * (P.k_cut : ℝ)) ^ P.k_cut) * (2 : ℝ) ^ P.k_cut := by positivity
    dsimp only [M_comb]; linarith only [hnn]
  let C_L_abs : ℝ := (Real.log M_comb + 2) / c_fin
  let C_L_fin : ℝ := max (max C_L_mw C_L_tail) (max C_Lsub C_L_abs)
  have hCL_ge : max P.C_Lg (24 * (P.K_ξ : ℝ) * ((P.S.a_star0 : ℝ) + 2)) ≤ C_L_fin :=
    le_trans hCLmw_ge (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨c_fin, C_L_fin, hc_fin, hCL_ge, ?_⟩
  intro N hN lenEdges L halfLen hL_C hvalid hdeg hh_lo hh_hi
    mE src dst hL2 hv2 segs_full hval_full hH_full J_edge H_heis_full hH_heis_full
  have hlogN_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by have hNr : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN; linarith only [hNr])
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL_mw : C_L_mw * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (by linarith only [hlogN_nn])) hL_C
  have hL_tail : C_L_tail * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (by linarith only [hlogN_nn])) hL_C
  have hL_sub : C_Lsub * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (by linarith only [hlogN_nn])) hL_C
  have hL_abs : C_L_abs * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (by linarith only [hlogN_nn])) hL_C
  -- Define exact active & physical star/subset parameters!
  let E0_star_act : ℕ → ℝ := fun v =>
    hermGroundEnergy (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hv2))
  let z_star_act : ℕ → ℝ := fun v =>
    let hHv := segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hv2)
    let Pv := hermFunGen hHv (fun lam => if lam < hermGroundEnergy hHv + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then 1 else 0)
    ((Pv * segsActHam 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hv2)).trace).re / ((2 ^ 1 : ℕ) : ℝ)
  let shift_star : ℕ → ℝ := fun v => (segsTotalDiamonds (subsetSegs lenEdges [v] []) : ℝ) / 4
  let z_star : ℕ → ℝ := fun v => z_star_act v + shift_star v
  let E0_star : ℕ → ℝ := fun v => E0_star_act v + shift_star v
  let E0_sub_act : List ℕ → ℕ → ℝ := fun S mask =>
    let verts := subsetVerts lenEdges S
    hermGroundEnergy (segsActHam_isHermitian verts.length (subsetSegs lenEdges verts (subseqByMask S mask)) (subsetSegs_valid hv2))
  let z_sub_act : List ℕ → ℕ → ℝ := fun S mask =>
    let verts := subsetVerts lenEdges S
    let hHs := segsActHam_isHermitian verts.length (subsetSegs lenEdges verts (subseqByMask S mask)) (subsetSegs_valid hv2)
    let Ps := hermFunGen hHs (fun lam => if lam < hermGroundEnergy hHs + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then 1 else 0)
    ((Ps * segsActHam verts.length (subsetSegs lenEdges verts (subseqByMask S mask)) (subsetSegs_valid hv2)).trace).re /
      ((2 ^ verts.length : ℕ) : ℝ)
  let shift_sub : List ℕ → ℕ → ℝ := fun S mask =>
    (segsTotalDiamonds (subsetSegs lenEdges (subsetVerts lenEdges S) (subseqByMask S mask)) : ℝ) / 4
  let z_sub : List ℕ → ℕ → ℝ := fun S mask => z_sub_act S mask + shift_sub S mask
  let E0_sub : List ℕ → ℕ → ℝ := fun S mask => E0_sub_act S mask + shift_sub S mask
  -- (1) `CompSpectralSpec` for all isolated stars `[v]` (`v < N`)
  have hspec_star : ∀ v < N,
      CompSpectralSpec 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hv2)
        P.g_inv (E0_star v) (z_star v) := fun v hv => by
    have hsp := hsub_spec hN lenEdges L hL_sub hvalid hdeg [v] (List.nodup_singleton v)
      (fun w hw => by rcases List.mem_singleton.mp hw with rfl; exact hv) [] (fun _ _ hc => by simp at hc)
    exact hsp.2.2.2
  -- (2) `CompSpectralSpec` for all connected subsets `(S, mask)`
  have hspec_sub : ∀ S ∈ enumConnectedSubsets lenEdges P.k_cut, ∀ mask < 2 ^ S.length,
      let verts := subsetVerts lenEdges S
      CompSpectralSpec verts.length (subsetSegs lenEdges verts (subseqByMask S mask))
        (subsetSegs_valid hv2) P.g_inv (E0_sub S mask) (z_sub S mask) := fun S hS mask _ => by
    obtain ⟨_, _, hnd_v, _, hsub_e⟩ := DWEvalSpec.enumConnectedSubsets_verts_spec hS
    have hv_lt : ∀ v ∈ subsetVerts lenEdges S, v < N := by
      intro v hv
      unfold subsetVerts at hv
      rw [List.mem_dedup, List.mem_flatMap] at hv
      rcases hv with ⟨k, hkS, hvk⟩
      have hkt : k < lenEdges.length := by
        have hmem_k : ∃ hlt : k < lenEdges.length,
            (lenEdges[k]'hlt).1 ∈ subsetVerts lenEdges S ∧ (lenEdges[k]'hlt).2.1 ∈ subsetVerts lenEdges S :=
          hsub_e (2 ^ S.length - 1) k (by
            have hall : ∀ (l : List ℕ), subseqByMask l (2 ^ l.length - 1) = l := by
              intro l; induction l with
              | nil => simp [subseqByMask, subseqByMask.go]
              | cons a r ihr =>
                unfold subseqByMask at ihr ⊢
                simp only [subseqByMask.go, List.length_cons, pow_succ]
                have hpos : 1 ≤ 2 ^ r.length := Nat.one_le_pow _ _ (by omega)
                have hmod : (2 ^ r.length * 2 - 1) % 2 = 1 := by omega
                have hdiv : (2 ^ r.length * 2 - 1) / 2 = 2 ^ r.length - 1 := by omega
                simp only [hmod, ↓reduceIte, hdiv, ihr]
            rw [hall S]; exact hkS)
        exact hmem_k.1
      have hget : lenEdges.getD k (0, 0, 0) = lenEdges[k]'hkt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkt]; rfl
      rw [hget] at hvk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvk
      rcases hvk with rfl | rfl
      · exact (hvalid _ (List.getElem_mem hkt)).1
      · exact (hvalid _ (List.getElem_mem hkt)).2.1
    have havoid : ∀ (k : ℕ) (hk : k < lenEdges.length), (subseqByMask S mask).contains k = true →
        (lenEdges[k]'hk).1 ∈ subsetVerts lenEdges S ∧ (lenEdges[k]'hk).2.1 ∈ subsetVerts lenEdges S := fun k hk hc => by
      obtain ⟨_, h1, h2⟩ := hsub_e mask k (List.contains_iff_mem.mp hc)
      exact ⟨h1, h2⟩
    have hsp := hsub_spec hN lenEdges L hL_sub hvalid hdeg (subsetVerts lenEdges S) hnd_v hv_lt
      (subseqByMask S mask) havoid
    exact hsp.2.2.2
  -- (3) Connected-subset count bound
  have hcnt : (enumConnectedSubsets lenEdges P.k_cut).length ≤ N * (3 * (6 * P.k_cut) ^ P.k_cut) :=
    enumConnectedSubsets_length_le_deg3 lenEdges (fun e he => ⟨(hvalid e he).1, (hvalid e he).2.1, (hvalid e he).2.2.1⟩) hdeg P.k_cut
  -- (4) Exact physical `+(M : ℝ) / 4` shift cancellation + Möbius decomposition + mean replacement!
  let connSubsets := enumConnectedSubsets lenEdges P.k_cut
  let z0_mobius_phys : ℝ :=
    ((List.range N).map z_star).sum +
    (connSubsets.map fun S =>
      ((List.range (2 ^ S.length)).map fun mask =>
        (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
          z_sub S mask).sum).sum
  let z0_mobius_act : ℝ :=
    ((List.range N).map z_star_act).sum +
    (connSubsets.map fun S =>
      ((List.range (2 ^ S.length)).map fun mask =>
        (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
          z_sub_act S mask).sum).sum
  -- Step 4A: `z0_mobius_phys = z0_mobius_act + (segsTotalDiamonds segs_full : ℝ) / 4`!
  have hshift_eq : z0_mobius_phys = z0_mobius_act + (segsTotalDiamonds segs_full : ℝ) / 4 := by
    have hmap_add : ∀ (l : List ℕ) (f g : ℕ → ℝ),
        (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g; induction l with
      | nil => simp
      | cons a r ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
    have hmap_mul_const : ∀ (l : List ℕ) (f : ℕ → ℝ) (c : ℝ),
        (l.map fun x => f x * c).sum = (l.map f).sum * c := by
      intro l f c; induction l with
      | nil => simp
      | cons a r ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
    have hstars_shift : ((List.range N).map shift_star).sum = (segsTotalDiamonds segs_full : ℝ) / 4 := by
      have hM1 : segsTotalDiamonds segs_full = segsTotalDiamonds (subsetSegs lenEdges (List.range N) []) :=
        DWEvalSpec.segsTotalDiamonds_subsetSegs_eq fun eIdx heIdx =>
          ⟨List.mem_range.mp heIdx,
           List.mem_range.mpr (hvalid _ (List.getElem_mem (List.mem_range.mp heIdx))).1,
           List.mem_range.mpr (hvalid _ (List.getElem_mem (List.mem_range.mp heIdx))).2.1⟩
      have hM2 : segsTotalDiamonds (subsetSegs lenEdges (List.range N) []) =
          ((List.range N).map fun v => segsTotalDiamonds (subsetSegs lenEdges [v] [])).sum :=
        (subsetSegs_cut_split_stars lenEdges (List.range N) List.nodup_range hv2).1
      rw [hM1, hM2]
      dsimp only [shift_star]
      have hsum_cast : ∀ (l : List ℕ) (f : ℕ → ℕ), ((l.map fun x => (f x : ℝ) / 4).sum) = ((l.map f).sum : ℝ) / 4 := by
        intro l f; induction l with
        | nil => simp
        | cons a r ihr => simp only [List.map_cons, List.sum_cons, ihr, Nat.cast_add, add_div]
      exact hsum_cast (List.range N) (fun v => segsTotalDiamonds (subsetSegs lenEdges [v] []))
    have hsub_shift_zero : ∀ S ∈ connSubsets,
        ((List.range (2 ^ S.length)).map fun mask =>
          (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
            z_sub S mask).sum =
        ((List.range (2 ^ S.length)).map fun mask =>
          (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
            z_sub_act S mask).sum := fun S hS => by
      obtain ⟨hSne, _, _, _, hsub_e⟩ := DWEvalSpec.enumConnectedSubsets_verts_spec hS
      have hconst_sh : ∀ mask, shift_sub S mask =
          (segsTotalDiamonds (subsetSegs lenEdges (subsetVerts lenEdges S) []) : ℝ) / 4 := fun mask => by
        dsimp only [shift_sub]
        rw [DWEvalSpec.segsTotalDiamonds_subsetSegs_eq (hsub_e mask)]
      have hsplit : ((List.range (2 ^ S.length)).map fun mask =>
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
              z_sub S mask) =
          ((List.range (2 ^ S.length)).map fun mask =>
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * z_sub_act S mask +
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
              ((segsTotalDiamonds (subsetSegs lenEdges (subsetVerts lenEdges S) []) : ℝ) / 4)) :=
        List.map_congr_left fun mask _ => by dsimp only [z_sub]; rw [hconst_sh mask, mul_add]
      rw [hsplit, hmap_add, hmap_mul_const, DWEvalSpec.subseqByMask_alt_sum_zero hSne, zero_mul, add_zero]
    dsimp only [z0_mobius_phys, z0_mobius_act]
    have h1 : ((List.range N).map z_star).sum = ((List.range N).map z_star_act).sum + (segsTotalDiamonds segs_full : ℝ) / 4 := by
      rw [← hstars_shift]; exact hmap_add (List.range N) z_star_act shift_star
    have h2 : (connSubsets.map fun S =>
          ((List.range (2 ^ S.length)).map fun mask =>
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * z_sub S mask).sum).sum =
        (connSubsets.map fun S =>
          ((List.range (2 ^ S.length)).map fun mask =>
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * z_sub_act S mask).sum).sum :=
      congrArg List.sum (List.map_congr_left fun S hS => hsub_shift_zero S hS)
    rw [h1, h2]; ring
  -- Step 4B: Exact `energyShift` Möbius decomposition `z0_fn univ - z0_mobius_z0 = ∑_{|T| > k_cut} mobiusCoeff z0_fn T`!
  let z0_fn : Finset (Fin mE) → ℝ := fun U =>
    energyShift (segsActHam_isHermitian (List.range N).length
      (subsetSegs lenEdges (List.range N) (intactOfFinset mE U)) (subsetSegs_valid hv2)) (P.B L)
  let z0_star : ℕ → ℝ := fun v =>
    energyShift (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hv2)) (P.B L)
  let z0_sub : List ℕ → ℕ → ℝ := fun S mask =>
    let verts := subsetVerts lenEdges S
    energyShift (segsActHam_isHermitian verts.length
      (subsetSegs lenEdges verts (subseqByMask S mask)) (subsetSegs_valid hv2)) (P.B L)
  let z0_mobius_z0 : ℝ :=
    ((List.range N).map z0_star).sum +
    (connSubsets.map fun S =>
      ((List.range (2 ^ S.length)).map fun mask =>
        (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
          z0_sub S mask).sum).sum
  have hfull_eq_z0univ : energyShift hH_full (P.B L) = z0_fn Finset.univ := by
    dsimp only [z0_fn, hH_full, segs_full]
    have hsegs : subsetSegs lenEdges (List.range N) (List.range mE) =
        subsetSegs lenEdges (List.range N) (intactOfFinset mE Finset.univ) :=
      subsetSegs_congr_intact fun k hk => (intactOfFinset_univ_contains hk).symm
    have hgen : ∀ (k : ℕ) (hk : k = N) (l₁ l₂ : List WireSeg) (hl : l₁ = l₂)
        (h1 : ValidSegs N l₁) (h2 : ValidSegs k l₂),
        energyShift (segsActHam_isHermitian N l₁ h1) (P.B L) =
        energyShift (segsActHam_isHermitian k l₂ h2) (P.B L) := by
      rintro _ rfl _ _ rfl _ _; rfl
    exact hgen (List.range N).length List.length_range _ _ hsegs _ _
  have hz0_mobius_err : |energyShift hH_full (P.B L) - z0_mobius_z0| ≤
      P.rhoB L hL2 ^ L * Real.exp (-20 * (L : ℝ)) := by
    rw [hfull_eq_z0univ]
    have hinv := PauliCluster.mobius_inversion z0_fn (Finset.univ : Finset (Fin mE))
    rw [Finset.powerset_univ] at hinv
    -- Split `∑ T : Finset (Fin mE), mobiusCoeff z0_fn T` into `T = ∅`, `1 ≤ |T| ≤ k_cut`, and `k_cut < |T|`!
    have hpart : (Finset.univ : Finset (Finset (Fin mE))) =
        ({∅} ∪ (Finset.univ.filter fun T : Finset (Fin mE) => 1 ≤ T.card ∧ T.card ≤ P.k_cut)) ∪
        (Finset.univ.filter fun T : Finset (Fin mE) => P.k_cut < T.card) := by
      ext T; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, true_and, true_iff]
      by_cases h0 : T.card = 0
      · exact Or.inl (Or.inl (Finset.card_eq_zero.mp h0))
      · by_cases hk : T.card ≤ P.k_cut
        · exact Or.inl (Or.inr ⟨by omega, hk⟩)
        · exact Or.inr (by omega)
    have hd1 : Disjoint ({∅} : Finset (Finset (Fin mE)))
        (Finset.univ.filter fun T : Finset (Fin mE) => 1 ≤ T.card ∧ T.card ≤ P.k_cut) := by
      rw [Finset.disjoint_left]; intro T h1 h2
      rw [Finset.mem_singleton] at h1; subst h1; have := (Finset.mem_filter.mp h2).2.1; simp at this
    have hd2 : Disjoint ({∅} ∪ Finset.univ.filter fun T : Finset (Fin mE) => 1 ≤ T.card ∧ T.card ≤ P.k_cut)
        (Finset.univ.filter fun T : Finset (Fin mE) => P.k_cut < T.card) := by
      rw [Finset.disjoint_left]; intro T h1 h2
      have hgt := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h0 | hle
      · rw [Finset.mem_singleton] at h0; subst h0; simp at hgt
      · have := (Finset.mem_filter.mp hle).2.2; omega
    -- Evaluate `T = ∅` term
    have hempty_val : mobiusCoeff z0_fn ∅ = ((List.range N).map z0_star).sum := by
      have h1 : mobiusCoeff z0_fn ∅ = z0_fn ∅ := by simp [mobiusCoeff]
      rw [h1]
      dsimp only [z0_fn]; rw [intactOfFinset_empty]
      exact energyShift_subsetSegs_cut_stars lenEdges (List.range N) List.nodup_range hv2 (P.B L)
    -- Evaluate `1 ≤ |T| ≤ k_cut` sum = `connSubsets` sum!
    have hdisj_add := energyShift_subsetSegs_disjoint_add lenEdges
      (fun e he => ⟨(hvalid e he).1, (hvalid e he).2.1, (hvalid e he).2.2.1, (hv2 e he).2⟩) (P.B L)
    have hconn_only : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin mE) => 1 ≤ T.card ∧ T.card ≤ P.k_cut),
          mobiusCoeff z0_fn T =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin mE) =>
          1 ≤ T.card ∧ T.card ≤ P.k_cut ∧ EdgeSetConnected (edgeEndpoints lenEdges) T),
          mobiusCoeff z0_fn T := by
      symm; refine Finset.sum_subset (fun T hT => by
        obtain ⟨h1, h2, _⟩ := (Finset.mem_filter.mp hT).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩) fun T hT hnot => ?_
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hT).2
      have hnc : ¬ EdgeSetConnected (edgeEndpoints lenEdges) T := fun hc =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, hc⟩)
      exact PauliCluster.mobius_coeff_zero_of_not_connected (edgeEndpoints lenEdges)
        (fun e => ⟨(lenEdges[e.val]'e.isLt).1, by simp [edgeEndpoints]⟩) z0_fn hdisj_add
        (Finset.card_pos.mp (by omega)) hnc
    obtain ⟨hnd_cs, hinj_cs, hprop_cs, hsurj_cs⟩ := DWEvalPure.enumConnectedSubsets_spec lenEdges P.k_cut
    have hbij_cs : Finset.univ.filter (fun T : Finset (Fin mE) =>
          1 ≤ T.card ∧ T.card ≤ P.k_cut ∧ EdgeSetConnected (edgeEndpoints lenEdges) T) =
        connSubsets.toFinset.image (edgeListToFinset lenEdges) := by
      ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact hsurj_cs T h1 h2 h3
      · rintro ⟨S, hS, rfl⟩; exact hprop_cs S hS
    have hmid_val : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin mE) => 1 ≤ T.card ∧ T.card ≤ P.k_cut),
          mobiusCoeff z0_fn T =
        (connSubsets.map fun S =>
          ((List.range (2 ^ S.length)).map fun mask =>
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
              z0_sub S mask).sum).sum := by
      rw [hconn_only, hbij_cs, Finset.sum_image (fun S₁ h1 S₂ h2 heq =>
        hinj_cs S₁ (List.mem_toFinset.mp h1) S₂ (List.mem_toFinset.mp h2) heq)]
      rw [← List.sum_toFinset _ hnd_cs]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSm : S ∈ connSubsets := List.mem_toFinset.mp hS
      obtain ⟨hSne, _, hnd_v, _, hsub_e⟩ := DWEvalSpec.enumConnectedSubsets_verts_spec hSm
      -- Get `S.Nodup` and `∀ e ∈ S, e < mE` from `enumConnectedSubsets`
      have hndS_and_lt : S.Nodup ∧ ∀ e ∈ S, e < lenEdges.length := by
        have hmem_s := hSm
        unfold connSubsets enumConnectedSubsets enumConnectedAtRoot at hmem_s
        rcases List.mem_flatMap.mp hmem_s with ⟨root, hr_m, hS1⟩
        rcases List.mem_flatMap.mp hS1 with ⟨r, _, hS2⟩
        obtain ⟨_, hpw, _, hlt, _⟩ := (enumConnectedAtRoot_spec lenEdges P.k_cut root (List.mem_range.mp hr_m)).1 r S hS2
        exact ⟨hpw.imp (fun {a b} h => Nat.ne_of_lt h), hlt⟩
      rw [mobiusCoeff_eq_subseqByMask_sum hndS_and_lt.1 hndS_and_lt.2 z0_fn]
      -- Split `Range N` into `verts := subsetVerts lenEdges S` and `outside`; outside stars cancel!
      let verts := subsetVerts lenEdges S
      let outside := (List.range N).filter fun v => decide (v ∉ verts)
      have hnd_out : outside.Nodup := List.nodup_range.filter _
      have hd_vo : ∀ v ∈ verts, v ∉ outside := fun v hv ho => by
        have : v ∉ verts := by simpa [outside] using (List.mem_filter.mp ho).2
        exact this hv
      have hv_lt : ∀ v ∈ verts, v < N := fun v hv => by
        dsimp only [verts] at hv; unfold subsetVerts at hv
        rw [List.mem_dedup, List.mem_flatMap] at hv
        rcases hv with ⟨k, hkS, hvk⟩
        have hkt : k < lenEdges.length := hndS_and_lt.2 k hkS
        have hget : lenEdges.getD k (0, 0, 0) = lenEdges[k]'hkt := by simp [List.getD_eq_getElem?_getD, hkt]
        rw [hget] at hvk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hvk
        rcases hvk with rfl | rfl
        · exact (hvalid _ (List.getElem_mem hkt)).1
        · exact (hvalid _ (List.getElem_mem hkt)).2.1
      have hnd_vo : (verts ++ outside).Nodup :=
        List.nodup_append.mpr ⟨hnd_v, hnd_out, fun a ha b hb hab => hd_vo a ha (hab ▸ hb)⟩
      have hperm_vo : (List.range N).Perm (verts ++ outside) := by
        refine (List.perm_ext_iff_of_nodup List.nodup_range hnd_vo).mpr fun v => ?_
        simp only [List.mem_append, List.mem_filter, List.mem_range, outside, decide_eq_true_eq]
        constructor
        · intro hv; by_cases h : v ∈ verts <;> [exact Or.inl h; exact Or.inr ⟨hv, h⟩]
        · rintro (h | ⟨hv, _⟩) <;> [exact hv_lt v h; exact hv]
      let c_out : ℝ := energyShift (segsActHam_isHermitian outside.length (subsetSegs lenEdges outside []) (subsetSegs_valid hv2)) (P.B L)
      have hmask_eq : ∀ mask, z0_fn (edgeListToFinset lenEdges (subseqByMask S mask)) = z0_sub S mask + c_out := fun mask => by
        have h1 : z0_fn (edgeListToFinset lenEdges (subseqByMask S mask)) =
            energyShift (segsActHam_isHermitian (List.range N).length
              (subsetSegs lenEdges (List.range N) (subseqByMask S mask)) (subsetSegs_valid hv2)) (P.B L) := by
          have hsc := subsetSegs_congr_intact (lenEdges := lenEdges) (verts := List.range N)
            (intact₁ := intactOfFinset lenEdges.length (edgeListToFinset lenEdges (subseqByMask S mask)))
            (intact₂ := subseqByMask S mask)
            (fun k hk => intactOfFinset_edgeListToFinset_contains hk)
          have hgen : ∀ (l₁ l₂ : List WireSeg) (hl : l₁ = l₂) (h1 : ValidSegs (List.range N).length l₁)
              (h2 : ValidSegs (List.range N).length l₂),
              energyShift (segsActHam_isHermitian (List.range N).length l₁ h1) (P.B L) =
              energyShift (segsActHam_isHermitian (List.range N).length l₂ h2) (P.B L) := by
            rintro _ _ rfl _ _; rfl
          exact hgen _ _ hsc _ _
        rw [h1, energyShift_subsetSegs_perm_verts lenEdges (subseqByMask S mask)
          List.nodup_range hnd_vo hperm_vo hv2 (P.B L)]
        exact energyShift_subsetSegs_split_disjoint lenEdges (subseqByMask S mask) hd_vo hv2
          (fun k hk hc => by
            obtain ⟨_, h1, h2⟩ := hsub_e mask k (List.contains_iff_mem.mp hc)
            exact ⟨hd_vo _ h1, hd_vo _ h2⟩) (P.B L)
      have hmap_add : ∀ (l : List ℕ) (f g : ℕ → ℝ), (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
        intro l f g; induction l with | nil => simp | cons a r ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
      have hmap_mul_c : ∀ (l : List ℕ) (f : ℕ → ℝ) (c : ℝ), (l.map fun x => f x * c).sum = (l.map f).sum * c := by
        intro l f c; induction l with | nil => simp | cons a r ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
      have hrew : ((List.range (2 ^ S.length)).map fun mask =>
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
              z0_fn (edgeListToFinset lenEdges (subseqByMask S mask))) =
          ((List.range (2 ^ S.length)).map fun mask =>
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * z0_sub S mask +
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * c_out) :=
        List.map_congr_left fun mask _ => by rw [hmask_eq mask, mul_add]
      rw [hrew, hmap_add, hmap_mul_c, DWEvalSpec.subseqByMask_alt_sum_zero hSne, zero_mul, add_zero]
    have hdiff_eq : z0_fn Finset.univ - z0_mobius_z0 =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin mE) => P.k_cut < T.card), mobiusCoeff z0_fn T := by
      conv_lhs => arg 1; rw [hinv, hpart]
      rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, hempty_val, hmid_val]
      dsimp only [z0_mobius_z0]; ring
    rw [hdiff_eq]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (htail hN lenEdges L hL_tail hvalid hdeg)
  -- Step 4C: Mean replacement `|z0_mobius_act - z0_mobius_z0|` via `hmw` + `kronSum_lowMean_add_exact_deg`!
  have hginv_pos : (0 : ℝ) < (1 : ℝ) / (P.g_inv : ℝ) := by
    have : (0 : ℝ) < (P.g_inv : ℝ) := by exact_mod_cast P.hg_inv
    positivity
  have hmean_stars : |((List.range N).map z_star_act).sum - ((List.range N).map z0_star).sum| ≤
      2 * (P.rhoB L hL2 ^ L * Real.exp (-c_add * (L : ℝ))) := by
    -- Show `z_star_act v = E0_star_act v` for every `v < N` (Kramers exact degeneracy!)
    have hz_eq_E : ∀ v < N, z_star_act v = E0_star_act v := fun v hv => by
      have hsp := hsub_spec hN lenEdges L hL_sub hvalid hdeg [v] (List.nodup_singleton v)
        (fun w hw => by rcases List.mem_singleton.mp hw with rfl; exact hv) [] (fun _ _ hc => by simp at hc)
      have hkr := segsActHam_kramers_ground_mult_ge_two (subsetSegs lenEdges [v] []) (subsetSegs_valid hv2)
      obtain ⟨hcard, hdich⟩ := kramers_deg2_of_lowCluster
        (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hv2))
        (by positivity : 0 ≤ 64 * Real.exp (-P.c_g * (L : ℝ))) hkr hsp.2.1 hsp.2.2.1
      let hHv := segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hv2)
      let Pv := hermFunGen hHv (fun lam => if lam < hermGroundEnergy hHv + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then 1 else 0)
      have hmul : Pv * segsActHam 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hv2) =
          hermFunGen hHv (fun lam => (if lam < hermGroundEnergy hHv + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then 1 else 0) * lam) := by
        dsimp only [Pv]
        conv_lhs => arg 2; rw [← hermFunGen_id hHv]
        rw [hermFunGen_mul]; rfl
      dsimp only [z_star_act, E0_star_act]
      change ((Pv * segsActHam 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hv2)).trace).re / ((2 ^ 1 : ℕ) : ℝ) = _
      rw [hmul, hermFunGen_trace_re]
      have hcongr : ∀ i,
          (if hHv.eigenvalues i < hermGroundEnergy hHv + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then (1 : ℝ) else 0) * hHv.eigenvalues i =
          (if hHv.eigenvalues i = hermGroundEnergy hHv then 1 else 0) * hermGroundEnergy hHv := fun i => by
        rcases hdich i with h1 | h2
        · have hlt : hermGroundEnergy hHv < hermGroundEnergy hHv + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 := by linarith only [hginv_pos]
          simp only [h1, hlt, ↓reduceIte]
        · have hne : hHv.eigenvalues i ≠ hermGroundEnergy hHv := by linarith only [h2, P.hg_net]
          have hnl : ¬ hHv.eigenvalues i < hermGroundEnergy hHv + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 :=
            fun h => by linarith only [h, h2, P.hginv_le, hginv_pos]
          simp only [hne, hnl, ↓reduceIte, zero_mul]
      simp_rw [hcongr, ← Finset.sum_mul, Finset.sum_boole, hcard]
      norm_num
    -- Compare all-cut `Range N` low-mean and `energyShift` via `hmw` at `intact = []`!
    have hmw0 := (hmw hN lenEdges L halfLen hL_mw hvalid hdeg hh_lo hh_hi []).2.2
    obtain ⟨hcard0, hdich0⟩ := cut_verts_exact_deg_spectrum P hCLsub_ge hsub_spec hN lenEdges L hL_sub hvalid hdeg
      (List.range N) List.nodup_range (fun v hv => List.mem_range.mp hv)
    have hval_0 : ValidSegs N (subsetSegs lenEdges (List.range N) []) := by
      simpa [List.length_range] using
        subsetSegs_valid (edges := lenEdges) (verts := List.range N) (intact := []) hv2
    have hmean0_eq :
        ((hermFunGen (segsActHam_isHermitian N (subsetSegs lenEdges (List.range N) []) hval_0)
            (fun lam => if lam < hermGroundEnergy (segsActHam_isHermitian N (subsetSegs lenEdges (List.range N) []) hval_0) +
              ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then 1 else 0) *
          segsActHam N (subsetSegs lenEdges (List.range N) []) hval_0).trace).re / ((2 ^ N : ℕ) : ℝ) =
        ((List.range N).map z_star_act).sum := by
      have hsum_z : ((List.range N).map z_star_act).sum = ((List.range N).map E0_star_act).sum :=
        congrArg List.sum (List.map_congr_left fun v hv => hz_eq_E v (List.mem_range.mp hv))
      rw [hsum_z]
      have hgen : ∀ (k : ℕ) (hk : k = N) (h1 : ValidSegs k (subsetSegs lenEdges (List.range N) []))
          (h2 : ValidSegs N (subsetSegs lenEdges (List.range N) [])),
          let hH1 := segsActHam_isHermitian k _ h1
          let hH2 := segsActHam_isHermitian N _ h2
          ((hermFunGen hH2 (fun lam => if lam < hermGroundEnergy hH2 + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then 1 else 0) *
              segsActHam N _ h2).trace).re / ((2 ^ N : ℕ) : ℝ) =
          ((hermFunGen hH1 (fun lam => if lam < hermGroundEnergy hH1 + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then 1 else 0) *
              segsActHam k _ h1).trace).re / ((2 ^ k : ℕ) : ℝ) := by
        rintro _ rfl _ _; rfl
      rw [hgen (List.range N).length List.length_range (subsetSegs_valid hv2) hval_0]
      let hHk := segsActHam_isHermitian (List.range N).length (subsetSegs lenEdges (List.range N) []) (subsetSegs_valid hv2)
      have hcard0' : (Finset.univ.filter fun i => hHk.eigenvalues i = ((List.range N).map E0_star_act).sum).card =
          2 ^ (List.range N).length := hcard0
      have hdich0' : ∀ i, hHk.eigenvalues i = ((List.range N).map E0_star_act).sum ∨
          ((List.range N).map E0_star_act).sum + P.g_net ≤ hHk.eigenvalues i := hdich0
      have hEk : hermGroundEnergy hHk = ((List.range N).map E0_star_act).sum :=
        (subsetSegs_cut_split_stars lenEdges (List.range N) List.nodup_range hv2).2.1
      have hmul : hermFunGen hHk (fun lam => if lam < hermGroundEnergy hHk + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then 1 else 0) *
            segsActHam (List.range N).length (subsetSegs lenEdges (List.range N) []) (subsetSegs_valid hv2) =
          hermFunGen hHk (fun lam => (if lam < hermGroundEnergy hHk + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then 1 else 0) * lam) := by
        conv_lhs => arg 2; rw [← hermFunGen_id hHk]
        rw [hermFunGen_mul]; rfl
      rw [hmul, hermFunGen_trace_re, hEk]
      have hcongr : ∀ i,
          (if hHk.eigenvalues i < ((List.range N).map E0_star_act).sum + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then (1 : ℝ) else 0) *
            hHk.eigenvalues i =
          (if hHk.eigenvalues i = ((List.range N).map E0_star_act).sum then 1 else 0) *
            ((List.range N).map E0_star_act).sum := fun i => by
        rcases hdich0' i with h1 | h2
        · have hlt : ((List.range N).map E0_star_act).sum < ((List.range N).map E0_star_act).sum + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 := by
            linarith only [hginv_pos]
          simp only [h1, hlt, ↓reduceIte]
        · have hne : hHk.eigenvalues i ≠ ((List.range N).map E0_star_act).sum := by linarith only [h2, P.hg_net]
          have hnl : ¬ hHk.eigenvalues i < ((List.range N).map E0_star_act).sum + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 :=
            fun h => by linarith only [h, h2, P.hginv_le, hginv_pos]
          simp only [hne, hnl, ↓reduceIte, zero_mul]
      simp_rw [hcongr, ← Finset.sum_mul, Finset.sum_boole, hcard0']
      have h2ne : ((2 ^ (List.range N).length : ℕ) : ℝ) ≠ 0 := by positivity
      exact mul_div_cancel_left₀ _ h2ne
    have hz0_all_eq : energyShift (segsActHam_isHermitian N (subsetSegs lenEdges (List.range N) []) hval_0) (P.B L) =
        ((List.range N).map z0_star).sum := by
      have hgen : ∀ (k : ℕ) (hk : k = N) (h1 : ValidSegs k (subsetSegs lenEdges (List.range N) []))
          (h2 : ValidSegs N (subsetSegs lenEdges (List.range N) [])),
          energyShift (segsActHam_isHermitian N _ h2) (P.B L) =
          energyShift (segsActHam_isHermitian k _ h1) (P.B L) := by
        rintro _ rfl _ _; rfl
      rw [hgen (List.range N).length List.length_range (subsetSegs_valid hv2) hval_0]
      exact energyShift_subsetSegs_cut_stars lenEdges (List.range N) List.nodup_range hv2 (P.B L)
    rw [hmean0_eq, hz0_all_eq] at hmw0
    exact hmw0
  -- Connected-subset mean error: for each `S ∈ connSubsets`, outside stars cancel identically across `mask`!
  have hmean_sub : ∀ S ∈ connSubsets,
      |((List.range (2 ^ S.length)).map fun mask =>
          (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * z_sub_act S mask).sum -
       ((List.range (2 ^ S.length)).map fun mask =>
          (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * z0_sub S mask).sum| ≤
      (2 : ℝ) ^ P.k_cut * (2 * (P.rhoB L hL2 ^ L * Real.exp (-c_add * (L : ℝ)))) := fun S hS => by
    obtain ⟨hSne, hSlen, hnd_v, _, hsub_e⟩ := DWEvalSpec.enumConnectedSubsets_verts_spec hS
    let verts := subsetVerts lenEdges S
    let outside := (List.range N).filter fun v => decide (v ∉ verts)
    have hnd_out : outside.Nodup := List.nodup_range.filter _
    have hd_vo : ∀ v ∈ verts, v ∉ outside := fun v hv ho => by
      have : v ∉ verts := by simpa [outside] using (List.mem_filter.mp ho).2
      exact this hv
    have hlt_S : ∀ e ∈ S, e < lenEdges.length := by
      have hmem_s := hS
      unfold connSubsets enumConnectedSubsets enumConnectedAtRoot at hmem_s
      rcases List.mem_flatMap.mp hmem_s with ⟨root, hr_m, hS1⟩
      rcases List.mem_flatMap.mp hS1 with ⟨r, _, hS2⟩
      exact ((enumConnectedAtRoot_spec lenEdges P.k_cut root (List.mem_range.mp hr_m)).1 r S hS2).2.2.2.1
    have hv_lt : ∀ v ∈ verts, v < N := fun v hv => by
      dsimp only [verts] at hv; unfold subsetVerts at hv
      rw [List.mem_dedup, List.mem_flatMap] at hv
      rcases hv with ⟨k, hkS, hvk⟩
      have hkt : k < lenEdges.length := hlt_S k hkS
      have hget : lenEdges.getD k (0, 0, 0) = lenEdges[k]'hkt := by simp [List.getD_eq_getElem?_getD, hkt]
      rw [hget] at hvk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hvk
      rcases hvk with rfl | rfl
      · exact (hvalid _ (List.getElem_mem hkt)).1
      · exact (hvalid _ (List.getElem_mem hkt)).2.1
    have hout_lt : ∀ v ∈ outside, v < N := fun v hv => List.mem_range.mp (List.mem_filter.mp hv).1
    have hnd_vo : (verts ++ outside).Nodup :=
      List.nodup_append.mpr ⟨hnd_v, hnd_out, fun a ha b hb hab => hd_vo a ha (hab ▸ hb)⟩
    have hperm_vo : (List.range N).Perm (verts ++ outside) := by
      refine (List.perm_ext_iff_of_nodup List.nodup_range hnd_vo).mpr fun v => ?_
      simp only [List.mem_append, List.mem_filter, List.mem_range, outside, decide_eq_true_eq]
      constructor
      · intro hv; by_cases h : v ∈ verts <;> [exact Or.inl h; exact Or.inr ⟨hv, h⟩]
      · rintro (h | ⟨hv, _⟩) <;> [exact hv_lt v h; exact hv]
    obtain ⟨hout_card, hout_dich⟩ :=
      cut_verts_exact_deg_spectrum P hCLsub_ge hsub_spec hN lenEdges L hL_sub hvalid hdeg outside hnd_out hout_lt
    let E_out : ℝ := (outside.map E0_star_act).sum
    let z0_out : ℝ := energyShift (segsActHam_isHermitian outside.length (subsetSegs lenEdges outside []) (subsetSegs_valid hv2)) (P.B L)
    -- For EVERY `mask`, compare `(z_sub_act S mask - z0_sub S mask) + (E_out - z0_out)` against `hmw` at `subseqByMask S mask`!
    have hmask_diff : ∀ mask : ℕ,
        |(z_sub_act S mask - z0_sub S mask) + (E_out - z0_out)| ≤
          2 * (P.rhoB L hL2 ^ L * Real.exp (-c_add * (L : ℝ))) := fun mask => by
      have hmw_m := (hmw hN lenEdges L halfLen hL_mw hvalid hdeg hh_lo hh_hi (subseqByMask S mask)).2.2
      have havoid_v : ∀ (k : ℕ) (hk : k < lenEdges.length), (subseqByMask S mask).contains k = true →
          (lenEdges[k]'hk).1 ∈ verts ∧ (lenEdges[k]'hk).2.1 ∈ verts := fun k hk hc => by
        obtain ⟨_, h1, h2⟩ := hsub_e mask k (List.contains_iff_mem.mp hc)
        exact ⟨h1, h2⟩
      have havoid_o : ∀ (k : ℕ) (hk : k < lenEdges.length), (subseqByMask S mask).contains k = true →
          (lenEdges[k]'hk).1 ∉ outside ∧ (lenEdges[k]'hk).2.1 ∉ outside := fun k hk hc => by
        obtain ⟨h1, h2⟩ := havoid_v k hk hc
        exact ⟨hd_vo _ h1, hd_vo _ h2⟩
      have hgap_v := hsub_spec hN lenEdges L hL_sub hvalid hdeg verts hnd_v hv_lt (subseqByMask S mask) havoid_v
      -- Transport low-energy mean across `Range N ~ verts ++ outside` and `subsetSegs_split_disjoint`!
      obtain ⟨U_p, hUp1, hUp2, hUpH⟩ := subsetSegs_perm_verts lenEdges (subseqByMask S mask)
        List.nodup_range hnd_vo hperm_vo hv2
      obtain ⟨_, U_s, hUs1, hUs2, hUsH⟩ := subsetSegs_split_disjoint lenEdges (subseqByMask S mask) hd_vo hv2 havoid_o
      have hval_m : ValidSegs N (subsetSegs lenEdges (List.range N) (subseqByMask S mask)) := by
        simpa [List.length_range] using
          subsetSegs_valid (edges := lenEdges) (verts := List.range N) (intact := subseqByMask S mask) hv2
      have hmean_full_eq :
          ((hermFunGen (segsActHam_isHermitian N (subsetSegs lenEdges (List.range N) (subseqByMask S mask)) hval_m)
              (fun lam => if lam < hermGroundEnergy (segsActHam_isHermitian N (subsetSegs lenEdges (List.range N) (subseqByMask S mask)) hval_m) +
                ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then 1 else 0) *
            segsActHam N (subsetSegs lenEdges (List.range N) (subseqByMask S mask)) hval_m).trace).re / ((2 ^ N : ℕ) : ℝ) =
          z_sub_act S mask + E_out := by
        have hgen : ∀ (k : ℕ) (hk : k = N) (h1 : ValidSegs k (subsetSegs lenEdges (List.range N) (subseqByMask S mask)))
            (h2 : ValidSegs N (subsetSegs lenEdges (List.range N) (subseqByMask S mask))),
            let hH1 := segsActHam_isHermitian k _ h1
            let hH2 := segsActHam_isHermitian N _ h2
            ((hermFunGen hH2 (fun lam => if lam < hermGroundEnergy hH2 + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then 1 else 0) *
                segsActHam N _ h2).trace).re / ((2 ^ N : ℕ) : ℝ) =
            ((hermFunGen hH1 (fun lam => if lam < hermGroundEnergy hH1 + ((1 : ℝ) / (P.g_inv : ℝ)) / 2 then 1 else 0) *
                segsActHam k _ h1).trace).re / ((2 ^ k : ℕ) : ℝ) := by
          rintro _ rfl _ _; rfl
        rw [hgen (List.range N).length List.length_range (subsetSegs_valid hv2) hval_m]
        have hlen_eq : (List.range N).length = (verts ++ outside).length := hperm_vo.length_eq
        have hpow_eq : 2 ^ (List.range N).length = 2 ^ verts.length * 2 ^ outside.length := by
          rw [hlen_eq, List.length_append, pow_add]
        let hH_r := segsActHam_isHermitian (List.range N).length (subsetSegs lenEdges (List.range N) (subseqByMask S mask)) (subsetSegs_valid hv2)
        let hH_vo := segsActHam_isHermitian (verts ++ outside).length (subsetSegs lenEdges (verts ++ outside) (subseqByMask S mask)) (subsetSegs_valid hv2)
        let hH_v := segsActHam_isHermitian verts.length (subsetSegs lenEdges verts (subseqByMask S mask)) (subsetSegs_valid hv2)
        let hH_o := segsActHam_isHermitian outside.length (subsetSegs lenEdges outside []) (subsetSegs_valid hv2)
        have hW_lt : 64 * Real.exp (-P.c_g * (L : ℝ)) < ((1 : ℝ) / (P.g_inv : ℝ)) / 2 := by
          have h1 : (1 : ℝ) / (8 * (P.g_inv : ℝ)) = ((1 : ℝ) / (P.g_inv : ℝ)) / 8 := by ring
          linarith only [hgap_v.1, h1, hginv_pos]
        have hcard_v : (Finset.univ.filter fun i => hH_v.eigenvalues i ≤ hermGroundEnergy hH_v + 64 * Real.exp (-P.c_g * (L : ℝ))).card =
            2 ^ verts.length := hgap_v.2.1
        have hdich_v : ∀ i, hH_v.eigenvalues i ≤ hermGroundEnergy hH_v + 64 * Real.exp (-P.c_g * (L : ℝ)) ∨
            hermGroundEnergy hH_v + P.g_net ≤ hH_v.eigenvalues i := hgap_v.2.2.1
        have hout_card' : (Finset.univ.filter fun j => hH_o.eigenvalues j = E_out).card = 2 ^ outside.length := hout_card
        have hout_dich' : ∀ j, hH_o.eigenvalues j = E_out ∨ E_out + P.g_net ≤ hH_o.eigenvalues j := hout_dich
        conv_lhs => arg 2; rw [hpow_eq]
        exact lowMean_transport_kronSum hH_r hH_vo hH_v hH_o U_p hUp1 hUp2 hUpH U_s
          (by ext a b; have h := congrFun (congrFun hUs1 a) b; simp only [Matrix.one_apply] at h ⊢; split_ifs at h ⊢; exact h; exact h)
          hUs2 hUsH
          (Nat.pow_pos (by omega : 0 < 2)) (Nat.pow_pos (by omega : 0 < 2))
          hginv_pos P.hginv_le hW_lt hcard_v hdich_v hout_card' hout_dich'
      have hz0_full_eq :
          energyShift (segsActHam_isHermitian N (subsetSegs lenEdges (List.range N) (subseqByMask S mask)) hval_m) (P.B L) =
          z0_sub S mask + z0_out := by
        have hgen : ∀ (k : ℕ) (hk : k = N) (h1 : ValidSegs k (subsetSegs lenEdges (List.range N) (subseqByMask S mask)))
            (h2 : ValidSegs N (subsetSegs lenEdges (List.range N) (subseqByMask S mask))),
            energyShift (segsActHam_isHermitian N _ h2) (P.B L) =
            energyShift (segsActHam_isHermitian k _ h1) (P.B L) := by
          rintro _ rfl _ _; rfl
        rw [hgen (List.range N).length List.length_range (subsetSegs_valid hv2) hval_m,
          energyShift_subsetSegs_perm_verts lenEdges (subseqByMask S mask)
            List.nodup_range hnd_vo hperm_vo hv2 (P.B L)]
        exact energyShift_subsetSegs_split_disjoint lenEdges (subseqByMask S mask) hd_vo hv2 havoid_o (P.B L)
      rw [hmean_full_eq, hz0_full_eq] at hmw_m
      have hrew : (z_sub_act S mask - z0_sub S mask) + (E_out - z0_out) =
          (z_sub_act S mask + E_out) - (z0_sub S mask + z0_out) := by ring
      rwa [hrew]
    -- Now cancel the `mask`-independent constant `(E_out - z0_out)` using `subseqByMask_alt_sum_zero`!
    have hmap_sub : ∀ (l : List ℕ) (f g : ℕ → ℝ), (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
      intro l f g; induction l with | nil => simp | cons a r ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
    have hmap_add : ∀ (l : List ℕ) (f g : ℕ → ℝ), (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g; induction l with | nil => simp | cons a r ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
    have hmap_mul_c : ∀ (l : List ℕ) (f : ℕ → ℝ) (c : ℝ), (l.map fun x => f x * c).sum = (l.map f).sum * c := by
      intro l f c; induction l with | nil => simp | cons a r ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
    have hlist_abs : ∀ (l : List ℕ) (f : ℕ → ℝ) (B : ℝ), (∀ x ∈ l, |f x| ≤ B) → |(l.map f).sum| ≤ (l.length : ℝ) * B := by
      intro l f B hB; induction l with
      | nil => simp
      | cons a r ihr =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have h1 := abs_add_le (f a) (r.map f).sum
        have h2 := hB a List.mem_cons_self
        have h3 := ihr fun x hx => hB x (List.mem_cons_of_mem _ hx)
        linarith only [h1, h2, h3]
    have hrew_diff :
        ((List.range (2 ^ S.length)).map fun mask =>
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * z_sub_act S mask).sum -
        ((List.range (2 ^ S.length)).map fun mask =>
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * z0_sub S mask).sum =
        ((List.range (2 ^ S.length)).map fun mask =>
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
              ((z_sub_act S mask - z0_sub S mask) + (E_out - z0_out))).sum := by
      rw [← hmap_sub]
      have h1 : ((List.range (2 ^ S.length)).map fun mask =>
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
              ((z_sub_act S mask - z0_sub S mask) + (E_out - z0_out))) =
          ((List.range (2 ^ S.length)).map fun mask =>
            ((if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * z_sub_act S mask -
             (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * z0_sub S mask) +
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * (E_out - z0_out)) :=
        List.map_congr_left fun mask _ => by ring
      rw [h1, hmap_add, hmap_mul_c, DWEvalSpec.subseqByMask_alt_sum_zero hSne, zero_mul, add_zero]
    rw [hrew_diff]
    have hbd := hlist_abs (List.range (2 ^ S.length))
      (fun mask => (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
        ((z_sub_act S mask - z0_sub S mask) + (E_out - z0_out)))
      (2 * (P.rhoB L hL2 ^ L * Real.exp (-c_add * (L : ℝ))))
      (fun mask _ => by
        rw [abs_mul]
        have hs1 : |if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1| = 1 := by
          split_ifs <;> norm_num
        rw [hs1, one_mul]; exact hmask_diff mask)
    rw [List.length_range, Nat.cast_pow, Nat.cast_ofNat] at hbd
    have hpow_le : (2 : ℝ) ^ S.length ≤ (2 : ℝ) ^ P.k_cut := pow_le_pow_right₀ (by norm_num) hSlen
    have hnn : 0 ≤ 2 * (P.rhoB L hL2 ^ L * Real.exp (-c_add * (L : ℝ))) := by
      have hρ_nn : 0 ≤ P.rhoB L hL2 := by
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
        unfold Sec6Params.rhoB; exact Real.rpow_nonneg (wM_pos_of_even h (by
          unfold Sec6Params.B; have := P.C_B_ge_8; nlinarith only [this, hL1] : 2 ≤ P.B L)
          (by omega) ⟨L / 2, two_mul _⟩).le _
      positivity
    exact le_trans hbd (mul_le_mul_of_nonneg_right hpow_le hnn)
  -- Step 4D: Combine full-graph ground-energy additivity + Möbius tail + mean replacement!
  have hmw_full := (hmw hN lenEdges L halfLen hL_mw hvalid hdeg hh_lo hh_hi (List.range mE)).2.1
  have hHeis_eq : (∑ e ∈ (Finset.univ : Finset (Fin mE)).filter (fun e => (List.range mE).contains e.val = true),
        ((J_edge e : ℝ) : ℂ) • spinDot N (src e) (dst e)) = H_heis_full := by
    dsimp only [H_heis_full]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e; simp
  have hE_heis_eq : hermGroundEnergy (by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [conjTranspose_smul, (spinDot_isHermitian N (src e) (dst e)).eq,
          RCLike.star_def, Complex.conj_ofReal] :
        (∑ e ∈ (Finset.univ : Finset (Fin mE)).filter (fun e => (List.range mE).contains e.val = true),
          ((J_edge e : ℝ) : ℂ) • spinDot N (src e) (dst e)).IsHermitian) =
      hermGroundEnergy hH_heis_full := by
    have hgen : ∀ (A B : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian),
        hermGroundEnergy hA = hermGroundEnergy hB := by rintro _ _ rfl _ _; rfl
    exact hgen _ _ hHeis_eq _ _
  have hadd_full : |hermGroundEnergy hH_full - energyShift hH_full (P.B L) - hermGroundEnergy hH_heis_full| ≤
      P.rhoB L hL2 ^ L * Real.exp (-c_add * (L : ℝ)) := by
    rwa [hE_heis_eq] at hmw_full
  have hρ_nn : 0 ≤ P.rhoB L hL2 := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    unfold Sec6Params.rhoB; exact Real.rpow_nonneg (wM_pos_of_even h (by
      unfold Sec6Params.B; have := P.C_B_ge_8; nlinarith only [this, hL1] : 2 ≤ P.B L)
      (by omega) ⟨L / 2, two_mul _⟩).le _
  have hmean_conn_sum :
      |(connSubsets.map fun S =>
          ((List.range (2 ^ S.length)).map fun mask =>
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * z_sub_act S mask).sum).sum -
       (connSubsets.map fun S =>
          ((List.range (2 ^ S.length)).map fun mask =>
            (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * z0_sub S mask).sum).sum| ≤
      (N : ℝ) * (3 * (6 * (P.k_cut : ℝ)) ^ P.k_cut) * (2 : ℝ) ^ P.k_cut *
        (2 * (P.rhoB L hL2 ^ L * Real.exp (-c_add * (L : ℝ)))) := by
    have hlist_sub_abs : ∀ (l : List (List ℕ)) (f g : List ℕ → ℝ) (B : ℝ),
        (∀ x ∈ l, |f x - g x| ≤ B) → |(l.map f).sum - (l.map g).sum| ≤ (l.length : ℝ) * B := by
      intro l f g B hB; induction l with
      | nil => simp
      | cons a r ihr =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hrew : (f a + (r.map f).sum) - (g a + (r.map g).sum) = (f a - g a) + ((r.map f).sum - (r.map g).sum) := by ring
        rw [hrew]
        have h1 := abs_add_le (f a - g a) ((r.map f).sum - (r.map g).sum)
        have h2 := hB a List.mem_cons_self
        have h3 := ihr fun x hx => hB x (List.mem_cons_of_mem _ hx)
        linarith only [h1, h2, h3]
    have h1 := hlist_sub_abs connSubsets _ _ _ hmean_sub
    have hcnt_r : (connSubsets.length : ℝ) ≤ (N : ℝ) * (3 * (6 * (P.k_cut : ℝ)) ^ P.k_cut) := by
      exact_mod_cast hcnt
    have h2 := mul_le_mul_of_nonneg_right hcnt_r (by positivity : 0 ≤ (2 : ℝ) ^ P.k_cut * (2 * (P.rhoB L hL2 ^ L * Real.exp (-c_add * (L : ℝ)))))
    calc _ ≤ (connSubsets.length : ℝ) * ((2 : ℝ) ^ P.k_cut * (2 * (P.rhoB L hL2 ^ L * Real.exp (-c_add * (L : ℝ))))) := h1
      _ ≤ _ := by linarith only [h2]
  have hfinal_err :
      |(((segsTotalDiamonds segs_full : ℝ) / 4) + hermGroundEnergy hH_full) -
        z0_mobius_phys - hermGroundEnergy hH_heis_full| ≤
      P.rhoB L hL2 ^ L * Real.exp (-c_fin * (L : ℝ)) := by
    rw [hshift_eq]
    have htri : (((segsTotalDiamonds segs_full : ℝ) / 4 + hermGroundEnergy hH_full) -
          (z0_mobius_act + (segsTotalDiamonds segs_full : ℝ) / 4) - hermGroundEnergy hH_heis_full) =
        (hermGroundEnergy hH_full - energyShift hH_full (P.B L) - hermGroundEnergy hH_heis_full) +
        (energyShift hH_full (P.B L) - z0_mobius_z0) -
        (((List.range N).map z_star_act).sum - ((List.range N).map z0_star).sum) -
        ((connSubsets.map fun S =>
            ((List.range (2 ^ S.length)).map fun mask =>
              (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * z_sub_act S mask).sum).sum -
         (connSubsets.map fun S =>
            ((List.range (2 ^ S.length)).map fun mask =>
              (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * z0_sub S mask).sum).sum) := by
      dsimp only [z0_mobius_act, z0_mobius_z0]; ring
    rw [htri]
    have h4abs : ∀ a b c d : ℝ, |a + b - c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
      have h1 := abs_sub (a + b - c) d
      have h2 := abs_sub (a + b) c
      have h3 := abs_add_le a b
      linarith only [h1, h2, h3]
    have hraw_add : Real.exp (-c_add * (L : ℝ)) ≤ Real.exp (-c_raw * (L : ℝ)) :=
      Real.exp_le_exp.mpr (by have h1 : c_raw ≤ c_add := min_le_left _ _; nlinarith only [h1, hL_pos])
    have hraw_20 : Real.exp (-20 * (L : ℝ)) ≤ Real.exp (-c_raw * (L : ℝ)) :=
      Real.exp_le_exp.mpr (by have h1 : c_raw ≤ 20 := min_le_right _ _; nlinarith only [h1, hL_pos])
    have hsum_raw :
        |hermGroundEnergy hH_full - energyShift hH_full (P.B L) - hermGroundEnergy hH_heis_full| +
        |energyShift hH_full (P.B L) - z0_mobius_z0| +
        |((List.range N).map z_star_act).sum - ((List.range N).map z0_star).sum| +
        |(connSubsets.map fun S =>
            ((List.range (2 ^ S.length)).map fun mask =>
              (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * z_sub_act S mask).sum).sum -
         (connSubsets.map fun S =>
            ((List.range (2 ^ S.length)).map fun mask =>
              (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) * z0_sub S mask).sum).sum| ≤
        (M_comb * (N : ℝ)) * (P.rhoB L hL2 ^ L * Real.exp (-c_raw * (L : ℝ))) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h1 := le_trans hadd_full (mul_le_mul_of_nonneg_left hraw_add (pow_nonneg hρ_nn _))
      have h2 := le_trans hz0_mobius_err (mul_le_mul_of_nonneg_left hraw_20 (pow_nonneg hρ_nn _))
      have h3 := le_trans hmean_stars (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hraw_add (pow_nonneg hρ_nn _)) (by norm_num))
      have h4 := le_trans hmean_conn_sum (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hraw_add (pow_nonneg hρ_nn _)) (by norm_num)) (by positivity))
      have hcoef : 4 + (N : ℝ) * (3 * (6 * (P.k_cut : ℝ)) ^ P.k_cut) * (2 : ℝ) ^ P.k_cut * 2 ≤ M_comb * (N : ℝ) := by
        dsimp only [M_comb]; nlinarith only [hN1]
      have hnn_e : 0 ≤ P.rhoB L hL2 ^ L * Real.exp (-c_raw * (L : ℝ)) := by positivity
      calc _ ≤ (4 + (N : ℝ) * (3 * (6 * (P.k_cut : ℝ)) ^ P.k_cut) * (2 : ℝ) ^ P.k_cut * 2) *
              (P.rhoB L hL2 ^ L * Real.exp (-c_raw * (L : ℝ))) := by linarith only [h1, h2, h3, h4]
        _ ≤ (M_comb * (N : ℝ)) * (P.rhoB L hL2 ^ L * Real.exp (-c_raw * (L : ℝ))) :=
            mul_le_mul_of_nonneg_right hcoef hnn_e
    -- Absorb `M_comb * N ≤ exp(c_fin * L)` using `hL_abs`!
    have hMN_le : M_comb * (N : ℝ) ≤ Real.exp (c_fin * (L : ℝ)) := by
      have hlogM : 0 ≤ Real.log M_comb := Real.log_nonneg (by linarith only [hM_comb])
      have hmul := mul_le_mul_of_nonneg_left hL_abs hc_fin.le
      dsimp only [C_L_abs] at hmul
      rw [← mul_assoc, mul_div_cancel₀ _ hc_fin.ne'] at hmul
      have hlog_sum : Real.log M_comb + Real.log ((N : ℝ) + 2) ≤ c_fin * (L : ℝ) := by
        nlinarith only [hmul, hlogM, hlogN_nn]
      have he := Real.exp_le_exp.mpr hlog_sum
      rw [Real.exp_add, Real.exp_log (by linarith only [hM_comb]), Real.exp_log (by positivity)] at he
      nlinarith only [he, hM_comb]
    have hsplit : Real.exp (c_fin * (L : ℝ)) * Real.exp (-c_raw * (L : ℝ)) = Real.exp (-c_fin * (L : ℝ)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [c_fin]; ring
    calc _ ≤ (M_comb * (N : ℝ)) * (P.rhoB L hL2 ^ L * Real.exp (-c_raw * (L : ℝ))) :=
          le_trans (h4abs _ _ _ _) hsum_raw
      _ ≤ Real.exp (c_fin * (L : ℝ)) * (P.rhoB L hL2 ^ L * Real.exp (-c_raw * (L : ℝ))) :=
          mul_le_mul_of_nonneg_right hMN_le (by positivity)
      _ = P.rhoB L hL2 ^ L * (Real.exp (c_fin * (L : ℝ)) * Real.exp (-c_raw * (L : ℝ))) := by ring
      _ = P.rhoB L hL2 ^ L * Real.exp (-c_fin * (L : ℝ)) := by rw [hsplit]
  exact ⟨z_star, E0_star, z_sub, E0_sub, hspec_star, hspec_sub, hcnt, hfinal_err⟩

end
end QMC.DiamondWires.Section6Mobius
