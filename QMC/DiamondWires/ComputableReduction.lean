import QMC.QMA.ComputablePiddock
import QMC.QMA.QMCMembership
import QMC.DiamondWires.NetworkAdditivity

set_option backward.isDefEq.respectTransparency false

/-!
# End-to-End Polynomial-Time TM2 `QMA`-Hardness via the Degree-3 Diamond-Wires Reduction (`ComputableReduction.lean`)

Composes the two verified end-to-end polynomial-time TM2 pipelines:
1. `piddockFromVerifierCode` (`QMC/QMA/ComputablePiddock.lean`):
   `QMA` (`gatesHP` → `gatesG2`) verifier codes → canonical positive-integer-weight triangular-lattice
   Heisenberg instances `RawWeightedTriInstance` (`encodeWeightedTri`).
2. `dwReduceFn` (`QMC/DiamondWires/DWPipeline.lean` + `NetworkAdditivity.dwAnalyticalBridge`):
   the simplified degree-3 diamond-wires reduction (Sections 2–6) →
   canonical unit-weight induced triangular-lattice Heisenberg instances `RawTriInstance`
   (`encodeRawTriInstance`, **max degree ≤ 3**).

Proves unconditionally:
- `unitInducedHeisenberg_QMAHard : QMAPerfectCompleteness.Main.QMAHard QMC.QMA.UnitInducedHeisenbergProblem`
- `unitInducedQMC_QMAHard : QMAPerfectCompleteness.Main.QMAHard QMC.QMA.UnitInducedQMCProblem`

- ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
- Genuine `QAlgorithms.Complexity.PolyTimeComputable` (`TM2ComputableInPolyTime`) reductions.
-/

namespace QMC.DiamondWires.ComputableReduction

open QAlgorithms.Complexity QMAPerfectCompleteness.Main
open QMC.Routing QMC.Reduction
open QMC.Preconditions.RealCircuit QMC.Preconditions.SnakeCircuit
open QMC.Preconditions.OrthoRoute13 QMC.Preconditions.SubdivideGrid QMC.Preconditions.PiddockFull
open QMC.QMA QMC.QMA.PolyRAM QMC.QMA.GateCompilers QMC.QMA.RoutingRAM QMC.QMA.Sec8Stage1
open QMC.DiamondWires.DWPipeline QMC.DiamondWires.NetworkAdditivity

/-! ## Section 1: Coalesced Weight Bound & Stage-by-Stage Site-Count Lower Bound -/

private lemma foldl_add_le_sum (ws : List (ℕ × ℕ × ℕ)) (p : (ℕ × ℕ × ℕ) → Bool) :
    (ws.filter p).foldl (fun acc e => acc + e.2.2) 0 ≤ (ws.map fun e => e.2.2).sum := by
  have hfold : ∀ (l : List (ℕ × ℕ × ℕ)) (init : ℕ),
      l.foldl (fun acc e => acc + e.2.2) init = init + (l.map fun e => e.2.2).sum := fun l => by
    induction l with
    | nil => intro init; simp
    | cons a tl ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [hfold, Nat.zero_add]
  induction ws with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte, List.map_cons, List.sum_cons]; omega

private lemma list_sum_le_length_mul (ws : List (ℕ × ℕ × ℕ)) (W : ℕ)
    (hW : ∀ e ∈ ws, e.2.2 ≤ W) :
    (ws.map fun e => e.2.2).sum ≤ ws.length * W := by
  induction ws with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := hW a List.mem_cons_self
    have htl := ih (fun e he => hW e (List.mem_cons_of_mem _ he))
    omega

private lemma foldl_max_le_of_all_le (l : List (ℕ × ℕ × ℕ)) (init B : ℕ)
    (hinit : init ≤ B) (hall : ∀ e ∈ l, e.2.2 ≤ B) :
    l.foldl (fun acc e => max acc e.2.2) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a tl ih =>
    simp only [List.foldl_cons]
    exact ih (max init a.2.2) (max_le hinit (hall a List.mem_cons_self))
      (fun e he => hall e (List.mem_cons_of_mem _ he))

/-- Every coalesced edge weight produced by `sec8CoalesceWeights` is bounded by `ws.length * W + 1`. -/
lemma sec8CoalesceWeights_foldl_max_le (nS : ℕ) (ws : List (ℕ × ℕ × ℕ)) (W : ℕ)
    (hW : ∀ e ∈ ws, e.2.2 ≤ W) :
    (sec8CoalesceWeights nS ws).foldl (fun acc e => max acc e.2.2) 1 ≤ ws.length * W + 1 := by
  refine foldl_max_le_of_all_le _ 1 (ws.length * W + 1) (by omega) ?_
  intro e he
  unfold sec8CoalesceWeights at he
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_filter, List.mem_range] at he
  rcases he with ⟨u, _, v, _, hsome⟩
  split_ifs at hsome with hpos
  cases hsome
  dsimp only
  have h1 := foldl_add_le_sum ws (fun x => decide ((x.1 = u ∧ x.2.1 = v) ∨ (x.1 = v ∧ x.2.1 = u)))
  have h2 := list_sum_le_length_mul ws W hW
  exact le_trans (le_trans h1 h2) (Nat.le_succ _)

private lemma splitPauliRoundStruct_sites_ge (thresh D : ℕ) (split3to2 : Bool) (G : GridPauliInt) :
    G.sites.length ≤ (splitPauliRoundStruct thresh D split3to2 G).sites.length := by
  unfold splitPauliRoundStruct; dsimp only; simp

private lemma pauli2ToRealXZStruct_sites_ge (D : ℕ) (G : GridPauliInt) :
    G.sites.length ≤ (pauli2ToRealXZStruct D G).sites.length := by
  unfold pauli2ToRealXZStruct; dsimp only; simp

private lemma stage2to5Struct_sites_ge (G : GridPauliInt) :
    G.sites.length ≤ (stage2to5Struct G).sites.length :=
  le_trans (splitPauliRoundStruct_sites_ge 4 6000 false G)
    (le_trans (splitPauliRoundStruct_sites_ge 3 36000 false _)
      (le_trans (splitPauliRoundStruct_sites_ge 2 216000 true _)
        (pauli2ToRealXZStruct_sites_ge 1296000 _)))

private lemma starSplitStruct_sites_ge (R : ℕ) (G : GridHeisInt) :
    G.sites.length ≤ (starSplitStruct R G).sites.length := by
  unfold starSplitStruct; dsimp only; simp

private lemma forkStepStruct_sites_ge (G : StarGridInt) :
    G.sites.length ≤ (forkStepStruct G).sites.length := by
  unfold forkStepStruct; dsimp only; simp

private lemma forkStepStruct_iter_sites_ge (k : ℕ) (G : StarGridInt) :
    G.sites.length ≤ (forkStepStruct^[k] G).sites.length := by
  induction k generalizing G with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact le_trans (forkStepStruct_sites_ge G) (ih (forkStepStruct G))

private lemma route13AttachStruct_sites_ge (R1 : ℕ) (G : StarGridInt) :
    G.sites.length ≤ (route13AttachStruct R1 G).sites.length := by
  simp [route13AttachStruct]

private lemma subdivPathStepStruct_sites_ge (G : GridPathInt) :
    G.sites.length ≤ (subdivPathStepStruct G).sites.length := by
  unfold subdivPathStepStruct; dsimp only; simp

private lemma subdivPathStepStruct_iter_sites_ge (k : ℕ) (G : GridPathInt) :
    G.sites.length ≤ (subdivPathStepStruct^[k] G).sites.length := by
  induction k generalizing G with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact le_trans (subdivPathStepStruct_sites_ge G) (ih (subdivPathStepStruct G))

private lemma crossingStepStruct_sites_ge (G : GridHeisInt) :
    G.sites.length ≤ (crossingStepStruct G).sites.length := by
  unfold crossingStepStruct; dsimp only; simp

private lemma scale3StepStruct_sites_ge (G : GridHeisInt) :
    G.sites.length ≤ (scale3StepStruct G).sites.length := by
  unfold scale3StepStruct; dsimp only; simp

private lemma negSubToTriStruct_sites_ge (G : GridHeisInt) :
    G.sites.length ≤ (negSubToTriStruct G).sites.length := by
  unfold negSubToTriStruct; dsimp only; simp

private lemma stage7to10Struct_sites_ge (R : ℕ) (G : GridHeisInt) :
    G.sites.length ≤ (stage7to10Struct R G).sites.length := by
  unfold stage7to10Struct stage10Struct stage9Struct stage8Struct stage7Struct
  have h7 : G.sites.length ≤ (forkStepStruct^[deg3Rounds R] (starSplitStruct R G)).sites.length :=
    le_trans (starSplitStruct_sites_ge R G) (forkStepStruct_iter_sites_ge _ _)
  have h8 : (forkStepStruct^[deg3Rounds R] (starSplitStruct R G)).sites.length ≤
      (subdivPathStepStruct^[routeSubdivRounds (deg3Radius R)]
        (route13AttachStruct (deg3Radius R) (forkStepStruct^[deg3Rounds R] (starSplitStruct R G)))).sites.length :=
    le_trans (route13AttachStruct_sites_ge _ _) (subdivPathStepStruct_iter_sites_ge _ _)
  have h9 : ∀ P : GridPathInt, P.sites.length ≤
      ((subdivPathStepStruct^[3] (crossingStepStruct P.toGridHeisInt)).toGridHeisInt).sites.length := fun P =>
    le_trans (crossingStepStruct_sites_ge P.toGridHeisInt) (subdivPathStepStruct_iter_sites_ge 3 _)
  have h10 : ∀ H : GridHeisInt, H.sites.length ≤
      (negSubToTriStruct (scale3StepStruct (scale3StepStruct H))).sites.length := fun H =>
    le_trans (scale3StepStruct_sites_ge H)
      (le_trans (scale3StepStruct_sites_ge _) (negSubToTriStruct_sites_ge _))
  exact le_trans h7 (le_trans h8 (le_trans (h9 _) (h10 _)))

private lemma htGatesToRealGatesPadded_length_ge {n : ℕ} (gs : List (Instr gatesHT n)) :
    2 * n + gs.length ≤ (htGatesToRealGatesPadded gs).length := by
  unfold htGatesToRealGatesPadded
  rw [List.length_append, padHRealGates_length]
  have hflat : ∀ l : List (Instr gatesHT n), l.length ≤ (l.flatMap htInstrToRealGates).length := by
    intro l; induction l with
    | nil => simp
    | cons hd tl ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have hhd : 1 ≤ (htInstrToRealGates hd).length := by
        rcases hd with ⟨⟨g, hg⟩, t⟩
        match g with
        | 0 => simp [htInstrToRealGates]
        | 1 => simp [htInstrToRealGates]
        | _ + 2 => exact absurd hg (by simp [gatesHT])
      omega
  have := hflat gs
  omega

private lemma liftNatListFn_encNatList' (f : List ℕ → List ℕ) (xs : List ℕ) :
    liftNatListFn f (QMC.QMA.encNatList xs) = QMC.QMA.encNatList (f xs) := by
  unfold liftNatListFn; rw [QMC.QMA.decNatList_encNatList]

/-- Opaque-`W` helper for `compileVerifierRaw_sites_ge_S` (prevents `whnf` unfolding `ampFlipVerifierG2`). -/
private theorem stage1_to_final_sites_ge_S (W : Verifier gatesHT) (hn : 0 < W.proofQubits + W.ancillaQubits) :
    ∃ inst : RawWeightedTriInstance,
      liftNatListFn (stage7to10Flat (2 * R4_piddock + 1))
        (liftNatListFn cmpToGridHeisFlat
          (liftNatListFn stage2to5Flat
            (QMC.QMA.encNatList (stage1Flat (circuitFlat (RawEncoding.eraseVerifier W)))))) =
        encodeWeightedTri inst ∧
      W.proofQubits + W.ancillaQubits + W.gates.length + 1 ≤ inst.sites.length := by
  set n := W.proofQubits + W.ancillaQubits
  set anc : List (Fin n) := (List.finRange W.ancillaQubits).map (Fin.natAdd W.proofQubits)
  set rgs := htGatesToRealGatesPadded W.gates
  have hrgs_ge : 2 * n + W.gates.length ≤ rgs.length := htGatesToRealGatesPadded_length_ge W.gates
  have hrgs_pos : 1 ≤ rgs.length := by omega
  set gs1D := compile1DCircuit (fun i : Fin rgs.length => rgs[i.val])
  have ⟨hL1_pos, _, h1D_loc, _⟩ := compile1DCircuit_spec hrgs_pos (fun i : Fin rgs.length => rgs[i.val])
  have hrgs_le_L1 : rgs.length ≤ gs1D.length := by
    have hgen : ∀ l : List (Fin rgs.length), l.length ≤ (l.flatMap fun i => compile1DGate rgs[i.val]).length := by
      intro l; induction l with
      | nil => simp
      | cons i tl ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        have := (compile1DGate_spec rgs[i.val]).1; omega
    have h1 := hgen (List.finRange rgs.length)
    rw [List.length_finRange] at h1
    exact h1
  have hn_le_L1 : n ≤ gs1D.length := by omega
  set L₁ := gs1D.length
  let gates1D : Fin L₁ → RealGate n × Fin n := fun r => gs1D[r.val]
  have h1D_all : ∀ r : Fin L₁, ∀ q ∈ (gates1D r).1.qubits,
      q.val ≤ (gates1D r).2.val + 1 ∧ (gates1D r).2.val ≤ q.val + 1 :=
    fun r => h1D_loc (gates1D r) (List.getElem_mem r.isLt)
  obtain ⟨G1, hwf1, hsome1, hN1_eq, _, h6_1, hrad1, hdeg1, _, halpha1, hbeta1, _⟩ :=
    snakeFlatToGridPauliInt_spec hn hL1_pos gates1D h1D_all anc W.output
  have hstage1_eq : stage1Flat (circuitFlat (RawEncoding.eraseVerifier W)) = gridPauliIntToNatList G1 := by
    unfold stage1Flat snakeFlatToPauli6Int
    rw [htFlatToRealFlat_circuitFlat W, realFlatTo1DFlat_eq W.output rgs hrgs_pos (by omega),
      real1DFlatToSnakeFlat_eq W.output gs1D hL1_pos hn_le_L1]
    exact congrArg (fun o => match o with | some G => gridPauliIntToNatList G | none => []) hsome1
  have hT_eq : (buildSnakeSteps gates1D anc W.output).length = n + 11 * n * L₁ + (W.output.val + 1) :=
    buildSnakeSteps_length gates1D anc W.output
  have hS_le_G1N : n + W.gates.length + 1 ≤ G1.N := by
    have h1 : 1 * (L₁ + 1) ≤ n * (L₁ + 1) := Nat.mul_le_mul_right (L₁ + 1) hn
    have h2 : n + W.gates.length ≤ L₁ := by omega
    rw [hN1_eq, hT_eq]; omega
  have hG1_sites : G1.sites.length = G1.N := hwf1.1
  have hgap1_4 : G1.alpha + 4 ≤ G1.beta := by
    have hR : 1 ≤ R_total_piddock := by clear * -; unfold R_total_piddock; omega
    have hT1 : 1 ≤ ((buildSnakeSteps gates1D anc W.output).length + 1) ^ 3 := one_le_pow₀ (by omega)
    rw [halpha1, hbeta1]
    have hnat : 17000 * R_total_piddock * ((buildSnakeSteps gates1D anc W.output).length + 1) ^ 3 + 4 ≤
        191000 * R_total_piddock * ((buildSnakeSteps gates1D anc W.output).length + 1) ^ 3 := by
      have hmul : 1 ≤ R_total_piddock * ((buildSnakeSteps gates1D anc W.output).length + 1) ^ 3 :=
        Nat.mul_pos hR hT1
      clear * - hmul
      nlinarith only [hmul]
    exact_mod_cast hnat
  obtain ⟨_, _, h25_all⟩ := stage2to5_spec
  obtain ⟨Rz, hRz_eq⟩ : ∃ x : RealXZInt, x = stage2to5Struct G1 := ⟨_, rfl⟩
  have hspec25 := h25_all G1 hwf1 h6_1 hrad1 hdeg1 hgap1_4
  dsimp only at hspec25
  rw [← hRz_eq] at hspec25
  obtain ⟨hfl25, hwf25, _, _, hrad25, _, hgap25, _, _, _, _⟩ := hspec25
  obtain ⟨hfl6, hwf6, hN6, _, hrad6, _, hgap6, _, _, _, _⟩ :=
    cmpToGridHeisStruct_spec R4_piddock Rz hwf25 hrad25 hgap25
  let G6 : GridHeisInt := cmpToGridHeisStruct Rz
  obtain ⟨_, _, _, h710_all⟩ := stage7to10_spec (2 * R4_piddock + 1)
  obtain ⟨inst, hinst_eq⟩ : ∃ x : RawWeightedTriInstance, x = stage7to10Struct (2 * R4_piddock + 1) G6 := ⟨_, rfl⟩
  have hspec710 := h710_all G6 hwf6 hrad6 hgap6
  dsimp only at hspec710
  rw [← hinst_eq] at hspec710
  obtain ⟨hfl710, _, _, _, _, _, _, _, _, _⟩ := hspec710
  refine ⟨inst, ?_, ?_⟩
  · unfold encodeWeightedTri
    rw [hstage1_eq, liftNatListFn_encNatList', hfl25, liftNatListFn_encNatList',
      hfl6, liftNatListFn_encNatList', hfl710]
  · have hG1_le_Rz : G1.sites.length ≤ Rz.sites.length := hRz_eq ▸ stage2to5Struct_sites_ge G1
    have hRz_le_G6 : Rz.sites.length ≤ G6.sites.length := by
      have h1 : Rz.sites.length = Rz.N := hwf25.1
      have h2 : G6.sites.length = G6.N := hwf6.1
      have h3 : G6.N = 4 * Rz.N := hN6
      omega
    have hG6_le_inst : G6.sites.length ≤ inst.sites.length :=
      hinst_eq ▸ stage7to10Struct_sites_ge (2 * R4_piddock + 1) G6
    omega

/-- **Site-Count Lower Bound (`compileVerifierRaw_sites_ge_S`)**:
    For every `gatesG2` verifier `V`, the HT-compiled circuit size
    `S = W.proofQubits + W.ancillaQubits + W.gates.length + 1` is at most
    `(compileVerifierRaw V).sites.length`. -/
theorem compileVerifierRaw_sites_ge_S (V : Verifier gatesG2) :
    let W := htCompileVerifier (ampFlipVerifierG2 V)
    W.proofQubits + W.ancillaQubits + W.gates.length + 1 ≤ (compileVerifierRaw V).sites.length := by
  obtain ⟨hn, _, _, _⟩ := htCompiled_to_realGates_yes_no V
  obtain ⟨inst, hstr, hle⟩ := stage1_to_final_sites_ge_S (htCompileVerifier (ampFlipVerifierG2 V)) hn
  have hpiddock : piddockFromVerifierCode V.encode = encodeWeightedTri inst := by
    unfold piddockFromVerifierCode
    rw [stage01Code_encode]
    exact hstr
  have hraw : compileVerifierRaw V = inst := by
    unfold compileVerifierRaw compileFromCode
    rw [hpiddock, decode_encodeWeightedTri]; rfl
  rw [hraw]
  exact hle

/-! ## Section 2: Master Non-Vacuous Degree-3 `QMA`-Hardness Theorems -/

private lemma cap_bounds_of_raw {C D S : ℕ} {raw : RawWeightedTriInstance}
    (hS_ge : S ≤ raw.sites.length)
    (hW_le : raw.weights.length ≤ C * S ^ D)
    (hwt_le : ∀ e ∈ raw.weights, 0 < e.2.2 ∧ e.2.2 ≤ C * S ^ D)
    (ha_le : raw.alpha.natAbs ≤ C * S ^ D)
    (hb_le : raw.beta.natAbs ≤ C * S ^ D) :
    ((sec8CoalesceWeights raw.sites.length raw.weights).foldl (fun acc e => max acc e.2.2) 1) ≤
      (C * C + 1) * (raw.sites.length + raw.weights.length + 1) ^ (2 * D) ∧
    zEnc raw.alpha ≤ (2 * C + 1) * (raw.sites.length + 1) ^ D ∧
    zEnc raw.beta ≤ (2 * C + 1) * (raw.sites.length + 1) ^ D := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := sec8CoalesceWeights_foldl_max_le raw.sites.length raw.weights (C * S ^ D) (fun e he => (hwt_le e he).2)
    have h2 : raw.weights.length * (C * S ^ D) ≤ (C * S ^ D) * (C * S ^ D) :=
      Nat.mul_le_mul_right _ hW_le
    have h3 : (C * S ^ D) * (C * S ^ D) + 1 = (C * C) * S ^ (2 * D) + 1 := by
      rw [two_mul, pow_add]; ring
    have h4 : S ^ (2 * D) ≤ (raw.sites.length + raw.weights.length + 1) ^ (2 * D) :=
      Nat.pow_le_pow_left (by omega) (2 * D)
    have h5 : 1 ≤ (raw.sites.length + raw.weights.length + 1) ^ (2 * D) := one_le_pow₀ (by omega)
    nlinarith only [h1, h2, h3, h4, h5]
  · have h1 : zEnc raw.alpha ≤ 2 * raw.alpha.natAbs + 1 := by unfold zEnc; split_ifs <;> omega
    have h2 : S ^ D ≤ (raw.sites.length + 1) ^ D := Nat.pow_le_pow_left (by omega) D
    have h3 : 1 ≤ (raw.sites.length + 1) ^ D := one_le_pow₀ (by omega)
    nlinarith only [h1, ha_le, h2, h3]
  · have h1 : zEnc raw.beta ≤ 2 * raw.beta.natAbs + 1 := by unfold zEnc; split_ifs <;> omega
    have h2 : S ^ D ≤ (raw.sites.length + 1) ^ D := Nat.pow_le_pow_left (by omega) D
    have h3 : 1 ≤ (raw.sites.length + 1) ^ D := one_le_pow₀ (by omega)
    nlinarith only [h1, hb_le, h2, h3]

section
attribute [local irreducible] dwReduceFn piddockFromVerifierCode compileVerifierRaw

set_option maxHeartbeats 400000 in
/-- **MASTER `QMA`-HARDNESS THEOREM FOR UNIT-WEIGHT INDUCED TRIANGULAR-LATTICE HEISENBERG (MAX DEGREE ≤ 3)**:
    Every promise problem `L ∈ QMAPerfectCompleteness.Main.QMA` reduces in polynomial time
    (`QAlgorithms.Complexity.PolyTimeComputable`, i.e., `Turing.TM2ComputableInPolyTime`)
    to `QMC.QMA.UnitInducedHeisenbergProblem` (max degree ≤ 3, unit weights, unary rational thresholds)
    via the diamond-wires reduction. -/
theorem unitInducedHeisenberg_QMAHard :
    QMAPerfectCompleteness.Main.QMAHard QMC.QMA.UnitInducedHeisenbergProblem := by
  intro L hL
  -- 1. Transport `L ∈ QMA = QMAClass gatesHP (2/3) (1/3)` to `QMAClass gatesG2 (2/3) (1/3)`
  have hL_g2 : L ∈ QMAClass gatesG2 (2 / 3) (1 / 3) := by
    rw [← qmaClass_hp_eq_g2 (2 / 3) (1 / 3)]; exact hL
  obtain ⟨vgen, V, hvgen, hVenc, hYes, hNo⟩ := hL_g2
  -- 2. Extract universal polynomial bounds `(C, D)` from `compileVerifierRaw_spec` (independent of `L` and `x`)
  obtain ⟨C, D, _, hspec⟩ := compileVerifierRaw_spec
  let C_w : ℕ := C * C + 1
  let D_w : ℕ := 2 * D
  let C_ab : ℕ := 2 * C + 1
  let D_ab : ℕ := D
  let B := dwAnalyticalBridge
  -- 3. Define the end-to-end polynomial-time TM2 reduction `f : Str → Str`
  let f : Str → Str := fun x =>
    dwReduceFn B.params C_w D_w C_ab D_ab
      B.c_t_g B.c_t0_g B.k_cut B.c_B B.c_B0 B.c_den B.c_den0 B.g_inv
      (piddockFromVerifierCode (vgen x))
  have hf_poly : PolyTimeComputable f :=
    polyTimeComputable_comp (piddockFromVerifierCode_uniform vgen V hvgen hVenc)
      (dwReduceFn_polyTimeComputable B.params C_w D_w C_ab D_ab
        B.c_t_g B.c_t0_g B.k_cut B.c_B B.c_B0 B.c_den B.c_den0 B.g_inv)
  refine ⟨f, hf_poly, ?_, ?_⟩
  · -- YES completeness
    intro x hx
    obtain ⟨raw, hraw_eq⟩ : ∃ r : RawWeightedTriInstance, r = compileVerifierRaw (V x) := ⟨_, rfl⟩
    obtain ⟨W, hW_eq⟩ : ∃ w : Verifier gatesHT, w = htCompileVerifier (ampFlipVerifierG2 (V x)) := ⟨_, rfl⟩
    have hspec_x := hspec (V x)
    dsimp only at hspec_x
    rw [← hraw_eq, ← hW_eq] at hspec_x
    obtain ⟨henc, hwf, _, hW_le, hwt_le, hgap4, ha_le, hb_le, hY_raw, _⟩ := hspec_x
    have hS_ge : W.proofQubits + W.ancillaQubits + W.gates.length + 1 ≤ raw.sites.length := by
      have h := compileVerifierRaw_sites_ge_S (V x)
      dsimp only at h
      rwa [← hraw_eq, ← hW_eq] at h
    have hnS : 1 ≤ raw.sites.length := by omega
    obtain ⟨hwcap, haZ_cap, hbZ_cap⟩ := cap_bounds_of_raw hS_ge hW_le hwt_le ha_le hb_le
    obtain ⟨outInst, hnd_out, hout_eq, hdeg3, hdenom, haltb, hYes_out, _⟩ :=
      dwReduceFn_sound_of_analytical B C_w D_w C_ab D_ab raw.sites raw.weights raw.alpha raw.beta
        hnS hwf.1 hwf.2.1 hgap4 (raw.toInstance hwf) rfl rfl hwcap haZ_cap hbZ_cap
    have hfx : f x = dwReduceFn B.params C_w D_w C_ab D_ab
        B.c_t_g B.c_t0_g B.k_cut B.c_B B.c_B0 B.c_den B.c_den0 B.g_inv
        (QMC.QMA.RoutingCompile.encNatList
          ([raw.sites.length, raw.weights.length, zEnc raw.alpha, zEnc raw.beta] ++
           (raw.sites.flatMap fun p => [zEnc p.1, zEnc p.2]) ++
           (raw.weights.flatMap fun e => [e.1, e.2.1, e.2.2]))) := by
      dsimp only [f]
      rw [hVenc x, ← henc]
      rfl
    have hwf_out : outInst.WellFormed := ⟨hnd_out, fun _ => hdeg3, hdenom, haltb⟩
    exact ⟨outInst, hwf_out, hfx.trans hout_eq, hYes_out (hY_raw (hYes x hx))⟩
  · -- NO soundness
    intro x hx
    obtain ⟨raw, hraw_eq⟩ : ∃ r : RawWeightedTriInstance, r = compileVerifierRaw (V x) := ⟨_, rfl⟩
    obtain ⟨W, hW_eq⟩ : ∃ w : Verifier gatesHT, w = htCompileVerifier (ampFlipVerifierG2 (V x)) := ⟨_, rfl⟩
    have hspec_x := hspec (V x)
    dsimp only at hspec_x
    rw [← hraw_eq, ← hW_eq] at hspec_x
    obtain ⟨henc, hwf, _, hW_le, hwt_le, hgap4, ha_le, hb_le, _, hN_raw⟩ := hspec_x
    have hS_ge : W.proofQubits + W.ancillaQubits + W.gates.length + 1 ≤ raw.sites.length := by
      have h := compileVerifierRaw_sites_ge_S (V x)
      dsimp only at h
      rwa [← hraw_eq, ← hW_eq] at h
    have hnS : 1 ≤ raw.sites.length := by omega
    obtain ⟨hwcap, haZ_cap, hbZ_cap⟩ := cap_bounds_of_raw hS_ge hW_le hwt_le ha_le hb_le
    obtain ⟨outInst, hnd_out, hout_eq, hdeg3, hdenom, haltb, _, hNo_out⟩ :=
      dwReduceFn_sound_of_analytical B C_w D_w C_ab D_ab raw.sites raw.weights raw.alpha raw.beta
        hnS hwf.1 hwf.2.1 hgap4 (raw.toInstance hwf) rfl rfl hwcap haZ_cap hbZ_cap
    have hfx : f x = dwReduceFn B.params C_w D_w C_ab D_ab
        B.c_t_g B.c_t0_g B.k_cut B.c_B B.c_B0 B.c_den B.c_den0 B.g_inv
        (QMC.QMA.RoutingCompile.encNatList
          ([raw.sites.length, raw.weights.length, zEnc raw.alpha, zEnc raw.beta] ++
           (raw.sites.flatMap fun p => [zEnc p.1, zEnc p.2]) ++
           (raw.weights.flatMap fun e => [e.1, e.2.1, e.2.2]))) := by
      dsimp only [f]
      rw [hVenc x, ← henc]
      rfl
    have hwf_out : outInst.WellFormed := ⟨hnd_out, fun _ => hdeg3, hdenom, haltb⟩
    exact ⟨outInst, hwf_out, hfx.trans hout_eq, hNo_out (hN_raw (hNo x hx))⟩

end

/-- **MASTER `QMA`-HARDNESS THEOREM FOR UNIT-WEIGHT INDUCED TRIANGULAR-LATTICE QUANTUM MAX CUT (MAX DEGREE ≤ 3)**:
    Every promise problem `L ∈ QMAPerfectCompleteness.Main.QMA` reduces in polynomial time
    (`QAlgorithms.Complexity.PolyTimeComputable`, i.e., `Turing.TM2ComputableInPolyTime`)
    to `QMC.QMA.UnitInducedQMCProblem` (max degree ≤ 3, unit weights, unary rational thresholds). -/
theorem unitInducedQMC_QMAHard :
    QMAPerfectCompleteness.Main.QMAHard QMC.QMA.UnitInducedQMCProblem := by
  intro L hL
  obtain ⟨f, hf_poly, hf_yes, hf_no⟩ := unitInducedHeisenberg_QMAHard L hL
  obtain ⟨g, hg_poly, hg_yes, hg_no⟩ := heisenberg_reduces_qmc
  exact ⟨g ∘ f, polyTimeComputable_comp hf_poly hg_poly,
    fun x hx => hg_yes (f x) (hf_yes x hx),
    fun x hx => hg_no (f x) (hf_no x hx)⟩

end QMC.DiamondWires.ComputableReduction
