import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import QMC.QMA.PolyRAM
import QMC.QMA.GateCompilers
import QMC.QMA.QMCProblem
import QMC.Preconditions.PiddockFull
import QMC.Preconditions.PiddockGadgets
import QMC.Reduction.MainTheorem

import QMC.QMA.ComputablePiddock_Stage9

set_option backward.isDefEq.respectTransparency false

namespace QMC.QMA

open QAlgorithms.Complexity QMAPerfectCompleteness.Main QMAPerfectCompleteness.Uniformity
open QMC.QMA.PolyRAM QMC.QMA.GateCompilers
open QMC.Spin QMC.Routing QMC.Reduction
open QMC.Preconditions.BDL QMC.Preconditions.Tensor QMC.Preconditions.CMP
open QMC.Preconditions.CMPGlobal QMC.Preconditions.Mediator QMC.Preconditions.KSV
open QMC.Preconditions.RealCircuit QMC.Preconditions.SnakeCircuit
open QMC.Preconditions.SingletDimer QMC.Preconditions.SignedToPosTri
open QMC.Preconditions.SubdivideGrid QMC.Preconditions.CrossBoxTri
open QMC.Preconditions.OrthoRoute13 QMC.Preconditions.GridToSignedTri
open QMC.Preconditions.GridPauliToHeis QMC.Preconditions.PiddockFull


section Stage10

open Matrix BigOperators Finset
open QAlgorithms.Complexity QMC.QMA.PolyRAM
open QMC.Spin QMC.Routing QMC.Reduction
open QMC.Preconditions.BDL QMC.Preconditions.Mediator QMC.Preconditions.SingletDimer
open QMC.Preconditions.SignedToPosTri QMC.Preconditions.SubdivideGrid
open QMC.Preconditions.CrossBoxTri QMC.Preconditions.OrthoRoute13 QMC.Preconditions.GridToSignedTri


/-! ### 6E. Stage 10: Signed Triangular → Positive-Integer-Weight Triangular (`RawWeightedTriInstance`) -/

/-! #### 6E.1. Stage 10A: Scale-3 Parallel `posSub` Subdivision (`putNegOnFirst = false`, iterated twice) -/

/-- Structural one-round scale-3 parallel `posSub` subdivision (`putNegOnFirst = false`):
    scales every site `p ↦ 3 p`, inserts dimers `A_k = 2 p_u + p_v` and `B_k = p_u + 2 p_v` for
    each edge `k`, and places the negative sign (if any) ONLY on `(v, B_k)`. -/
def scale3StepStruct (G : GridHeisInt) : GridHeisInt :=
  let E := G.edges.length
  let W := dimerW G.constShift G.edges
  let s0 := dimerS0 E W
  let addShift : ℕ :=
    6 * (s0 * s0 * E) + (G.edges.map fun e => 6 * (1 + e.2.2.natAbs * e.2.2.natAbs)).sum
  { N := G.N + 2 * E
    sites :=
      (G.sites.map (ptScale 3)) ++
      (G.edges.flatMap fun e =>
        let pu := G.sites[e.1]?.getD (0, 0)
        let pv := G.sites[e.2.1]?.getD (0, 0)
        [(2 * pu.1 + pv.1, 2 * pu.2 + pv.2), (pu.1 + 2 * pv.1, pu.2 + 2 * pv.2)])
    edges :=
      (List.range E).flatMap fun k =>
        match G.edges[k]? with
        | some e =>
            [(e.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ)),
             (e.2.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ) * e.2.2),
             (G.N + 2 * k, G.N + 2 * k + 1, ((2 * (s0 * s0) : ℕ) : ℤ))]
        | none => []
    constShift := 4 * G.constShift + (addShift : ℤ)
    alpha := 4 * G.alpha + 1
    beta := 4 * G.beta - 1 }

/-- Flat `List ℕ → List ℕ` implementation of one scale-3 parallel `posSub` round. -/
def scale3StepFlat (xs : List ℕ) : List ℕ :=
  match natListToGridHeisInt? xs with
  | none => []
  | some _ =>
    let N := xs[0]?.getD 0
    let E := xs[1]?.getD 0
    let W := 1 + (xs[2]?.getD 0) / 2 +
      ((List.range E).map fun k => (xs[5 + 2 * N + 3 * k + 2]?.getD 0) / 2).sum
    let sumSq := ((List.range E).map fun k =>
      let mag := (xs[5 + 2 * N + 3 * k + 2]?.getD 0) / 2
      6 * (1 + mag * mag)).sum
    let s0 := dimerS0 E W
    let addShift := 6 * (s0 * s0 * E) + sumSq
    let ecs' := encZAddNat (encZScaleNat 4 (xs[2]?.getD 0)) (2 * addShift)
    let ea' := encZAddNat (encZScaleNat 4 (xs[3]?.getD 0)) 2
    let eb' := encZAddNat (encZScaleNat 4 (xs[4]?.getD 0)) 3
    let scaledSites := (List.range N).flatMap fun q =>
      [encZScaleNat 3 (xs[5 + 2 * q]?.getD 0), encZScaleNat 3 (xs[5 + 2 * q + 1]?.getD 0)]
    let dimerSites := (List.range E).flatMap fun k =>
      let base := 5 + 2 * N + 3 * k
      let u := xs[base]?.getD 0
      let v := xs[base + 1]?.getD 0
      let exu := xs[5 + 2 * u]?.getD 0
      let eyu := xs[5 + 2 * u + 1]?.getD 0
      let exv := xs[5 + 2 * v]?.getD 0
      let eyv := xs[5 + 2 * v + 1]?.getD 0
      [encZAddNat (encZScaleNat 2 exu) exv, encZAddNat (encZScaleNat 2 eyu) eyv,
       encZAddNat exu (encZScaleNat 2 exv), encZAddNat eyu (encZScaleNat 2 eyv)]
    let newEdges := (List.range E).flatMap fun k =>
      let base := 5 + 2 * N + 3 * k
      let u := xs[base]?.getD 0
      let v := xs[base + 1]?.getD 0
      let ew := xs[base + 2]?.getD 0
      [u, N + 2 * k, 8 * s0,
       v, N + 2 * k + 1, encZScaleNat (4 * s0) ew,
       N + 2 * k, N + 2 * k + 1, 4 * (s0 * s0)]
    [N + 2 * E, 3 * E, ecs', ea', eb'] ++ scaledSites ++ dimerSites ++ newEdges

/-- `BImp` subroutine for Pass 3 of `scale3StepBImp`: emit `4 * E` dimer sites. -/
def scale3StepPass3BImp : BImp :=
  .forLoop 5 6 (.reg 3) (bSeq [
    .assign 7 (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))),
    .assign 8 (.load (.reg 7)),
    .assign 9 (.load (.add (.reg 7) (.const 1))),
    .assign 7 (.load (.add (.const 5) (.mul (.const 2) (.reg 8)))),
    .assign 10 (.load (.add (.const 5) (.mul (.const 2) (.reg 9)))),
    encZScaleConstBImp 2 7 12,
    encZAddBImp 12 10 12,
    encZScaleConstBImp 2 10 15,
    encZAddBImp 7 15 15,
    .store (.add (.reg 13) (.reg 14)) (.reg 12),
    .store (.add (.add (.reg 13) (.reg 14)) (.const 2)) (.reg 15),
    .assign 7 (.load (.add (.const 6) (.mul (.const 2) (.reg 8)))),
    .assign 10 (.load (.add (.const 6) (.mul (.const 2) (.reg 9)))),
    encZScaleConstBImp 2 7 12,
    encZAddBImp 12 10 12,
    encZScaleConstBImp 2 10 15,
    encZAddBImp 7 15 15,
    .store (.add (.add (.reg 13) (.reg 14)) (.const 1)) (.reg 12),
    .store (.add (.add (.reg 13) (.reg 14)) (.const 3)) (.reg 15),
    .assign 14 (.add (.reg 14) (.const 4))
  ])

/-- `BImp` subroutine for Pass 4 of `scale3StepBImp`: emit `9 * E` new edges. -/
def scale3StepPass4BImp : BImp :=
  .forLoop 5 6 (.reg 3) (bSeq [
    .assign 7 (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))),
    .assign 8 (.load (.reg 7)),
    .assign 9 (.load (.add (.reg 7) (.const 1))),
    .assign 10 (.load (.add (.reg 7) (.const 2))),
    encZScaleBImp 12 10 10,
    .assign 7 (.add (.reg 2) (.mul (.const 2) (.reg 5))),
    .store (.add (.reg 13) (.reg 14)) (.reg 8),
    .store (.add (.add (.reg 13) (.reg 14)) (.const 1)) (.reg 7),
    .store (.add (.add (.reg 13) (.reg 14)) (.const 2)) (.mul (.const 2) (.reg 12)),
    .store (.add (.add (.reg 13) (.reg 14)) (.const 3)) (.reg 9),
    .store (.add (.add (.reg 13) (.reg 14)) (.const 4)) (.add (.reg 7) (.const 1)),
    .store (.add (.add (.reg 13) (.reg 14)) (.const 5)) (.reg 10),
    .store (.add (.add (.reg 13) (.reg 14)) (.const 6)) (.reg 7),
    .store (.add (.add (.reg 13) (.reg 14)) (.const 7)) (.add (.reg 7) (.const 1)),
    .store (.add (.add (.reg 13) (.reg 14)) (.const 8)) (.reg 15),
    .assign 14 (.add (.reg 14) (.const 9))
  ])

/-- Pass 1 of `scale3StepBImp`: compute `W` (r4), `sumSq` (r15), and `s0` (r11). -/
def scale3StepPass1BImp : BImp :=
  bSeq [
    .assign 4 (.add (.const 1) (.div (.load (.const 2)) (.const 2))),
    .assign 15 (.const 0),
    .forLoop 5 6 (.reg 3) (bSeq [
      .assign 7 (.add (.const 7) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))),
      .assign 8 (.div (.load (.reg 7)) (.const 2)),
      .assign 4 (.add (.reg 4) (.reg 8)),
      .assign 15 (.add (.reg 15) (.mul (.const 6) (.add (.const 1) (.mul (.reg 8) (.reg 8)))))
    ]),
    dimerS0BImp 3 4 11 10
  ]

/-- Header pass of `scale3StepBImp`: compute `addShift, ecs', ea', eb'`, store 5 header words, set `r14 := 5`. -/
def scale3StepHdrBImp : BImp :=
  bSeq [
    .assign 10 (.mul (.reg 11) (.reg 11)),
    .assign 10 (.mul (.reg 10) (.reg 3)),
    .assign 10 (.add (.mul (.const 6) (.reg 10)) (.reg 15)),
    .assign 10 (.mul (.const 2) (.reg 10)),
    .assign 7 (.load (.const 2)),
    encZScaleConstBImp 4 7 8,
    encZAddBImp 8 10 8,
    .assign 7 (.load (.const 3)),
    encZScaleConstBImp 4 7 9,
    .assign 10 (.const 2),
    encZAddBImp 9 10 9,
    .assign 7 (.load (.const 4)),
    encZScaleConstBImp 4 7 12,
    .assign 10 (.const 3),
    encZAddBImp 12 10 12,
    .store (.reg 13) (.add (.reg 2) (.mul (.const 2) (.reg 3))),
    .store (.add (.reg 13) (.const 1)) (.mul (.const 3) (.reg 3)),
    .store (.add (.reg 13) (.const 2)) (.reg 8),
    .store (.add (.reg 13) (.const 3)) (.reg 9),
    .store (.add (.reg 13) (.const 4)) (.reg 12),
    .assign 14 (.const 5)
  ]

/-- Pass 2 of `scale3StepBImp`: emit `2 * N` scaled original site coordinates. -/
def scale3StepPass2BImp : BImp :=
  .forLoop 5 6 (.reg 2) (bSeq [
    .assign 7 (.add (.const 5) (.mul (.const 2) (.reg 5))),
    .assign 8 (.load (.reg 7)),
    .assign 9 (.load (.add (.reg 7) (.const 1))),
    encZScaleConstBImp 3 8 8,
    encZScaleConstBImp 3 9 9,
    .store (.add (.reg 13) (.reg 14)) (.reg 8),
    .store (.add (.add (.reg 13) (.reg 14)) (.const 1)) (.reg 9),
    .assign 14 (.add (.reg 14) (.const 2))
  ])

/-- Valid-input body of `scale3StepBImp`. -/
def scale3StepBodyBImp : BImp :=
  bSeq [
    scale3StepPass1BImp,
    scale3StepHdrBImp,
    scale3StepPass2BImp,
    scale3StepPass3BImp,
    .assign 12 (.mul (.const 4) (.reg 11)),
    .assign 15 (.mul (.reg 11) (.reg 11)),
    .assign 15 (.mul (.const 4) (.reg 15)),
    scale3StepPass4BImp
  ]

/-- `BImp` program implementing `scale3StepFlat`. -/
def scale3StepBImp : BImp :=
  bSeq [
    .assign 13 (.reg 0),
    .assign 14 (.const 0),
    gridHeisValidateBImp,
    .ifNz (.reg 1) scale3StepBodyBImp .skip
  ]

lemma scale3StepBImp_ok : scale3StepBImp.ok = true := by decide

def BImp.noWriteUnary : BImp → Bool
  | .skip => true
  | .assign _ _ => true
  | .store _ _ => true
  | .sqrt _ _ _ _ => true
  | .writeUnary _ _ => false
  | .seq a b => a.noWriteUnary && b.noWriteUnary
  | .ifNz _ t e => t.noWriteUnary && e.noWriteUnary
  | .forLoop _ _ _ body => body.noWriteUnary

lemma scale3StepBImp_noWriteUnary : scale3StepBImp.noWriteUnary = true := by decide

lemma bimpExec_out_eq (P : BImp) (h : P.noWriteUnary = true) (s : ImpState) :
    (P.exec s).out = s.out := by
  induction P generalizing s with
  | skip => rfl
  | assign _ _ => rfl
  | store _ _ => rfl
  | sqrt _ _ _ _ => rfl
  | writeUnary _ _ => simp [BImp.noWriteUnary] at h
  | seq a b iha ihb =>
    simp only [BImp.noWriteUnary, Bool.and_eq_true] at h
    simp only [BImp.exec, ihb h.2, iha h.1]
  | ifNz _ t e iht ihe =>
    simp only [BImp.noWriteUnary, Bool.and_eq_true] at h
    simp only [BImp.exec]; split_ifs
    · exact iht h.1 s
    · exact ihe h.2 s
  | forLoop i limReg lim body ih =>
    simp only [BImp.noWriteUnary] at h
    simp only [BImp.exec]
    have hloop : ∀ k j (st : ImpState), (forLoopExec i body.exec k j st).out = st.out := by
      intro k; induction k with
      | zero => intro _ _; rfl
      | succ m ihm =>
        intro j st; simp only [forLoopExec, ihm, ImpState.setReg, ih h]
    rw [hloop]; rfl

lemma bimpRun_out_eq {P : BImp} (hno : P.noWriteUnary = true) {s s' : ImpState} {k V M : ℕ}
    (h : P.Run s s' k V M) : s'.out = s.out :=
  h.exec_eq ▸ bimpExec_out_eq P hno s

lemma scale3StepPass1BImp_run {xs : List ℕ} {G : GridHeisInt} {L V M : ℕ} {sv : ImpState}
    (hparse : natListToGridHeisInt? xs = some G)
    (hlen_L : xs.length ≤ L) (hxs_getD_lt : ∀ (j : ℕ), xs[j]?.getD 0 < 2 ^ L)
    (hV_ge_base : 20 * L + 20 * 2 ^ L + 100 ≤ V)
    (hW_V : (L + 1) * 2 ^ L + 2 ^ L + 20 ≤ V)
    (hSq_V : 12 * L * 2 ^ (2 * L) + 12 * 2 ^ (2 * L) + 20 ≤ V)
    (hmem_in : ∀ j < xs.length, memRead sv.mem j = xs[j]?.getD 0)
    (hsv_r2 : sv.regs 2 = G.N) (hsv_r3 : sv.regs 3 = G.edges.length) (hsv_r13 : sv.regs 13 = xs.length)
    (hs0_V : dimerS0 G.edges.length (1 + (xs[2]?.getD 0) / 2 +
      ((List.range G.edges.length).map fun j => (xs[5 + 2 * G.N + 3 * j + 2]?.getD 0) / 2).sum) +
      G.edges.length + (1 + (xs[2]?.getD 0) / 2 +
      ((List.range G.edges.length).map fun j => (xs[5 + 2 * G.N + 3 * j + 2]?.getD 0) / 2).sum) + 100 ≤ V) :
    let W := 1 + (xs[2]?.getD 0) / 2 +
      ((List.range G.edges.length).map fun j => (xs[5 + 2 * G.N + 3 * j + 2]?.getD 0) / 2).sum
    let sumSq := ((List.range G.edges.length).map fun j =>
      let mag := (xs[5 + 2 * G.N + 3 * j + 2]?.getD 0) / 2; 6 * (1 + mag * mag)).sum
    ∃ sS0 : ImpState,
      scale3StepPass1BImp.Run sv sS0 (G.edges.length * (45 + 10) + 80) V M ∧
      sS0.mem = sv.mem ∧ sS0.regs 2 = G.N ∧ sS0.regs 3 = G.edges.length ∧
      sS0.regs 11 = dimerS0 G.edges.length W ∧ sS0.regs 13 = xs.length ∧ sS0.regs 15 = sumSq := by
  obtain ⟨h5, hxs_len, _, _, _, _, _, _, _, _⟩ := natListToGridHeisInt?_eq_some hparse
  set N := G.N; set E := G.edges.length
  have hNE_le : 5 + 2 * N + 3 * E ≤ L := by clear * - hxs_len hlen_L; omega
  have h2L_pos : 0 < 2 ^ L := Nat.two_pow_pos L
  have h2L_le_22L : 2 ^ L ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by decide) (by omega)
  have hxs_getD_le : ∀ j, xs[j]?.getD 0 ≤ 2 ^ L := fun j => le_of_lt (hxs_getD_lt j)
  let Wk (k : ℕ) : ℕ := 1 + (xs[2]?.getD 0) / 2 +
    ((List.range k).map fun j => (xs[5 + 2 * N + 3 * j + 2]?.getD 0) / 2).sum
  let Sqk (k : ℕ) : ℕ := ((List.range k).map fun j =>
    let mag := (xs[5 + 2 * N + 3 * j + 2]?.getD 0) / 2; 6 * (1 + mag * mag)).sum
  have hWk_le : ∀ k ≤ E, Wk k ≤ (L + 1) * 2 ^ L := fun k hk => by
    have hsum_le : ∀ n, ((List.range n).map fun j => (xs[5 + 2 * N + 3 * j + 2]?.getD 0) / 2).sum ≤ n * 2 ^ L := fun n => by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have h1 : (xs[5 + 2 * N + 3 * m + 2]?.getD 0) / 2 ≤ 2 ^ L :=
          le_trans (Nat.div_le_self _ 2) (hxs_getD_le (5 + 2 * N + 3 * m + 2))
        clear * - ih h1; nlinarith
    have h0_lt := hxs_getD_lt 2
    have h0 : 1 + (xs[2]?.getD 0) / 2 ≤ 2 ^ L := by clear * - h0_lt h2L_pos; omega
    have h1 := hsum_le k
    have h2 : k * 2 ^ L ≤ E * 2 ^ L := Nat.mul_le_mul_right _ hk
    have h3 : (E + 1) * 2 ^ L ≤ (L + 1) * 2 ^ L := Nat.mul_le_mul_right _ (by clear * - hNE_le; omega)
    dsimp only [Wk]; clear * - h0 h1 h2 h3; nlinarith
  have hSqk_le : ∀ k ≤ E, Sqk k ≤ 12 * L * 2 ^ (2 * L) := fun k hk => by
    have hsum_le : ∀ n, Sqk n ≤ n * (12 * 2 ^ (2 * L)) := fun n => by
      induction n with
      | zero => simp [Sqk]
      | succ m ih =>
        dsimp only [Sqk] at ih ⊢
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have h1 := hxs_getD_le (5 + 2 * N + 3 * m + 2)
        have hsq : ((xs[5 + 2 * N + 3 * m + 2]?.getD 0) / 2) * ((xs[5 + 2 * N + 3 * m + 2]?.getD 0) / 2) ≤ 2 ^ (2 * L) := by
          rw [show 2 ^ (2 * L) = 2 ^ L * 2 ^ L by rw [← Nat.pow_add, two_mul]]
          exact Nat.mul_le_mul (by omega) (by omega)
        have h1p : 1 ≤ 2 ^ (2 * L) := Nat.two_pow_pos _
        clear * - ih hsq h1p; nlinarith
    have h1 := hsum_le k
    have h2 : k * (12 * 2 ^ (2 * L)) ≤ L * (12 * 2 ^ (2 * L)) := Nat.mul_le_mul_right _ (by clear * - hk hNE_le; omega)
    clear * - h1 h2; linarith
  obtain ⟨p1a, hp1a_eq, _, hp1a_m, hp1a_s, hp1a_u⟩ := exists_setReg sv 4 (1 + (xs[2]?.getD 0) / 2)
  obtain ⟨p1b, hp1b_eq, _, hp1b_m, hp1b_s, hp1b_u⟩ := exists_setReg p1a 15 0
  have hstep_p1a := imp_assign_step (dst := 4) (e := .add (.const 1) (.div (.load (.const 2)) (.const 2))) (V := V) (M := M) hp1a_eq
    (by simp only [RExpr.eval, hmem_in 2 (by omega)])
    (by simp only [RExpr.maxVal, RExpr.eval, hmem_in 2 (by omega)]
        have h2 := hxs_getD_le 2; (repeat' apply max_le); all_goals (clear * - h2 hV_ge_base; omega))
  have hstep_p1b := imp_assign_step (dst := 15) (e := .const 0) (V := V) (M := M) hp1b_eq rfl (by simp [RExpr.maxVal])
  let Inv1 (k : ℕ) (s : ImpState) : Prop :=
    s.mem = sv.mem ∧ s.regs 2 = N ∧ s.regs 3 = E ∧ s.regs 13 = xs.length ∧
    s.regs 5 = k ∧ s.regs 4 = Wk k ∧ s.regs 15 = Sqk k
  obtain ⟨sL1, hsL1_inv, hsL1_run⟩ := BImp.Run.forLoop (i := 5) (limReg := 6) (lim := .reg 3)
    (body := bSeq [
      .assign 7 (.add (.const 7) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))),
      .assign 8 (.div (.load (.reg 7)) (.const 2)),
      .assign 4 (.add (.reg 4) (.reg 8)),
      .assign 15 (.add (.reg 15) (.mul (.const 6) (.add (.const 1) (.mul (.reg 8) (.reg 8)))))])
    (s := p1b) (N := E) (K := 45) (V := V) (M := M) Inv1
    (by simp [RExpr.eval, hp1b_u 3 (by decide), hp1a_u 3 (by decide), hsv_r3])
    (by simp [RExpr.maxVal, hp1b_u 3 (by decide), hp1a_u 3 (by decide), hsv_r3]; clear * - hNE_le hV_ge_base; omega)
    (by clear * - hNE_le hV_ge_base; omega)
    (by refine ⟨hp1b_m.trans hp1a_m,
          by simp [ImpState.setReg, hp1b_u 2 (by decide), hp1a_u 2 (by decide), hsv_r2],
          by simp [ImpState.setReg, hp1b_u 3 (by decide), hp1a_u 3 (by decide), hsv_r3],
          by simp [ImpState.setReg, hp1b_u 13 (by decide), hp1a_u 13 (by decide), hsv_r13],
          by simp [ImpState.setReg],
          by simp [ImpState.setReg, hp1b_u 4 (by decide), hp1a_s, Wk],
          by simp [ImpState.setReg, hp1b_s, Sqk]⟩)
    (fun k hk s hinv => by
      rcases hinv with ⟨hm, hr2, hr3, hr13, hr5, hr4, hr15⟩
      set addr := 5 + 2 * N + 3 * k + 2
      have haddr_lt : addr < xs.length := by dsimp only [addr]; clear * - hxs_len hk; omega
      set mag := (xs[addr]?.getD 0) / 2
      have hmag_le : mag ≤ 2 ^ L := le_trans (Nat.div_le_self _ _) (hxs_getD_le addr)
      have hmag2_le : mag * mag ≤ 2 ^ (2 * L) := by
        rw [show 2 ^ (2 * L) = 2 ^ L * 2 ^ L by rw [← Nat.pow_add, two_mul]]
        exact Nat.mul_le_mul hmag_le hmag_le
      have hWk1 : Wk (k + 1) = Wk k + mag := by
        dsimp only [Wk]; rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, addr, mag]; omega
      have hSqk1 : Sqk (k + 1) = Sqk k + 6 * (1 + mag * mag) := by
        dsimp only [Sqk]; rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, addr, mag]
      have hWk_b := hWk_le k (by omega)
      have hSqk_b := hSqk_le k (by omega)
      obtain ⟨q1, hq1_eq, _, hq1_m, hq1_s, hq1_u⟩ := exists_setReg s 7 addr
      obtain ⟨q2, hq2_eq, _, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 8 mag
      obtain ⟨q3, hq3_eq, _, hq3_m, hq3_s, hq3_u⟩ := exists_setReg q2 4 (Wk k + mag)
      obtain ⟨q4, hq4_eq, _, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 15 (Sqk k + 6 * (1 + mag * mag))
      have ha1 := imp_assign_step (dst := 7) (e := .add (.const 7) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))) (V := V) (M := M) hq1_eq
        (by simp only [RExpr.eval, hr2, hr5, addr]; omega)
        (by simp only [RExpr.maxVal, RExpr.eval, hr2, hr5]; (repeat' apply max_le); all_goals (clear * - haddr_lt hlen_L hV_ge_base; dsimp only [addr] at haddr_lt; omega))
      have ha2 := imp_assign_step (dst := 8) (e := .div (.load (.reg 7)) (.const 2)) (V := V) (M := M) hq2_eq
        (by simp only [RExpr.eval, hq1_s, hq1_m, hm, hmem_in addr haddr_lt, mag])
        (by simp only [RExpr.maxVal, RExpr.eval, hq1_s, hq1_m, hm, hmem_in addr haddr_lt]
            have hx := hxs_getD_le addr; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - haddr_lt hlen_L hx hV_ge_base; omega))
      have hq2_r4 : q2.regs 4 = Wk k := (hq2_u 4 (by decide)).trans ((hq1_u 4 (by decide)).trans hr4)
      have ha3 := imp_assign_step (dst := 4) (e := .add (.reg 4) (.reg 8)) (V := V) (M := M) hq3_eq
        (by simp only [RExpr.eval, hq2_r4, hq2_s])
        (by simp only [RExpr.maxVal, RExpr.eval, hq2_r4, hq2_s]; (repeat' apply max_le); all_goals (clear * - hWk_b hmag_le hW_V; omega))
      have hq3_r8 : q3.regs 8 = mag := (hq3_u 8 (by decide)).trans hq2_s
      have hq3_r15 : q3.regs 15 = Sqk k := (hq3_u 15 (by decide)).trans ((hq2_u 15 (by decide)).trans ((hq1_u 15 (by decide)).trans hr15))
      have ha4 := imp_assign_step (dst := 15) (e := .add (.reg 15) (.mul (.const 6) (.add (.const 1) (.mul (.reg 8) (.reg 8))))) (V := V) (M := M) hq4_eq
        (by simp only [RExpr.eval, hq3_r15, hq3_r8])
        (by simp only [RExpr.maxVal, RExpr.eval, hq3_r15, hq3_r8]
            (repeat' apply max_le); all_goals (clear * - hSqk_b hmag_le hmag2_le h2L_le_22L hSq_V; omega))
      have hq4_unt : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 4 → r ≠ 15 → q4.regs r = s.regs r := fun r h7 h8 h4 h15 =>
        (hq4_u r h15).trans ((hq3_u r h4).trans ((hq2_u r h8).trans (hq1_u r h7)))
      refine ⟨q4, (ha1.seq (ha2.seq (ha3.seq (ha4.seq (BImp.Run.skip _ V M))))).mono (by clear * -; simp [RExpr.steps]) le_rfl le_rfl,
        hq4_m.trans (hq3_m.trans (hq2_m.trans (hq1_m.trans hm))),
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (2 : Fin 16) ≠ 5)]; exact (hq4_unt 2 (by decide) (by decide) (by decide) (by decide)).trans hr2,
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (3 : Fin 16) ≠ 5)]; exact (hq4_unt 3 (by decide) (by decide) (by decide) (by decide)).trans hr3,
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 5)]; exact (hq4_unt 13 (by decide) (by decide) (by decide) (by decide)).trans hr13,
        by simp [ImpState.setReg],
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (4 : Fin 16) ≠ 5), hWk1]; exact (hq4_u 4 (by decide)).trans hq3_s,
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (15 : Fin 16) ≠ 5), hSqk1]; exact hq4_s⟩)
  rcases hsL1_inv with ⟨hsL1_mem, hsL1_r2, hsL1_r3, hsL1_r13, _, hsL1_r4, hsL1_r15⟩
  have hW_ge1 : 1 ≤ Wk E := by dsimp only [Wk]; omega
  have hrun_s0 := dimerS0BImp_run (rE := 3) (rW := 4) (rOut := 11) (rTmp := 10) (s := sL1) (V := V) (M := M)
    (by decide) (by decide) hsL1_r3 hsL1_r4 hW_ge1 hs0_V
  obtain ⟨sS0a, hsS0a_eq, _, hsS0a_m, _, hsS0a_u⟩ := exists_setReg sL1 10 (100 * (E + 1) * Wk E * Wk E + 1)
  obtain ⟨sS0, hsS0_eq, _, hsS0_m, hsS0_r11, hsS0_u⟩ := exists_setReg sS0a 11 (dimerS0 E (Wk E))
  have hrun_s0' : (dimerS0BImp 3 4 11 10).Run sL1 sS0 40 V M := by rw [hsS0_eq, hsS0a_eq]; exact hrun_s0
  refine ⟨sS0,
    (hstep_p1a.seq (hstep_p1b.seq (hsL1_run.seq (hrun_s0'.seq (BImp.Run.skip _ V M))))).mono
      (by simp [RExpr.steps]; omega) le_rfl le_rfl,
    hsS0_m.trans (hsS0a_m.trans hsL1_mem),
    (hsS0_u 2 (by decide)).trans ((hsS0a_u 2 (by decide)).trans hsL1_r2),
    (hsS0_u 3 (by decide)).trans ((hsS0a_u 3 (by decide)).trans hsL1_r3),
    hsS0_r11,
    (hsS0_u 13 (by decide)).trans ((hsS0a_u 13 (by decide)).trans hsL1_r13),
    (hsS0_u 15 (by decide)).trans ((hsS0a_u 15 (by decide)).trans hsL1_r15)⟩

lemma scale3StepHdrBImp_run {xs : List ℕ} {G : GridHeisInt} {s0 sumSq L V M : ℕ} {sS0 : ImpState}
    (hparse : natListToGridHeisInt? xs = some G)
    (hlen_L : xs.length ≤ L) (hxs_getD_le : ∀ (j : ℕ), xs[j]?.getD 0 ≤ 2 ^ L)
    (hV_ge_base : 20 * L + 20 * 2 ^ L + 100 ≤ V)
    (hV_big : 100 * (s0 * s0 * (G.edges.length + 1)) + 100 * (s0 * 2 ^ L) + 100 * (L + 1) * 2 ^ (2 * L) + 1000 ≤ V)
    (hs0_le_s0sq : s0 ≤ s0 * s0) (hs0sq_le_E : s0 * s0 ≤ s0 * s0 * (G.edges.length + 1))
    (haddShift_le : 2 * (6 * (s0 * s0 * G.edges.length) + sumSq) + 10 * 2 ^ L + 100 ≤ V)
    (hM_ge : 16 * L + 10 ≤ M)
    (hmem_in : ∀ j < xs.length, memRead sS0.mem j = xs[j]?.getD 0)
    (hsS0_r2 : sS0.regs 2 = G.N) (hsS0_r3 : sS0.regs 3 = G.edges.length)
    (hsS0_r11 : sS0.regs 11 = s0) (hsS0_r13 : sS0.regs 13 = xs.length) (hsS0_r15 : sS0.regs 15 = sumSq) :
    let addShift := 6 * (s0 * s0 * G.edges.length) + sumSq
    let hdrList := [G.N + 2 * G.edges.length, 3 * G.edges.length,
      encZAddNat (encZScaleNat 4 (xs[2]?.getD 0)) (2 * addShift),
      encZAddNat (encZScaleNat 4 (xs[3]?.getD 0)) 2,
      encZAddNat (encZScaleNat 4 (xs[4]?.getD 0)) 3]
    ∃ sHdr : ImpState,
      scale3StepHdrBImp.Run sS0 sHdr 320 V M ∧
      (∀ j < xs.length, memRead sHdr.mem j = xs[j]?.getD 0) ∧
      sHdr.regs 2 = G.N ∧ sHdr.regs 3 = G.edges.length ∧ sHdr.regs 11 = s0 ∧
      sHdr.regs 13 = xs.length ∧ sHdr.regs 14 = 5 ∧
      ∀ j (hj : j < hdrList.length), memRead sHdr.mem (xs.length + j) = hdrList[j]'hj := by
  obtain ⟨h5, hxs_len, _, _, _, _, _, _, _, _⟩ := natListToGridHeisInt?_eq_some hparse
  set N := G.N; set E := G.edges.length; set outB := xs.length
  have hNE_le : 5 + 2 * N + 3 * E ≤ L := by clear * - hxs_len hlen_L; omega
  set addShift := 6 * (s0 * s0 * E) + sumSq
  set ecs' := encZAddNat (encZScaleNat 4 (xs[2]?.getD 0)) (2 * addShift)
  set ea' := encZAddNat (encZScaleNat 4 (xs[3]?.getD 0)) 2
  set eb' := encZAddNat (encZScaleNat 4 (xs[4]?.getD 0)) 3
  obtain ⟨h1, hh1_eq, _, hh1_m, hh1_s, hh1_u⟩ := exists_setReg sS0 10 (s0 * s0)
  obtain ⟨h2, hh2_eq, _, hh2_m, hh2_s, hh2_u⟩ := exists_setReg h1 10 (s0 * s0 * E)
  obtain ⟨h3, hh3_eq, _, hh3_m, hh3_s, hh3_u⟩ := exists_setReg h2 10 addShift
  obtain ⟨h4, hh4_eq, _, hh4_m, hh4_s, hh4_u⟩ := exists_setReg h3 10 (2 * addShift)
  have ha_h1 := imp_assign_step (dst := 10) (e := .mul (.reg 11) (.reg 11)) (V := V) (M := M) hh1_eq
    (by simp [RExpr.eval, hsS0_r11])
    (by simp only [RExpr.maxVal, RExpr.eval, hsS0_r11]; (repeat' apply max_le); all_goals (clear * - hs0_le_s0sq hs0sq_le_E hV_big; omega))
  have ha_h2 := imp_assign_step (dst := 10) (e := .mul (.reg 10) (.reg 3)) (V := V) (M := M) hh2_eq
    (by simp [RExpr.eval, hh1_s, hh1_u 3 (by decide), hsS0_r3])
    (by simp only [RExpr.maxVal, RExpr.eval, hh1_s, hh1_u 3 (by decide), hsS0_r3]
        have h2' : s0 * s0 * E ≤ s0 * s0 * (E + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
        (repeat' apply max_le); all_goals (clear * - hs0sq_le_E h2' hNE_le hV_ge_base hV_big; omega))
  have ha_h3 := imp_assign_step (dst := 10) (e := .add (.mul (.const 6) (.reg 10)) (.reg 15)) (V := V) (M := M) hh3_eq
    (by simp [RExpr.eval, hh2_s, hh2_u 15 (by decide), hh1_u 15 (by decide), hsS0_r15, addShift])
    (by simp only [RExpr.maxVal, RExpr.eval, hh2_s, hh2_u 15 (by decide), hh1_u 15 (by decide), hsS0_r15]
        (repeat' apply max_le); all_goals (dsimp only [addShift] at haddShift_le; clear * - haddShift_le; omega))
  have hadd_V : 2 * addShift ≤ V := by dsimp only [addShift]; clear * - haddShift_le; omega
  have ha_h4 := imp_assign_step (dst := 10) (e := .mul (.const 2) (.reg 10)) (V := V) (M := M) hh4_eq
    (by simp [RExpr.eval, hh3_s])
    (by simp only [RExpr.maxVal, RExpr.eval, hh3_s]; (repeat' apply max_le); all_goals (clear * - hadd_V hV_ge_base; omega))
  have hh4_mem : h4.mem = sS0.mem := hh4_m.trans (hh3_m.trans (hh2_m.trans hh1_m))
  have hh4_unt : ∀ r : Fin 16, r ≠ 10 → h4.regs r = sS0.regs r := fun r hr =>
    (hh4_u r hr).trans ((hh3_u r hr).trans ((hh2_u r hr).trans (hh1_u r hr)))
  obtain ⟨h5a, hh5a_eq, _, hh5a_m, hh5a_s, hh5a_u⟩ := exists_setReg h4 7 (xs[2]?.getD 0)
  have ha_h5a := imp_assign_step (dst := 7) (e := .load (.const 2)) (V := V) (M := M) hh5a_eq
    (by simp [RExpr.eval, hh4_mem, hmem_in 2 (by omega)])
    (by simp only [RExpr.maxVal, RExpr.eval, hh4_mem, hmem_in 2 (by omega)]; have := hxs_getD_le 2; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - this hV_ge_base; omega))
  obtain ⟨h5b, hh5b_eq, _, hh5b_m, hh5b_s, hh5b_u⟩ := exists_setReg h5a 8 (encZScaleNat 4 (xs[2]?.getD 0))
  have ha_h5b : (encZScaleConstBImp 4 7 8).Run h5a h5b 30 V M :=
    hh5b_eq ▸ encZScaleConstBImp_run hh5a_s (by have := hxs_getD_le 2; (repeat' apply max_le); all_goals (clear * - this hV_ge_base; omega))
  obtain ⟨h5c, hh5c_eq, _, hh5c_m, hh5c_s, hh5c_u⟩ := exists_setReg h5b 8 ecs'
  have ha_h5c : (encZAddBImp 8 10 8).Run h5b h5c 50 V M :=
    hh5c_eq ▸ encZAddBImp_run hh5b_s ((hh5b_u 10 (by decide)).trans ((hh5a_u 10 (by decide)).trans hh4_s))
      (by have h1 : encZScaleNat 4 (xs[2]?.getD 0) ≤ 4 * 2 ^ L + 1 := by
            unfold encZScaleNat; split_ifs <;> (have := hxs_getD_le 2; omega)
          clear * - h1 haddShift_le; omega)
  have hh5c_mem : h5c.mem = sS0.mem := hh5c_m.trans (hh5b_m.trans (hh5a_m.trans hh4_mem))
  obtain ⟨h6a, hh6a_eq, _, hh6a_m, hh6a_s, hh6a_u⟩ := exists_setReg h5c 7 (xs[3]?.getD 0)
  have ha_h6a := imp_assign_step (dst := 7) (e := .load (.const 3)) (V := V) (M := M) hh6a_eq
    (by simp [RExpr.eval, hh5c_mem, hmem_in 3 (by omega)])
    (by simp only [RExpr.maxVal, RExpr.eval, hh5c_mem, hmem_in 3 (by omega)]; have := hxs_getD_le 3; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - this hV_ge_base; omega))
  obtain ⟨h6b, hh6b_eq, _, hh6b_m, hh6b_s, hh6b_u⟩ := exists_setReg h6a 9 (encZScaleNat 4 (xs[3]?.getD 0))
  have ha_h6b : (encZScaleConstBImp 4 7 9).Run h6a h6b 30 V M :=
    hh6b_eq ▸ encZScaleConstBImp_run hh6a_s (by have := hxs_getD_le 3; (repeat' apply max_le); all_goals (clear * - this hV_ge_base; omega))
  obtain ⟨h6c, hh6c_eq, _, hh6c_m, hh6c_s, hh6c_u⟩ := exists_setReg h6b 10 2
  have ha_h6c := imp_assign_step (dst := 10) (e := .const 2) (V := V) (M := M) hh6c_eq rfl (by simp [RExpr.maxVal]; clear * - hV_ge_base; omega)
  obtain ⟨h6d, hh6d_eq, _, hh6d_m, hh6d_s, hh6d_u⟩ := exists_setReg h6c 9 ea'
  have ha_h6d : (encZAddBImp 9 10 9).Run h6c h6d 50 V M :=
    hh6d_eq ▸ encZAddBImp_run ((hh6c_u 9 (by decide)).trans hh6b_s) hh6c_s
      (by have h1 : encZScaleNat 4 (xs[3]?.getD 0) ≤ 4 * 2 ^ L + 1 := by
            unfold encZScaleNat; split_ifs <;> (have := hxs_getD_le 3; omega)
          clear * - h1 hV_ge_base; omega)
  have hh6d_mem : h6d.mem = sS0.mem := hh6d_m.trans (hh6c_m.trans (hh6b_m.trans (hh6a_m.trans hh5c_mem)))
  obtain ⟨h7a, hh7a_eq, _, hh7a_m, hh7a_s, hh7a_u⟩ := exists_setReg h6d 7 (xs[4]?.getD 0)
  have ha_h7a := imp_assign_step (dst := 7) (e := .load (.const 4)) (V := V) (M := M) hh7a_eq
    (by simp [RExpr.eval, hh6d_mem, hmem_in 4 (by omega)])
    (by simp only [RExpr.maxVal, RExpr.eval, hh6d_mem, hmem_in 4 (by omega)]; have := hxs_getD_le 4; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - this hV_ge_base; omega))
  obtain ⟨h7b, hh7b_eq, _, hh7b_m, hh7b_s, hh7b_u⟩ := exists_setReg h7a 12 (encZScaleNat 4 (xs[4]?.getD 0))
  have ha_h7b : (encZScaleConstBImp 4 7 12).Run h7a h7b 30 V M :=
    hh7b_eq ▸ encZScaleConstBImp_run hh7a_s (by have := hxs_getD_le 4; (repeat' apply max_le); all_goals (clear * - this hV_ge_base; omega))
  obtain ⟨h7c, hh7c_eq, _, hh7c_m, hh7c_s, hh7c_u⟩ := exists_setReg h7b 10 3
  have ha_h7c := imp_assign_step (dst := 10) (e := .const 3) (V := V) (M := M) hh7c_eq rfl (by simp [RExpr.maxVal]; clear * - hV_ge_base; omega)
  obtain ⟨h7d, hh7d_eq, _, hh7d_m, hh7d_s, hh7d_u⟩ := exists_setReg h7c 12 eb'
  have ha_h7d : (encZAddBImp 12 10 12).Run h7c h7d 50 V M :=
    hh7d_eq ▸ encZAddBImp_run ((hh7c_u 12 (by decide)).trans hh7b_s) hh7c_s
      (by have h1 : encZScaleNat 4 (xs[4]?.getD 0) ≤ 4 * 2 ^ L + 1 := by
            unfold encZScaleNat; split_ifs <;> (have := hxs_getD_le 4; omega)
          clear * - h1 hV_ge_base; omega)
  have hh7d_mem : h7d.mem = sS0.mem := hh7d_m.trans (hh7c_m.trans (hh7b_m.trans (hh7a_m.trans hh6d_mem)))
  have hh7d_unt : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 12 → h7d.regs r = sS0.regs r :=
    fun r h7 h8 h9 h10 h12 =>
      (hh7d_u r h12).trans ((hh7c_u r h10).trans ((hh7b_u r h12).trans ((hh7a_u r h7).trans
      ((hh6d_u r h9).trans ((hh6c_u r h10).trans ((hh6b_u r h9).trans ((hh6a_u r h7).trans
      ((hh5c_u r h8).trans ((hh5b_u r h8).trans ((hh5a_u r h7).trans (hh4_unt r h10)))))))))))
  have hh7d_r2 : h7d.regs 2 = N := (hh7d_unt 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsS0_r2
  have hh7d_r3 : h7d.regs 3 = E := (hh7d_unt 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsS0_r3
  have hh7d_r11 : h7d.regs 11 = s0 := (hh7d_unt 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsS0_r11
  have hh7d_r13 : h7d.regs 13 = outB := (hh7d_unt 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsS0_r13
  have hh7d_r8 : h7d.regs 8 = ecs' :=
    (hh7d_u 8 (by decide)).trans ((hh7c_u 8 (by decide)).trans ((hh7b_u 8 (by decide)).trans ((hh7a_u 8 (by decide)).trans
    ((hh6d_u 8 (by decide)).trans ((hh6c_u 8 (by decide)).trans ((hh6b_u 8 (by decide)).trans ((hh6a_u 8 (by decide)).trans hh5c_s)))))))
  have hh7d_r9 : h7d.regs 9 = ea' :=
    (hh7d_u 9 (by decide)).trans ((hh7c_u 9 (by decide)).trans ((hh7b_u 9 (by decide)).trans ((hh7a_u 9 (by decide)).trans hh6d_s)))
  have hh7d_r12 : h7d.regs 12 = eb' := hh7d_s
  have hecs_le : ecs' ≤ V := by
    have h1 : encZScaleNat 4 (xs[2]?.getD 0) ≤ 4 * 2 ^ L + 1 := by unfold encZScaleNat; split_ifs <;> (have := hxs_getD_le 2; omega)
    have h2 : ecs' ≤ encZScaleNat 4 (xs[2]?.getD 0) + 2 * addShift + 2 := by dsimp only [ecs']; unfold encZAddNat; dsimp only; split_ifs <;> omega
    clear * - h1 h2 haddShift_le; omega
  have hea_le : ea' ≤ V := by
    have h1 : encZScaleNat 4 (xs[3]?.getD 0) ≤ 4 * 2 ^ L + 1 := by unfold encZScaleNat; split_ifs <;> (have := hxs_getD_le 3; omega)
    have h2 : ea' ≤ encZScaleNat 4 (xs[3]?.getD 0) + 4 := by dsimp only [ea']; unfold encZAddNat; dsimp only; split_ifs <;> omega
    clear * - h1 h2 hV_ge_base; omega
  have heb_le : eb' ≤ V := by
    have h1 : encZScaleNat 4 (xs[4]?.getD 0) ≤ 4 * 2 ^ L + 1 := by unfold encZScaleNat; split_ifs <;> (have := hxs_getD_le 4; omega)
    have h2 : eb' ≤ encZScaleNat 4 (xs[4]?.getD 0) + 5 := by dsimp only [eb']; unfold encZAddNat; dsimp only; split_ifs <;> omega
    clear * - h1 h2 hV_ge_base; omega
  obtain ⟨m0, hm0_eq, _, hm0_r, hm0_m⟩ := exists_setMem h7d outB (N + 2 * E)
  obtain ⟨m1, hm1_eq, _, hm1_r, hm1_m⟩ := exists_setMem m0 (outB + 1) (3 * E)
  obtain ⟨m2, hm2_eq, _, hm2_r, hm2_m⟩ := exists_setMem m1 (outB + 2) ecs'
  obtain ⟨m3, hm3_eq, _, hm3_r, hm3_m⟩ := exists_setMem m2 (outB + 3) ea'
  obtain ⟨m4, hm4_eq, _, hm4_r, hm4_m⟩ := exists_setMem m3 (outB + 4) eb'
  have hm1_rh : m1.regs = h7d.regs := hm1_r.trans hm0_r
  have hm2_rh : m2.regs = h7d.regs := hm2_r.trans hm1_rh
  have hm3_rh : m3.regs = h7d.regs := hm3_r.trans hm2_rh
  have hm4_rh : m4.regs = h7d.regs := hm4_r.trans hm3_rh
  have hst0 := imp_store_step (a := .reg 13) (v := .add (.reg 2) (.mul (.const 2) (.reg 3))) (V := V) (M := M) hm0_eq
    (by simp [RExpr.eval, hh7d_r13]) (by simp [RExpr.eval, hh7d_r2, hh7d_r3])
    (by simp [RExpr.maxVal, hh7d_r13]; clear * - hlen_L hV_ge_base; omega)
    (by simp only [RExpr.maxVal, RExpr.eval, hh7d_r2, hh7d_r3]; (repeat' apply max_le); all_goals (clear * - hNE_le hV_ge_base; omega))
    (by clear * - hlen_L hM_ge; omega)
  have hst1 := imp_store_step (a := .add (.reg 13) (.const 1)) (v := .mul (.const 3) (.reg 3)) (V := V) (M := M) hm1_eq
    (by simp [RExpr.eval, hm0_r, hh7d_r13]) (by simp [RExpr.eval, hm0_r, hh7d_r3])
    (by simp only [RExpr.maxVal, RExpr.eval, hm0_r, hh7d_r13]; (repeat' apply max_le); all_goals (clear * - hlen_L hV_ge_base; omega))
    (by simp only [RExpr.maxVal, RExpr.eval, hm0_r, hh7d_r3]; (repeat' apply max_le); all_goals (clear * - hNE_le hV_ge_base; omega))
    (by clear * - hlen_L hM_ge; omega)
  have hst2 := imp_store_step (a := .add (.reg 13) (.const 2)) (v := .reg 8) (V := V) (M := M) hm2_eq
    (by simp [RExpr.eval, hm1_rh, hh7d_r13]) (by simp [RExpr.eval, hm1_rh, hh7d_r8])
    (by simp only [RExpr.maxVal, RExpr.eval, hm1_rh, hh7d_r13]; (repeat' apply max_le); all_goals (clear * - hlen_L hV_ge_base; omega))
    (by simp [RExpr.maxVal, hm1_rh, hh7d_r8, hecs_le])
    (by clear * - hlen_L hM_ge; omega)
  have hst3 := imp_store_step (a := .add (.reg 13) (.const 3)) (v := .reg 9) (V := V) (M := M) hm3_eq
    (by simp [RExpr.eval, hm2_rh, hh7d_r13]) (by simp [RExpr.eval, hm2_rh, hh7d_r9])
    (by simp only [RExpr.maxVal, RExpr.eval, hm2_rh, hh7d_r13]; (repeat' apply max_le); all_goals (clear * - hlen_L hV_ge_base; omega))
    (by simp [RExpr.maxVal, hm2_rh, hh7d_r9, hea_le])
    (by clear * - hlen_L hM_ge; omega)
  have hst4 := imp_store_step (a := .add (.reg 13) (.const 4)) (v := .reg 12) (V := V) (M := M) hm4_eq
    (by simp [RExpr.eval, hm3_rh, hh7d_r13]) (by simp [RExpr.eval, hm3_rh, hh7d_r12])
    (by simp only [RExpr.maxVal, RExpr.eval, hm3_rh, hh7d_r13]; (repeat' apply max_le); all_goals (clear * - hlen_L hV_ge_base; omega))
    (by simp [RExpr.maxVal, hm3_rh, hh7d_r12, heb_le])
    (by clear * - hlen_L hM_ge; omega)
  obtain ⟨sHdr, hsHdr_eq, _, hsHdr_m, hsHdr_s, hsHdr_u⟩ := exists_setReg m4 14 5
  have ha_r14 := imp_assign_step (dst := 14) (e := .const 5) (V := V) (M := M) hsHdr_eq rfl (by simp [RExpr.maxVal]; clear * - hV_ge_base; omega)
  have hrun_hdr : scale3StepHdrBImp.Run sS0 sHdr 320 V M :=
    (ha_h1.seq (ha_h2.seq (ha_h3.seq (ha_h4.seq (ha_h5a.seq (ha_h5b.seq (ha_h5c.seq
    (ha_h6a.seq (ha_h6b.seq (ha_h6c.seq (ha_h6d.seq (ha_h7a.seq (ha_h7b.seq (ha_h7c.seq (ha_h7d.seq
    (hst0.seq (hst1.seq (hst2.seq (hst3.seq (hst4.seq (ha_r14.seq (BImp.Run.skip _ V M)))))))))))))))))))))).mono
      (by clear * -; simp [RExpr.steps]) le_rfl le_rfl
  refine ⟨sHdr, hrun_hdr,
    fun j hj => by
      have hj' : j < outB := hj
      rw [hsHdr_m, hm4_m, memRead_memWrite_ne _ (show j ≠ outB + 4 by omega),
          hm3_m, memRead_memWrite_ne _ (show j ≠ outB + 3 by omega),
          hm2_m, memRead_memWrite_ne _ (show j ≠ outB + 2 by omega),
          hm1_m, memRead_memWrite_ne _ (show j ≠ outB + 1 by omega),
          hm0_m, memRead_memWrite_ne _ (show j ≠ outB by omega), hh7d_mem]
      exact hmem_in j hj,
    by rw [hsHdr_u 2 (by decide), hm4_rh, hh7d_r2],
    by rw [hsHdr_u 3 (by decide), hm4_rh, hh7d_r3],
    by rw [hsHdr_u 11 (by decide), hm4_rh, hh7d_r11],
    by rw [hsHdr_u 13 (by decide), hm4_rh, hh7d_r13],
    hsHdr_s,
    fun j hj => by
      have hj5 : j < 5 := hj
      rw [hsHdr_m]
      interval_cases j
      · rw [hm4_m, memRead_memWrite_ne _ (show outB + 0 ≠ outB + 4 by omega), hm3_m, memRead_memWrite_ne _ (show outB + 0 ≠ outB + 3 by omega),
            hm2_m, memRead_memWrite_ne _ (show outB + 0 ≠ outB + 2 by omega), hm1_m, memRead_memWrite_ne _ (show outB + 0 ≠ outB + 1 by omega),
            hm0_m, show outB + 0 = outB by omega, memRead_memWrite_self]; rfl
      · rw [hm4_m, memRead_memWrite_ne _ (show outB + 1 ≠ outB + 4 by omega), hm3_m, memRead_memWrite_ne _ (show outB + 1 ≠ outB + 3 by omega),
            hm2_m, memRead_memWrite_ne _ (show outB + 1 ≠ outB + 2 by omega), hm1_m, memRead_memWrite_self]; rfl
      · rw [hm4_m, memRead_memWrite_ne _ (show outB + 2 ≠ outB + 4 by omega), hm3_m, memRead_memWrite_ne _ (show outB + 2 ≠ outB + 3 by omega),
            hm2_m, memRead_memWrite_self]; rfl
      · rw [hm4_m, memRead_memWrite_ne _ (show outB + 3 ≠ outB + 4 by omega), hm3_m, memRead_memWrite_self]; rfl
      · rw [hm4_m, memRead_memWrite_self]; rfl⟩

lemma scale3StepPass2BImp_run {xs hdrList : List ℕ} {G : GridHeisInt} {s0 L V M : ℕ} {sHdr : ImpState}
    (hparse : natListToGridHeisInt? xs = some G)
    (hlen_L : xs.length ≤ L) (hxs_getD_le : ∀ (j : ℕ), xs[j]?.getD 0 ≤ 2 ^ L)
    (hV_ge_base : 20 * L + 20 * 2 ^ L + 100 ≤ V) (hM_ge : 16 * L + 10 ≤ M)
    (hhdr_len : hdrList.length = 5)
    (hsHdr_in : ∀ j < xs.length, memRead sHdr.mem j = xs[j]?.getD 0)
    (hsHdr_r2 : sHdr.regs 2 = G.N) (hsHdr_r3 : sHdr.regs 3 = G.edges.length)
    (hsHdr_r11 : sHdr.regs 11 = s0) (hsHdr_r13 : sHdr.regs 13 = xs.length) (hsHdr_r14 : sHdr.regs 14 = 5)
    (hsHdr_out : ∀ j (hj : j < hdrList.length), memRead sHdr.mem (xs.length + j) = hdrList[j]'hj) :
    let scSites := (List.range G.N).flatMap fun q =>
      [encZScaleNat 3 (xs[5 + 2 * q]?.getD 0), encZScaleNat 3 (xs[5 + 2 * q + 1]?.getD 0)]
    ∃ sL2 : ImpState,
      scale3StepPass2BImp.Run sHdr sL2 (G.N * (120 + 25) + 20) V M ∧
      (∀ j < xs.length, memRead sL2.mem j = xs[j]?.getD 0) ∧
      sL2.regs 2 = G.N ∧ sL2.regs 3 = G.edges.length ∧ sL2.regs 11 = s0 ∧
      sL2.regs 13 = xs.length ∧ sL2.regs 14 = 5 + 2 * G.N ∧
      ∀ j (hj : j < (hdrList ++ scSites).length), memRead sL2.mem (xs.length + j) = (hdrList ++ scSites)[j]'hj := by
  obtain ⟨_, hxs_len, _, _, _, _, _, _, _, _⟩ := natListToGridHeisInt?_eq_some hparse
  set N := G.N; set E := G.edges.length; set outB := xs.length
  have hNE_le : 5 + 2 * N + 3 * E ≤ L := by clear * - hxs_len hlen_L; omega
  let scSites (k : ℕ) : List ℕ := (List.range k).flatMap fun q =>
    [encZScaleNat 3 (xs[5 + 2 * q]?.getD 0), encZScaleNat 3 (xs[5 + 2 * q + 1]?.getD 0)]
  have hsc_len : ∀ k, (scSites k).length = 2 * k := fun k => by
    dsimp only [scSites]; rw [List.length_flatMap]; simp [mul_comm]
  let Inv2 (k : ℕ) (s : ImpState) : Prop :=
    (∀ j < xs.length, memRead s.mem j = xs[j]?.getD 0) ∧
    s.regs 2 = N ∧ s.regs 3 = E ∧ s.regs 11 = s0 ∧ s.regs 13 = outB ∧
    s.regs 5 = k ∧ s.regs 14 = 5 + 2 * k ∧
    ∀ j (hj : j < (hdrList ++ scSites k).length), memRead s.mem (outB + j) = (hdrList ++ scSites k)[j]'hj
  obtain ⟨sL2, hsL2_inv, hsL2_run⟩ := BImp.Run.forLoop (i := 5) (limReg := 6) (lim := .reg 2)
    (body := _) (s := sHdr) (N := N) (K := 120) (V := V) (M := M) Inv2
    (by simp [RExpr.eval, hsHdr_r2]) (by simp [RExpr.maxVal, hsHdr_r2]; clear * - hNE_le hV_ge_base; omega)
    (by clear * - hNE_le hV_ge_base; omega)
    (by refine ⟨hsHdr_in, by simp [ImpState.setReg, hsHdr_r2], by simp [ImpState.setReg, hsHdr_r3],
          by simp [ImpState.setReg, hsHdr_r11], by simp [ImpState.setReg, hsHdr_r13],
          by simp [ImpState.setReg], by simp [ImpState.setReg, hsHdr_r14],
          fun j hj => by simp only [scSites, List.range_zero, List.flatMap_nil, List.append_nil] at hj ⊢; exact hsHdr_out j hj⟩)
    (fun q hq s hinv => by
      rcases hinv with ⟨hmin, hr2, hr3, hr11, hr13, hr5, hr14, hmout⟩
      set a := 5 + 2 * q
      have ha_lt : a + 1 < xs.length := by dsimp only [a]; clear * - hxs_len hq; omega
      set ex := xs[a]?.getD 0; set ey := xs[a + 1]?.getD 0
      have hex_le : ex ≤ 2 ^ L := hxs_getD_le a
      have hey_le : ey ≤ 2 ^ L := hxs_getD_le (a + 1)
      have h3x_le : encZScaleNat 3 ex ≤ 3 * 2 ^ L + 1 := by unfold encZScaleNat; split_ifs <;> omega
      have h3y_le : encZScaleNat 3 ey ≤ 3 * 2 ^ L + 1 := by unfold encZScaleNat; split_ifs <;> omega
      obtain ⟨q1, hq1_eq, _, hq1_m, hq1_s, hq1_u⟩ := exists_setReg s 7 a
      obtain ⟨q2, hq2_eq, _, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 8 ex
      obtain ⟨q3, hq3_eq, _, hq3_m, hq3_s, hq3_u⟩ := exists_setReg q2 9 ey
      have hb1 := imp_assign_step (dst := 7) (e := .add (.const 5) (.mul (.const 2) (.reg 5))) (V := V) (M := M) hq1_eq
        (by simp [RExpr.eval, hr5, a]) (by simp only [RExpr.maxVal, RExpr.eval, hr5]; (repeat' apply max_le); all_goals (clear * - ha_lt hlen_L hV_ge_base; dsimp only [a] at ha_lt; omega))
      have hb2 := imp_assign_step (dst := 8) (e := .load (.reg 7)) (V := V) (M := M) hq2_eq
        (by simp [RExpr.eval, hq1_s, hq1_m, hmin a (by omega), ex])
        (by simp only [RExpr.maxVal, RExpr.eval, hq1_s, hq1_m, hmin a (by omega)]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - ha_lt hlen_L hex_le hV_ge_base; omega))
      have hb3 := imp_assign_step (dst := 9) (e := .load (.add (.reg 7) (.const 1))) (V := V) (M := M) hq3_eq
        (by simp [RExpr.eval, hq2_u 7 (by decide), hq1_s, hq2_m, hq1_m, hmin (a + 1) ha_lt, ey])
        (by simp only [RExpr.maxVal, RExpr.eval, hq2_u 7 (by decide), hq1_s, hq2_m, hq1_m, hmin (a + 1) ha_lt]
            (repeat' apply max_le); all_goals (change _ ≤ V; clear * - ha_lt hlen_L hey_le hV_ge_base; omega))
      obtain ⟨q4, hq4_eq, _, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 8 (encZScaleNat 3 ex)
      have hb4 : (encZScaleConstBImp 3 8 8).Run q3 q4 30 V M :=
        hq4_eq ▸ encZScaleConstBImp_run ((hq3_u 8 (by decide)).trans hq2_s) (by (repeat' apply max_le); all_goals (clear * - hex_le hV_ge_base; omega))
      obtain ⟨q5, hq5_eq, _, hq5_m, hq5_s, hq5_u⟩ := exists_setReg q4 9 (encZScaleNat 3 ey)
      have hb5 : (encZScaleConstBImp 3 9 9).Run q4 q5 30 V M :=
        hq5_eq ▸ encZScaleConstBImp_run ((hq4_u 9 (by decide)).trans hq3_s) (by (repeat' apply max_le); all_goals (clear * - hey_le hV_ge_base; omega))
      have hq5_unt : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 9 → q5.regs r = s.regs r := fun r h7 h8 h9 =>
        (hq5_u r h9).trans ((hq4_u r h8).trans ((hq3_u r h9).trans ((hq2_u r h8).trans (hq1_u r h7))))
      have hq5_r8 : q5.regs 8 = encZScaleNat 3 ex := (hq5_u 8 (by decide)).trans hq4_s
      have hq5_mem : q5.mem = s.mem := hq5_m.trans (hq4_m.trans (hq3_m.trans (hq2_m.trans hq1_m)))
      set pos := outB + (5 + 2 * q)
      have h13_14 : q5.regs 13 = outB ∧ q5.regs 14 = 5 + 2 * q :=
        ⟨(hq5_unt 13 (by decide) (by decide) (by decide)).trans hr13,
         (hq5_unt 14 (by decide) (by decide) (by decide)).trans hr14⟩
      obtain ⟨q6, hq6_eq, _, hq6_r, hq6_m⟩ := exists_setMem q5 pos (encZScaleNat 3 ex)
      obtain ⟨q7, hq7_eq, _, hq7_r, hq7_m⟩ := exists_setMem q6 (pos + 1) (encZScaleNat 3 ey)
      have hb6 := imp_store_step (a := .add (.reg 13) (.reg 14)) (v := .reg 8) (V := V) (M := M) hq6_eq
        (by simp [RExpr.eval, h13_14.1, h13_14.2, pos]) (by simp [RExpr.eval, hq5_r8])
        (by simp only [RExpr.maxVal, RExpr.eval, h13_14.1, h13_14.2]; (repeat' apply max_le); all_goals (clear * - hlen_L hNE_le hq hV_ge_base; omega))
        (by simp [RExpr.maxVal, hq5_r8]; clear * - h3x_le hV_ge_base; omega)
        (by dsimp only [pos, outB]; clear * - hlen_L hNE_le hq hM_ge; omega)
      have hb7 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 1)) (v := .reg 9) (V := V) (M := M) hq7_eq
        (by simp [RExpr.eval, hq6_r, h13_14.1, h13_14.2, pos]) (by simp [RExpr.eval, hq6_r, hq5_s])
        (by simp only [RExpr.maxVal, RExpr.eval, hq6_r, h13_14.1, h13_14.2]; (repeat' apply max_le); all_goals (clear * - hlen_L hNE_le hq hV_ge_base; omega))
        (by simp [RExpr.maxVal, hq6_r, hq5_s]; clear * - h3y_le hV_ge_base; omega)
        (by dsimp only [pos, outB]; clear * - hlen_L hNE_le hq hM_ge; omega)
      obtain ⟨q8, hq8_eq, _, hq8_m, hq8_s, hq8_u⟩ := exists_setReg q7 14 (5 + 2 * q + 2)
      have hb8 := imp_assign_step (dst := 14) (e := .add (.reg 14) (.const 2)) (V := V) (M := M) hq8_eq
        (by simp [RExpr.eval, hq7_r, hq6_r, h13_14.2])
        (by simp only [RExpr.maxVal, RExpr.eval, hq7_r, hq6_r, h13_14.2]; (repeat' apply max_le); all_goals (clear * - hNE_le hq hV_ge_base; omega))
      have hsc_step : hdrList ++ scSites (q + 1) = (hdrList ++ scSites q) ++ [encZScaleNat 3 ex, encZScaleNat 3 ey] := by
        simp only [scSites, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, a, ex, ey]
      refine ⟨q8, (hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq (hb6.seq (hb7.seq (hb8.seq (BImp.Run.skip _ V M))))))))).mono
        (by clear * -; simp [RExpr.steps]) le_rfl le_rfl,
        fun j hj => by
          have hpos_ge : xs.length ≤ pos := by dsimp only [pos, outB]; omega
          simp only [ImpState.setReg]; rw [hq8_m, hq7_m, memRead_memWrite_ne _ (show j ≠ pos + 1 by omega),
            hq6_m, memRead_memWrite_ne _ (show j ≠ pos by omega), hq5_mem]; exact hmin j hj,
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (2 : Fin 16) ≠ 5)]; rw [hq8_u 2 (by decide), hq7_r, hq6_r]; exact (hq5_unt 2 (by decide) (by decide) (by decide)).trans hr2,
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (3 : Fin 16) ≠ 5)]; rw [hq8_u 3 (by decide), hq7_r, hq6_r]; exact (hq5_unt 3 (by decide) (by decide) (by decide)).trans hr3,
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (11 : Fin 16) ≠ 5)]; rw [hq8_u 11 (by decide), hq7_r, hq6_r]; exact (hq5_unt 11 (by decide) (by decide) (by decide)).trans hr11,
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 5)]; rw [hq8_u 13 (by decide), hq7_r, hq6_r]; exact h13_14.1,
        by simp [ImpState.setReg],
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 5)]; rw [hq8_s]; omega,
        fun j hj => by
          simp only [ImpState.setReg]; rw [hq8_m, hq7_m, hq6_m]
          have hlen_p : (hdrList ++ scSites q).length = 5 + 2 * q := by simp [hhdr_len, hsc_len]
          have hpos_eq : pos = outB + (5 + 2 * q) := rfl
          by_cases hj1 : j < 5 + 2 * q
          · rw [memRead_memWrite_ne _ (show outB + j ≠ pos + 1 by omega),
                memRead_memWrite_ne _ (show outB + j ≠ pos by omega), hq5_mem, hmout j (by omega)]
            simp only [hsc_step, List.getElem_append_left (by omega : j < (hdrList ++ scSites q).length)]
          · have hj2 : j = 5 + 2 * q ∨ j = 5 + 2 * q + 1 := by
              rw [hsc_step, List.length_append, hlen_p] at hj; simp at hj; clear * - hj hj1; omega
            rcases hj2 with rfl | rfl
            · rw [memRead_memWrite_ne _ (show outB + (5 + 2 * q) ≠ pos + 1 by omega),
                  show outB + (5 + 2 * q) = pos by omega, memRead_memWrite_self]
              simp only [hsc_step, List.getElem_append_right (by omega : (hdrList ++ scSites q).length ≤ 5 + 2 * q), hlen_p, Nat.sub_self, List.getElem_cons_zero]
            · rw [show outB + (5 + 2 * q + 1) = pos + 1 by omega, memRead_memWrite_self]
              simp only [hsc_step, List.getElem_append_right (by omega : (hdrList ++ scSites q).length ≤ 5 + 2 * q + 1), hlen_p,
                show 5 + 2 * q + 1 - (5 + 2 * q) = 1 by omega, List.getElem_cons_succ, List.getElem_cons_zero]⟩)
  exact ⟨sL2, hsL2_run.mono (by simp [RExpr.steps]; omega) le_rfl le_rfl,
    hsL2_inv.1, hsL2_inv.2.1, hsL2_inv.2.2.1, hsL2_inv.2.2.2.1,
    hsL2_inv.2.2.2.2.1, hsL2_inv.2.2.2.2.2.2.1, hsL2_inv.2.2.2.2.2.2.2⟩

lemma scale3StepPass3BImp_run {xs pref2 : List ℕ} {G : GridHeisInt} {s0 L V M : ℕ} {sL2 : ImpState}
    (hparse : natListToGridHeisInt? xs = some G)
    (hlen_L : xs.length ≤ L) (hxs_getD_le : ∀ (j : ℕ), xs[j]?.getD 0 ≤ 2 ^ L)
    (hV_ge_base : 20 * L + 20 * 2 ^ L + 100 ≤ V) (hM_ge : 16 * L + 10 ≤ M)
    (hpref2_len : pref2.length = 5 + 2 * G.N)
    (hsL2_in : ∀ j < xs.length, memRead sL2.mem j = xs[j]?.getD 0)
    (hsL2_r2 : sL2.regs 2 = G.N) (hsL2_r3 : sL2.regs 3 = G.edges.length)
    (hsL2_r11 : sL2.regs 11 = s0) (hsL2_r13 : sL2.regs 13 = xs.length)
    (hsL2_r14 : sL2.regs 14 = 5 + 2 * G.N)
    (hsL2_out : ∀ j (hj : j < pref2.length), memRead sL2.mem (xs.length + j) = pref2[j]'hj) :
    let dmSites := (List.range G.edges.length).flatMap fun j =>
      let base := 5 + 2 * G.N + 3 * j
      let u := xs[base]?.getD 0; let v := xs[base + 1]?.getD 0
      let exu := xs[5 + 2 * u]?.getD 0; let eyu := xs[5 + 2 * u + 1]?.getD 0
      let exv := xs[5 + 2 * v]?.getD 0; let eyv := xs[5 + 2 * v + 1]?.getD 0
      [encZAddNat (encZScaleNat 2 exu) exv, encZAddNat (encZScaleNat 2 eyu) eyv,
       encZAddNat exu (encZScaleNat 2 exv), encZAddNat eyu (encZScaleNat 2 eyv)]
    ∃ sL3 : ImpState,
      scale3StepPass3BImp.Run sL2 sL3 (G.edges.length * (460 + 25) + 20) V M ∧
      (∀ j < xs.length, memRead sL3.mem j = xs[j]?.getD 0) ∧
      sL3.regs 2 = G.N ∧ sL3.regs 3 = G.edges.length ∧ sL3.regs 11 = s0 ∧
      sL3.regs 13 = xs.length ∧ sL3.regs 14 = 5 + 2 * G.N + 4 * G.edges.length ∧
      ∀ j (hj : j < (pref2 ++ dmSites).length), memRead sL3.mem (xs.length + j) = (pref2 ++ dmSites)[j]'hj := by
  obtain ⟨_, hxs_len, _, _, _, _, _, _, hG_edges, hG_ok⟩ := natListToGridHeisInt?_eq_some hparse
  set N := G.N; set E := G.edges.length; set outB := xs.length
  have hNE_le : 5 + 2 * N + 3 * E ≤ L := by clear * - hxs_len hlen_L; omega
  let dmSites (k : ℕ) : List ℕ := (List.range k).flatMap fun j =>
    let base := 5 + 2 * N + 3 * j
    let u := xs[base]?.getD 0; let v := xs[base + 1]?.getD 0
    let exu := xs[5 + 2 * u]?.getD 0; let eyu := xs[5 + 2 * u + 1]?.getD 0
    let exv := xs[5 + 2 * v]?.getD 0; let eyv := xs[5 + 2 * v + 1]?.getD 0
    [encZAddNat (encZScaleNat 2 exu) exv, encZAddNat (encZScaleNat 2 eyu) eyv,
     encZAddNat exu (encZScaleNat 2 exv), encZAddNat eyu (encZScaleNat 2 eyv)]
  have hdm_len : ∀ k, (dmSites k).length = 4 * k := fun k => by
    dsimp only [dmSites]; rw [List.length_flatMap]; simp [mul_comm]
  let Inv3 (k : ℕ) (s : ImpState) : Prop :=
    (∀ j < xs.length, memRead s.mem j = xs[j]?.getD 0) ∧
    s.regs 2 = N ∧ s.regs 3 = E ∧ s.regs 11 = s0 ∧ s.regs 13 = outB ∧
    s.regs 5 = k ∧ s.regs 14 = 5 + 2 * N + 4 * k ∧
    ∀ j (hj : j < (pref2 ++ dmSites k).length), memRead s.mem (outB + j) = (pref2 ++ dmSites k)[j]'hj
  obtain ⟨sL3, hsL3_inv, hsL3_run⟩ := BImp.Run.forLoop (i := 5) (limReg := 6) (lim := .reg 3)
    (body := _) (s := sL2) (N := E) (K := 460) (V := V) (M := M) Inv3
    (by simp [RExpr.eval, hsL2_r3]) (by simp [RExpr.maxVal, hsL2_r3]; clear * - hNE_le hV_ge_base; omega)
    (by clear * - hNE_le hV_ge_base; omega)
    (by refine ⟨hsL2_in, by simp [ImpState.setReg, hsL2_r2], by simp [ImpState.setReg, hsL2_r3],
          by simp [ImpState.setReg, hsL2_r11], by simp [ImpState.setReg, hsL2_r13],
          by simp [ImpState.setReg], by simp [ImpState.setReg, hsL2_r14],
          fun j hj => by simp only [dmSites, List.range_zero, List.flatMap_nil, List.append_nil] at hj ⊢; exact hsL2_out j hj⟩)
    (fun k hk s hinv => by
      rcases hinv with ⟨hmin, hr2, hr3, hr11, hr13, hr5, hr14, hmout⟩
      set base := 5 + 2 * N + 3 * k
      have hbase_lt : base + 1 < xs.length := by dsimp only [base]; clear * - hxs_len hk; omega
      set u := xs[base]?.getD 0; set v := xs[base + 1]?.getD 0
      have huv_ok : u < v ∧ v < N := by
        have he_mem : (u, v, decZ (xs[base + 2]?.getD 0)) ∈ G.edges := by
          rw [hG_edges]; exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
        exact hG_ok _ he_mem
      have hu_lt : 5 + 2 * u + 1 < xs.length := by clear * - huv_ok hxs_len; omega
      have hv_lt : 5 + 2 * v + 1 < xs.length := by clear * - huv_ok hxs_len; omega
      set exu := xs[5 + 2 * u]?.getD 0; set eyu := xs[5 + 2 * u + 1]?.getD 0
      set exv := xs[5 + 2 * v]?.getD 0; set eyv := xs[5 + 2 * v + 1]?.getD 0
      have hexu_le := hxs_getD_le (5 + 2 * u); have heyu_le := hxs_getD_le (5 + 2 * u + 1)
      have hexv_le := hxs_getD_le (5 + 2 * v); have heyv_le := hxs_getD_le (5 + 2 * v + 1)
      set ax := encZAddNat (encZScaleNat 2 exu) exv; set ay := encZAddNat (encZScaleNat 2 eyu) eyv
      set bx := encZAddNat exu (encZScaleNat 2 exv); set by_ := encZAddNat eyu (encZScaleNat 2 eyv)
      have hsc2_le : ∀ x ≤ 2 ^ L, encZScaleNat 2 x ≤ 2 * 2 ^ L + 1 := fun x hx => by unfold encZScaleNat; split_ifs <;> omega
      have hadd_le : ∀ a b, encZAddNat a b ≤ a + b + 2 := fun a b => by unfold encZAddNat; dsimp only; split_ifs <;> omega
      have hax_le : ax ≤ 3 * 2 ^ L + 3 := le_trans (hadd_le _ _) (by have := hsc2_le exu hexu_le; clear * - this hexv_le; omega)
      have hay_le : ay ≤ 3 * 2 ^ L + 3 := le_trans (hadd_le _ _) (by have := hsc2_le eyu heyu_le; clear * - this heyv_le; omega)
      have hbx_le : bx ≤ 3 * 2 ^ L + 3 := le_trans (hadd_le _ _) (by have := hsc2_le exv hexv_le; clear * - this hexu_le; omega)
      have hby_le : by_ ≤ 3 * 2 ^ L + 3 := le_trans (hadd_le _ _) (by have := hsc2_le eyv heyv_le; clear * - this heyu_le; omega)
      obtain ⟨q1, hq1_eq, _, hq1_m, hq1_s, hq1_u⟩ := exists_setReg s 7 base
      obtain ⟨q2, hq2_eq, _, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 8 u
      obtain ⟨q3, hq3_eq, _, hq3_m, hq3_s, hq3_u⟩ := exists_setReg q2 9 v
      have hb1 := imp_assign_step (dst := 7) (e := .add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))) (V := V) (M := M) hq1_eq
        (by simp [RExpr.eval, hr2, hr5, base]; omega)
        (by simp only [RExpr.maxVal, RExpr.eval, hr2, hr5]; (repeat' apply max_le); all_goals (clear * - hbase_lt hlen_L hV_ge_base; dsimp only [base] at hbase_lt; omega))
      have hb2 := imp_assign_step (dst := 8) (e := .load (.reg 7)) (V := V) (M := M) hq2_eq
        (by simp [RExpr.eval, hq1_s, hq1_m, hmin base (by omega), u])
        (by simp only [RExpr.maxVal, RExpr.eval, hq1_s, hq1_m, hmin base (by omega)]; have := hxs_getD_le base; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hbase_lt hlen_L this hV_ge_base; omega))
      have hb3 := imp_assign_step (dst := 9) (e := .load (.add (.reg 7) (.const 1))) (V := V) (M := M) hq3_eq
        (by simp [RExpr.eval, hq2_u 7 (by decide), hq1_s, hq2_m, hq1_m, hmin (base + 1) hbase_lt, v])
        (by simp only [RExpr.maxVal, RExpr.eval, hq2_u 7 (by decide), hq1_s, hq2_m, hq1_m, hmin (base + 1) hbase_lt]
            have := hxs_getD_le (base + 1); (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hbase_lt hlen_L this hV_ge_base; omega))
      have hq3_r8 : q3.regs 8 = u := (hq3_u 8 (by decide)).trans hq2_s
      have hq3_mem : q3.mem = s.mem := hq3_m.trans (hq2_m.trans hq1_m)
      obtain ⟨q4, hq4_eq, _, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 7 exu
      obtain ⟨q5, hq5_eq, _, hq5_m, hq5_s, hq5_u⟩ := exists_setReg q4 10 exv
      have hb4 := imp_assign_step (dst := 7) (e := .load (.add (.const 5) (.mul (.const 2) (.reg 8)))) (V := V) (M := M) hq4_eq
        (by simp [RExpr.eval, hq3_r8, hq3_mem, hmin (5 + 2 * u) (by omega), exu])
        (by simp only [RExpr.maxVal, RExpr.eval, hq3_r8, hq3_mem, hmin (5 + 2 * u) (by omega)]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hu_lt hlen_L hexu_le hV_ge_base; omega))
      have hb5 := imp_assign_step (dst := 10) (e := .load (.add (.const 5) (.mul (.const 2) (.reg 9)))) (V := V) (M := M) hq5_eq
        (by simp [RExpr.eval, hq4_u 9 (by decide), hq3_s, hq4_m, hq3_mem, hmin (5 + 2 * v) (by omega), exv])
        (by simp only [RExpr.maxVal, RExpr.eval, hq4_u 9 (by decide), hq3_s, hq4_m, hq3_mem, hmin (5 + 2 * v) (by omega)]
            (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hv_lt hlen_L hexv_le hV_ge_base; omega))
      obtain ⟨q6, hq6_eq, _, hq6_m, hq6_s, hq6_u⟩ := exists_setReg q5 12 (encZScaleNat 2 exu)
      have hb6 : (encZScaleConstBImp 2 7 12).Run q5 q6 30 V M :=
        hq6_eq ▸ encZScaleConstBImp_run ((hq5_u 7 (by decide)).trans hq4_s) (by (repeat' apply max_le); all_goals (clear * - hexu_le hV_ge_base; omega))
      obtain ⟨q7, hq7_eq, _, hq7_m, hq7_s, hq7_u⟩ := exists_setReg q6 12 ax
      have hb7 : (encZAddBImp 12 10 12).Run q6 q7 50 V M :=
        hq7_eq ▸ encZAddBImp_run hq6_s ((hq6_u 10 (by decide)).trans hq5_s)
          (by have := hsc2_le exu hexu_le; clear * - this hexv_le hV_ge_base; omega)
      obtain ⟨q8, hq8_eq, _, hq8_m, hq8_s, hq8_u⟩ := exists_setReg q7 15 (encZScaleNat 2 exv)
      have hb8 : (encZScaleConstBImp 2 10 15).Run q7 q8 30 V M :=
        hq8_eq ▸ encZScaleConstBImp_run ((hq7_u 10 (by decide)).trans ((hq6_u 10 (by decide)).trans hq5_s))
          (by (repeat' apply max_le); all_goals (clear * - hexv_le hV_ge_base; omega))
      obtain ⟨q9, hq9_eq, _, hq9_m, hq9_s, hq9_u⟩ := exists_setReg q8 15 bx
      have hb9 : (encZAddBImp 7 15 15).Run q8 q9 50 V M :=
        hq9_eq ▸ encZAddBImp_run ((hq8_u 7 (by decide)).trans ((hq7_u 7 (by decide)).trans ((hq6_u 7 (by decide)).trans ((hq5_u 7 (by decide)).trans hq4_s))))
          hq8_s (by have := hsc2_le exv hexv_le; clear * - this hexu_le hV_ge_base; omega)
      have hq9_unt : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 12 → r ≠ 15 → q9.regs r = s.regs r :=
        fun r h7 h8 h9 h10 h12 h15 =>
          (hq9_u r h15).trans ((hq8_u r h15).trans ((hq7_u r h12).trans ((hq6_u r h12).trans
            ((hq5_u r h10).trans ((hq4_u r h7).trans ((hq3_u r h9).trans ((hq2_u r h8).trans (hq1_u r h7))))))))
      have hq9_r8 : q9.regs 8 = u := (hq9_u 8 (by decide)).trans ((hq8_u 8 (by decide)).trans ((hq7_u 8 (by decide)).trans ((hq6_u 8 (by decide)).trans ((hq5_u 8 (by decide)).trans ((hq4_u 8 (by decide)).trans hq3_r8)))))
      have hq9_r9 : q9.regs 9 = v := (hq9_u 9 (by decide)).trans ((hq8_u 9 (by decide)).trans ((hq7_u 9 (by decide)).trans ((hq6_u 9 (by decide)).trans ((hq5_u 9 (by decide)).trans ((hq4_u 9 (by decide)).trans hq3_s)))))
      have hq9_r12 : q9.regs 12 = ax := (hq9_u 12 (by decide)).trans ((hq8_u 12 (by decide)).trans hq7_s)
      have hq9_mem : q9.mem = s.mem := hq9_m.trans (hq8_m.trans (hq7_m.trans (hq6_m.trans (hq5_m.trans (hq4_m.trans hq3_mem)))))
      set pos := outB + (5 + 2 * N + 4 * k)
      have h13_14 : q9.regs 13 = outB ∧ q9.regs 14 = 5 + 2 * N + 4 * k :=
        ⟨(hq9_unt 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr13,
         (hq9_unt 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr14⟩
      obtain ⟨q10, hq10_eq, _, hq10_r, hq10_m⟩ := exists_setMem q9 pos ax
      obtain ⟨q11, hq11_eq, _, hq11_r, hq11_m⟩ := exists_setMem q10 (pos + 2) bx
      have hb10 := imp_store_step (a := .add (.reg 13) (.reg 14)) (v := .reg 12) (V := V) (M := M) hq10_eq
        (by simp [RExpr.eval, h13_14.1, h13_14.2, pos]) (by simp [RExpr.eval, hq9_r12])
        (by simp only [RExpr.maxVal, RExpr.eval, h13_14.1, h13_14.2]; (repeat' apply max_le); all_goals (clear * - hlen_L hNE_le hk hV_ge_base; omega))
        (by simp [RExpr.maxVal, hq9_r12]; clear * - hax_le hV_ge_base; omega)
        (by dsimp only [pos, outB]; clear * - hlen_L hNE_le hk hM_ge; omega)
      have hb11 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 2)) (v := .reg 15) (V := V) (M := M) hq11_eq
        (by simp [RExpr.eval, hq10_r, h13_14.1, h13_14.2, pos]) (by simp [RExpr.eval, hq10_r, hq9_s])
        (by simp only [RExpr.maxVal, RExpr.eval, hq10_r, h13_14.1, h13_14.2]; (repeat' apply max_le); all_goals (clear * - hlen_L hNE_le hk hV_ge_base; omega))
        (by simp [RExpr.maxVal, hq10_r, hq9_s]; clear * - hbx_le hV_ge_base; omega)
        (by dsimp only [pos, outB]; clear * - hlen_L hNE_le hk hM_ge; omega)
      have hq11_r' : q11.regs = q9.regs := hq11_r.trans hq10_r
      have hpos_ge : xs.length ≤ pos := by dsimp only [pos, outB]; omega
      have hq11_in : ∀ j < xs.length, memRead q11.mem j = xs[j]?.getD 0 := fun j hj => by
        rw [hq11_m, memRead_memWrite_ne _ (show j ≠ pos + 2 by omega),
            hq10_m, memRead_memWrite_ne _ (show j ≠ pos by omega), hq9_mem]; exact hmin j hj
      obtain ⟨q12, hq12_eq, _, hq12_m, hq12_s, hq12_u⟩ := exists_setReg q11 7 eyu
      obtain ⟨q13, hq13_eq, _, hq13_m, hq13_s, hq13_u⟩ := exists_setReg q12 10 eyv
      have hb12 := imp_assign_step (dst := 7) (e := .load (.add (.const 6) (.mul (.const 2) (.reg 8)))) (V := V) (M := M) hq12_eq
        (by simp only [RExpr.eval, hq11_r', hq9_r8, show 6 + 2 * u = 5 + 2 * u + 1 by omega]; exact hq11_in (5 + 2 * u + 1) hu_lt)
        (by simp only [RExpr.maxVal, RExpr.eval, hq11_r', hq9_r8, show 6 + 2 * u = 5 + 2 * u + 1 by omega, hq11_in (5 + 2 * u + 1) hu_lt]
            (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hu_lt hlen_L heyu_le hV_ge_base; omega))
      have hb13 := imp_assign_step (dst := 10) (e := .load (.add (.const 6) (.mul (.const 2) (.reg 9)))) (V := V) (M := M) hq13_eq
        (by simp only [RExpr.eval, hq12_u 9 (by decide), hq11_r', hq9_r9, hq12_m, show 6 + 2 * v = 5 + 2 * v + 1 by omega]; exact hq11_in (5 + 2 * v + 1) hv_lt)
        (by simp only [RExpr.maxVal, RExpr.eval, hq12_u 9 (by decide), hq11_r', hq9_r9, hq12_m, show 6 + 2 * v = 5 + 2 * v + 1 by omega, hq11_in (5 + 2 * v + 1) hv_lt]
            (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hv_lt hlen_L heyv_le hV_ge_base; omega))
      obtain ⟨q14, hq14_eq, _, hq14_m, hq14_s, hq14_u⟩ := exists_setReg q13 12 (encZScaleNat 2 eyu)
      have hb14 : (encZScaleConstBImp 2 7 12).Run q13 q14 30 V M :=
        hq14_eq ▸ encZScaleConstBImp_run ((hq13_u 7 (by decide)).trans hq12_s) (by (repeat' apply max_le); all_goals (clear * - heyu_le hV_ge_base; omega))
      obtain ⟨q15, hq15_eq, _, hq15_m, hq15_s, hq15_u⟩ := exists_setReg q14 12 ay
      have hb15 : (encZAddBImp 12 10 12).Run q14 q15 50 V M :=
        hq15_eq ▸ encZAddBImp_run hq14_s ((hq14_u 10 (by decide)).trans hq13_s)
          (by have := hsc2_le eyu heyu_le; clear * - this heyv_le hV_ge_base; omega)
      obtain ⟨q16, hq16_eq, _, hq16_m, hq16_s, hq16_u⟩ := exists_setReg q15 15 (encZScaleNat 2 eyv)
      have hb16 : (encZScaleConstBImp 2 10 15).Run q15 q16 30 V M :=
        hq16_eq ▸ encZScaleConstBImp_run ((hq15_u 10 (by decide)).trans ((hq14_u 10 (by decide)).trans hq13_s))
          (by (repeat' apply max_le); all_goals (clear * - heyv_le hV_ge_base; omega))
      obtain ⟨q17, hq17_eq, _, hq17_m, hq17_s, hq17_u⟩ := exists_setReg q16 15 by_
      have hb17 : (encZAddBImp 7 15 15).Run q16 q17 50 V M :=
        hq17_eq ▸ encZAddBImp_run ((hq16_u 7 (by decide)).trans ((hq15_u 7 (by decide)).trans ((hq14_u 7 (by decide)).trans ((hq13_u 7 (by decide)).trans hq12_s))))
          hq16_s (by have := hsc2_le eyv heyv_le; clear * - this heyu_le hV_ge_base; omega)
      have hq17_unt : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 12 → r ≠ 15 → q17.regs r = s.regs r :=
        fun r h7 h8 h9 h10 h12 h15 =>
          (hq17_u r h15).trans ((hq16_u r h15).trans ((hq15_u r h12).trans ((hq14_u r h12).trans
            ((hq13_u r h10).trans ((hq12_u r h7).trans (by rw [hq11_r']; exact hq9_unt r h7 h8 h9 h10 h12 h15))))))
      have hq17_r12 : q17.regs 12 = ay := (hq17_u 12 (by decide)).trans ((hq16_u 12 (by decide)).trans hq15_s)
      have hq17_mem : q17.mem = q11.mem := hq17_m.trans (hq16_m.trans (hq15_m.trans (hq14_m.trans (hq13_m.trans hq12_m))))
      have h13_14' : q17.regs 13 = outB ∧ q17.regs 14 = 5 + 2 * N + 4 * k :=
        ⟨(hq17_unt 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr13,
         (hq17_unt 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr14⟩
      obtain ⟨q18, hq18_eq, _, hq18_r, hq18_m⟩ := exists_setMem q17 (pos + 1) ay
      obtain ⟨q19, hq19_eq, _, hq19_r, hq19_m⟩ := exists_setMem q18 (pos + 3) by_
      have hb18 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 1)) (v := .reg 12) (V := V) (M := M) hq18_eq
        (by simp [RExpr.eval, h13_14'.1, h13_14'.2, pos]) (by simp [RExpr.eval, hq17_r12])
        (by simp only [RExpr.maxVal, RExpr.eval, h13_14'.1, h13_14'.2]; (repeat' apply max_le); all_goals (clear * - hlen_L hNE_le hk hV_ge_base; omega))
        (by simp [RExpr.maxVal, hq17_r12]; clear * - hay_le hV_ge_base; omega)
        (by dsimp only [pos, outB]; clear * - hlen_L hNE_le hk hM_ge; omega)
      have hb19 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 3)) (v := .reg 15) (V := V) (M := M) hq19_eq
        (by simp [RExpr.eval, hq18_r, h13_14'.1, h13_14'.2, pos]) (by simp [RExpr.eval, hq18_r, hq17_s])
        (by simp only [RExpr.maxVal, RExpr.eval, hq18_r, h13_14'.1, h13_14'.2]; (repeat' apply max_le); all_goals (clear * - hlen_L hNE_le hk hV_ge_base; omega))
        (by simp [RExpr.maxVal, hq18_r, hq17_s]; clear * - hby_le hV_ge_base; omega)
        (by dsimp only [pos, outB]; clear * - hlen_L hNE_le hk hM_ge; omega)
      obtain ⟨q20, hq20_eq, _, hq20_m, hq20_s, hq20_u⟩ := exists_setReg q19 14 (5 + 2 * N + 4 * k + 4)
      have hb20 := imp_assign_step (dst := 14) (e := .add (.reg 14) (.const 4)) (V := V) (M := M) hq20_eq
        (by simp [RExpr.eval, hq19_r, hq18_r, h13_14'.2])
        (by simp only [RExpr.maxVal, RExpr.eval, hq19_r, hq18_r, h13_14'.2]; (repeat' apply max_le); all_goals (clear * - hNE_le hk hV_ge_base; omega))
      have hdm_step : pref2 ++ dmSites (k + 1) = (pref2 ++ dmSites k) ++ [ax, ay, bx, by_] := by
        simp only [dmSites, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
          base, u, v, exu, eyu, exv, eyv, ax, ay, bx, by_]
      refine ⟨q20,
        (hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq (hb6.seq (hb7.seq (hb8.seq (hb9.seq (hb10.seq
        (hb11.seq (hb12.seq (hb13.seq (hb14.seq (hb15.seq (hb16.seq (hb17.seq (hb18.seq (hb19.seq
        (hb20.seq (BImp.Run.skip _ V M))))))))))))))))))))).mono (by clear * -; simp [RExpr.steps]) le_rfl le_rfl,
        fun j hj => by
          simp only [ImpState.setReg]; rw [hq20_m, hq19_m, memRead_memWrite_ne _ (show j ≠ pos + 3 by omega),
            hq18_m, memRead_memWrite_ne _ (show j ≠ pos + 1 by omega), hq17_mem]; exact hq11_in j hj,
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (2 : Fin 16) ≠ 5)]; rw [hq20_u 2 (by decide), hq19_r, hq18_r]; exact (hq17_unt 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr2,
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (3 : Fin 16) ≠ 5)]; rw [hq20_u 3 (by decide), hq19_r, hq18_r]; exact (hq17_unt 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr3,
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (11 : Fin 16) ≠ 5)]; rw [hq20_u 11 (by decide), hq19_r, hq18_r]; exact (hq17_unt 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr11,
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 5)]; rw [hq20_u 13 (by decide), hq19_r, hq18_r]; exact h13_14'.1,
        by simp [ImpState.setReg],
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 5)]; rw [hq20_s]; omega,
        fun j hj => by
          simp only [ImpState.setReg]; rw [hq20_m, hq19_m, hq18_m]
          have hlen_p : (pref2 ++ dmSites k).length = 5 + 2 * N + 4 * k := by simp [hpref2_len, hdm_len]
          have hpos_eq : pos = outB + (5 + 2 * N + 4 * k) := rfl
          by_cases hj1 : j < 5 + 2 * N + 4 * k
          · rw [memRead_memWrite_ne _ (show outB + j ≠ pos + 3 by omega),
                memRead_memWrite_ne _ (show outB + j ≠ pos + 1 by omega), hq17_mem,
                hq11_m, memRead_memWrite_ne _ (show outB + j ≠ pos + 2 by omega),
                hq10_m, memRead_memWrite_ne _ (show outB + j ≠ pos by omega), hq9_mem,
                hmout j (by omega)]
            simp only [hdm_step, List.getElem_append_left (by omega : j < (pref2 ++ dmSites k).length)]
          · have hj4 : j - (5 + 2 * N + 4 * k) < 4 := by
              rw [hdm_step, List.length_append, hlen_p] at hj; simp at hj; clear * - hj hj1; omega
            obtain ⟨d, hd4, rfl⟩ : ∃ d < 4, j = 5 + 2 * N + 4 * k + d :=
              ⟨j - (5 + 2 * N + 4 * k), hj4, by clear * - hj1; omega⟩
            simp only [hdm_step, List.getElem_append_right (by omega : (pref2 ++ dmSites k).length ≤ 5 + 2 * N + 4 * k + d), hlen_p,
              show 5 + 2 * N + 4 * k + d - (5 + 2 * N + 4 * k) = d by omega]
            interval_cases d
            · rw [show outB + (5 + 2 * N + 4 * k + 0) = pos by omega,
                  memRead_memWrite_ne _ (show pos ≠ pos + 3 by omega), memRead_memWrite_ne _ (show pos ≠ pos + 1 by omega), hq17_mem,
                  hq11_m, memRead_memWrite_ne _ (show pos ≠ pos + 2 by omega), hq10_m, memRead_memWrite_self]; rfl
            · rw [show outB + (5 + 2 * N + 4 * k + 1) = pos + 1 by omega,
                  memRead_memWrite_ne _ (show pos + 1 ≠ pos + 3 by omega), memRead_memWrite_self]; rfl
            · rw [show outB + (5 + 2 * N + 4 * k + 2) = pos + 2 by omega,
                  memRead_memWrite_ne _ (show pos + 2 ≠ pos + 3 by omega), memRead_memWrite_ne _ (show pos + 2 ≠ pos + 1 by omega), hq17_mem,
                  hq11_m, memRead_memWrite_self]; rfl
            · rw [show outB + (5 + 2 * N + 4 * k + 3) = pos + 3 by omega,
                  memRead_memWrite_self]; rfl⟩)
  exact ⟨sL3, hsL3_run.mono (by simp [RExpr.steps]; omega) le_rfl le_rfl,
    hsL3_inv.1, hsL3_inv.2.1, hsL3_inv.2.2.1, hsL3_inv.2.2.2.1,
    hsL3_inv.2.2.2.2.1, hsL3_inv.2.2.2.2.2.2.1, hsL3_inv.2.2.2.2.2.2.2⟩

lemma scale3StepPass4BImp_run {xs pref3 : List ℕ} {G : GridHeisInt} {s0 L V M : ℕ} {p4c : ImpState}
    (hparse : natListToGridHeisInt? xs = some G)
    (hlen_L : xs.length ≤ L) (hxs_getD_le : ∀ (j : ℕ), xs[j]?.getD 0 ≤ 2 ^ L)
    (hV_ge_base : 20 * L + 20 * 2 ^ L + 100 ≤ V)
    (hV_big : 100 * (s0 * s0 * (G.edges.length + 1)) + 100 * (s0 * 2 ^ L) + 100 * (L + 1) * 2 ^ (2 * L) + 1000 ≤ V)
    (hs0_le_s0sq : s0 ≤ s0 * s0) (hs0sq_le_E : s0 * s0 ≤ s0 * s0 * (G.edges.length + 1))
    (hM_ge : 16 * L + 10 ≤ M)
    (hpref3_len : pref3.length = 5 + 2 * G.N + 4 * G.edges.length)
    (hp4c_in : ∀ j < xs.length, memRead p4c.mem j = xs[j]?.getD 0)
    (hp4c_r2 : p4c.regs 2 = G.N) (hp4c_r3 : p4c.regs 3 = G.edges.length)
    (hp4c_r12 : p4c.regs 12 = 4 * s0) (hp4c_r15 : p4c.regs 15 = 4 * (s0 * s0))
    (hp4c_r13 : p4c.regs 13 = xs.length) (hp4c_r14 : p4c.regs 14 = 5 + 2 * G.N + 4 * G.edges.length)
    (hp4c_out : ∀ j (hj : j < pref3.length), memRead p4c.mem (xs.length + j) = pref3[j]'hj) :
    let newEd := (List.range G.edges.length).flatMap fun j =>
      let base := 5 + 2 * G.N + 3 * j
      let u := xs[base]?.getD 0; let v := xs[base + 1]?.getD 0; let ew := xs[base + 2]?.getD 0
      [u, G.N + 2 * j, 8 * s0, v, G.N + 2 * j + 1, encZScaleNat (4 * s0) ew, G.N + 2 * j, G.N + 2 * j + 1, 4 * (s0 * s0)]
    ∃ sL4 : ImpState,
      scale3StepPass4BImp.Run p4c sL4 (G.edges.length * (160 + 25) + 20) V M ∧
      sL4.regs 13 = xs.length ∧ sL4.regs 14 = 5 + 2 * G.N + 4 * G.edges.length + 9 * G.edges.length ∧
      ∀ j (hj : j < (pref3 ++ newEd).length), memRead sL4.mem (xs.length + j) = (pref3 ++ newEd)[j]'hj := by
  obtain ⟨_, hxs_len, _, _, _, _, _, _, _, _⟩ := natListToGridHeisInt?_eq_some hparse
  set N := G.N; set E := G.edges.length; set outB := xs.length
  have hNE_le : 5 + 2 * N + 3 * E ≤ L := by clear * - hxs_len hlen_L; omega
  have h2L_pos : 0 < 2 ^ L := Nat.two_pow_pos L
  let newEd (k : ℕ) : List ℕ := (List.range k).flatMap fun j =>
    let base := 5 + 2 * N + 3 * j
    let u := xs[base]?.getD 0; let v := xs[base + 1]?.getD 0; let ew := xs[base + 2]?.getD 0
    [u, N + 2 * j, 8 * s0, v, N + 2 * j + 1, encZScaleNat (4 * s0) ew, N + 2 * j, N + 2 * j + 1, 4 * (s0 * s0)]
  have hne_len : ∀ k, (newEd k).length = 9 * k := fun k => by
    dsimp only [newEd]; rw [List.length_flatMap]; simp [mul_comm]
  let Inv4 (k : ℕ) (s : ImpState) : Prop :=
    (∀ j < xs.length, memRead s.mem j = xs[j]?.getD 0) ∧
    s.regs 2 = N ∧ s.regs 3 = E ∧ s.regs 12 = 4 * s0 ∧ s.regs 15 = 4 * (s0 * s0) ∧ s.regs 13 = outB ∧
    s.regs 5 = k ∧ s.regs 14 = 5 + 2 * N + 4 * E + 9 * k ∧
    ∀ j (hj : j < (pref3 ++ newEd k).length), memRead s.mem (outB + j) = (pref3 ++ newEd k)[j]'hj
  obtain ⟨sL4, hsL4_inv, hsL4_run⟩ := BImp.Run.forLoop (i := 5) (limReg := 6) (lim := .reg 3)
    (body := _) (s := p4c) (N := E) (K := 160) (V := V) (M := M) Inv4
    (by simp [RExpr.eval, hp4c_r3]) (by simp [RExpr.maxVal, hp4c_r3]; clear * - hNE_le hV_ge_base; omega)
    (by clear * - hNE_le hV_ge_base; omega)
    (by refine ⟨hp4c_in, by simp [ImpState.setReg, hp4c_r2], by simp [ImpState.setReg, hp4c_r3],
          by simp [ImpState.setReg, hp4c_r12], by simp [ImpState.setReg, hp4c_r15],
          by simp [ImpState.setReg, hp4c_r13], by simp [ImpState.setReg], by simp [ImpState.setReg, hp4c_r14],
          fun j hj => by simp only [newEd, List.range_zero, List.flatMap_nil, List.append_nil] at hj ⊢; exact hp4c_out j hj⟩)
    (fun k hk s hinv => by
      rcases hinv with ⟨hmin, hr2, hr3, hr12, hr15, hr13, hr5, hr14, hmout⟩
      set base := 5 + 2 * N + 3 * k
      have hbase_lt : base + 2 < xs.length := by dsimp only [base]; clear * - hxs_len hk; omega
      set u := xs[base]?.getD 0; set v := xs[base + 1]?.getD 0; set ew := xs[base + 2]?.getD 0
      have hu_le := hxs_getD_le base; have hv_le := hxs_getD_le (base + 1); have hew_le := hxs_getD_le (base + 2)
      set ew' := encZScaleNat (4 * s0) ew
      have hew'_le : ew' ≤ 8 * (s0 * 2 ^ L) + 1 := by
        dsimp only [ew']; unfold encZScaleNat
        split_ifs
        · exact Nat.zero_le _
        · have h1 : 4 * s0 * (ew / 2) ≤ 4 * (s0 * 2 ^ L) := by
            rw [show 4 * (s0 * 2 ^ L) = (4 * s0) * 2 ^ L by ring]
            exact Nat.mul_le_mul_left _ (by omega)
          clear * - h1; omega
      obtain ⟨q1, hq1_eq, _, hq1_m, hq1_s, hq1_u⟩ := exists_setReg s 7 base
      obtain ⟨q2, hq2_eq, _, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 8 u
      obtain ⟨q3, hq3_eq, _, hq3_m, hq3_s, hq3_u⟩ := exists_setReg q2 9 v
      obtain ⟨q4, hq4_eq, _, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 10 ew
      have hc1 := imp_assign_step (dst := 7) (e := .add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))) (V := V) (M := M) hq1_eq
        (by simp [RExpr.eval, hr2, hr5, base]; omega)
        (by simp only [RExpr.maxVal, RExpr.eval, hr2, hr5]; (repeat' apply max_le); all_goals (clear * - hbase_lt hlen_L hV_ge_base; dsimp only [base] at hbase_lt; omega))
      have hc2 := imp_assign_step (dst := 8) (e := .load (.reg 7)) (V := V) (M := M) hq2_eq
        (by simp [RExpr.eval, hq1_s, hq1_m, hmin base (by omega), u])
        (by simp only [RExpr.maxVal, RExpr.eval, hq1_s, hq1_m, hmin base (by omega)]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hbase_lt hlen_L hu_le hV_ge_base; omega))
      have hc3 := imp_assign_step (dst := 9) (e := .load (.add (.reg 7) (.const 1))) (V := V) (M := M) hq3_eq
        (by simp [RExpr.eval, hq2_u 7 (by decide), hq1_s, hq2_m, hq1_m, hmin (base + 1) (by omega), v])
        (by simp only [RExpr.maxVal, RExpr.eval, hq2_u 7 (by decide), hq1_s, hq2_m, hq1_m, hmin (base + 1) (by omega)]
            (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hbase_lt hlen_L hv_le hV_ge_base; omega))
      have hc4 := imp_assign_step (dst := 10) (e := .load (.add (.reg 7) (.const 2))) (V := V) (M := M) hq4_eq
        (by simp [RExpr.eval, hq3_u 7 (by decide), hq2_u 7 (by decide), hq1_s, hq3_m, hq2_m, hq1_m, hmin (base + 2) hbase_lt, ew])
        (by simp only [RExpr.maxVal, RExpr.eval, hq3_u 7 (by decide), hq2_u 7 (by decide), hq1_s, hq3_m, hq2_m, hq1_m, hmin (base + 2) hbase_lt]
            (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hbase_lt hlen_L hew_le hV_ge_base; omega))
      have hq4_r12 : q4.regs 12 = 4 * s0 := (hq4_u 12 (by decide)).trans ((hq3_u 12 (by decide)).trans ((hq2_u 12 (by decide)).trans ((hq1_u 12 (by decide)).trans hr12)))
      obtain ⟨q5, hq5_eq, _, hq5_m, hq5_s, hq5_u⟩ := exists_setReg q4 10 ew'
      have hc5 : (encZScaleBImp 12 10 10).Run q4 q5 30 V M :=
        hq5_eq ▸ encZScaleBImp_run hq4_r12 hq4_s
          (by have h1 : 4 * s0 * (ew / 2) ≤ 4 * (s0 * 2 ^ L) := by
                rw [show 4 * (s0 * 2 ^ L) = (4 * s0) * 2 ^ L by ring]
                exact Nat.mul_le_mul_left _ (by omega)
              have h2 : 4 * s0 ≤ 4 * (s0 * 2 ^ L) := by
                rw [show 4 * (s0 * 2 ^ L) = (4 * s0) * 2 ^ L by ring]
                exact Nat.le_mul_of_pos_right _ h2L_pos
              (repeat' apply max_le); all_goals (clear * - h1 h2 hew_le hV_ge_base hV_big; omega))
      obtain ⟨q6, hq6_eq, _, hq6_m, hq6_s, hq6_u⟩ := exists_setReg q5 7 (N + 2 * k)
      have hq5_unt : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → q5.regs r = s.regs r := fun r h7 h8 h9 h10 =>
        (hq5_u r h10).trans ((hq4_u r h10).trans ((hq3_u r h9).trans ((hq2_u r h8).trans (hq1_u r h7))))
      have hc6 := imp_assign_step (dst := 7) (e := .add (.reg 2) (.mul (.const 2) (.reg 5))) (V := V) (M := M) hq6_eq
        (by simp [RExpr.eval, hq5_unt 2 (by decide) (by decide) (by decide) (by decide), hq5_unt 5 (by decide) (by decide) (by decide) (by decide), hr2, hr5])
        (by simp only [RExpr.maxVal, RExpr.eval, hq5_unt 2 (by decide) (by decide) (by decide) (by decide), hq5_unt 5 (by decide) (by decide) (by decide) (by decide), hr2, hr5]
            (repeat' apply max_le); all_goals (clear * - hNE_le hk hV_ge_base; omega))
      have hq6_unt : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → q6.regs r = s.regs r := fun r h7 h8 h9 h10 =>
        (hq6_u r h7).trans (hq5_unt r h7 h8 h9 h10)
      have hq6_r8 : q6.regs 8 = u := (hq6_u 8 (by decide)).trans ((hq5_u 8 (by decide)).trans ((hq4_u 8 (by decide)).trans ((hq3_u 8 (by decide)).trans hq2_s)))
      have hq6_r9 : q6.regs 9 = v := (hq6_u 9 (by decide)).trans ((hq5_u 9 (by decide)).trans ((hq4_u 9 (by decide)).trans hq3_s))
      have hq6_r10 : q6.regs 10 = ew' := (hq6_u 10 (by decide)).trans hq5_s
      have hq6_mem : q6.mem = s.mem := hq6_m.trans (hq5_m.trans (hq4_m.trans (hq3_m.trans (hq2_m.trans hq1_m))))
      set pos := outB + (5 + 2 * N + 4 * E + 9 * k)
      have hpos_M : pos + 8 < M := by dsimp only [pos, outB]; clear * - hlen_L hNE_le hk hM_ge; omega
      have hpos_V : pos + 8 ≤ V := by dsimp only [pos, outB]; clear * - hlen_L hNE_le hk hV_ge_base; omega
      have h13_14 : q6.regs 13 = outB ∧ q6.regs 14 = 5 + 2 * N + 4 * E + 9 * k :=
        ⟨(hq6_unt 13 (by decide) (by decide) (by decide) (by decide)).trans hr13,
         (hq6_unt 14 (by decide) (by decide) (by decide) (by decide)).trans hr14⟩
      have h12_15 : q6.regs 12 = 4 * s0 ∧ q6.regs 15 = 4 * (s0 * s0) :=
        ⟨(hq6_unt 12 (by decide) (by decide) (by decide) (by decide)).trans hr12,
         (hq6_unt 15 (by decide) (by decide) (by decide) (by decide)).trans hr15⟩
      obtain ⟨e0, he0_eq, _, he0_r, he0_m⟩ := exists_setMem q6 pos u
      obtain ⟨e1, he1_eq, _, he1_r, he1_m⟩ := exists_setMem e0 (pos + 1) (N + 2 * k)
      obtain ⟨e2, he2_eq, _, he2_r, he2_m⟩ := exists_setMem e1 (pos + 2) (8 * s0)
      obtain ⟨e3, he3_eq, _, he3_r, he3_m⟩ := exists_setMem e2 (pos + 3) v
      obtain ⟨e4, he4_eq, _, he4_r, he4_m⟩ := exists_setMem e3 (pos + 4) (N + 2 * k + 1)
      obtain ⟨e5, he5_eq, _, he5_r, he5_m⟩ := exists_setMem e4 (pos + 5) ew'
      obtain ⟨e6, he6_eq, _, he6_r, he6_m⟩ := exists_setMem e5 (pos + 6) (N + 2 * k)
      obtain ⟨e7, he7_eq, _, he7_r, he7_m⟩ := exists_setMem e6 (pos + 7) (N + 2 * k + 1)
      obtain ⟨e8, he8_eq, _, he8_r, he8_m⟩ := exists_setMem e7 (pos + 8) (4 * (s0 * s0))
      have he1_rq : e1.regs = q6.regs := he1_r.trans he0_r
      have he2_rq : e2.regs = q6.regs := he2_r.trans he1_rq
      have he3_rq : e3.regs = q6.regs := he3_r.trans he2_rq
      have he4_rq : e4.regs = q6.regs := he4_r.trans he3_rq
      have he5_rq : e5.regs = q6.regs := he5_r.trans he4_rq
      have he6_rq : e6.regs = q6.regs := he6_r.trans he5_rq
      have he7_rq : e7.regs = q6.regs := he7_r.trans he6_rq
      have he8_rq : e8.regs = q6.regs := he8_r.trans he7_rq
      have hst_e0 := imp_store_step (a := .add (.reg 13) (.reg 14)) (v := .reg 8) (V := V) (M := M) he0_eq
        (by simp [RExpr.eval, h13_14.1, h13_14.2, pos]) (by simp [RExpr.eval, hq6_r8])
        (by simp only [RExpr.maxVal, RExpr.eval, h13_14.1, h13_14.2]; (repeat' apply max_le); all_goals (dsimp only [pos] at hpos_V; clear * - hpos_V; omega))
        (by simp [RExpr.maxVal, hq6_r8]; clear * - hu_le hV_ge_base; omega) (by omega)
      have hst_e1 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 1)) (v := .reg 7) (V := V) (M := M) he1_eq
        (by simp [RExpr.eval, he0_r, h13_14.1, h13_14.2, pos]) (by simp [RExpr.eval, he0_r, hq6_s])
        (by simp only [RExpr.maxVal, RExpr.eval, he0_r, h13_14.1, h13_14.2]; (repeat' apply max_le); all_goals (dsimp only [pos] at hpos_V; clear * - hpos_V; omega))
        (by simp [RExpr.maxVal, he0_r, hq6_s]; clear * - hNE_le hk hV_ge_base; omega) (by omega)
      have hst_e2 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 2)) (v := .mul (.const 2) (.reg 12)) (V := V) (M := M) he2_eq
        (by simp [RExpr.eval, he1_rq, h13_14.1, h13_14.2, pos]) (by simp [RExpr.eval, he1_rq, h12_15.1]; omega)
        (by simp only [RExpr.maxVal, RExpr.eval, he1_rq, h13_14.1, h13_14.2]; (repeat' apply max_le); all_goals (dsimp only [pos] at hpos_V; clear * - hpos_V; omega))
        (by simp only [RExpr.maxVal, RExpr.eval, he1_rq, h12_15.1]; (repeat' apply max_le); all_goals (clear * - hs0_le_s0sq hs0sq_le_E hV_big; omega)) (by omega)
      have hst_e3 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 3)) (v := .reg 9) (V := V) (M := M) he3_eq
        (by simp [RExpr.eval, he2_rq, h13_14.1, h13_14.2, pos]) (by simp [RExpr.eval, he2_rq, hq6_r9])
        (by simp only [RExpr.maxVal, RExpr.eval, he2_rq, h13_14.1, h13_14.2]; (repeat' apply max_le); all_goals (dsimp only [pos] at hpos_V; clear * - hpos_V; omega))
        (by simp [RExpr.maxVal, he2_rq, hq6_r9]; clear * - hv_le hV_ge_base; omega) (by omega)
      have hst_e4 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 4)) (v := .add (.reg 7) (.const 1)) (V := V) (M := M) he4_eq
        (by simp [RExpr.eval, he3_rq, h13_14.1, h13_14.2, pos]) (by simp [RExpr.eval, he3_rq, hq6_s])
        (by simp only [RExpr.maxVal, RExpr.eval, he3_rq, h13_14.1, h13_14.2]; (repeat' apply max_le); all_goals (dsimp only [pos] at hpos_V; clear * - hpos_V; omega))
        (by simp only [RExpr.maxVal, RExpr.eval, he3_rq, hq6_s]; (repeat' apply max_le); all_goals (clear * - hNE_le hk hV_ge_base; omega)) (by omega)
      have hst_e5 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 5)) (v := .reg 10) (V := V) (M := M) he5_eq
        (by simp [RExpr.eval, he4_rq, h13_14.1, h13_14.2, pos]) (by simp [RExpr.eval, he4_rq, hq6_r10])
        (by simp only [RExpr.maxVal, RExpr.eval, he4_rq, h13_14.1, h13_14.2]; (repeat' apply max_le); all_goals (dsimp only [pos] at hpos_V; clear * - hpos_V; omega))
        (by simp [RExpr.maxVal, he4_rq, hq6_r10]; clear * - hew'_le hV_big; omega) (by omega)
      have hst_e6 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 6)) (v := .reg 7) (V := V) (M := M) he6_eq
        (by simp [RExpr.eval, he5_rq, h13_14.1, h13_14.2, pos]) (by simp [RExpr.eval, he5_rq, hq6_s])
        (by simp only [RExpr.maxVal, RExpr.eval, he5_rq, h13_14.1, h13_14.2]; (repeat' apply max_le); all_goals (dsimp only [pos] at hpos_V; clear * - hpos_V; omega))
        (by simp [RExpr.maxVal, he5_rq, hq6_s]; clear * - hNE_le hk hV_ge_base; omega) (by omega)
      have hst_e7 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 7)) (v := .add (.reg 7) (.const 1)) (V := V) (M := M) he7_eq
        (by simp [RExpr.eval, he6_rq, h13_14.1, h13_14.2, pos]) (by simp [RExpr.eval, he6_rq, hq6_s])
        (by simp only [RExpr.maxVal, RExpr.eval, he6_rq, h13_14.1, h13_14.2]; (repeat' apply max_le); all_goals (dsimp only [pos] at hpos_V; clear * - hpos_V; omega))
        (by simp only [RExpr.maxVal, RExpr.eval, he6_rq, hq6_s]; (repeat' apply max_le); all_goals (clear * - hNE_le hk hV_ge_base; omega)) (by omega)
      have hst_e8 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 8)) (v := .reg 15) (V := V) (M := M) he8_eq
        (by simp [RExpr.eval, he7_rq, h13_14.1, h13_14.2, pos]) (by simp [RExpr.eval, he7_rq, h12_15.2])
        (by simp only [RExpr.maxVal, RExpr.eval, he7_rq, h13_14.1, h13_14.2]; (repeat' apply max_le); all_goals (dsimp only [pos] at hpos_V; clear * - hpos_V; omega))
        (by simp [RExpr.maxVal, he7_rq, h12_15.2]; clear * - hs0sq_le_E hV_big; omega) (by omega)
      obtain ⟨q7, hq7_eq, _, hq7_m, hq7_s, hq7_u⟩ := exists_setReg e8 14 (5 + 2 * N + 4 * E + 9 * k + 9)
      have hc_r14 := imp_assign_step (dst := 14) (e := .add (.reg 14) (.const 9)) (V := V) (M := M) hq7_eq
        (by simp [RExpr.eval, he8_rq, h13_14.2])
        (by simp only [RExpr.maxVal, RExpr.eval, he8_rq, h13_14.2]; (repeat' apply max_le); all_goals (dsimp only [pos, outB] at hpos_V; clear * - hpos_V hxs_len; omega))
      have he8_mem_ne : ∀ idx, idx < pos → memRead e8.mem idx = memRead q6.mem idx := fun idx hidx => by
        rw [he8_m, memRead_memWrite_ne _ (show idx ≠ pos + 8 by omega), he7_m, memRead_memWrite_ne _ (show idx ≠ pos + 7 by omega),
            he6_m, memRead_memWrite_ne _ (show idx ≠ pos + 6 by omega), he5_m, memRead_memWrite_ne _ (show idx ≠ pos + 5 by omega),
            he4_m, memRead_memWrite_ne _ (show idx ≠ pos + 4 by omega), he3_m, memRead_memWrite_ne _ (show idx ≠ pos + 3 by omega),
            he2_m, memRead_memWrite_ne _ (show idx ≠ pos + 2 by omega), he1_m, memRead_memWrite_ne _ (show idx ≠ pos + 1 by omega),
            he0_m, memRead_memWrite_ne _ (show idx ≠ pos by omega)]
      have hne_step : pref3 ++ newEd (k + 1) = (pref3 ++ newEd k) ++
          [u, N + 2 * k, 8 * s0, v, N + 2 * k + 1, ew', N + 2 * k, N + 2 * k + 1, 4 * (s0 * s0)] := by
        simp only [newEd, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
          base, u, v, ew, ew']
      refine ⟨q7,
        (hc1.seq (hc2.seq (hc3.seq (hc4.seq (hc5.seq (hc6.seq (hst_e0.seq (hst_e1.seq (hst_e2.seq
        (hst_e3.seq (hst_e4.seq (hst_e5.seq (hst_e6.seq (hst_e7.seq (hst_e8.seq (hc_r14.seq (BImp.Run.skip _ V M))))))))))))))))).mono
        (by clear * -; simp [RExpr.steps]) le_rfl le_rfl,
        fun j hj => by
          simp only [ImpState.setReg]; rw [hq7_m, he8_mem_ne j (by dsimp only [pos, outB]; omega), hq6_mem]; exact hmin j hj,
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (2 : Fin 16) ≠ 5)]; rw [hq7_u 2 (by decide), he8_rq]; exact (hq6_unt 2 (by decide) (by decide) (by decide) (by decide)).trans hr2,
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (3 : Fin 16) ≠ 5)]; rw [hq7_u 3 (by decide), he8_rq]; exact (hq6_unt 3 (by decide) (by decide) (by decide) (by decide)).trans hr3,
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (12 : Fin 16) ≠ 5)]; rw [hq7_u 12 (by decide), he8_rq]; exact h12_15.1,
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (15 : Fin 16) ≠ 5)]; rw [hq7_u 15 (by decide), he8_rq]; exact h12_15.2,
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 5)]; rw [hq7_u 13 (by decide), he8_rq]; exact h13_14.1,
        by simp [ImpState.setReg],
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 5)]; rw [hq7_s]; omega,
        fun j hj => by
          simp only [ImpState.setReg]; rw [hq7_m]
          have hlen_p : (pref3 ++ newEd k).length = 5 + 2 * N + 4 * E + 9 * k := by simp [hpref3_len, hne_len]
          by_cases hj1 : j < 5 + 2 * N + 4 * E + 9 * k
          · rw [he8_mem_ne (outB + j) (by dsimp only [pos]; omega), hq6_mem, hmout j (by omega)]
            simp only [hne_step, List.getElem_append_left (by omega : j < (pref3 ++ newEd k).length)]
          · have hj9 : j - (5 + 2 * N + 4 * E + 9 * k) < 9 := by
              rw [hne_step, List.length_append, hlen_p] at hj; simp at hj; clear * - hj hj1; omega
            obtain ⟨d, hd9, rfl⟩ : ∃ d < 9, j = 5 + 2 * N + 4 * E + 9 * k + d :=
              ⟨j - (5 + 2 * N + 4 * E + 9 * k), hj9, by clear * - hj1; omega⟩
            have hpos_eq : pos = outB + (5 + 2 * N + 4 * E + 9 * k) := rfl
            simp only [hne_step, List.getElem_append_right (by omega : (pref3 ++ newEd k).length ≤ 5 + 2 * N + 4 * E + 9 * k + d), hlen_p,
              show 5 + 2 * N + 4 * E + 9 * k + d - (5 + 2 * N + 4 * E + 9 * k) = d by omega]
            interval_cases d
            · rw [show outB + (5 + 2 * N + 4 * E + 9 * k + 0) = pos by omega,
                  he8_m, memRead_memWrite_ne _ (show pos ≠ pos + 8 by omega), he7_m, memRead_memWrite_ne _ (show pos ≠ pos + 7 by omega),
                  he6_m, memRead_memWrite_ne _ (show pos ≠ pos + 6 by omega), he5_m, memRead_memWrite_ne _ (show pos ≠ pos + 5 by omega),
                  he4_m, memRead_memWrite_ne _ (show pos ≠ pos + 4 by omega), he3_m, memRead_memWrite_ne _ (show pos ≠ pos + 3 by omega),
                  he2_m, memRead_memWrite_ne _ (show pos ≠ pos + 2 by omega), he1_m, memRead_memWrite_ne _ (show pos ≠ pos + 1 by omega),
                  he0_m, memRead_memWrite_self]; rfl
            · rw [show outB + (5 + 2 * N + 4 * E + 9 * k + 1) = pos + 1 by omega,
                  he8_m, memRead_memWrite_ne _ (show pos + 1 ≠ pos + 8 by omega), he7_m, memRead_memWrite_ne _ (show pos + 1 ≠ pos + 7 by omega),
                  he6_m, memRead_memWrite_ne _ (show pos + 1 ≠ pos + 6 by omega), he5_m, memRead_memWrite_ne _ (show pos + 1 ≠ pos + 5 by omega),
                  he4_m, memRead_memWrite_ne _ (show pos + 1 ≠ pos + 4 by omega), he3_m, memRead_memWrite_ne _ (show pos + 1 ≠ pos + 3 by omega),
                  he2_m, memRead_memWrite_ne _ (show pos + 1 ≠ pos + 2 by omega), he1_m, memRead_memWrite_self]; rfl
            · rw [show outB + (5 + 2 * N + 4 * E + 9 * k + 2) = pos + 2 by omega,
                  he8_m, memRead_memWrite_ne _ (show pos + 2 ≠ pos + 8 by omega), he7_m, memRead_memWrite_ne _ (show pos + 2 ≠ pos + 7 by omega),
                  he6_m, memRead_memWrite_ne _ (show pos + 2 ≠ pos + 6 by omega), he5_m, memRead_memWrite_ne _ (show pos + 2 ≠ pos + 5 by omega),
                  he4_m, memRead_memWrite_ne _ (show pos + 2 ≠ pos + 4 by omega), he3_m, memRead_memWrite_ne _ (show pos + 2 ≠ pos + 3 by omega),
                  he2_m, memRead_memWrite_self]; rfl
            · rw [show outB + (5 + 2 * N + 4 * E + 9 * k + 3) = pos + 3 by omega,
                  he8_m, memRead_memWrite_ne _ (show pos + 3 ≠ pos + 8 by omega), he7_m, memRead_memWrite_ne _ (show pos + 3 ≠ pos + 7 by omega),
                  he6_m, memRead_memWrite_ne _ (show pos + 3 ≠ pos + 6 by omega), he5_m, memRead_memWrite_ne _ (show pos + 3 ≠ pos + 5 by omega),
                  he4_m, memRead_memWrite_ne _ (show pos + 3 ≠ pos + 4 by omega), he3_m, memRead_memWrite_self]; rfl
            · rw [show outB + (5 + 2 * N + 4 * E + 9 * k + 4) = pos + 4 by omega,
                  he8_m, memRead_memWrite_ne _ (show pos + 4 ≠ pos + 8 by omega), he7_m, memRead_memWrite_ne _ (show pos + 4 ≠ pos + 7 by omega),
                  he6_m, memRead_memWrite_ne _ (show pos + 4 ≠ pos + 6 by omega), he5_m, memRead_memWrite_ne _ (show pos + 4 ≠ pos + 5 by omega),
                  he4_m, memRead_memWrite_self]; rfl
            · rw [show outB + (5 + 2 * N + 4 * E + 9 * k + 5) = pos + 5 by omega,
                  he8_m, memRead_memWrite_ne _ (show pos + 5 ≠ pos + 8 by omega), he7_m, memRead_memWrite_ne _ (show pos + 5 ≠ pos + 7 by omega),
                  he6_m, memRead_memWrite_ne _ (show pos + 5 ≠ pos + 6 by omega), he5_m, memRead_memWrite_self]; rfl
            · rw [show outB + (5 + 2 * N + 4 * E + 9 * k + 6) = pos + 6 by omega,
                  he8_m, memRead_memWrite_ne _ (show pos + 6 ≠ pos + 8 by omega), he7_m, memRead_memWrite_ne _ (show pos + 6 ≠ pos + 7 by omega),
                  he6_m, memRead_memWrite_self]; rfl
            · rw [show outB + (5 + 2 * N + 4 * E + 9 * k + 7) = pos + 7 by omega,
                  he8_m, memRead_memWrite_ne _ (show pos + 7 ≠ pos + 8 by omega), he7_m, memRead_memWrite_self]; rfl
            · rw [show outB + (5 + 2 * N + 4 * E + 9 * k + 8) = pos + 8 by omega,
                  he8_m, memRead_memWrite_self]; rfl⟩)
  exact ⟨sL4, hsL4_run.mono (by simp [RExpr.steps]; omega) le_rfl le_rfl,
    hsL4_inv.2.2.2.2.2.1, hsL4_inv.2.2.2.2.2.2.2.1, hsL4_inv.2.2.2.2.2.2.2.2⟩

set_option maxHeartbeats 1600000 in
/-- **Polynomial-Time TM2 Computability of `scale3StepFlat`** via `bimpNatListStage`! -/
theorem scale3StepFlat_polyTimeComputable : PolyTimeComputable (liftNatListFn scale3StepFlat) := by
  let pSteps : Polynomial ℕ := Polynomial.C 1200 * Polynomial.X + Polynomial.C 1200
  let pBits : Polynomial ℕ := Polynomial.C 36 * Polynomial.X + Polynomial.C 120
  let pMem : Polynomial ℕ := Polynomial.C 20 * Polynomial.X + Polynomial.C 40
  let valBound : ℕ → ℕ := fun L => 2 ^ (32 * L + 80)
  refine bimpNatListStage_run_polyTimeComputable scale3StepFlat scale3StepBImp scale3StepBImp_ok
    pSteps pBits pMem valBound ?_ ?_ ?_ ?_
  · intro L
    dsimp only [valBound]
    have h1 : 2 ^ (L + 1) ≤ 2 ^ (32 * L + 79) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ≤ 2 ^ (32 * L + 79) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have h3 : 2 ^ (32 * L + 80) = 2 * 2 ^ (32 * L + 79) := by
      rw [show 32 * L + 80 = (32 * L + 79) + 1 by omega, Nat.pow_succ]; ring
    omega
  · intro L
    simp only [pMem, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega
  · intro L v hv
    have hlt : v < 2 ^ (32 * L + 81) := lt_of_le_of_lt hv (Nat.pow_lt_pow_right (by decide) (by omega))
    have hbl := bitsOfNat_length_le_of_lt_two_pow hlt
    simp only [pBits, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    clear * - hbl; omega
  · intro L xs st hlen_L hxs_L hr0 _ hout_nil hmem_in _
    generalize hV_def : valBound L = V
    set M := pMem.eval L
    have hL_2L : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
    have h2L_pos : 0 < 2 ^ L := Nat.two_pow_pos L
    have hpow_le_V : ∀ e ≤ 32 * L + 80, 2 ^ e ≤ V := fun e he => by
      rw [← hV_def]; exact Nat.pow_le_pow_right (by decide) he
    have hxs_le : ∀ x ∈ xs, x ≤ 2 ^ L := fun x hx => le_of_lt (hxs_L x hx)
    have hV_ge_base : 20 * L + 20 * 2 ^ L + 100 ≤ V := by
      have h1 : 20 * L + 20 * 2 ^ L + 100 ≤ 2 ^ (L + 8) := by
        have h256 : 2 ^ (L + 8) = 256 * 2 ^ L := by rw [Nat.pow_add]; ring
        clear * - hL_2L h2L_pos h256; omega
      exact le_trans h1 (hpow_le_V (L + 8) (by omega))
    have hV_xs : ∀ x ∈ xs, 6 * x + 20 ≤ V := fun x hx => by
      have hx' := hxs_le x hx
      clear * - hx' hV_ge_base; omega
    have hV_len : 3 * xs.length + 20 ≤ V := by
      clear * - hlen_L hV_ge_base; omega
    have hM_ge : 16 * L + 10 ≤ M := by
      simp only [M, pMem, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega
    obtain ⟨s1, hs1_eq, hs1_o, hs1_m, hs1_s, hs1_u⟩ := exists_setReg st 13 xs.length
    obtain ⟨s2, hs2_eq, hs2_o, hs2_m, hs2_s, hs2_u⟩ := exists_setReg s1 14 0
    have hp1 := imp_assign_step (dst := 13) (e := .reg 0) (V := V) (M := M) hs1_eq hr0
      (by simp [RExpr.maxVal, hr0]; clear * - hV_len; omega)
    have hp2 := imp_assign_step (dst := 14) (e := .const 0) (V := V) (M := M) hs2_eq rfl (by simp [RExpr.maxVal])
    have hs2_r0 : s2.regs 0 = xs.length := (hs2_u 0 (ne_of_beq_false rfl)).trans ((hs1_u 0 (ne_of_beq_false rfl)).trans hr0)
    have hs2_r13 : s2.regs 13 = xs.length := (hs2_u 13 (ne_of_beq_false rfl)).trans hs1_s
    have hs2_mem : s2.mem = st.mem := hs2_m.trans hs1_m
    have hs2_out : s2.out = st.out := hs2_o.trans hs1_o
    obtain ⟨sv, hsv_run, hsv_o, hsv_m, hsv_r0, hsv_r14, hsv_res⟩ :=
      gridHeisValidateBImp_run (st := s2) (V := V) (M := M) hs2_r0
        (fun j hj => by rw [hs2_mem]; exact hmem_in j hj) hV_xs hV_len
    have hsv_r13 : sv.regs 13 = xs.length := by
      have hnw : gridHeisValidateBImp.writesReg 13 = false := by decide
      exact (hsv_run.exec_eq ▸ BImp.writesReg_false_eq gridHeisValidateBImp 13 hnw s2).trans hs2_r13
    have hsv_mem : sv.mem = st.mem := hsv_m.trans hs2_mem
    have hsv_out : sv.out = st.out := hsv_o.trans hs2_out
    cases hparse : natListToGridHeisInt? xs with
    | none =>
      rw [hparse] at hsv_res
      have hres_nil : scale3StepFlat xs = [] := by unfold scale3StepFlat; rw [hparse]
      have hbr := BImp.Run.ifNz_false (c := .reg 1) (t := scale3StepBodyBImp) (by simp [RExpr.eval, hsv_res])
        (by simp [RExpr.maxVal, hsv_res]) (BImp.Run.skip sv V M)
      have htot_run : scale3StepBImp.Run st sv (pSteps.eval L) V M :=
        (hp1.seq (hp2.seq (hsv_run.seq (hbr.seq (BImp.Run.skip sv V M))))).mono
          (by simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, RExpr.steps]; clear * - hlen_L; omega)
          le_rfl le_rfl
      refine ⟨sv, htot_run, (bimpRun_out_eq scale3StepBImp_noWriteUnary htot_run).trans hout_nil,
        by rw [hres_nil]; exact hsv_r14,
        by rw [hres_nil, hsv_r13]; simp only [List.length_nil, add_zero]; clear * - hV_len; omega,
        by rw [hres_nil, hsv_r13]; simp only [List.length_nil, add_zero]; clear * - hlen_L hM_ge; omega,
        by rw [hres_nil]; simp,
        fun j hj => by rw [hres_nil] at hj; simp at hj⟩
    | some G =>
      rw [hparse] at hsv_res
      obtain ⟨h5, hxs_len, hN_eq, hE_eq, _, _, _, _, _, hG_ok⟩ := natListToGridHeisInt?_eq_some hparse
      obtain ⟨hsv_r1, hsv_r2, hsv_r3⟩ := hsv_res
      set N := G.N
      set E := G.edges.length
      have hNE_le : 5 + 2 * N + 3 * E ≤ L := by clear * - hxs_len hlen_L; omega
      have hmem_getD : ∀ j, j < xs.length → memRead st.mem j = xs[j]?.getD 0 := fun j hj => by
        rw [hmem_in j hj, List.getElem?_eq_getElem hj]; rfl
      have hxs_getD_lt : ∀ j, xs[j]?.getD 0 < 2 ^ L := fun j => by
        by_cases hj : j < xs.length
        · rw [List.getElem?_eq_getElem hj, Option.getD_some]; exact hxs_L _ (List.getElem_mem hj)
        · rw [List.getElem?_eq_none (by omega)]; exact h2L_pos
      have hxs_getD_le : ∀ j, xs[j]?.getD 0 ≤ 2 ^ L := fun j => le_of_lt (hxs_getD_lt j)
      -- Pass 1: compute W and sumSq
      let Wk (k : ℕ) : ℕ := 1 + (xs[2]?.getD 0) / 2 +
        ((List.range k).map fun j => (xs[5 + 2 * N + 3 * j + 2]?.getD 0) / 2).sum
      let Sqk (k : ℕ) : ℕ := ((List.range k).map fun j =>
        let mag := (xs[5 + 2 * N + 3 * j + 2]?.getD 0) / 2
        6 * (1 + mag * mag)).sum
      have hWk_le : ∀ k ≤ E, Wk k ≤ (L + 1) * 2 ^ L := fun k hk => by
        have hsum_le : ∀ n, ((List.range n).map fun j => (xs[5 + 2 * N + 3 * j + 2]?.getD 0) / 2).sum ≤ n * 2 ^ L := fun n => by
          induction n with
          | zero => simp
          | succ m ih =>
            rw [List.range_succ, List.map_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            have h1 : (xs[5 + 2 * N + 3 * m + 2]?.getD 0) / 2 ≤ 2 ^ L :=
              le_trans (Nat.div_le_self _ 2) (hxs_getD_le (5 + 2 * N + 3 * m + 2))
            clear * - ih h1; nlinarith
        have h0_lt := hxs_getD_lt 2
        have h0 : 1 + (xs[2]?.getD 0) / 2 ≤ 2 ^ L := by clear * - h0_lt h2L_pos; omega
        have h1 := hsum_le k
        have h2 : k * 2 ^ L ≤ E * 2 ^ L := Nat.mul_le_mul_right _ hk
        have h3 : (E + 1) * 2 ^ L ≤ (L + 1) * 2 ^ L := Nat.mul_le_mul_right _ (by clear * - hNE_le; omega)
        dsimp only [Wk]; clear * - h0 h1 h2 h3; nlinarith
      have hSqk_le : ∀ k ≤ E, Sqk k ≤ 12 * L * 2 ^ (2 * L) := fun k hk => by
        have hsum_le : ∀ n, Sqk n ≤ n * (12 * 2 ^ (2 * L)) := fun n => by
          induction n with
          | zero => simp [Sqk]
          | succ m ih =>
            dsimp only [Sqk] at ih ⊢
            rw [List.range_succ, List.map_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            have h1 := hxs_getD_le (5 + 2 * N + 3 * m + 2)
            have hsq : ((xs[5 + 2 * N + 3 * m + 2]?.getD 0) / 2) * ((xs[5 + 2 * N + 3 * m + 2]?.getD 0) / 2) ≤ 2 ^ (2 * L) := by
              rw [show 2 ^ (2 * L) = 2 ^ L * 2 ^ L by rw [← Nat.pow_add, two_mul]]
              exact Nat.mul_le_mul (by omega) (by omega)
            have h1p : 1 ≤ 2 ^ (2 * L) := Nat.two_pow_pos _
            clear * - ih hsq h1p; nlinarith
        have h1 := hsum_le k
        have h2 : k * (12 * 2 ^ (2 * L)) ≤ L * (12 * 2 ^ (2 * L)) := Nat.mul_le_mul_right _ (by clear * - hk hNE_le; omega)
        clear * - h1 h2; linarith
      set W := Wk E
      set sumSq := Sqk E
      set s0 := dimerS0 E W
      have hW_ge1 : 1 ≤ W := by dsimp only [W, Wk]; clear * -; omega
      have hW_le : W ≤ (L + 1) * 2 ^ L := hWk_le E le_rfl
      have hSq_le : sumSq ≤ 12 * L * 2 ^ (2 * L) := hSqk_le E le_rfl
      have hL20_pow : (L + 1) ^ 20 ≤ 2 ^ (20 * L) := by
        calc (L + 1) ^ 20 ≤ (2 ^ L) ^ 20 := Nat.pow_le_pow_left hL_2L 20
          _ = 2 ^ (20 * L) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have hs0_le : s0 ≤ 400 * 101 ^ 3 * (L + 1) ^ 9 * 2 ^ (6 * L) := by
        set Λ := 100 * (E + 1) * W * W + 1
        have hΛ_le : Λ ≤ 101 * ((L + 1) ^ 3 * 2 ^ (2 * L)) := by
          have hE1 : E + 1 ≤ L + 1 := by clear * - hNE_le; omega
          have hW2 : W * W ≤ (L + 1) ^ 2 * 2 ^ (2 * L) := by
            have := Nat.mul_le_mul hW_le hW_le
            have hrew : (L + 1) * 2 ^ L * ((L + 1) * 2 ^ L) = (L + 1) ^ 2 * 2 ^ (2 * L) := by
              rw [show 2 ^ (2 * L) = 2 ^ L * 2 ^ L by rw [← Nat.pow_add, two_mul]]; ring
            linarith
          have hEW2 : (E + 1) * W * W ≤ (L + 1) ^ 3 * 2 ^ (2 * L) := by
            rw [mul_assoc]
            have := Nat.mul_le_mul hE1 hW2
            have hrew : (L + 1) * ((L + 1) ^ 2 * 2 ^ (2 * L)) = (L + 1) ^ 3 * 2 ^ (2 * L) := by ring
            linarith
          have h1 : 1 ≤ (L + 1) ^ 3 * 2 ^ (2 * L) := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.two_pow_pos _)
          have h100 : 100 * (E + 1) * W * W = 100 * ((E + 1) * W * W) := by ring
          dsimp only [Λ]; rw [h100]; clear * - hEW2 h1; omega
        have hΛ3 : Λ * Λ * Λ ≤ 101 ^ 3 * ((L + 1) ^ 9 * 2 ^ (6 * L)) := by
          have h1 := Nat.mul_le_mul (Nat.mul_le_mul hΛ_le hΛ_le) hΛ_le
          have hrew : 101 * ((L + 1) ^ 3 * 2 ^ (2 * L)) * (101 * ((L + 1) ^ 3 * 2 ^ (2 * L))) *
              (101 * ((L + 1) ^ 3 * 2 ^ (2 * L))) = 101 ^ 3 * ((L + 1) ^ 9 * 2 ^ (6 * L)) := by
            rw [show 2 ^ (6 * L) = 2 ^ (2 * L) * 2 ^ (2 * L) * 2 ^ (2 * L) by
              rw [← Nat.pow_add, ← Nat.pow_add]; ring_nf]; ring
          linarith
        have hs0_eq : s0 = 400 * (Λ * Λ * Λ) := by dsimp only [s0, dimerS0, Λ]; ring
        rw [hs0_eq]; nlinarith only [hΛ3]
      have hs0sqE_le : 100 * (s0 * s0 * (E + 1)) ≤ 2 ^ (32 * L + 68) := by
        have hs0sq : s0 * s0 ≤ (400 * 101 ^ 3) ^ 2 * ((L + 1) ^ 18 * 2 ^ (12 * L)) := by
          have h1 := Nat.mul_le_mul hs0_le hs0_le
          have hrew : 400 * 101 ^ 3 * (L + 1) ^ 9 * 2 ^ (6 * L) *
              (400 * 101 ^ 3 * (L + 1) ^ 9 * 2 ^ (6 * L)) =
              (400 * 101 ^ 3) ^ 2 * ((L + 1) ^ 18 * 2 ^ (12 * L)) := by
            rw [show 2 ^ (12 * L) = 2 ^ (6 * L) * 2 ^ (6 * L) by rw [← Nat.pow_add]; ring_nf]; ring
          linarith
        have hE1 : E + 1 ≤ (L + 1) ^ 2 := by
          have : E + 1 ≤ L + 1 := by clear * - hNE_le; omega
          exact le_trans this (Nat.le_self_pow (by decide) _)
        have h1 := Nat.mul_le_mul hs0sq hE1
        have h2 : (L + 1) ^ 18 * 2 ^ (12 * L) * (L + 1) ^ 2 = (L + 1) ^ 20 * 2 ^ (12 * L) := by ring
        have h3 : (L + 1) ^ 20 * 2 ^ (12 * L) ≤ 2 ^ (32 * L) := by
          calc (L + 1) ^ 20 * 2 ^ (12 * L) ≤ 2 ^ (20 * L) * 2 ^ (12 * L) := Nat.mul_le_mul_right _ hL20_pow
            _ = 2 ^ (32 * L) := by rw [← Nat.pow_add]; ring_nf
        have hc : 100 * (400 * 101 ^ 3) ^ 2 ≤ 2 ^ 68 := by decide
        have h4 : 100 * (s0 * s0 * (E + 1)) ≤ (100 * (400 * 101 ^ 3) ^ 2) * 2 ^ (32 * L) := by
          calc 100 * (s0 * s0 * (E + 1))
              ≤ 100 * ((400 * 101 ^ 3) ^ 2 * ((L + 1) ^ 18 * 2 ^ (12 * L)) * (L + 1) ^ 2) := Nat.mul_le_mul_left _ h1
            _ = (100 * (400 * 101 ^ 3) ^ 2) * ((L + 1) ^ 20 * 2 ^ (12 * L)) := by ring
            _ ≤ (100 * (400 * 101 ^ 3) ^ 2) * 2 ^ (32 * L) := Nat.mul_le_mul_left _ h3
        calc 100 * (s0 * s0 * (E + 1)) ≤ 2 ^ 68 * 2 ^ (32 * L) := le_trans h4 (Nat.mul_le_mul_right _ hc)
          _ = 2 ^ (32 * L + 68) := by rw [← Nat.pow_add, Nat.add_comm]
      have hV_big : 100 * (s0 * s0 * (E + 1)) + 100 * (s0 * 2 ^ L) + 100 * (L + 1) * 2 ^ (2 * L) + 1000 ≤ V := by
        have h1 : 100 * (s0 * 2 ^ L) ≤ 2 ^ (32 * L + 68) := by
          have hL9 : (L + 1) ^ 9 ≤ 2 ^ (20 * L) := le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)) hL20_pow
          have h2p : 2 ^ (6 * L) * 2 ^ L ≤ 2 ^ (12 * L) := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
          have h3 : (L + 1) ^ 9 * 2 ^ (6 * L) * 2 ^ L ≤ 2 ^ (32 * L) := by
            rw [mul_assoc]
            calc (L + 1) ^ 9 * (2 ^ (6 * L) * 2 ^ L) ≤ 2 ^ (20 * L) * 2 ^ (12 * L) := Nat.mul_le_mul hL9 h2p
              _ = 2 ^ (32 * L) := by rw [← Nat.pow_add]; ring_nf
          have hc : 100 * (400 * 101 ^ 3) ≤ 2 ^ 68 := by decide
          calc 100 * (s0 * 2 ^ L)
              ≤ 100 * (400 * 101 ^ 3 * (L + 1) ^ 9 * 2 ^ (6 * L) * 2 ^ L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs0_le)
            _ = (100 * (400 * 101 ^ 3)) * ((L + 1) ^ 9 * 2 ^ (6 * L) * 2 ^ L) := by ring
            _ ≤ 2 ^ 68 * 2 ^ (32 * L) := Nat.mul_le_mul hc h3
            _ = 2 ^ (32 * L + 68) := by rw [← Nat.pow_add, Nat.add_comm]
        have h2 : 100 * (L + 1) * 2 ^ (2 * L) + 1000 ≤ 2 ^ (32 * L + 68) := by
          have hL1 : (L + 1) * 2 ^ (2 * L) ≤ 2 ^ (32 * L) := by
            calc (L + 1) * 2 ^ (2 * L) ≤ 2 ^ L * 2 ^ (2 * L) := Nat.mul_le_mul_right _ hL_2L
              _ = 2 ^ (3 * L) := by rw [← Nat.pow_add]; ring_nf
              _ ≤ 2 ^ (32 * L) := Nat.pow_le_pow_right (by decide) (by omega)
          have hpos : 1 ≤ 2 ^ (32 * L) := Nat.two_pow_pos _
          have h1100 : 100 * (L + 1) * 2 ^ (2 * L) + 1000 ≤ 1100 * 2 ^ (32 * L) := by
            have h1 : 100 * (L + 1) * 2 ^ (2 * L) = 100 * ((L + 1) * 2 ^ (2 * L)) := by ring
            rw [h1]; clear * - hL1 hpos; omega
          have h268 : 1100 ≤ 2 ^ 68 := by decide
          calc 100 * (L + 1) * 2 ^ (2 * L) + 1000
              ≤ 1100 * 2 ^ (32 * L) := h1100
            _ ≤ 2 ^ 68 * 2 ^ (32 * L) := Nat.mul_le_mul_right _ h268
            _ = 2 ^ (32 * L + 68) := by rw [← Nat.pow_add, Nat.add_comm]
        have h3 : 4 * 2 ^ (32 * L + 68) ≤ V := by
          rw [show 4 * 2 ^ (32 * L + 68) = 2 ^ (32 * L + 70) by rw [show 32 * L + 70 = (32 * L + 68) + 2 by omega, Nat.pow_add]; ring]
          exact hpow_le_V (32 * L + 70) (by omega)
        clear * - hs0sqE_le h1 h2 h3; omega
      have h2L_le_22L : 2 ^ L ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by decide) (by omega)
      have hSq_V : 12 * L * 2 ^ (2 * L) + 12 * 2 ^ (2 * L) + 20 ≤ V := by
        have h1 : 12 * L * 2 ^ (2 * L) + 12 * 2 ^ (2 * L) = 12 * ((L + 1) * 2 ^ (2 * L)) := by ring
        have h2 : 100 * (L + 1) * 2 ^ (2 * L) = 100 * ((L + 1) * 2 ^ (2 * L)) := by ring
        rw [h1]; rw [h2] at hV_big; clear * - hV_big; omega
      have hW_V : (L + 1) * 2 ^ L + 2 ^ L + 20 ≤ V := by
        have h1 : (L + 1) * 2 ^ L ≤ (L + 1) * 2 ^ (2 * L) := Nat.mul_le_mul_left _ h2L_le_22L
        have h2 : 2 ^ L ≤ (L + 1) * 2 ^ (2 * L) := le_trans h2L_le_22L (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
        have h3 : 100 * (L + 1) * 2 ^ (2 * L) = 100 * ((L + 1) * 2 ^ (2 * L)) := by ring
        rw [h3] at hV_big; clear * - h1 h2 hV_big; omega
      have haddShift_le : 2 * (6 * (s0 * s0 * E) + sumSq) + 10 * 2 ^ L + 100 ≤ V := by
        have h1 : s0 * s0 * E ≤ s0 * s0 * (E + 1) := Nat.mul_le_mul_left _ (Nat.le_succ E)
        have h2 : 2 * (12 * L * 2 ^ (2 * L)) ≤ 24 * ((L + 1) * 2 ^ (2 * L)) := by
          rw [show 2 * (12 * L * 2 ^ (2 * L)) = 24 * (L * 2 ^ (2 * L)) by ring]
          exact Nat.mul_le_mul_left 24 (Nat.mul_le_mul_right (2 ^ (2 * L)) (Nat.le_succ L))
        have h3 : 10 * 2 ^ L ≤ 10 * ((L + 1) * 2 ^ (2 * L)) :=
          Nat.mul_le_mul_left 10 (le_trans h2L_le_22L (Nat.le_mul_of_pos_left _ (Nat.succ_pos L)))
        have h4 : 100 * (L + 1) * 2 ^ (2 * L) = 100 * ((L + 1) * 2 ^ (2 * L)) := by ring
        rw [h4] at hV_big
        clear * - h1 hSq_le h2 h3 hV_big; omega
      have hs0_V : dimerS0 E W + E + W + 100 ≤ V := by
        have h1 : s0 ≤ s0 * s0 * (E + 1) := by
          have hs0_1 : 1 ≤ s0 := by
            have := (dimerS0_ge_bound E W).2.1; dsimp only [s0]; omega
          exact le_trans (Nat.le_mul_of_pos_right _ hs0_1) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        have hW2 : W ≤ (L + 1) * 2 ^ (2 * L) := le_trans hW_le (Nat.mul_le_mul_left _ h2L_le_22L)
        have hE2 : E ≤ (L + 1) * 2 ^ (2 * L) := le_trans (by clear * - hNE_le; omega) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
        have h4 : 100 * (L + 1) * 2 ^ (2 * L) = 100 * ((L + 1) * 2 ^ (2 * L)) := by ring
        rw [h4] at hV_big
        change s0 + E + W + 100 ≤ V; clear * - h1 hW2 hE2 hV_big; omega
      have hs0_le_s0sq : s0 ≤ s0 * s0 := Nat.le_mul_of_pos_right _ (by have := (dimerS0_ge_bound E W).2.1; dsimp only [s0]; omega)
      have hs0sq_le_E : s0 * s0 ≤ s0 * s0 * (E + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      -- Pass 1 + dimerS0 via `scale3StepPass1BImp_run`
      obtain ⟨sS0, hsS0_run, hsS0_mem, hsS0_r2, hsS0_r3, hsS0_r11, hsS0_r13, hsS0_r15⟩ :=
        scale3StepPass1BImp_run hparse hlen_L hxs_getD_lt hV_ge_base hW_V hSq_V
          (fun j hj => by rw [hsv_mem]; exact hmem_getD j hj) hsv_r2 hsv_r3 hsv_r13 hs0_V
      -- Header via `scale3StepHdrBImp_run`
      obtain ⟨sHdr, hsHdr_run, hsHdr_in, hsHdr_r2, hsHdr_r3, hsHdr_r11, hsHdr_r13, hsHdr_r14, hsHdr_out⟩ :=
        scale3StepHdrBImp_run hparse hlen_L hxs_getD_le hV_ge_base hV_big hs0_le_s0sq hs0sq_le_E haddShift_le hM_ge
          (fun j hj => by rw [hsS0_mem, hsv_mem]; exact hmem_getD j hj) hsS0_r2 hsS0_r3 hsS0_r11 hsS0_r13 hsS0_r15
      -- Pass 2 via `scale3StepPass2BImp_run`
      set addShift := 6 * (s0 * s0 * E) + sumSq
      set hdrList : List ℕ := [N + 2 * E, 3 * E,
        encZAddNat (encZScaleNat 4 (xs[2]?.getD 0)) (2 * addShift),
        encZAddNat (encZScaleNat 4 (xs[3]?.getD 0)) 2,
        encZAddNat (encZScaleNat 4 (xs[4]?.getD 0)) 3]
      obtain ⟨sL2, hsL2_run, hsL2_in, hsL2_r2, hsL2_r3, hsL2_r11, hsL2_r13, hsL2_r14, hsL2_out⟩ :=
        scale3StepPass2BImp_run hparse hlen_L hxs_getD_le hV_ge_base hM_ge rfl
          hsHdr_in hsHdr_r2 hsHdr_r3 hsHdr_r11 hsHdr_r13 hsHdr_r14 hsHdr_out
      -- Pass 3 via `scale3StepPass3BImp_run`
      set scSitesN : List ℕ := (List.range N).flatMap fun q =>
        [encZScaleNat 3 (xs[5 + 2 * q]?.getD 0), encZScaleNat 3 (xs[5 + 2 * q + 1]?.getD 0)]
      have hscN_len : scSitesN.length = 2 * N := by dsimp only [scSitesN]; rw [List.length_flatMap]; simp [mul_comm]
      set pref2 := hdrList ++ scSitesN
      have hpref2_len : pref2.length = 5 + 2 * N := by
        simp only [pref2, hdrList, List.length_append, List.length_cons, List.length_nil, hscN_len]
      obtain ⟨sL3, hsL3_run, hsL3_in, hsL3_r2, hsL3_r3, hsL3_r11, hsL3_r13, hsL3_r14, hsL3_out⟩ :=
        scale3StepPass3BImp_run hparse hlen_L hxs_getD_le hV_ge_base hM_ge hpref2_len
          hsL2_in hsL2_r2 hsL2_r3 hsL2_r11 hsL2_r13 hsL2_r14 hsL2_out
      -- Pass 4 via `scale3StepPass4BImp_run`
      obtain ⟨p4a, hp4a_eq, _, hp4a_m, hp4a_s, hp4a_u⟩ := exists_setReg sL3 12 (4 * s0)
      obtain ⟨p4b, hp4b_eq, _, hp4b_m, hp4b_s, hp4b_u⟩ := exists_setReg p4a 15 (s0 * s0)
      obtain ⟨p4c, hp4c_eq, _, hp4c_m, hp4c_s, hp4c_u⟩ := exists_setReg p4b 15 (4 * (s0 * s0))
      have hstep_p4a := imp_assign_step (dst := 12) (e := .mul (.const 4) (.reg 11)) (V := V) (M := M) hp4a_eq
        (by simp [RExpr.eval, hsL3_r11])
        (by simp only [RExpr.maxVal, RExpr.eval, hsL3_r11]; (repeat' apply max_le); all_goals (clear * - hs0_le_s0sq hs0sq_le_E hV_big; omega))
      have hstep_p4b := imp_assign_step (dst := 15) (e := .mul (.reg 11) (.reg 11)) (V := V) (M := M) hp4b_eq
        (by simp [RExpr.eval, hp4a_u 11 (by decide), hsL3_r11])
        (by simp only [RExpr.maxVal, RExpr.eval, hp4a_u 11 (by decide), hsL3_r11]; (repeat' apply max_le); all_goals (clear * - hs0_le_s0sq hs0sq_le_E hV_big; omega))
      have hstep_p4c := imp_assign_step (dst := 15) (e := .mul (.const 4) (.reg 15)) (V := V) (M := M) hp4c_eq
        (by simp [RExpr.eval, hp4b_s])
        (by simp only [RExpr.maxVal, RExpr.eval, hp4b_s]; (repeat' apply max_le); all_goals (clear * - hs0sq_le_E hV_big; omega))
      set dmSitesE : List ℕ := (List.range E).flatMap fun j =>
        let base := 5 + 2 * N + 3 * j
        let u := xs[base]?.getD 0; let v := xs[base + 1]?.getD 0
        let exu := xs[5 + 2 * u]?.getD 0; let eyu := xs[5 + 2 * u + 1]?.getD 0
        let exv := xs[5 + 2 * v]?.getD 0; let eyv := xs[5 + 2 * v + 1]?.getD 0
        [encZAddNat (encZScaleNat 2 exu) exv, encZAddNat (encZScaleNat 2 eyu) eyv,
         encZAddNat exu (encZScaleNat 2 exv), encZAddNat eyu (encZScaleNat 2 eyv)]
      have hdmE_len : dmSitesE.length = 4 * E := by
        dsimp only [dmSitesE]; rw [List.length_flatMap]; simp [mul_comm]
      set pref3 := pref2 ++ dmSitesE
      have hpref3_len : pref3.length = 5 + 2 * N + 4 * E := by simp [pref3, hpref2_len, hdmE_len]
      obtain ⟨sL4, hsL4_run, hsL4_r13, hsL4_r14, hsL4_out⟩ :=
        scale3StepPass4BImp_run hparse hlen_L hxs_getD_le hV_ge_base hV_big hs0_le_s0sq hs0sq_le_E hM_ge hpref3_len
          (fun j hj => by rw [hp4c_m, hp4b_m, hp4a_m]; exact hsL3_in j hj)
          ((hp4c_u 2 (by decide)).trans ((hp4b_u 2 (by decide)).trans ((hp4a_u 2 (by decide)).trans hsL3_r2)))
          ((hp4c_u 3 (by decide)).trans ((hp4b_u 3 (by decide)).trans ((hp4a_u 3 (by decide)).trans hsL3_r3)))
          ((hp4c_u 12 (by decide)).trans ((hp4b_u 12 (by decide)).trans hp4a_s))
          hp4c_s
          ((hp4c_u 13 (by decide)).trans ((hp4b_u 13 (by decide)).trans ((hp4a_u 13 (by decide)).trans hsL3_r13)))
          ((hp4c_u 14 (by decide)).trans ((hp4b_u 14 (by decide)).trans ((hp4a_u 14 (by decide)).trans hsL3_r14)))
          (fun j hj => by rw [hp4c_m, hp4b_m, hp4a_m]; exact hsL3_out j hj)
      set newEdE : List ℕ := (List.range E).flatMap fun j =>
        let base := 5 + 2 * N + 3 * j
        let u := xs[base]?.getD 0; let v := xs[base + 1]?.getD 0; let ew := xs[base + 2]?.getD 0
        [u, N + 2 * j, 8 * s0, v, N + 2 * j + 1, encZScaleNat (4 * s0) ew, N + 2 * j, N + 2 * j + 1, 4 * (s0 * s0)]
      have hneE_len : newEdE.length = 9 * E := by
        dsimp only [newEdE]; rw [List.length_flatMap]; simp [mul_comm]
      have hres_eq : scale3StepFlat xs = pref3 ++ newEdE := by
        unfold scale3StepFlat; rw [hparse]
        simp only [hN_eq, hE_eq, pref3, pref2, hdrList, scSitesN, dmSitesE, newEdE, List.append_assoc]
        rfl
      have hres_len : (scale3StepFlat xs).length = 5 + 2 * N + 4 * E + 9 * E := by
        rw [hres_eq, List.length_append, hpref3_len, hneE_len]
      have hbody_run := hsS0_run.seq (hsHdr_run.seq (hsL2_run.seq (hsL3_run.seq
        (hstep_p4a.seq (hstep_p4b.seq (hstep_p4c.seq (hsL4_run.seq (BImp.Run.skip _ V M))))))))
      have hbr := BImp.Run.ifNz_true (c := .reg 1) (e := .skip) (by simp [RExpr.eval, hsv_r1])
        (by simp [RExpr.maxVal, hsv_r1]; clear * - hV_ge_base; omega) hbody_run
      have htot_run : scale3StepBImp.Run st sL4 (pSteps.eval L) V M :=
        (hp1.seq (hp2.seq (hsv_run.seq (hbr.seq (BImp.Run.skip _ V M))))).mono
          (by simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, RExpr.steps]
              clear * - hlen_L hNE_le; omega) le_rfl le_rfl
      refine ⟨sL4, htot_run, (bimpRun_out_eq scale3StepBImp_noWriteUnary htot_run).trans hout_nil,
        by rw [hres_len]; exact hsL4_r14,
        by rw [hsL4_r13, hres_len]; clear * - hlen_L hNE_le hV_ge_base; omega,
        by rw [hsL4_r13, hres_len]; clear * - hlen_L hNE_le hM_ge; omega,
        by rw [hres_len]; simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; clear * - hNE_le; omega,
        fun j hj => by simp only [hsL4_r13, hres_eq]; exact hsL4_out j (by simpa [hres_eq] using hj)⟩

/-- **Flat Equivalence for `scale3StepFlat` and `scale3StepStruct`**. -/
theorem scale3StepFlat_eq (G : GridHeisInt) (hwf : G.WellFormed) :
    scale3StepFlat (gridHeisIntToNatList G) = gridHeisIntToNatList (scale3StepStruct G) := by
  set xs := gridHeisIntToNatList G
  have hparse : natListToGridHeisInt? xs = some G := natListToGridHeisInt?_enc G hwf
  obtain ⟨_, _, hN_eq, hE_eq, _, _, _, _, _, _⟩ := natListToGridHeisInt?_eq_some hparse
  have hS_len : G.sites.length = G.N := hwf.1
  have hE_ok : ∀ e ∈ G.edges, e.1 < e.2.1 ∧ e.2.1 < G.N ∧ e.2.2 ≠ 0 := hwf.2.2.1
  have hxs_hdr : xs[2]?.getD 0 = encZ G.constShift ∧ xs[3]?.getD 0 = encZ G.alpha ∧ xs[4]?.getD 0 = encZ G.beta := by
    refine ⟨rfl, rfl, rfl⟩
  have hflS_len : (G.sites.flatMap fun p => [encZ p.1, encZ p.2]).length = 2 * G.N := by
    rw [List.length_flatMap]; simp [hS_len, mul_comm]
  have hxs_site : ∀ q (hq : q < G.N),
      xs[5 + 2 * q]?.getD 0 = encZ (G.sites[q]'(by omega)).1 ∧
      xs[5 + 2 * q + 1]?.getD 0 = encZ (G.sites[q]'(by omega)).2 := fun q hq => by
    have hgen : ∀ (l : List Point) (i : ℕ) (hi : i < l.length) (o : ℕ) (ho : o < 2),
        (l.flatMap fun p => [encZ p.1, encZ p.2])[2 * i + o]? =
        some ([encZ (l[i]'hi).1, encZ (l[i]'hi).2][o]'(by simp; omega)) := by
      intro l; induction l with
      | nil => intro i hi; simp at hi
      | cons p tl ih =>
        intro i hi o ho; cases i with
        | zero =>
          simp only [List.flatMap_cons, mul_zero, zero_add]
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]; rfl
        | succ i' =>
          simp only [List.flatMap_cons]
          rw [List.getElem?_append_right (by simp; omega),
              show 2 * (i' + 1) + o - ([encZ p.1, encZ p.2] : List ℕ).length = 2 * i' + o by simp; omega]
          simpa using ih i' (by simpa using hi) o ho
    have hpre : ([G.N, G.edges.length, encZ G.constShift, encZ G.alpha, encZ G.beta] : List ℕ).length = 5 := rfl
    refine ⟨?_, ?_⟩
    · dsimp only [xs, gridHeisIntToNatList]
      rw [List.getElem?_append_left (by simp [hflS_len]; omega),
          List.getElem?_append_right (by rw [hpre]; omega), hpre,
          show 5 + 2 * q - 5 = 2 * q + 0 by omega]
      exact congrArg (fun o => o.getD 0) (hgen G.sites q (by omega) 0 (by decide))
    · dsimp only [xs, gridHeisIntToNatList]
      rw [List.getElem?_append_left (by simp [hflS_len]; omega),
          List.getElem?_append_right (by rw [hpre]; omega), hpre,
          show 5 + 2 * q + 1 - 5 = 2 * q + 1 by omega]
      exact congrArg (fun o => o.getD 0) (hgen G.sites q (by omega) 1 (by decide))
  have hxs_edge : ∀ k (hk : k < G.edges.length),
      xs[5 + 2 * G.N + 3 * k]?.getD 0 = (G.edges[k]'hk).1 ∧
      xs[5 + 2 * G.N + 3 * k + 1]?.getD 0 = (G.edges[k]'hk).2.1 ∧
      xs[5 + 2 * G.N + 3 * k + 2]?.getD 0 = encZ (G.edges[k]'hk).2.2 := fun k hk => by
    have hgen : ∀ (l : List (ℕ × ℕ × ℤ)) (i : ℕ) (hi : i < l.length) (o : ℕ) (ho : o < 3),
        (l.flatMap fun e => [e.1, e.2.1, encZ e.2.2])[3 * i + o]? =
        some ([(l[i]'hi).1, (l[i]'hi).2.1, encZ (l[i]'hi).2.2][o]'(by simp; omega)) := by
      intro l; induction l with
      | nil => intro i hi; simp at hi
      | cons e tl ih =>
        intro i hi o ho; cases i with
        | zero =>
          simp only [List.flatMap_cons, mul_zero, zero_add]
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]; rfl
        | succ i' =>
          simp only [List.flatMap_cons]
          rw [List.getElem?_append_right (by simp; omega),
              show 3 * (i' + 1) + o - ([e.1, e.2.1, encZ e.2.2] : List ℕ).length = 3 * i' + o by simp; omega]
          simpa using ih i' (by simpa using hi) o ho
    have hpre : ([G.N, G.edges.length, encZ G.constShift, encZ G.alpha, encZ G.beta] ++
        (G.sites.flatMap fun p => [encZ p.1, encZ p.2])).length = 5 + 2 * G.N := by simp [hflS_len]; omega
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [xs, gridHeisIntToNatList]
      rw [List.getElem?_append_right (by rw [hpre]; omega), hpre,
          show 5 + 2 * G.N + 3 * k - (5 + 2 * G.N) = 3 * k + 0 by omega]
      exact congrArg (fun o => o.getD 0) (hgen G.edges k hk 0 (by decide))
    · dsimp only [xs, gridHeisIntToNatList]
      rw [List.getElem?_append_right (by rw [hpre]; omega), hpre,
          show 5 + 2 * G.N + 3 * k + 1 - (5 + 2 * G.N) = 3 * k + 1 by omega]
      exact congrArg (fun o => o.getD 0) (hgen G.edges k hk 1 (by decide))
    · dsimp only [xs, gridHeisIntToNatList]
      rw [List.getElem?_append_right (by rw [hpre]; omega), hpre,
          show 5 + 2 * G.N + 3 * k + 2 - (5 + 2 * G.N) = 3 * k + 2 by omega]
      exact congrArg (fun o => o.getD 0) (hgen G.edges k hk 2 (by decide))
  have hW_eq : 1 + (xs[2]?.getD 0) / 2 +
      ((List.range G.edges.length).map fun k => (xs[5 + 2 * G.N + 3 * k + 2]?.getD 0) / 2).sum =
      dimerW G.constShift G.edges := by
    rw [hxs_hdr.1, encZ_div2]
    dsimp only [dimerW]; congr 1
    have hgen : ((List.range G.edges.length).map fun k => (xs[5 + 2 * G.N + 3 * k + 2]?.getD 0) / 2) =
        G.edges.map fun e => e.2.2.natAbs := by
      apply List.ext_getElem (by simp)
      intro k hk _; have hk' : k < G.edges.length := by simpa using hk
      simp only [List.getElem_map, List.getElem_range, (hxs_edge k hk').2.2, encZ_div2]
    rw [hgen]
  have hSq_eq : ((List.range G.edges.length).map fun k =>
      let mag := (xs[5 + 2 * G.N + 3 * k + 2]?.getD 0) / 2
      6 * (1 + mag * mag)).sum =
      (G.edges.map fun e => 6 * (1 + e.2.2.natAbs * e.2.2.natAbs)).sum := by
    congr 1; apply List.ext_getElem (by simp)
    intro k hk _; have hk' : k < G.edges.length := by simpa using hk
    simp only [List.getElem_map, List.getElem_range, (hxs_edge k hk').2.2, encZ_div2]
  have hsc_eq : ((List.range G.N).flatMap fun q =>
      [encZScaleNat 3 (xs[5 + 2 * q]?.getD 0), encZScaleNat 3 (xs[5 + 2 * q + 1]?.getD 0)]) =
      (G.sites.map (ptScale 3)).flatMap fun p => [encZ p.1, encZ p.2] := by
    have hgen : ∀ n (hn : n ≤ G.N),
        ((List.range n).flatMap fun q =>
          [encZScaleNat 3 (xs[5 + 2 * q]?.getD 0), encZScaleNat 3 (xs[5 + 2 * q + 1]?.getD 0)]) =
        ((G.sites.take n).map (ptScale 3)).flatMap fun p => [encZ p.1, encZ p.2] := by
      intro n; induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.flatMap_append, ih (by omega),
            List.take_succ_eq_append_getElem (by omega), List.map_append, List.flatMap_append]
        congr 1
        have ⟨hx, hy⟩ := hxs_site k (by omega)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
          hx, hy, encZScaleNat_encZ, ptScale]; rfl
    have h := hgen G.N le_rfl
    rw [List.take_of_length_le (le_of_eq hS_len)] at h; exact h
  have hdm_eq : ((List.range G.edges.length).flatMap fun k =>
      let base := 5 + 2 * G.N + 3 * k
      let u := xs[base]?.getD 0; let v := xs[base + 1]?.getD 0
      let exu := xs[5 + 2 * u]?.getD 0; let eyu := xs[5 + 2 * u + 1]?.getD 0
      let exv := xs[5 + 2 * v]?.getD 0; let eyv := xs[5 + 2 * v + 1]?.getD 0
      [encZAddNat (encZScaleNat 2 exu) exv, encZAddNat (encZScaleNat 2 eyu) eyv,
       encZAddNat exu (encZScaleNat 2 exv), encZAddNat eyu (encZScaleNat 2 eyv)]) =
      (G.edges.flatMap fun e =>
        let pu := G.sites[e.1]?.getD (0, 0); let pv := G.sites[e.2.1]?.getD (0, 0)
        [(2 * pu.1 + pv.1, 2 * pu.2 + pv.2), (pu.1 + 2 * pv.1, pu.2 + 2 * pv.2)]).flatMap
        fun p => [encZ p.1, encZ p.2] := by
    have hgen : ∀ n (hn : n ≤ G.edges.length),
        ((List.range n).flatMap fun k =>
          let base := 5 + 2 * G.N + 3 * k
          let u := xs[base]?.getD 0; let v := xs[base + 1]?.getD 0
          let exu := xs[5 + 2 * u]?.getD 0; let eyu := xs[5 + 2 * u + 1]?.getD 0
          let exv := xs[5 + 2 * v]?.getD 0; let eyv := xs[5 + 2 * v + 1]?.getD 0
          [encZAddNat (encZScaleNat 2 exu) exv, encZAddNat (encZScaleNat 2 eyu) eyv,
           encZAddNat exu (encZScaleNat 2 exv), encZAddNat eyu (encZScaleNat 2 eyv)]) =
        ((G.edges.take n).flatMap fun e =>
          let pu := G.sites[e.1]?.getD (0, 0); let pv := G.sites[e.2.1]?.getD (0, 0)
          [(2 * pu.1 + pv.1, 2 * pu.2 + pv.2), (pu.1 + 2 * pv.1, pu.2 + 2 * pv.2)]).flatMap
          fun p => [encZ p.1, encZ p.2] := by
      intro n; induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.flatMap_append, ih (by omega),
            List.take_succ_eq_append_getElem (by omega), List.flatMap_append, List.flatMap_append]
        congr 1
        have he := hxs_edge k (by omega)
        have hok := hE_ok (G.edges[k]'(by omega)) (List.getElem_mem (by omega))
        have hsu := hxs_site (G.edges[k]'(by omega)).1 (by omega)
        have hsv := hxs_site (G.edges[k]'(by omega)).2.1 hok.2.1
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          he.1, he.2.1, hsu.1, hsu.2, hsv.1, hsv.2,
          List.getElem?_eq_getElem (by omega : (G.edges[k]'(by omega)).1 < G.sites.length),
          List.getElem?_eq_getElem (by omega : (G.edges[k]'(by omega)).2.1 < G.sites.length),
          Option.getD_some, encZScaleNat_encZ, encZAddNat_encZ]
        rfl
    simpa using hgen G.edges.length le_rfl
  set s0 := dimerS0 G.edges.length (dimerW G.constShift G.edges)
  have hed_eq : ((List.range G.edges.length).flatMap fun k =>
      let base := 5 + 2 * G.N + 3 * k
      let u := xs[base]?.getD 0; let v := xs[base + 1]?.getD 0; let ew := xs[base + 2]?.getD 0
      [u, G.N + 2 * k, 8 * s0, v, G.N + 2 * k + 1, encZScaleNat (4 * s0) ew,
       G.N + 2 * k, G.N + 2 * k + 1, 4 * (s0 * s0)]) =
      (scale3StepStruct G).edges.flatMap fun e => [e.1, e.2.1, encZ e.2.2] := by
    dsimp only [scale3StepStruct]
    rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro k hk; rw [List.mem_range] at hk
    have he := hxs_edge k hk
    simp only [List.getElem?_eq_getElem hk, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, he.1, he.2.1, he.2.2, encZScaleNat_encZ]
    rw [show (8 * s0 : ℕ) = encZ ((4 * s0 : ℕ) : ℤ) by rw [encZ_ofNat]; ring,
        show (4 * (s0 * s0) : ℕ) = encZ ((2 * (s0 * s0) : ℕ) : ℤ) by rw [encZ_ofNat]; ring]
  have hed_len : (scale3StepStruct G).edges.length = 3 * G.edges.length := by
    dsimp only [scale3StepStruct]
    rw [List.length_flatMap]
    have hgen : ∀ n (hn : n ≤ G.edges.length),
        ((List.range n).map fun k =>
          (match G.edges[k]? with
           | some e => [(e.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ)),
                        (e.2.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ) * e.2.2),
                        (G.N + 2 * k, G.N + 2 * k + 1, ((2 * (s0 * s0) : ℕ) : ℤ))]
           | none => []).length).sum = 3 * n := by
      intro n; induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
        simp [List.getElem?_eq_getElem (by omega : k < G.edges.length)]; omega
    exact hgen G.edges.length le_rfl
  dsimp only [scale3StepFlat]
  rw [hparse]; dsimp only
  rw [hN_eq, hE_eq, hW_eq, hSq_eq, hxs_hdr.1, hxs_hdr.2.1, hxs_hdr.2.2, hsc_eq, hdm_eq, hed_eq]
  have hecs : encZAddNat (encZScaleNat 4 (encZ G.constShift))
      (2 * (6 * (s0 * s0 * G.edges.length) + (G.edges.map fun e => 6 * (1 + e.2.2.natAbs * e.2.2.natAbs)).sum)) =
      encZ (scale3StepStruct G).constShift := by
    rw [encZScaleNat_encZ, ← encZ_ofNat, encZAddNat_encZ]; rfl
  have hea : encZAddNat (encZScaleNat 4 (encZ G.alpha)) 2 = encZ (scale3StepStruct G).alpha := by
    rw [encZScaleNat_encZ, show (2 : ℕ) = encZ 1 by rfl, encZAddNat_encZ]; rfl
  have heb : encZAddNat (encZScaleNat 4 (encZ G.beta)) 3 = encZ (scale3StepStruct G).beta := by
    rw [encZScaleNat_encZ, show (3 : ℕ) = encZ (-1) by rfl, encZAddNat_encZ]
    exact congrArg encZ (by dsimp only [scale3StepStruct]; omega)
  rw [hecs, hea, heb]
  simp only [gridHeisIntToNatList, hed_len]
  simp only [scale3StepStruct, List.flatMap_append, List.append_assoc]

lemma scale3Step_edge_sum_eq (N0 N s0 k : ℕ) (e : ℕ × ℕ × ℤ) :
    (([(e.1, N + 2 * k, ((4 * s0 : ℕ) : ℤ)),
       (e.2.1, N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ) * e.2.2),
       (N + 2 * k, N + 2 * k + 1, ((2 * (s0 * s0) : ℕ) : ℤ))].map fun (e' : ℕ × ℕ × ℤ) =>
      (e'.2.2 : ℂ) • heisOr0 N0 e'.1 e'.2.1).sum) =
    (((((2 * s0 : ℕ) : ℝ) ^ 2 * (1 / 2) : ℝ) : ℂ) • heisOr0 N0 (N + 2 * k) (N + 2 * k + 1)) +
    (((((2 * s0 : ℕ) : ℝ) * 2 : ℝ) : ℂ) • heisOr0 N0 e.1 (N + 2 * k) +
     ((((2 * s0 : ℕ) : ℝ) * (2 * (e.2.2 : ℝ)) : ℝ) : ℂ) • heisOr0 N0 e.2.1 (N + 2 * k + 1)) := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hc0 : (((2 * (s0 * s0) : ℕ) : ℤ) : ℂ) = (((((2 * s0 : ℕ) : ℝ) ^ 2 * (1 / 2) : ℝ)) : ℂ) := by push_cast; ring
  have hc1 : (((4 * s0 : ℕ) : ℤ) : ℂ) = ((((2 * s0 : ℕ) : ℝ) * 2 : ℝ) : ℂ) := by push_cast; ring
  have hc2 : (((4 * s0 : ℕ) * e.2.2 : ℤ) : ℂ) = ((((2 * s0 : ℕ) : ℝ) * (2 * (e.2.2 : ℝ)) : ℝ) : ℂ) := by push_cast; ring
  rw [hc0, hc1, hc2]; abel

set_option maxHeartbeats 1600000 in
/-- **Full Geometric + Spectral + Norm Specification for `scale3StepStruct`**. -/
theorem scale3StepStruct_spec (G : GridHeisInt) (hwf : G.WellFormed)
    (htri : ∀ e ∈ G.edges, triAdj (G.sites[e.1]?.getD (0, 0)) (G.sites[e.2.1]?.getD (0, 0)))
    (hgap : G.alpha + 4 ≤ G.beta) :
    let G' := scale3StepStruct G
    ∃ (hwf' : G'.WellFormed),
      G'.N = G.N + 2 * G.edges.length ∧
      G'.edges.length = 3 * G.edges.length ∧
      (∀ e ∈ G'.edges, triAdj (G'.sites[e.1]?.getD (0, 0)) (G'.sites[e.2.1]?.getD (0, 0))) ∧
      (∀ q (hq : q < G.N), G'.sites[q]?.getD (0, 0) = ptScale 3 (G.sites[q]?.getD (0, 0))) ∧
      (∀ k (hk : k < G.edges.length),
        let pu := G.sites[(G.edges[k]'hk).1]?.getD (0, 0)
        let pv := G.sites[(G.edges[k]'hk).2.1]?.getD (0, 0)
        G'.sites[G.N + 2 * k]?.getD (0, 0) = ptAdd (ptScale 3 pu) (ptSub pv pu) ∧
        G'.sites[G.N + 2 * k + 1]?.getD (0, 0) = ptAdd (ptScale 3 pu) (ptScale 2 (ptSub pv pu))) ∧
      (∀ e ∈ G'.edges,
        ∃ (k : ℕ) (hk : k < G.edges.length),
          let pu := G.sites[(G.edges[k]'hk).1]?.getD (0, 0)
          let d := ptSub (G.sites[(G.edges[k]'hk).2.1]?.getD (0, 0)) pu
          (G'.sites[e.1]?.getD (0, 0) = ptScale 3 pu ∧ G'.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 3 pu) d) ∨
          (G'.sites[e.1]?.getD (0, 0) = ptAdd (ptScale 3 pu) (ptScale 3 d) ∧ G'.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 3 pu) (ptScale 2 d)) ∨
          (G'.sites[e.1]?.getD (0, 0) = ptAdd (ptScale 3 pu) d ∧ G'.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 3 pu) (ptScale 2 d))) ∧
      (∀ e ∈ G'.edges, e.2.2 < 0 →
        ∃ (k : ℕ) (hk : k < G.edges.length), (G.edges[k]'hk).2.2 < 0 ∧
          let pu := G.sites[(G.edges[k]'hk).1]?.getD (0, 0)
          let pv := G.sites[(G.edges[k]'hk).2.1]?.getD (0, 0)
          G'.sites[e.1]?.getD (0, 0) = ptScale 3 pv ∧
          G'.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 3 pu) (ptScale 2 (ptSub pv pu))) ∧
      dimerW G'.constShift G'.edges ≤ 10 ^ 20 * ((G.edges.length + 1) * dimerW G.constShift G.edges) ^ 20 ∧
      G'.alpha + 4 ≤ G'.beta ∧
      G'.alpha.natAbs ≤ 4 * G.alpha.natAbs + 1 ∧
      G'.beta.natAbs ≤ 4 * G.beta.natAbs + 1 ∧
      (groundEnergy (G.toSignedHeisHam hwf).toMatrix ≤ (G.alpha : ℝ) →
        groundEnergy (G'.toSignedHeisHam hwf').toMatrix ≤ (G'.alpha : ℝ)) ∧
      ((G.beta : ℝ) ≤ groundEnergy (G.toSignedHeisHam hwf).toMatrix →
        (G'.beta : ℝ) ≤ groundEnergy (G'.toSignedHeisHam hwf').toMatrix) := by
  intro G'
  have ⟨hS_len, hS_nd, hE_ok, hE_nd⟩ := hwf
  set E := G.edges.length
  set W := dimerW G.constShift G.edges
  set s0 := dimerS0 E W
  have hW_ge1 : 1 ≤ W := by dsimp only [W, dimerW]; omega
  have hs0_ge : 400 ≤ s0 := (dimerS0_ge_bound E W).2.1
  have hs0_pos : 0 < s0 := by omega
  have hdm_len : (G.edges.flatMap fun e =>
      let pu := G.sites[e.1]?.getD (0, 0); let pv := G.sites[e.2.1]?.getD (0, 0)
      [(2 * pu.1 + pv.1, 2 * pu.2 + pv.2), (pu.1 + 2 * pv.1, pu.2 + 2 * pv.2)]).length = 2 * E := by
    rw [List.length_flatMap]; simp [E, mul_comm]
  have hS'_len : G'.sites.length = G'.N := by
    dsimp only [G', scale3StepStruct]; rw [List.length_append, List.length_map, hS_len, hdm_len]
  have hE'_len : G'.edges.length = 3 * E := by
    dsimp only [G', scale3StepStruct]; rw [List.length_flatMap]
    have hgen : ∀ n (hn : n ≤ E),
        ((List.range n).map fun k =>
          (match G.edges[k]? with
           | some e => [(e.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ)),
                        (e.2.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ) * e.2.2),
                        (G.N + 2 * k, G.N + 2 * k + 1, ((2 * (s0 * s0) : ℕ) : ℤ))]
           | none => []).length).sum = 3 * n := by
      intro n; induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk; rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
        simp [List.getElem?_eq_getElem (by omega : k < E)]; omega
    exact hgen E le_rfl
  -- Site position lookup formulas
  have hsite_orig : ∀ q (hq : q < G.N), G'.sites[q]?.getD (0, 0) = ptScale 3 (G.sites[q]?.getD (0, 0)) := fun q hq => by
    dsimp only [G', scale3StepStruct]
    rw [List.getElem?_append_left (by simp [hS_len]; omega), List.getElem?_map,
        List.getElem?_eq_getElem (by omega : q < G.sites.length)]; rfl
  have hsite_dimer : ∀ k (hk : k < E),
      let pu := G.sites[(G.edges[k]'hk).1]?.getD (0, 0)
      let pv := G.sites[(G.edges[k]'hk).2.1]?.getD (0, 0)
      G'.sites[G.N + 2 * k]?.getD (0, 0) = ptAdd (ptScale 3 pu) (ptSub pv pu) ∧
      G'.sites[G.N + 2 * k + 1]?.getD (0, 0) = ptAdd (ptScale 3 pu) (ptScale 2 (ptSub pv pu)) := fun k hk => by
    have hgen : ∀ (l : List (ℕ × ℕ × ℤ)) (i : ℕ) (hi : i < l.length) (o : ℕ) (ho : o < 2),
        (l.flatMap fun e =>
          let pu := G.sites[e.1]?.getD (0, 0); let pv := G.sites[e.2.1]?.getD (0, 0)
          [(2 * pu.1 + pv.1, 2 * pu.2 + pv.2), (pu.1 + 2 * pv.1, pu.2 + 2 * pv.2)])[2 * i + o]? =
        some (let pu := G.sites[(l[i]'hi).1]?.getD (0, 0); let pv := G.sites[(l[i]'hi).2.1]?.getD (0, 0)
              [(2 * pu.1 + pv.1, 2 * pu.2 + pv.2), (pu.1 + 2 * pv.1, pu.2 + 2 * pv.2)][o]'(by simp; omega)) := by
      intro l; induction l with
      | nil => intro i hi; simp at hi
      | cons e tl ih =>
        intro i hi o ho; cases i with
        | zero =>
          simp only [List.flatMap_cons, mul_zero, zero_add]
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]; rfl
        | succ i' =>
          simp only [List.flatMap_cons]
          rw [List.getElem?_append_right (by simp; omega)]
          simp only [List.length_cons, List.length_nil]
          rw [show 2 * (i' + 1) + o - (0 + 1 + 1) = 2 * i' + o by omega]
          simpa using ih i' (by simpa using hi) o ho
    have hmap_len : (G.sites.map (ptScale 3)).length = G.N := by simp [hS_len]
    refine ⟨?_, ?_⟩
    · dsimp only [G', scale3StepStruct]
      rw [List.getElem?_append_right (by rw [hmap_len]; omega), hmap_len,
          show G.N + 2 * k - G.N = 2 * k + 0 by omega, hgen G.edges k hk 0 (by decide)]
      dsimp only [Option.getD, List.getElem_cons_zero, ptAdd, ptScale, ptSub]; ext <;> ring
    · dsimp only [G', scale3StepStruct]
      rw [List.getElem?_append_right (by rw [hmap_len]; omega), hmap_len,
          show G.N + 2 * k + 1 - G.N = 2 * k + 1 by omega, hgen G.edges k hk 1 (by decide)]
      dsimp only [Option.getD, List.getElem_cons_succ, List.getElem_cons_zero, ptAdd, ptScale, ptSub]; ext <;> ring
  -- Site injectivity (`G'.sites.Nodup`) via `3*p + d` arithmetic
  have hdir_inj : ∀ p1 d1 p2 d2 : Point, d1 ∈ dirList → d2 ∈ dirList →
      ptAdd (ptScale 3 p1) d1 = ptAdd (ptScale 3 p2) d2 →
      (p1 = p2 ∧ d1 = d2) := by
    intro p1 d1 p2 d2 hd1 hd2 heq
    have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
    simp only [ptAdd, ptScale] at hx hy
    unfold dirList at hd1 hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd1 hd2
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (exfalso; omega) | exact ⟨Prod.ext (by omega) (by omega), rfl⟩
  have hdir12_ne : ∀ p1 d1 p2 d2 : Point, d1 ∈ dirList → d2 ∈ dirList →
      ptAdd (ptScale 3 p1) d1 = ptAdd (ptScale 3 p2) (ptScale 2 d2) →
      (p1 = ptAdd p2 d2 ∧ d1 = (-d2.1, -d2.2)) := by
    intro p1 d1 p2 d2 hd1 hd2 heq
    have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
    simp only [ptAdd, ptScale] at hx hy
    unfold dirList at hd1 hd2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd1 hd2
    rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (exfalso; omega) | exact ⟨Prod.ext (by simp [ptAdd]; omega) (by simp [ptAdd]; omega), by decide⟩
  have hdir_ne0 : ∀ p1 p2 d2 : Point, d2 ∈ dirList →
      ptScale 3 p1 ≠ ptAdd (ptScale 3 p2) d2 ∧ ptScale 3 p1 ≠ ptAdd (ptScale 3 p2) (ptScale 2 d2) := by
    intro p1 p2 d2 hd2
    unfold dirList at hd2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd2
    rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      (have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h; simp only [ptAdd, ptScale] at hx hy; omega)
  have hsite_eq_imp : ∀ i j (hi : i < G.N) (hj : j < G.N),
      G.sites[i]?.getD (0, 0) = G.sites[j]?.getD (0, 0) → i = j := fun i j hi hj heq => by
    simp only [List.getElem?_eq_getElem (by omega : i < G.sites.length),
      List.getElem?_eq_getElem (by omega : j < G.sites.length), Option.getD_some] at heq
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hS_nd) (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) heq)
  have hS'_nd : G'.sites.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hi' : i < G'.N := by omega
    have hj' : j < G'.N := by omega
    have heq' : G'.sites[i]?.getD (0, 0) = G'.sites[j]?.getD (0, 0) := by
      simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]; exact heq
    suffices i = j by exact Fin.ext this
    by_cases hiN : i < G.N <;> by_cases hjN : j < G.N
    · rw [hsite_orig i hiN, hsite_orig j hjN] at heq'
      have hp : G.sites[i]?.getD (0, 0) = G.sites[j]?.getD (0, 0) := by
        have hx := congrArg Prod.fst heq'; have hy := congrArg Prod.snd heq'
        simp only [ptScale] at hx hy; exact Prod.ext (by omega) (by omega)
      exact hsite_eq_imp i j hiN hjN hp
    · rw [hsite_orig i hiN] at heq'
      set k := (j - G.N) / 2
      have hk : k < E := by dsimp only [G', scale3StepStruct] at hj'; omega
      have hd := htri (G.edges[k]'hk) (List.getElem_mem hk)
      have hne0 := hdir_ne0 (G.sites[i]?.getD (0, 0)) (G.sites[(G.edges[k]'hk).1]?.getD (0, 0)) _ hd
      by_cases hev : (j - G.N) % 2 = 0
      · have hj_eq : j = G.N + 2 * k := by omega
        rw [hj_eq, (hsite_dimer k hk).1] at heq'; exact (hne0.1 heq').elim
      · have hj_eq : j = G.N + 2 * k + 1 := by omega
        rw [hj_eq, (hsite_dimer k hk).2] at heq'; exact (hne0.2 heq').elim
    · rw [hsite_orig j hjN] at heq'
      set k := (i - G.N) / 2
      have hk : k < E := by dsimp only [G', scale3StepStruct] at hi'; omega
      have hd := htri (G.edges[k]'hk) (List.getElem_mem hk)
      have hne0 := hdir_ne0 (G.sites[j]?.getD (0, 0)) (G.sites[(G.edges[k]'hk).1]?.getD (0, 0)) _ hd
      by_cases hev : (i - G.N) % 2 = 0
      · have hi_eq : i = G.N + 2 * k := by omega
        rw [hi_eq, (hsite_dimer k hk).1] at heq'; exact (hne0.1 heq'.symm).elim
      · have hi_eq : i = G.N + 2 * k + 1 := by omega
        rw [hi_eq, (hsite_dimer k hk).2] at heq'; exact (hne0.2 heq'.symm).elim
    · set k1 := (i - G.N) / 2; set k2 := (j - G.N) / 2
      have hk1 : k1 < E := by dsimp only [G', scale3StepStruct] at hi'; omega
      have hk2 : k2 < E := by dsimp only [G', scale3StepStruct] at hj'; omega
      have hok1 := hE_ok (G.edges[k1]'hk1) (List.getElem_mem hk1)
      have hok2 := hE_ok (G.edges[k2]'hk2) (List.getElem_mem hk2)
      have hd1 := htri (G.edges[k1]'hk1) (List.getElem_mem hk1)
      have hd2 := htri (G.edges[k2]'hk2) (List.getElem_mem hk2)
      have huv_eq_imp : (G.edges[k1]'hk1).1 = (G.edges[k2]'hk2).1 → (G.edges[k1]'hk1).2.1 = (G.edges[k2]'hk2).2.1 → k1 = k2 := by
        intro hu hv
        have hnd := List.nodup_iff_injective_getElem.mp hE_nd
        have hpair : (G.edges.map fun e => (e.1, e.2.1))[k1]'(by simp [E]; omega) =
            (G.edges.map fun e => (e.1, e.2.1))[k2]'(by simp [E]; omega) := by simp [hu, hv]
        exact congrArg Fin.val (hnd (a₁ := ⟨k1, by simp [E]; omega⟩) (a₂ := ⟨k2, by simp [E]; omega⟩) hpair)
      by_cases he1 : (i - G.N) % 2 = 0 <;> by_cases he2 : (j - G.N) % 2 = 0
      · have hi_eq : i = G.N + 2 * k1 := by omega
        have hj_eq : j = G.N + 2 * k2 := by omega
        rw [hi_eq, hj_eq, (hsite_dimer k1 hk1).1, (hsite_dimer k2 hk2).1] at heq'
        obtain ⟨hp, hd⟩ := hdir_inj _ _ _ _ hd1 hd2 heq'
        have hv : G.sites[(G.edges[k1]'hk1).2.1]?.getD (0, 0) = G.sites[(G.edges[k2]'hk2).2.1]?.getD (0, 0) := by
          have hx := congrArg Prod.fst hd; have hy := congrArg Prod.snd hd
          have hpx := congrArg Prod.fst hp; have hpy := congrArg Prod.snd hp
          simp only [ptSub] at hx hy; exact Prod.ext (by omega) (by omega)
        have hk_eq := huv_eq_imp (hsite_eq_imp _ _ (by omega) (by omega) hp) (hsite_eq_imp _ _ hok1.2.1 hok2.2.1 hv)
        omega
      · have hi_eq : i = G.N + 2 * k1 := by omega
        have hj_eq : j = G.N + 2 * k2 + 1 := by omega
        rw [hi_eq, hj_eq, (hsite_dimer k1 hk1).1, (hsite_dimer k2 hk2).2] at heq'
        obtain ⟨hp, hd⟩ := hdir12_ne _ _ _ _ hd1 hd2 heq'
        have hu1v2 : (G.edges[k1]'hk1).1 = (G.edges[k2]'hk2).2.1 := by
          apply hsite_eq_imp _ _ (by omega) hok2.2.1
          rw [hp]; simp only [ptAdd, ptSub]; ext <;> ring
        have hv1u2 : (G.edges[k1]'hk1).2.1 = (G.edges[k2]'hk2).1 := by
          apply hsite_eq_imp _ _ hok1.2.1 (by omega)
          have hx := congrArg Prod.fst hd; have hy := congrArg Prod.snd hd
          have hpx := congrArg Prod.fst hp; have hpy := congrArg Prod.snd hp
          simp only [ptSub, ptAdd] at hx hy hpx hpy; exact Prod.ext (by omega) (by omega)
        omega
      · have hi_eq : i = G.N + 2 * k1 + 1 := by omega
        have hj_eq : j = G.N + 2 * k2 := by omega
        rw [hi_eq, hj_eq, (hsite_dimer k1 hk1).2, (hsite_dimer k2 hk2).1] at heq'
        obtain ⟨hp, hd⟩ := hdir12_ne _ _ _ _ hd2 hd1 heq'.symm
        have hu2v1 : (G.edges[k2]'hk2).1 = (G.edges[k1]'hk1).2.1 := by
          apply hsite_eq_imp _ _ (by omega) hok1.2.1
          rw [hp]; simp only [ptAdd, ptSub]; ext <;> ring
        have hv2u1 : (G.edges[k2]'hk2).2.1 = (G.edges[k1]'hk1).1 := by
          apply hsite_eq_imp _ _ hok2.2.1 (by omega)
          have hx := congrArg Prod.fst hd; have hy := congrArg Prod.snd hd
          have hpx := congrArg Prod.fst hp; have hpy := congrArg Prod.snd hp
          simp only [ptSub, ptAdd] at hx hy hpx hpy; exact Prod.ext (by omega) (by omega)
        omega
      · have hi_eq : i = G.N + 2 * k1 + 1 := by omega
        have hj_eq : j = G.N + 2 * k2 + 1 := by omega
        rw [hi_eq, hj_eq, (hsite_dimer k1 hk1).2, (hsite_dimer k2 hk2).2] at heq'
        -- Rewrite `3*pu + 2*(pv - pu) = 3*pv + (pu - pv)` and use `hdir_inj`!
        have hrev : ∀ p q : Point, ptAdd (ptScale 3 p) (ptScale 2 (ptSub q p)) = ptAdd (ptScale 3 q) (ptSub p q) := fun p q => by
          unfold ptAdd ptScale ptSub; ext <;> ring
        rw [hrev, hrev] at heq'
        obtain ⟨hp, hd⟩ := hdir_inj _ _ _ _ (triAdj_symm _ _ hd1) (triAdj_symm _ _ hd2) heq'
        have hu : G.sites[(G.edges[k1]'hk1).1]?.getD (0, 0) = G.sites[(G.edges[k2]'hk2).1]?.getD (0, 0) := by
          have hx := congrArg Prod.fst hd; have hy := congrArg Prod.snd hd
          have hpx := congrArg Prod.fst hp; have hpy := congrArg Prod.snd hp
          simp only [ptSub] at hx hy; exact Prod.ext (by omega) (by omega)
        have hk_eq := huv_eq_imp (hsite_eq_imp _ _ (by omega) (by omega) hu) (hsite_eq_imp _ _ hok1.2.1 hok2.2.1 hp)
        omega
  -- Edge bounds, non-zero weights, Nodup, triAdj, position, and negative-edge properties
  have hE'_ok : ∀ e ∈ G'.edges, e.1 < e.2.1 ∧ e.2.1 < G'.N ∧ e.2.2 ≠ 0 := by
    intro e he
    dsimp only [G', scale3StepStruct] at he ⊢
    rcases List.mem_flatMap.mp he with ⟨k, hk, hek⟩
    rw [List.mem_range] at hk
    simp only [List.getElem?_eq_getElem hk, List.mem_cons, List.not_mem_nil, or_false] at hek
    have hok := hE_ok (G.edges[k]'hk) (List.getElem_mem hk)
    rcases hek with rfl | rfl | rfl <;> dsimp only
    · exact ⟨by omega, by omega, by exact_mod_cast (show 4 * s0 ≠ 0 by omega)⟩
    · exact ⟨by omega, by omega, mul_ne_zero (by exact_mod_cast (show 4 * s0 ≠ 0 by omega)) hok.2.2⟩
    · exact ⟨by omega, by omega, by have := Nat.mul_pos hs0_pos hs0_pos; exact_mod_cast (show 2 * (s0 * s0) ≠ 0 by omega)⟩
  have hE'_nd : (G'.edges.map fun e => (e.1, e.2.1)).Nodup := by
    dsimp only [G', scale3StepStruct]
    rw [List.map_flatMap]
    have hgen : ∀ l : List ℕ, l.Nodup → (∀ k ∈ l, k < E) →
        (l.flatMap fun k =>
          (match G.edges[k]? with
           | some e => [(e.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ)),
                        (e.2.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ) * e.2.2),
                        (G.N + 2 * k, G.N + 2 * k + 1, ((2 * (s0 * s0) : ℕ) : ℤ))]
           | none => []).map fun (e : ℕ × ℕ × ℤ) => (e.1, e.2.1)).Nodup := by
      intro l hnd hl; induction l with
      | nil => simp
      | cons k tl ih =>
        rcases List.nodup_cons.mp hnd with ⟨hk_not, htl_nd⟩
        have hk : k < E := hl k (List.mem_cons_self ..)
        have hok := hE_ok (G.edges[k]'hk) (List.getElem_mem hk)
        simp only [List.flatMap_cons, List.getElem?_eq_getElem hk, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons]
        have hdisj : ∀ a b, (b = G.N + 2 * k ∨ b = G.N + 2 * k + 1) →
            (a, b) ∉ tl.flatMap (fun k' =>
              (match G.edges[k']? with
               | some e => [(e.1, G.N + 2 * k', ((4 * s0 : ℕ) : ℤ)),
                            (e.2.1, G.N + 2 * k' + 1, ((4 * s0 : ℕ) : ℤ) * e.2.2),
                            (G.N + 2 * k', G.N + 2 * k' + 1, ((2 * (s0 * s0) : ℕ) : ℤ))]
               | none => []).map fun (e : ℕ × ℕ × ℤ) => (e.1, e.2.1)) := by
          intro a b hb hmem
          rcases List.mem_flatMap.mp hmem with ⟨k', hk', hmem'⟩
          have hk'E : k' < E := hl k' (List.mem_cons_of_mem _ hk')
          have hne : k ≠ k' := fun h => hk_not (h ▸ hk')
          simp only [List.getElem?_eq_getElem hk'E, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem'
          rcases hmem' with h | h | h <;> (have h2 := congrArg Prod.snd h; dsimp only at h2; omega)
        refine ⟨?_, ?_, ?_, ih htl_nd (fun x hx => hl x (List.mem_cons_of_mem _ hx))⟩
        · rintro (h | h | h)
          · injection h; omega
          · injection h; omega
          · exact hdisj _ _ (Or.inl rfl) h
        · rintro (h | h)
          · injection h; omega
          · exact hdisj _ _ (Or.inr rfl) h
        · exact hdisj _ _ (Or.inr rfl)
    exact hgen (List.range E) List.nodup_range (fun k hk => List.mem_range.mp hk)
  have hwf' : G'.WellFormed := ⟨hS'_len, hS'_nd, hE'_ok, hE'_nd⟩
  have htri' : ∀ e ∈ G'.edges, triAdj (G'.sites[e.1]?.getD (0, 0)) (G'.sites[e.2.1]?.getD (0, 0)) := by
    intro e he
    dsimp only [G', scale3StepStruct] at he
    rcases List.mem_flatMap.mp he with ⟨k, hk, hek⟩
    rw [List.mem_range] at hk
    simp only [List.getElem?_eq_getElem hk, List.mem_cons, List.not_mem_nil, or_false] at hek
    have hok := hE_ok (G.edges[k]'hk) (List.getElem_mem hk)
    have hd := htri (G.edges[k]'hk) (List.getElem_mem hk)
    rcases hek with rfl | rfl | rfl <;> dsimp only
    · rw [hsite_orig _ (by omega), (hsite_dimer k hk).1]; exact triAdj_ptAdd_dir _ _ hd
    · rw [hsite_orig _ hok.2.1, (hsite_dimer k hk).2]
      have hsub : ptSub (ptAdd (ptScale 3 (G.sites[(G.edges[k]'hk).1]?.getD (0, 0)))
            (ptScale 2 (ptSub (G.sites[(G.edges[k]'hk).2.1]?.getD (0, 0)) (G.sites[(G.edges[k]'hk).1]?.getD (0, 0)))))
            (ptScale 3 (G.sites[(G.edges[k]'hk).2.1]?.getD (0, 0))) =
          ptSub (G.sites[(G.edges[k]'hk).1]?.getD (0, 0)) (G.sites[(G.edges[k]'hk).2.1]?.getD (0, 0)) := by
        unfold ptAdd ptScale ptSub; ext <;> ring
      unfold triAdj; rw [hsub]; exact triAdj_symm _ _ hd
    · rw [(hsite_dimer k hk).1, (hsite_dimer k hk).2]
      have hsub : ptSub (ptAdd (ptScale 3 (G.sites[(G.edges[k]'hk).1]?.getD (0, 0)))
            (ptScale 2 (ptSub (G.sites[(G.edges[k]'hk).2.1]?.getD (0, 0)) (G.sites[(G.edges[k]'hk).1]?.getD (0, 0)))))
            (ptAdd (ptScale 3 (G.sites[(G.edges[k]'hk).1]?.getD (0, 0)))
            (ptSub (G.sites[(G.edges[k]'hk).2.1]?.getD (0, 0)) (G.sites[(G.edges[k]'hk).1]?.getD (0, 0)))) =
          ptSub (G.sites[(G.edges[k]'hk).2.1]?.getD (0, 0)) (G.sites[(G.edges[k]'hk).1]?.getD (0, 0)) := by
        unfold ptAdd ptScale ptSub; ext <;> ring
      unfold triAdj; rw [hsub]; exact hd
  have hedges_pos : ∀ e ∈ G'.edges,
      ∃ (k : ℕ) (hk : k < E),
        let pu := G.sites[(G.edges[k]'hk).1]?.getD (0, 0)
        let d := ptSub (G.sites[(G.edges[k]'hk).2.1]?.getD (0, 0)) pu
        (G'.sites[e.1]?.getD (0, 0) = ptScale 3 pu ∧ G'.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 3 pu) d) ∨
        (G'.sites[e.1]?.getD (0, 0) = ptAdd (ptScale 3 pu) (ptScale 3 d) ∧ G'.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 3 pu) (ptScale 2 d)) ∨
        (G'.sites[e.1]?.getD (0, 0) = ptAdd (ptScale 3 pu) d ∧ G'.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 3 pu) (ptScale 2 d)) := by
    intro e he
    dsimp only [G', scale3StepStruct] at he
    rcases List.mem_flatMap.mp he with ⟨k, hk, hek⟩
    rw [List.mem_range] at hk
    simp only [List.getElem?_eq_getElem hk, List.mem_cons, List.not_mem_nil, or_false] at hek
    have hok := hE_ok (G.edges[k]'hk) (List.getElem_mem hk)
    refine ⟨k, hk, ?_⟩
    rcases hek with rfl | rfl | rfl <;> dsimp only
    · exact Or.inl ⟨hsite_orig _ (by omega), (hsite_dimer k hk).1⟩
    · refine Or.inr (Or.inl ⟨?_, (hsite_dimer k hk).2⟩)
      rw [hsite_orig _ hok.2.1]; unfold ptAdd ptScale ptSub; ext <;> ring
    · exact Or.inr (Or.inr ⟨(hsite_dimer k hk).1, (hsite_dimer k hk).2⟩)
  have hneg' : ∀ e ∈ G'.edges, e.2.2 < 0 →
      ∃ (k : ℕ) (hk : k < E), (G.edges[k]'hk).2.2 < 0 ∧
        let pu := G.sites[(G.edges[k]'hk).1]?.getD (0, 0)
        let pv := G.sites[(G.edges[k]'hk).2.1]?.getD (0, 0)
        G'.sites[e.1]?.getD (0, 0) = ptScale 3 pv ∧
        G'.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 3 pu) (ptScale 2 (ptSub pv pu)) := by
    intro e he hneg_w
    dsimp only [G', scale3StepStruct] at he
    rcases List.mem_flatMap.mp he with ⟨k, hk, hek⟩
    rw [List.mem_range] at hk
    simp only [List.getElem?_eq_getElem hk, List.mem_cons, List.not_mem_nil, or_false] at hek
    have hok := hE_ok (G.edges[k]'hk) (List.getElem_mem hk)
    rcases hek with rfl | rfl | rfl <;> dsimp only at hneg_w ⊢
    · omega
    · refine ⟨k, hk, ?_, hsite_orig _ hok.2.1, (hsite_dimer k hk).2⟩
      have h4s : (0 : ℤ) < ((4 * s0 : ℕ) : ℤ) := by omega
      nlinarith
    · omega
  -- Spectral BDL simulation (`H_keep = ⟨4 * G.constShift, []⟩`, `gs k = posSub u v hne 2 (2 * w)`)
  let H_keep : SignedHeisHam G.N := ⟨4 * (G.constShift : ℝ), []⟩
  let gs : Fin E → DimerGadget G.N := fun k =>
    let e := G.edges[k.val]
    let hok := hE_ok e (List.getElem_mem k.isLt)
    DimerGadget.posSub ⟨e.1, by omega⟩ ⟨e.2.1, hok.2.1⟩
      (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) 2 (2 * (e.2.2 : ℝ))
  have hW_real : (1 : ℝ) ≤ (W : ℝ) := Nat.one_le_cast.mpr hW_ge1
  have hcs_real : |(G.constShift : ℝ)| ≤ (W : ℝ) := by
    have : G.constShift.natAbs ≤ W := by dsimp only [W, dimerW]; omega
    rw [abs_intCast_eq_natAbs]; exact Nat.cast_le.mpr this
  have hE_w_le : ∀ k : Fin E, |(G.edges[k.val].2.2 : ℝ)| ≤ (W : ℝ) := fun k => by
    have h1 : G.edges[k.val].2.2.natAbs ≤ (G.edges.map fun e => e.2.2.natAbs).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨G.edges[k.val], List.getElem_mem k.isLt, rfl⟩)
    have h2 : G.edges[k.val].2.2.natAbs ≤ W := by dsimp only [W, dimerW]; omega
    rw [abs_intCast_eq_natAbs]; exact Nat.cast_le.mpr h2
  have hvm_le : (parallelDimerVmHam gs).totNorm ≤ 12 * (E : ℝ) * (W : ℝ) := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerVmHam
    simp only [abs_zero, zero_add, List.map_flatMap]
    have hgen : ∀ l : List (Fin E),
        (l.flatMap fun k => ((gs k).vmEdges k).map fun e => 3 * |e.w|).sum ≤ 12 * (l.length : ℝ) * (W : ℝ) := by
      intro l; induction l with
      | nil => simp
      | cons k tl ih =>
        simp only [List.flatMap_cons, List.sum_append, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hkW := hE_w_le k
        have h1 : (((gs k).vmEdges k).map fun e => 3 * |e.w|).sum ≤ 12 * (W : ℝ) := by
          dsimp only [gs, DimerGadget.vmEdges]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        linarith
    simpa using hgen (List.finRange E)
  have hve_le : (parallelDimerVeHam H_keep gs).totNorm ≤ 12 * ((E : ℝ) + 1) * (W : ℝ) ^ 2 := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerVeHam
    have hve_nil : ((List.finRange E).flatMap fun k => (gs k).veEdges) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro k _; rfl
    rw [hve_nil]; dsimp only [H_keep]
    simp only [List.append_nil, List.map_nil, List.sum_nil, add_zero]
    have hself_sum : |∑ k : Fin E, (gs k).selfShift| ≤ 12 * (E : ℝ) * (W : ℝ) ^ 2 := by
      have h1 : ∀ k : Fin E, 0 ≤ (gs k).selfShift ∧ (gs k).selfShift ≤ 12 * (W : ℝ) ^ 2 := fun k => by
        dsimp only [gs, DimerGadget.selfShift]
        have hkW := hE_w_le k
        have hsq : (G.edges[k.val].2.2 : ℝ) ^ 2 ≤ (W : ℝ) ^ 2 := by
          rw [← sq_abs (G.edges[k.val].2.2 : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) hkW 2
        have h1W : (1 : ℝ) ≤ (W : ℝ) ^ 2 := one_le_pow₀ hW_real
        exact ⟨by positivity, by nlinarith only [hsq, h1W]⟩
      have hnn : 0 ≤ ∑ k : Fin E, (gs k).selfShift := Finset.sum_nonneg fun k _ => (h1 k).1
      rw [abs_of_nonneg hnn]
      calc ∑ k : Fin E, (gs k).selfShift ≤ ∑ _k : Fin E, (12 * (W : ℝ) ^ 2) := Finset.sum_le_sum fun k _ => (h1 k).2
        _ = 12 * (E : ℝ) * (W : ℝ) ^ 2 := by simp [Finset.sum_const]; ring
    have htri_abs := abs_add_le (4 * (G.constShift : ℝ)) (∑ k : Fin E, (gs k).selfShift)
    have h4c : |4 * (G.constShift : ℝ)| ≤ 4 * (W : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hW_sq : (W : ℝ) ≤ (W : ℝ) ^ 2 := by nlinarith only [hW_real]
      linarith only [hcs_real, hW_sq]
    have hW2_nn : (0 : ℝ) ≤ (W : ℝ) ^ 2 := sq_nonneg _
    nlinarith only [htri_abs, hself_sum, h4c, hW2_nn]
  have htgt_le : (parallelDimerTargetHam H_keep gs).totNorm ≤ 16 * ((E : ℝ) + 1) * (W : ℝ) := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerTargetHam
    dsimp only [H_keep]
    simp only [List.nil_append, List.map_flatMap]
    have h4c : |4 * (G.constShift : ℝ)| ≤ 4 * (W : ℝ) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith only [hcs_real]
    have hgen : ∀ l : List (Fin E),
        (l.flatMap fun k => (gs k).targetEdges.map fun e => 3 * |e.w|).sum ≤ 12 * (l.length : ℝ) * (W : ℝ) := by
      intro l; induction l with
      | nil => simp
      | cons k tl ih =>
        simp only [List.flatMap_cons, List.sum_append, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hkW := hE_w_le k
        have h1 : ((gs k).targetEdges.map fun e => 3 * |e.w|).sum ≤ 12 * (W : ℝ) := by
          dsimp only [gs, DimerGadget.targetEdges]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith only [hkW]
        linarith only [h1, ih]
    have h2 : ((List.finRange E).flatMap fun k => (gs k).targetEdges.map fun e => 3 * |e.w|).sum ≤ 12 * (E : ℝ) * (W : ℝ) := by
      simpa using hgen (List.finRange E)
    have hE0 : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg E
    nlinarith only [h4c, h2, hE0, hW_real]
  set Λ_nat := 100 * (E + 1) * W * W + 1
  have hΛ_bound : max (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm)
      (parallelDimerTargetHam H_keep gs).totNorm + 1 ≤ (Λ_nat : ℝ) := by
    have hE0 : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg E
    have hW_sq : (W : ℝ) ≤ (W : ℝ) ^ 2 := by nlinarith only [hW_real]
    have hΛ_eq : (Λ_nat : ℝ) = 100 * ((E : ℝ) + 1) * (W : ℝ) ^ 2 + 1 := by
      dsimp only [Λ_nat]; push_cast; ring
    rw [hΛ_eq]
    have h1 : (parallelDimerVmHam gs).totNorm ≤ 100 * ((E : ℝ) + 1) * (W : ℝ) ^ 2 := by nlinarith only [hvm_le, hE0, hW_real, hW_sq]
    have h2 : (parallelDimerVeHam H_keep gs).totNorm ≤ 100 * ((E : ℝ) + 1) * (W : ℝ) ^ 2 := by nlinarith only [hve_le, hE0, hW_real, hW_sq]
    have h3 : (parallelDimerTargetHam H_keep gs).totNorm ≤ 100 * ((E : ℝ) + 1) * (W : ℝ) ^ 2 := by nlinarith only [htgt_le, hE0, hW_real, hW_sq]
    linarith only [max_le (max_le h1 h2) h3]
  have hs0_bd := dimerS0_ge_bound E W
  have hbdl := parallel_dimer_bdl_simulation_of_le H_keep gs hΛ_bound hs0_bd.2.2
  have htgt_mat : (parallelDimerTargetHam H_keep gs).toMatrix = (4 : ℂ) • (G.toSignedHeisHam hwf).toMatrix := by
    have hG4 := (signedHeisHam_smul4_groundEnergy (G.toSignedHeisHam hwf)).1
    rw [← hG4]
    dsimp only [parallelDimerTargetHam, H_keep, SignedHeisHam.toMatrix, GridHeisInt.toSignedHeisHam]
    congr 1
    simp only [List.nil_append, List.map_flatMap, List.map_map]
    have hgen : ∀ l : List (Fin E),
        (l.flatMap fun k => (gs k).targetEdges.map fun e => (e.w : ℂ) • heisenberg G.N e.u e.v).sum =
        (l.map fun k => ((4 * (G.edges[k.val].2.2 : ℝ) : ℝ) : ℂ) •
          heisOr0 G.N G.edges[k.val].1 G.edges[k.val].2.1).sum := by
      intro l; induction l with
      | nil => simp
      | cons k tl ih =>
        simp only [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
        congr 1
        have hok := hE_ok G.edges[k.val] (List.getElem_mem k.isLt)
        dsimp only [gs, DimerGadget.targetEdges]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [heisOr0_of_lt (by omega) hok.2.1]; congr 1; push_cast; ring
    rw [hgen (List.finRange E)]
    congr 1; apply List.ext_getElem (by simp [E])
    intro i hi _
    have hiE : i < E := by simpa [E] using hi
    have hok := hE_ok (G.edges[i]'hiE) (List.getElem_mem hiE)
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_attach, Function.comp_apply, Fin.val_cast]
    rw [heisOr0_of_lt (by omega) hok.2.1]
  have hsim_mat : (G'.toSignedHeisHam hwf').toMatrix =
      (parallelDimerSimHam H_keep gs (((2 * s0 : ℕ) : ℝ) ^ 2)).toMatrix := by
    dsimp only [SignedHeisHam.toMatrix, GridHeisInt.toSignedHeisHam, parallelDimerSimHam, dimerH0Ham,
      parallelDimerVeHam, parallelDimerVmHam]
    congr 1
    · congr 1
      have hself_eq : (∑ k : Fin E, (gs k).selfShift) =
          ((G.edges.map fun e => 6 * (1 + e.2.2.natAbs * e.2.2.natAbs)).sum : ℕ) := by
        have h1 : ∀ k : Fin E, (gs k).selfShift =
            ((6 * (1 + G.edges[k.val].2.2.natAbs * G.edges[k.val].2.2.natAbs) : ℕ) : ℝ) := fun k => by
          dsimp only [gs, DimerGadget.selfShift]
          have hW2 : ((G.edges[k.val].2.2.natAbs * G.edges[k.val].2.2.natAbs : ℕ) : ℝ) =
              (G.edges[k.val].2.2 : ℝ) ^ 2 := by
            push_cast; rw [← sq, ← abs_intCast_eq_natAbs, sq_abs]
          push_cast at hW2 ⊢; linarith
        simp_rw [h1]
        rw [← Nat.cast_sum]; congr 1
        rw [← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp [E])
        intro i hi _; simp [List.getElem_ofFn, E]
      dsimp only [G', scale3StepStruct, H_keep]
      rw [hself_eq]
      generalize (G.edges.map fun e => 6 * (1 + e.2.2.natAbs * e.2.2.natAbs)).sum = S_val
      change (((4 * G.constShift + ((6 * (s0 * s0 * E) + S_val : ℕ) : ℤ) : ℤ) : ℝ) : ℂ) =
        (((((2 * s0 : ℕ) : ℝ) ^ 2) * (3 * (E : ℝ) / 2) + (4 * (G.constShift : ℝ) + (S_val : ℝ)) : ℝ) : ℂ)
      push_cast; ring
    · have hsqrt : Real.sqrt (((2 * s0 : ℕ) : ℝ) ^ 2) = ((2 * s0 : ℕ) : ℝ) :=
        Real.sqrt_sq (Nat.cast_nonneg _)
      rw [hsqrt]
      have hve_nil : ((List.finRange E).flatMap fun k => (gs k).veEdges) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro k _; rfl
      have hkeep_nil : H_keep.edges = [] := rfl
      rw [hkeep_nil, hve_nil]
      simp only [List.append_nil, List.map_nil, List.map_append, List.sum_append, List.sum_nil, add_zero]
      have hattach_eq : ∀ (N0 : ℕ) (l : List (ℕ × ℕ × ℤ)) (hl : ∀ e ∈ l, e.1 < e.2.1 ∧ e.2.1 < N0 ∧ e.2.2 ≠ 0),
          ((l.attach.map fun ⟨e, he⟩ =>
            ({ u := ⟨e.1, by have := hl e he; omega⟩, v := ⟨e.2.1, (hl e he).2.1⟩,
               hne := fun h => by have := congrArg Fin.val h; dsimp only at this; have := hl e he; omega,
               w := (e.2.2 : ℝ) } : SignedHeisEdge N0)).map
            fun e => (e.w : ℂ) • heisenberg N0 e.u e.v).sum =
          (l.map fun e => (e.2.2 : ℂ) • heisOr0 N0 e.1 e.2.1).sum := by
        intro N0 l hl
        rw [List.map_map]; congr 1; apply List.ext_getElem (by simp)
        intro i hi _
        have hi' : i < l.length := by simpa using hi
        have he := hl (l[i]'hi') (List.getElem_mem hi')
        simp only [List.getElem_map, List.getElem_attach, Function.comp_apply]
        rw [heisOr0_of_lt (by omega) he.2.1]; push_cast; rfl
      have hsum_fm_M : ∀ {α : Type} (l : List α) (f : α → List (Matrix (Fin (2 ^ (G.N + 2 * E))) (Fin (2 ^ (G.N + 2 * E))) ℂ)),
          (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
        intro α l f; induction l with | nil => simp | cons a tl ih => simp [List.flatMap_cons, List.sum_append, ih]
      rw [hattach_eq G'.N G'.edges hwf'.2.2.1]
      dsimp only [G', scale3StepStruct]
      rw [List.map_flatMap, hsum_fm_M]
      let mH0 : Fin E → Matrix (Fin (2 ^ (G.N + 2 * E))) (Fin (2 ^ (G.N + 2 * E))) ℂ := fun k =>
        (((((2 * s0 : ℕ) : ℝ) ^ 2 * (1 / 2) : ℝ) : ℂ) • heisenberg (G.N + 2 * E) (dimerA G.N E k) (dimerB G.N E k))
      let mVm : Fin E → Matrix (Fin (2 ^ (G.N + 2 * E))) (Fin (2 ^ (G.N + 2 * E))) ℂ := fun k =>
        (((gs k).vmEdges k).map fun e => ((((2 * s0 : ℕ) : ℝ) * e.w : ℝ) : ℂ) • heisenberg (G.N + 2 * E) e.u e.v).sum
      have hH0_s : (((List.finRange E).map fun k =>
            ({ u := dimerA G.N E k, v := dimerB G.N E k, hne := dimerA_ne_dimerB G.N E k, w := (1 / 2 : ℝ) } :
              SignedHeisEdge (G.N + 2 * E))).map (fun e => { e with w := (((2 * s0 : ℕ) : ℝ) ^ 2) * e.w }) |>.map
            fun e => (e.w : ℂ) • heisenberg (G.N + 2 * E) e.u e.v).sum = ((List.finRange E).map mH0).sum := by
        rw [List.map_map, List.map_map]; rfl
      have hVm_s : ((((List.finRange E).flatMap fun k => (gs k).vmEdges k).map fun e =>
            { e with w := ((2 * s0 : ℕ) : ℝ) * e.w }).map
            fun e => (e.w : ℂ) • heisenberg (G.N + 2 * E) e.u e.v).sum = ((List.finRange E).map mVm).sum := by
        simp only [List.map_flatMap, hsum_fm_M, List.map_map]; rfl
      have hsum2 : ∀ (l : List (Fin E)) (f g : Fin E → Matrix (Fin (2 ^ (G.N + 2 * E))) (Fin (2 ^ (G.N + 2 * E))) ℂ),
          (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
        intro l f g; induction l with | nil => simp | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; abel
      rw [hH0_s, hVm_s, ← hsum2]
      congr 1; apply List.ext_getElem (by simp [E])
      intro k hk _
      have hkE : k < E := by simpa [E] using hk
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, List.getElem?_eq_getElem hkE]
      set kf : Fin E := ⟨k, hkE⟩
      dsimp only [mH0, mVm, gs, DimerGadget.vmEdges, origEmb, dimerA, dimerB, kf]
      have hheis : ∀ (u v : ℕ) (hu : u < G.N + 2 * E) (hv : v < G.N + 2 * E),
          heisenberg (G.N + 2 * E) ⟨u, hu⟩ ⟨v, hv⟩ = heisOr0 (G.N + 2 * E) u v := fun u v hu hv =>
        (heisOr0_of_lt hu hv).symm
      rw [scale3Step_edge_sum_eq (G.N + 2 * E) G.N s0 k (G.edges[k]'hkE)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hheis, Fin.val_cast]
      rfl
  have herr : |groundEnergy (G'.toSignedHeisHam hwf').toMatrix -
      4 * groundEnergy (G.toSignedHeisHam hwf).toMatrix| ≤ 1 := by
    rw [hsim_mat]
    have hE4 := (signedHeisHam_smul4_groundEnergy (G.toSignedHeisHam hwf)).2
    have hE4' := (signedHeisHam_smul4_groundEnergy (G.toSignedHeisHam hwf)).1
    rw [← hE4, hE4', ← htgt_mat]
    exact hbdl
  obtain ⟨hgap', hY', hN'⟩ := gap4_step hgap herr
  -- Polynomial `dimerW` bound
  have hdimerW_bd : dimerW G'.constShift G'.edges ≤ 10 ^ 20 * ((E + 1) * W) ^ 20 := by
    set U := (E + 1) * W
    have hU_ge1 : 1 ≤ U := Nat.mul_pos (Nat.succ_pos _) hW_ge1
    have hW_U : W ≤ U := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hE_U : E + 1 ≤ U := Nat.le_mul_of_pos_right _ hW_ge1
    have hΛ_U : Λ_nat ≤ 101 * U ^ 3 := by
      have h1 : (E + 1) * W * W ≤ U ^ 3 := by
        rw [show U ^ 3 = U * U * U by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul hE_U hW_U) hW_U
      have h2 : 1 ≤ U ^ 3 := one_le_pow₀ hU_ge1
      have h100 : 100 * (E + 1) * W * W = 100 * ((E + 1) * W * W) := by ring
      dsimp only [Λ_nat]; rw [h100]; clear * - h1 h2; omega
    have hs0_U : s0 ≤ 400 * 101 ^ 3 * U ^ 9 := by
      have h1 : Λ_nat ^ 3 ≤ (101 * U ^ 3) ^ 3 := Nat.pow_le_pow_left hΛ_U 3
      have h2 : (101 * U ^ 3) ^ 3 = 101 ^ 3 * U ^ 9 := by ring
      have h3 : s0 = 400 * Λ_nat ^ 3 := by dsimp only [s0, dimerS0, Λ_nat]; ring
      rw [h3]; nlinarith only [h1, h2]
    have hs0sq_U : s0 * s0 ≤ (400 * 101 ^ 3) ^ 2 * U ^ 18 := by
      have h1 := Nat.mul_le_mul hs0_U hs0_U
      have h2 : 400 * 101 ^ 3 * U ^ 9 * (400 * 101 ^ 3 * U ^ 9) = (400 * 101 ^ 3) ^ 2 * U ^ 18 := by ring
      linarith only [h1, h2]
    have hsq_le : (G.edges.map fun e => 6 * (1 + e.2.2.natAbs * e.2.2.natAbs)).sum ≤ 12 * E * (W * W) := by
      have hgen : ∀ l : List (ℕ × ℕ × ℤ), (∀ e ∈ l, e.2.2.natAbs ≤ W) →
          (l.map fun e => 6 * (1 + e.2.2.natAbs * e.2.2.natAbs)).sum ≤ 12 * l.length * (W * W) := by
        intro l hl; induction l with
        | nil => simp
        | cons e tl ih =>
          have h1 := hl e (List.mem_cons_self ..)
          have h1sq := Nat.mul_le_mul h1 h1
          have h1w : 1 ≤ W * W := Nat.mul_pos hW_ge1 hW_ge1
          have ihtl := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          nlinarith only [h1sq, h1w, ihtl]
      exact hgen G.edges (fun e he => by
        have : e.2.2.natAbs ≤ (G.edges.map fun x => x.2.2.natAbs).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨e, he, rfl⟩)
        dsimp only [W, dimerW]; omega)
    have hcs_bd : G'.constShift.natAbs ≤ 4 * W + 6 * (s0 * s0) * E + 12 * E * (W * W) := by
      dsimp only [G', scale3StepStruct]
      have h1 := Int.natAbs_add_le (4 * G.constShift)
        (((6 * (s0 * s0 * E) + (G.edges.map fun e => 6 * (1 + e.2.2.natAbs * e.2.2.natAbs)).sum : ℕ) : ℤ))
      have h2 : (4 * G.constShift).natAbs = 4 * G.constShift.natAbs := by rw [Int.natAbs_mul]; rfl
      have h3 : G.constShift.natAbs ≤ W := by dsimp only [W, dimerW]; omega
      rw [h2, Int.natAbs_natCast] at h1
      have h4 : 6 * (s0 * s0 * E) = 6 * (s0 * s0) * E := by ring
      linarith only [h1, h3, h4, hsq_le]
    have hed_w : (G'.edges.map fun e => e.2.2.natAbs).sum ≤ E * (2 * (s0 * s0) + 8 * s0 * W) := by
      have hsum_fm_N : ∀ (l : List ℕ) (f : ℕ → List ℕ), (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
        intro l f; induction l with | nil => simp | cons a tl ih => simp [List.flatMap_cons, List.sum_append, ih]
      dsimp only [G', scale3StepStruct]
      rw [List.map_flatMap, hsum_fm_N]
      have hterm : ∀ k ∈ List.range E,
          ((match G.edges[k]? with
            | some e => [(e.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ)),
                         (e.2.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ) * e.2.2),
                         (G.N + 2 * k, G.N + 2 * k + 1, ((2 * (s0 * s0) : ℕ) : ℤ))]
            | none => []).map fun (e : ℕ × ℕ × ℤ) => e.2.2.natAbs).sum ≤ 2 * (s0 * s0) + 8 * s0 * W := by
        intro k hk; rw [List.mem_range] at hk
        simp only [List.getElem?_eq_getElem hk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Int.natAbs_natCast, Int.natAbs_mul]
        have h1 : (G.edges[k]'hk).2.2.natAbs ≤ W := by
          have : (G.edges[k]'hk).2.2.natAbs ≤ (G.edges.map fun x => x.2.2.natAbs).sum :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨G.edges[k]'hk, List.getElem_mem hk, rfl⟩)
          dsimp only [W, dimerW]; omega
        have h4s : 4 * s0 * (G.edges[k]'hk).2.2.natAbs ≤ 4 * s0 * W := Nat.mul_le_mul_left _ h1
        have h4s1 : 4 * s0 ≤ 4 * s0 * W := Nat.le_mul_of_pos_right _ hW_ge1
        have h8 : 4 * s0 * W + 4 * s0 * W = 8 * s0 * W := by ring
        clear * - h4s h4s1 h8; omega
      have hgen : ∀ (l : List ℕ) (f : ℕ → ℕ) (B : ℕ), (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B := by
        intro l f B hB; induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have ha := hB a (List.mem_cons_self ..)
          have ht := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
          nlinarith only [ha, ht]
      simpa using hgen (List.range E) _ _ hterm
    have hE_le_U : E ≤ U := by clear * - hE_U; omega
    have h1_U20 : 1 ≤ U ^ 20 := one_le_pow₀ hU_ge1
    have hW_U20 : W ≤ U ^ 20 := le_trans hW_U (Nat.le_self_pow (by decide) _)
    have hs0sqE : s0 * s0 * E ≤ (400 * 101 ^ 3) ^ 2 * U ^ 20 := by
      have h1 := Nat.mul_le_mul hs0sq_U hE_le_U
      have hU19 : U ^ 18 * U ≤ U ^ 20 := by
        rw [show U ^ 20 = U ^ 18 * U * U by ring]; exact Nat.le_mul_of_pos_right _ hU_ge1
      nlinarith only [h1, hU19]
    have hs0EW : s0 * W * E ≤ 400 * 101 ^ 3 * U ^ 20 := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul hs0_U hW_U) hE_le_U
      have hU11 : U ^ 9 * U * U ≤ U ^ 20 := by
        have : U ^ 9 * U * U = U ^ 11 := by ring
        rw [this]; exact Nat.pow_le_pow_right hU_ge1 (by decide)
      nlinarith only [h1, hU11]
    have hEW2 : E * (W * W) ≤ U ^ 20 := by
      have h1 := Nat.mul_le_mul hE_le_U (Nat.mul_le_mul hW_U hW_U)
      have hU3 : U * (U * U) ≤ U ^ 20 := by
        have : U * (U * U) = U ^ 3 := by ring
        rw [this]; exact Nat.pow_le_pow_right hU_ge1 (by decide)
      linarith only [h1, hU3]
    have htot_c : 1 + 4 + 8 * (400 * 101 ^ 3) ^ 2 + 12 + 8 * (400 * 101 ^ 3) ≤ 10 ^ 20 := by decide
    have hrew1 : E * (2 * (s0 * s0) + 8 * s0 * W) = 2 * (s0 * s0 * E) + 8 * (s0 * W * E) := by ring
    dsimp only [dimerW]
    nlinarith only [hcs_bd, hed_w, hrew1, h1_U20, hW_U20, hs0sqE, hs0EW, hEW2, htot_c]
  have ha' : G'.alpha.natAbs ≤ 4 * G.alpha.natAbs + 1 := by
    dsimp only [G', scale3StepStruct]; have h1 := Int.natAbs_add_le (4 * G.alpha) 1
    have h2 : (4 * G.alpha).natAbs = 4 * G.alpha.natAbs := by rw [Int.natAbs_mul]; rfl
    omega
  have hb' : G'.beta.natAbs ≤ 4 * G.beta.natAbs + 1 := by
    dsimp only [G', scale3StepStruct]; have h1 := Int.natAbs_sub_le (4 * G.beta) 1
    have h2 : (4 * G.beta).natAbs = 4 * G.beta.natAbs := by rw [Int.natAbs_mul]; rfl
    omega
  refine ⟨hwf', rfl, hE'_len, htri', hsite_orig, hsite_dimer, hedges_pos, hneg',
    hdimerW_bd, hgap', ha', hb', hY', hN'⟩

/-! ### 6E.2 Mod-9 Residue Disjointness & Two-Round Scale-3 Spec (`scale3StepIter2_spec`) -/

def pathResidues9 : List (ZMod 9 × ZMod 9) :=
  (List.finRange 9).flatMap fun k =>
    [((k.val : ZMod 9), 0), (0, (k.val : ZMod 9)), ((k.val : ZMod 9), ((9 - k.val : ℕ) : ZMod 9))]

def negApexResidue9 (dIdx : Fin 3) (isTwo : Bool) (isB : Bool) : ZMod 9 × ZMod 9 :=
  let d : Point := match dIdx with | ⟨0, _⟩ => (1, 0) | ⟨1, _⟩ => (0, 1) | ⟨2, _⟩ => (1, -1)
  let r : Point := rot60 d
  let m : ℤ := (if isTwo then 2 else 6) + (if isB then 1 else 0)
  let pt : Point := (m * d.1 + r.1, m * d.2 + r.2)
  ((pt.1 : ZMod 9), (pt.2 : ZMod 9))

lemma negApexResidues9_disjoint :
    (∀ (d : Fin 3) (t b : Bool), negApexResidue9 d t b ∉ pathResidues9) ∧
    (∀ (d₁ d₂ : Fin 3) (t₁ t₂ b₁ b₂ : Bool),
      negApexResidue9 d₁ t₁ b₁ = negApexResidue9 d₂ t₂ b₂ → d₁ = d₂ ∧ t₁ = t₂ ∧ b₁ = b₂) := by
  decide

lemma pt_mod9_eq_of_eq {p q : Point} (h : p = q) :
    ((p.1 : ZMod 9), (p.2 : ZMod 9)) = ((q.1 : ZMod 9), (q.2 : ZMod 9)) := by rw [h]

lemma orientTriEdge_adj {p q : Point} (h : triAdj p q) :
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

lemma pathResidues9_mem_of_scale9 (p d : Point) (m : Fin 9) (hd : d ∈ dirList) :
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

lemma orient_6d_7d_mod9 (p d : Point) (hd : d ∈ dirList) :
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

def scale3WStep (U : ℕ) : ℕ := 10 ^ 21 * U ^ 21

/-- **Two-Round Scale-3 Specification (`scale3StepStruct (scale3StepStruct G)`)**:
    maps any `triAdj`-embedded `GridHeisInt` to a `GridHeisInt` whose sites all lie in
    `pathResidues9` mod 9 and whose negative edges all lie at `(9p + 6d, 9p + 7d)`! -/
theorem scale3StepIter2_spec (G : GridHeisInt) (hwf : G.WellFormed)
    (htri : ∀ e ∈ G.edges, triAdj (G.sites[e.1]?.getD (0, 0)) (G.sites[e.2.1]?.getD (0, 0)))
    (hgap : G.alpha + 4 ≤ G.beta) :
    let G2 := scale3StepStruct (scale3StepStruct G)
    scale3StepFlat (scale3StepFlat (gridHeisIntToNatList G)) = gridHeisIntToNatList G2 ∧
    ∃ hwf2 : G2.WellFormed,
      G2.N = G.N + 8 * G.edges.length ∧
      G2.edges.length = 9 * G.edges.length ∧
      (∀ e ∈ G2.edges, triAdj (G2.sites[e.1]?.getD (0, 0)) (G2.sites[e.2.1]?.getD (0, 0))) ∧
      (∀ i < G2.N,
        let pt := G2.sites[i]?.getD (0, 0)
        ((pt.1 : ZMod 9), (pt.2 : ZMod 9)) ∈ pathResidues9) ∧
      (∀ e ∈ G2.edges, e.2.2 < 0 →
        ∃ (p d : Point), d ∈ dirList ∧
          G2.sites[e.1]?.getD (0, 0) = ptAdd (ptScale 9 p) (ptScale 6 d) ∧
          G2.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 9 p) (ptScale 7 d)) ∧
      (G2.edges.length + 1) * dimerW G2.constShift G2.edges ≤
        scale3WStep (scale3WStep ((G.edges.length + 1) * dimerW G.constShift G.edges)) ∧
      G2.alpha + 4 ≤ G2.beta ∧
      G2.alpha.natAbs ≤ 16 * G.alpha.natAbs + 5 ∧
      G2.beta.natAbs ≤ 16 * G.beta.natAbs + 5 ∧
      (groundEnergy (G.toSignedHeisHam hwf).toMatrix ≤ (G.alpha : ℝ) →
        groundEnergy (G2.toSignedHeisHam hwf2).toMatrix ≤ (G2.alpha : ℝ)) ∧
      ((G.beta : ℝ) ≤ groundEnergy (G.toSignedHeisHam hwf).toMatrix →
        (G2.beta : ℝ) ≤ groundEnergy (G2.toSignedHeisHam hwf2).toMatrix) := by
  set G1 := scale3StepStruct G
  set G2 := scale3StepStruct G1
  obtain ⟨hwf1, hN1, hE1, htri1, horig1, hdim1, hedges1, hneg1, hW1, hgap1, ha1, hb1, hY1, hN1_sp⟩ :=
    scale3StepStruct_spec G hwf htri hgap
  obtain ⟨hwf2, hN2, hE2, htri2, horig2, hdim2, _, hneg2, hW2, hgap2, ha2, hb2, hY2, hN2_sp⟩ :=
    scale3StepStruct_spec G1 hwf1 htri1 hgap1
  change G1.N = G.N + 2 * G.edges.length at hN1
  change G1.edges.length = 3 * G.edges.length at hE1
  change G1.alpha.natAbs ≤ 4 * G.alpha.natAbs + 1 at ha1
  change G1.beta.natAbs ≤ 4 * G.beta.natAbs + 1 at hb1
  change G2.N = G1.N + 2 * G1.edges.length at hN2
  change G2.edges.length = 3 * G1.edges.length at hE2
  change G2.alpha.natAbs ≤ 4 * G1.alpha.natAbs + 1 at ha2
  change G2.beta.natAbs ≤ 4 * G1.beta.natAbs + 1 at hb2
  have hflat : scale3StepFlat (scale3StepFlat (gridHeisIntToNatList G)) = gridHeisIntToNatList G2 := by
    rw [scale3StepFlat_eq G hwf, scale3StepFlat_eq G1 hwf1]
  have hG2_res : ∀ i < G2.N,
      let pt := G2.sites[i]?.getD (0, 0)
      ((pt.1 : ZMod 9), (pt.2 : ZMod 9)) ∈ pathResidues9 := by
    intro i hi
    dsimp only
    by_cases hi1 : i < G1.N
    · rw [horig2 i hi1]
      by_cases hi0 : i < G.N
      · rw [horig1 i hi0]
        have hpt : ptScale 3 (ptScale 3 (G.sites[i]?.getD (0, 0))) =
            ptAdd (ptScale 9 (G.sites[i]?.getD (0, 0))) (ptScale ((⟨0, by decide⟩ : Fin 9).val : ℤ) (1, 0)) := by
          unfold ptAdd ptScale; ext <;> ring
        rw [hpt]; exact pathResidues9_mem_of_scale9 _ _ ⟨0, by decide⟩ (by decide)
      · set k0 := (i - G.N) / 2
        have hk0 : k0 < G.edges.length := by omega
        have hd0 : ptSub (G.sites[(G.edges[k0]'hk0).2.1]?.getD (0, 0)) (G.sites[(G.edges[k0]'hk0).1]?.getD (0, 0)) ∈ dirList :=
          htri (G.edges[k0]'hk0) (List.getElem_mem hk0)
        by_cases hev : (i - G.N) % 2 = 0
        · have hi_eq : i = G.N + 2 * k0 := by omega
          rw [hi_eq, (hdim1 k0 hk0).1]
          have hpt : ptScale 3 (ptAdd (ptScale 3 (G.sites[(G.edges[k0]'hk0).1]?.getD (0, 0)))
                (ptSub (G.sites[(G.edges[k0]'hk0).2.1]?.getD (0, 0)) (G.sites[(G.edges[k0]'hk0).1]?.getD (0, 0)))) =
              ptAdd (ptScale 9 (G.sites[(G.edges[k0]'hk0).1]?.getD (0, 0)))
                (ptScale ((⟨3, by decide⟩ : Fin 9).val : ℤ)
                  (ptSub (G.sites[(G.edges[k0]'hk0).2.1]?.getD (0, 0)) (G.sites[(G.edges[k0]'hk0).1]?.getD (0, 0)))) := by
            unfold ptAdd ptScale; ext <;> ring
          rw [hpt]; exact pathResidues9_mem_of_scale9 _ _ ⟨3, by decide⟩ hd0
        · have hi_eq : i = G.N + 2 * k0 + 1 := by omega
          rw [hi_eq, (hdim1 k0 hk0).2]
          have hpt : ptScale 3 (ptAdd (ptScale 3 (G.sites[(G.edges[k0]'hk0).1]?.getD (0, 0)))
                (ptScale 2 (ptSub (G.sites[(G.edges[k0]'hk0).2.1]?.getD (0, 0)) (G.sites[(G.edges[k0]'hk0).1]?.getD (0, 0))))) =
              ptAdd (ptScale 9 (G.sites[(G.edges[k0]'hk0).1]?.getD (0, 0)))
                (ptScale ((⟨6, by decide⟩ : Fin 9).val : ℤ)
                  (ptSub (G.sites[(G.edges[k0]'hk0).2.1]?.getD (0, 0)) (G.sites[(G.edges[k0]'hk0).1]?.getD (0, 0)))) := by
            unfold ptAdd ptScale; ext <;> ring
          rw [hpt]; exact pathResidues9_mem_of_scale9 _ _ ⟨6, by decide⟩ hd0
    · set k1 := (i - G1.N) / 2
      have hk1 : k1 < G1.edges.length := by omega
      obtain ⟨k0, hk0, hcase⟩ := hedges1 (G1.edges[k1]'hk1) (List.getElem_mem hk1)
      set p0 := G.sites[(G.edges[k0]'hk0).1]?.getD (0, 0)
      set d0 := ptSub (G.sites[(G.edges[k0]'hk0).2.1]?.getD (0, 0)) p0
      have hd0 : d0 ∈ dirList := htri (G.edges[k0]'hk0) (List.getElem_mem hk0)
      by_cases hev : (i - G1.N) % 2 = 0
      · have hi_eq : i = G1.N + 2 * k1 := by omega
        rw [hi_eq, (hdim2 k1 hk1).1]
        rcases hcase with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rw [hu1, hv1]
        · have hpt : ptAdd (ptScale 3 (ptScale 3 p0)) (ptSub (ptAdd (ptScale 3 p0) d0) (ptScale 3 p0)) =
              ptAdd (ptScale 9 p0) (ptScale ((⟨1, by decide⟩ : Fin 9).val : ℤ) d0) := by
            unfold ptAdd ptScale ptSub; ext <;> ring
          rw [hpt]; exact pathResidues9_mem_of_scale9 _ _ ⟨1, by decide⟩ hd0
        · have hpt : ptAdd (ptScale 3 (ptAdd (ptScale 3 p0) (ptScale 3 d0)))
                (ptSub (ptAdd (ptScale 3 p0) (ptScale 2 d0)) (ptAdd (ptScale 3 p0) (ptScale 3 d0))) =
              ptAdd (ptScale 9 p0) (ptScale ((⟨8, by decide⟩ : Fin 9).val : ℤ) d0) := by
            unfold ptAdd ptScale ptSub; ext <;> ring
          rw [hpt]; exact pathResidues9_mem_of_scale9 _ _ ⟨8, by decide⟩ hd0
        · have hpt : ptAdd (ptScale 3 (ptAdd (ptScale 3 p0) d0))
                (ptSub (ptAdd (ptScale 3 p0) (ptScale 2 d0)) (ptAdd (ptScale 3 p0) d0)) =
              ptAdd (ptScale 9 p0) (ptScale ((⟨4, by decide⟩ : Fin 9).val : ℤ) d0) := by
            unfold ptAdd ptScale ptSub; ext <;> ring
          rw [hpt]; exact pathResidues9_mem_of_scale9 _ _ ⟨4, by decide⟩ hd0
      · have hi_eq : i = G1.N + 2 * k1 + 1 := by omega
        rw [hi_eq, (hdim2 k1 hk1).2]
        rcases hcase with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rw [hu1, hv1]
        · have hpt : ptAdd (ptScale 3 (ptScale 3 p0))
                (ptScale 2 (ptSub (ptAdd (ptScale 3 p0) d0) (ptScale 3 p0))) =
              ptAdd (ptScale 9 p0) (ptScale ((⟨2, by decide⟩ : Fin 9).val : ℤ) d0) := by
            unfold ptAdd ptScale ptSub; ext <;> ring
          rw [hpt]; exact pathResidues9_mem_of_scale9 _ _ ⟨2, by decide⟩ hd0
        · have hpt : ptAdd (ptScale 3 (ptAdd (ptScale 3 p0) (ptScale 3 d0)))
                (ptScale 2 (ptSub (ptAdd (ptScale 3 p0) (ptScale 2 d0)) (ptAdd (ptScale 3 p0) (ptScale 3 d0)))) =
              ptAdd (ptScale 9 p0) (ptScale ((⟨7, by decide⟩ : Fin 9).val : ℤ) d0) := by
            unfold ptAdd ptScale ptSub; ext <;> ring
          rw [hpt]; exact pathResidues9_mem_of_scale9 _ _ ⟨7, by decide⟩ hd0
        · have hpt : ptAdd (ptScale 3 (ptAdd (ptScale 3 p0) d0))
                (ptScale 2 (ptSub (ptAdd (ptScale 3 p0) (ptScale 2 d0)) (ptAdd (ptScale 3 p0) d0))) =
              ptAdd (ptScale 9 p0) (ptScale ((⟨5, by decide⟩ : Fin 9).val : ℤ) d0) := by
            unfold ptAdd ptScale ptSub; ext <;> ring
          rw [hpt]; exact pathResidues9_mem_of_scale9 _ _ ⟨5, by decide⟩ hd0
  have hG2_neg : ∀ e ∈ G2.edges, e.2.2 < 0 →
      ∃ (p d : Point), d ∈ dirList ∧
        G2.sites[e.1]?.getD (0, 0) = ptAdd (ptScale 9 p) (ptScale 6 d) ∧
        G2.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 9 p) (ptScale 7 d) := by
    intro e he hneg_w
    obtain ⟨k2, hk2, hk2_neg, hu2, hv2⟩ := hneg2 e he hneg_w
    obtain ⟨k1, hk1, _, hu1, hv1⟩ := hneg1 (G1.edges[k2]'hk2) (List.getElem_mem hk2) hk2_neg
    refine ⟨G.sites[(G.edges[k1]'hk1).1]?.getD (0, 0),
      ptSub (G.sites[(G.edges[k1]'hk1).2.1]?.getD (0, 0)) (G.sites[(G.edges[k1]'hk1).1]?.getD (0, 0)),
      htri (G.edges[k1]'hk1) (List.getElem_mem hk1), ?_, ?_⟩
    · rw [hu2, hv1]; unfold ptAdd ptScale; ext <;> ring
    · rw [hv2, hu1, hv1]; unfold ptAdd ptScale ptSub; ext <;> ring
  have hW_step : ∀ (E0 W0 E1 W1 : ℕ), 1 ≤ W0 → E1 = 3 * E0 → W1 ≤ 10 ^ 20 * ((E0 + 1) * W0) ^ 20 →
      (E1 + 1) * W1 ≤ scale3WStep ((E0 + 1) * W0) := fun E0 W0 E1 W1 hW0 hE1 hW1' => by
    have hE1_le : E1 + 1 ≤ 3 * ((E0 + 1) * W0) := by
      have h1 : E0 + 1 ≤ (E0 + 1) * W0 := Nat.le_mul_of_pos_right _ hW0
      omega
    have h3_10 : 3 * 10 ^ 20 ≤ 10 ^ 21 := by decide
    calc (E1 + 1) * W1
        ≤ (3 * ((E0 + 1) * W0)) * (10 ^ 20 * ((E0 + 1) * W0) ^ 20) := Nat.mul_le_mul hE1_le hW1'
      _ = (3 * 10 ^ 20) * ((E0 + 1) * W0) ^ 21 := by ring
      _ ≤ 10 ^ 21 * ((E0 + 1) * W0) ^ 21 := Nat.mul_le_mul_right _ h3_10
  have hW1_step : (G1.edges.length + 1) * dimerW G1.constShift G1.edges ≤
      scale3WStep ((G.edges.length + 1) * dimerW G.constShift G.edges) :=
    hW_step _ _ _ _ (by unfold dimerW; omega) hE1 hW1
  have hW2_step : (G2.edges.length + 1) * dimerW G2.constShift G2.edges ≤
      scale3WStep (scale3WStep ((G.edges.length + 1) * dimerW G.constShift G.edges)) := by
    have h1 := hW_step _ _ _ _ (by unfold dimerW; omega) hE2 hW2
    exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW1_step 21))
  exact ⟨hflat, hwf2, by omega, by omega, htri2, hG2_res, hG2_neg, hW2_step,
    hgap2, by omega, by omega, fun h => hY2 (hY1 h), fun h => hN2_sp (hN1_sp h)⟩

/-! ### 6E.3 Stage 10B: Negative-Edge Sign-Flip to Positive-Weight Triangular Lattice (`negSubToTri`) -/

/-- Encoded-`ℤ` computation of the two apex sites `(a, b)` for `orientTriEdge pu pv`. -/
def orientTriApexEnc (exu eyu exv eyv : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let edx := encZAddNat exv (encZNegNat exu)
  let edy := encZAddNat eyv (encZNegNat eyu)
  let isPos := (edx == 2) || (edx == 0 && edy == 2)
  let bx0 := if isPos then exu else exv
  let by0 := if isPos then eyu else eyv
  let dax := if edy == 0 then 0 else if edx == 0 then 3 else 2
  let day := if edy == 0 then 2 else if edx == 0 then 2 else 0
  let dbx := if edy == 0 then 2 else if edx == 0 then 3 else 4
  let dby := if edy == 0 then 2 else if edx == 0 then 4 else 3
  (encZAddNat bx0 dax, encZAddNat by0 day, encZAddNat bx0 dbx, encZAddNat by0 dby)

lemma orientTriApexEnc_eq {pu pv : Point} (h : triAdj pu pv) :
    let bd := orientTriEdge pu pv
    let a := ptAdd bd.1 (rot60 bd.2)
    let b := ptAdd a bd.2
    orientTriApexEnc (encZ pu.1) (encZ pu.2) (encZ pv.1) (encZ pv.2) =
      (encZ a.1, encZ a.2, encZ b.1, encZ b.2) := by
  have hd : ptSub pv pu ∈ dirList := h
  set d := ptSub pv pu
  have hpv : pv = (pu.1 + d.1, pu.2 + d.2) := by
    dsimp only [d, ptSub]; ext <;> ring
  rw [hpv]
  have hsubZ : ∀ a c : ℤ, encZAddNat (encZ (a + c)) (encZNegNat (encZ a)) = encZ c := fun a c => by
    rw [encZNegNat_encZ, encZAddNat_encZ]; congr 1; ring
  have hptSub : ∀ c1 c2 : ℤ, ptSub (pu.1 + c1, pu.2 + c2) pu = (c1, c2) := fun c1 c2 => by
    unfold ptSub; ext <;> ring
  have hptSub_rev : ∀ c1 c2 : ℤ, ptSub pu (pu.1 + c1, pu.2 + c2) = (-c1, -c2) := fun c1 c2 => by
    unfold ptSub; ext <;> ring
  unfold dirList at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with hd' | hd' | hd' | hd' | hd' | hd' <;> rw [hd'] <;>
    (dsimp only; unfold orientTriApexEnc orientTriEdge
     rw [hsubZ, hsubZ, hptSub, hptSub_rev]
     have he0 : encZ 0 = 0 := rfl; have he1 : encZ 1 = 2 := rfl; have hem1 : encZ (-1) = 3 := rfl
     try rw [he0]; try rw [he1]; try rw [hem1]
     dsimp only [isPosTriDir, ptAdd, rot60]
     repeat (first | rw [if_pos (by decide)] | rw [if_neg (by decide)])
     try rw [show (0 : ℕ) = encZ 0 from rfl]
     try rw [show (2 : ℕ) = encZ 1 from rfl]
     try rw [show (3 : ℕ) = encZ (-1) from rfl]
     try rw [show (4 : ℕ) = encZ 2 from rfl]
     simp only [encZAddNat_encZ]
     refine Prod.ext (congrArg encZ (by ring)) (Prod.ext (congrArg encZ (by ring))
       (Prod.ext (congrArg encZ (by ring)) (congrArg encZ (by ring)))))

/-- Structural Stage 10B transform: replaces every negative edge of a mod-9-separated
    `triAdj`-embedded `GridHeisInt` by a positive-weight `negSub` dimer triangle, producing a
    canonical positive-integer-weight `RawWeightedTriInstance`! -/
def negSubToTriStruct (G : GridHeisInt) : RawWeightedTriInstance :=
  let W := dimerW G.constShift G.edges
  let E := G.edges.length
  let posEdges := G.edges.filter fun e => decide (0 < e.2.2)
  let negEdges := G.edges.filter fun e => decide (e.2.2 < 0)
  let M := negEdges.length
  let s0 := dimerS0 E W
  let sumSqNeg := (negEdges.map fun e => 6 * (1 + e.2.2.natAbs * e.2.2.natAbs)).sum
  let addShift := 6 * (s0 * s0 * M) + sumSqNeg
  let cs' : ℤ := 4 * G.constShift + (addShift : ℤ)
  let apexSites : List Point := negEdges.flatMap fun e =>
    let pu := G.sites[e.1]?.getD (0, 0)
    let pv := G.sites[e.2.1]?.getD (0, 0)
    let bd := orientTriEdge pu pv
    let a := ptAdd bd.1 (rot60 bd.2)
    [a, ptAdd a bd.2]
  let posWeights : List (ℕ × ℕ × ℕ) := posEdges.map fun e => (e.1, e.2.1, 4 * e.2.2.natAbs)
  let negWeights : List (ℕ × ℕ × ℕ) := (List.range M).flatMap fun k =>
    match negEdges[k]? with
    | some e =>
      [(e.1, G.N + 2 * k, 4 * s0),
       (e.2.1, G.N + 2 * k, 4 * s0 * e.2.2.natAbs),
       (G.N + 2 * k, G.N + 2 * k + 1, 2 * (s0 * s0))]
    | none => []
  { sites := G.sites ++ apexSites
    weights := posWeights ++ negWeights
    alpha := (4 * G.alpha + 1) - cs'
    beta := (4 * G.beta - 1) - cs' }

/-- Flat `List ℕ → List ℕ` implementation of Stage 10B (`negSubToTriStruct`). -/
def negSubToTriFlat (xs : List ℕ) : List ℕ :=
  match natListToGridHeisInt? xs with
  | none => []
  | some _ =>
    let N := xs[0]?.getD 0
    let E := xs[1]?.getD 0
    let W := 1 + (xs[2]?.getD 0) / 2 +
      ((List.range E).map fun j => (xs[5 + 2 * N + 3 * j + 2]?.getD 0) / 2).sum
    let M := ((List.range E).map fun j => (xs[5 + 2 * N + 3 * j + 2]?.getD 0) % 2).sum
    let P := ((List.range E).map fun j =>
      let ew := xs[5 + 2 * N + 3 * j + 2]?.getD 0
      if ew % 2 == 0 && ew != 0 then 1 else 0).sum
    let sumSqNeg := ((List.range E).map fun j =>
      let ew := xs[5 + 2 * N + 3 * j + 2]?.getD 0
      let mag := ew / 2
      if ew % 2 == 1 then 6 * (1 + mag * mag) else 0).sum
    let s0 := dimerS0 E W
    let addShift := 6 * (s0 * s0 * M) + sumSqNeg
    let ecs' := encZAddNat (encZScaleNat 4 (xs[2]?.getD 0)) (2 * addShift)
    let negCs' := encZNegNat ecs'
    let ea' := encZAddNat (encZAddNat (encZScaleNat 4 (xs[3]?.getD 0)) 2) negCs'
    let eb' := encZAddNat (encZAddNat (encZScaleNat 4 (xs[4]?.getD 0)) 3) negCs'
    let hdr := [N + 2 * M, P + 3 * M, ea', eb']
    let origSites := (List.range N).flatMap fun q =>
      [xs[5 + 2 * q]?.getD 0, xs[5 + 2 * q + 1]?.getD 0]
    let apexSites := (List.range E).flatMap fun j =>
      let base := 5 + 2 * N + 3 * j
      let ew := xs[base + 2]?.getD 0
      if ew % 2 == 1 then
        let u := xs[base]?.getD 0; let v := xs[base + 1]?.getD 0
        let exu := xs[5 + 2 * u]?.getD 0; let eyu := xs[5 + 2 * u + 1]?.getD 0
        let exv := xs[5 + 2 * v]?.getD 0; let eyv := xs[5 + 2 * v + 1]?.getD 0
        let t := orientTriApexEnc exu eyu exv eyv
        [t.1, t.2.1, t.2.2.1, t.2.2.2]
      else []
    let posWeights := (List.range E).flatMap fun j =>
      let base := 5 + 2 * N + 3 * j
      let ew := xs[base + 2]?.getD 0
      if ew % 2 == 0 && ew != 0 then
        [xs[base]?.getD 0, xs[base + 1]?.getD 0, 4 * (ew / 2)]
      else []
    let negWeights := ((List.range E).foldl (fun (acc : ℕ × List ℕ) j =>
      let base := 5 + 2 * N + 3 * j
      let ew := xs[base + 2]?.getD 0
      if ew % 2 == 1 then
        let k := acc.1
        let u := xs[base]?.getD 0; let v := xs[base + 1]?.getD 0
        (k + 1, acc.2 ++ [u, N + 2 * k, 4 * s0, v, N + 2 * k, 4 * s0 * (ew / 2), N + 2 * k, N + 2 * k + 1, 2 * (s0 * s0)])
      else acc) (0, [])).2
    hdr ++ origSites ++ apexSites ++ posWeights ++ negWeights

lemma encZ_mod2_eq1_iff (z : ℤ) : (encZ z) % 2 = 1 ↔ z < 0 := by
  unfold encZ; split_ifs with h
  · constructor
    · intro h1; omega
    · intro h2; omega
  · constructor
    · intro _; omega
    · intro _; omega

lemma encZ_pos_iff (z : ℤ) : ((encZ z) % 2 == 0 && (encZ z) != 0) = decide (0 < z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => decide
    | succ k =>
      have h0 : (2 * (k + 1) : ℕ) % 2 = 0 := Nat.mul_mod_right 2 (k + 1)
      have hne : (2 * (k + 1) : ℕ) ≠ 0 := by omega
      have he : encZ ((k + 1 : ℕ) : ℤ) = 2 * (k + 1) := by
        unfold encZ; split_ifs with hlt
        · omega
        · rw [Int.natAbs_natCast]
      change ((encZ ((k + 1 : ℕ) : ℤ)) % 2 == 0 && (encZ ((k + 1 : ℕ) : ℤ)) != 0) = decide (0 < ((k + 1 : ℕ) : ℤ))
      rw [he, h0]
      have hne_b : (2 * (k + 1) != 0) = true := bne_iff_ne.mpr hne
      rw [hne_b]; simp only [beq_self_eq_true, Bool.and_self]
      symm; exact decide_eq_true (by omega)
  | negSucc n =>
    have hlt : ¬(0 < Int.negSucc n) := Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero n))
    simp [encZ, hlt]

/-- **Flat Equivalence for `negSubToTriFlat` and `negSubToTriStruct`**. -/
theorem negSubToTriFlat_eq (G : GridHeisInt) (hwf : G.WellFormed)
    (htri : ∀ e ∈ G.edges, triAdj (G.sites[e.1]?.getD (0, 0)) (G.sites[e.2.1]?.getD (0, 0))) :
    negSubToTriFlat (gridHeisIntToNatList G) = rawWeightedTriToNatList (negSubToTriStruct G) := by
  set xs := gridHeisIntToNatList G
  have hparse : natListToGridHeisInt? xs = some G := natListToGridHeisInt?_enc G hwf
  obtain ⟨_, _, hN_eq, hE_eq, _, _, _, _, _, _⟩ := natListToGridHeisInt?_eq_some hparse
  have hS_len : G.sites.length = G.N := hwf.1
  have hE_ok : ∀ e ∈ G.edges, e.1 < e.2.1 ∧ e.2.1 < G.N ∧ e.2.2 ≠ 0 := hwf.2.2.1
  have hxs_hdr : xs[2]?.getD 0 = encZ G.constShift ∧ xs[3]?.getD 0 = encZ G.alpha ∧ xs[4]?.getD 0 = encZ G.beta :=
    ⟨rfl, rfl, rfl⟩
  have hflS_len : (G.sites.flatMap fun p => [encZ p.1, encZ p.2]).length = 2 * G.N := by
    rw [List.length_flatMap]; simp [hS_len, mul_comm]
  have hxs_site : ∀ q (hq : q < G.N),
      xs[5 + 2 * q]?.getD 0 = encZ (G.sites[q]'(by omega)).1 ∧
      xs[5 + 2 * q + 1]?.getD 0 = encZ (G.sites[q]'(by omega)).2 := fun q hq => by
    have hgen : ∀ (l : List Point) (i : ℕ) (hi : i < l.length) (o : ℕ) (ho : o < 2),
        (l.flatMap fun p => [encZ p.1, encZ p.2])[2 * i + o]? =
        some ([encZ (l[i]'hi).1, encZ (l[i]'hi).2][o]'(by simp; omega)) := by
      intro l; induction l with
      | nil => intro i hi; simp at hi
      | cons p tl ih =>
        intro i hi o ho; cases i with
        | zero =>
          simp only [List.flatMap_cons, mul_zero, zero_add]
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]; rfl
        | succ i' =>
          simp only [List.flatMap_cons]
          rw [List.getElem?_append_right (by simp; omega),
              show 2 * (i' + 1) + o - ([encZ p.1, encZ p.2] : List ℕ).length = 2 * i' + o by simp; omega]
          simpa using ih i' (by simpa using hi) o ho
    have hpre : ([G.N, G.edges.length, encZ G.constShift, encZ G.alpha, encZ G.beta] : List ℕ).length = 5 := rfl
    refine ⟨?_, ?_⟩
    · dsimp only [xs, gridHeisIntToNatList]
      rw [List.getElem?_append_left (by simp [hflS_len]; omega),
          List.getElem?_append_right (by rw [hpre]; omega), hpre,
          show 5 + 2 * q - 5 = 2 * q + 0 by omega]
      exact congrArg (fun o => o.getD 0) (hgen G.sites q (by omega) 0 (by decide))
    · dsimp only [xs, gridHeisIntToNatList]
      rw [List.getElem?_append_left (by simp [hflS_len]; omega),
          List.getElem?_append_right (by rw [hpre]; omega), hpre,
          show 5 + 2 * q + 1 - 5 = 2 * q + 1 by omega]
      exact congrArg (fun o => o.getD 0) (hgen G.sites q (by omega) 1 (by decide))
  have hxs_edge : ∀ k (hk : k < G.edges.length),
      xs[5 + 2 * G.N + 3 * k]?.getD 0 = (G.edges[k]'hk).1 ∧
      xs[5 + 2 * G.N + 3 * k + 1]?.getD 0 = (G.edges[k]'hk).2.1 ∧
      xs[5 + 2 * G.N + 3 * k + 2]?.getD 0 = encZ (G.edges[k]'hk).2.2 := fun k hk => by
    have hgen : ∀ (l : List (ℕ × ℕ × ℤ)) (i : ℕ) (hi : i < l.length) (o : ℕ) (ho : o < 3),
        (l.flatMap fun e => [e.1, e.2.1, encZ e.2.2])[3 * i + o]? =
        some ([(l[i]'hi).1, (l[i]'hi).2.1, encZ (l[i]'hi).2.2][o]'(by simp; omega)) := by
      intro l; induction l with
      | nil => intro i hi; simp at hi
      | cons e tl ih =>
        intro i hi o ho; cases i with
        | zero =>
          simp only [List.flatMap_cons, mul_zero, zero_add]
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]; rfl
        | succ i' =>
          simp only [List.flatMap_cons]
          rw [List.getElem?_append_right (by simp; omega),
              show 3 * (i' + 1) + o - ([e.1, e.2.1, encZ e.2.2] : List ℕ).length = 3 * i' + o by simp; omega]
          simpa using ih i' (by simpa using hi) o ho
    have hpre : ([G.N, G.edges.length, encZ G.constShift, encZ G.alpha, encZ G.beta] ++
        (G.sites.flatMap fun p => [encZ p.1, encZ p.2])).length = 5 + 2 * G.N := by simp [hflS_len]; omega
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [xs, gridHeisIntToNatList]
      rw [List.getElem?_append_right (by rw [hpre]; omega), hpre,
          show 5 + 2 * G.N + 3 * k - (5 + 2 * G.N) = 3 * k + 0 by omega]
      exact congrArg (fun o => o.getD 0) (hgen G.edges k hk 0 (by decide))
    · dsimp only [xs, gridHeisIntToNatList]
      rw [List.getElem?_append_right (by rw [hpre]; omega), hpre,
          show 5 + 2 * G.N + 3 * k + 1 - (5 + 2 * G.N) = 3 * k + 1 by omega]
      exact congrArg (fun o => o.getD 0) (hgen G.edges k hk 1 (by decide))
    · dsimp only [xs, gridHeisIntToNatList]
      rw [List.getElem?_append_right (by rw [hpre]; omega), hpre,
          show 5 + 2 * G.N + 3 * k + 2 - (5 + 2 * G.N) = 3 * k + 2 by omega]
      exact congrArg (fun o => o.getD 0) (hgen G.edges k hk 2 (by decide))
  set posEdges := G.edges.filter fun e => decide (0 < e.2.2)
  set negEdges := G.edges.filter fun e => decide (e.2.2 < 0)
  have hW_eq : 1 + (xs[2]?.getD 0) / 2 +
      ((List.range G.edges.length).map fun k => (xs[5 + 2 * G.N + 3 * k + 2]?.getD 0) / 2).sum =
      dimerW G.constShift G.edges := by
    rw [hxs_hdr.1, encZ_div2]; dsimp only [dimerW]; congr 1
    have hgen : ((List.range G.edges.length).map fun k => (xs[5 + 2 * G.N + 3 * k + 2]?.getD 0) / 2) =
        G.edges.map fun e => e.2.2.natAbs := by
      apply List.ext_getElem (by simp)
      intro k hk _; have hk' : k < G.edges.length := by simpa using hk
      simp only [List.getElem_map, List.getElem_range, (hxs_edge k hk').2.2, encZ_div2]
    rw [hgen]
  have hM_eq : ((List.range G.edges.length).map fun j => (xs[5 + 2 * G.N + 3 * j + 2]?.getD 0) % 2).sum =
      negEdges.length := by
    have hgen : ∀ n (hn : n ≤ G.edges.length),
        ((List.range n).map fun j => (xs[5 + 2 * G.N + 3 * j + 2]?.getD 0) % 2).sum =
        ((G.edges.take n).filter fun e => decide (e.2.2 < 0)).length := by
      intro n; induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, List.sum_append, ih (by omega),
            List.take_succ_eq_append_getElem (by omega), List.filter_append, List.length_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          (hxs_edge k (by omega)).2.2, List.filter_cons, List.filter_nil]
        by_cases hneg : (G.edges[k]'(by omega)).2.2 < 0
        · have h1 : encZ (G.edges[k]'(by omega)).2.2 % 2 = 1 := (encZ_mod2_eq1_iff _).mpr hneg
          simp [hneg, h1]
        · have h0 : encZ (G.edges[k]'(by omega)).2.2 % 2 = 0 := by
            have := mt (encZ_mod2_eq1_iff (G.edges[k]'(by omega)).2.2).mp hneg; omega
          simp [hneg, h0]
    simpa [negEdges] using hgen G.edges.length le_rfl
  have hP_eq : ((List.range G.edges.length).map fun j =>
      let ew := xs[5 + 2 * G.N + 3 * j + 2]?.getD 0
      if ew % 2 == 0 && ew != 0 then 1 else 0).sum = posEdges.length := by
    have hgen : ∀ n (hn : n ≤ G.edges.length),
        ((List.range n).map fun j =>
          let ew := xs[5 + 2 * G.N + 3 * j + 2]?.getD 0
          if ew % 2 == 0 && ew != 0 then 1 else 0).sum =
        ((G.edges.take n).filter fun e => decide (0 < e.2.2)).length := by
      intro n; induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, List.sum_append, ih (by omega),
            List.take_succ_eq_append_getElem (by omega), List.filter_append, List.length_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          (hxs_edge k (by omega)).2.2, encZ_pos_iff, List.filter_cons, List.filter_nil]
        by_cases hpos : 0 < (G.edges[k]'(by omega)).2.2 <;> simp [hpos]
    simpa [posEdges] using hgen G.edges.length le_rfl
  have hSq_eq : ((List.range G.edges.length).map fun j =>
      let ew := xs[5 + 2 * G.N + 3 * j + 2]?.getD 0
      let mag := ew / 2
      if ew % 2 == 1 then 6 * (1 + mag * mag) else 0).sum =
      (negEdges.map fun e => 6 * (1 + e.2.2.natAbs * e.2.2.natAbs)).sum := by
    have hgen : ∀ n (hn : n ≤ G.edges.length),
        ((List.range n).map fun j =>
          let ew := xs[5 + 2 * G.N + 3 * j + 2]?.getD 0
          let mag := ew / 2
          if ew % 2 == 1 then 6 * (1 + mag * mag) else 0).sum =
        (((G.edges.take n).filter fun e => decide (e.2.2 < 0)).map fun e => 6 * (1 + e.2.2.natAbs * e.2.2.natAbs)).sum := by
      intro n; induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, List.sum_append, ih (by omega),
            List.take_succ_eq_append_getElem (by omega), List.filter_append, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          (hxs_edge k (by omega)).2.2, encZ_div2, List.filter_cons, List.filter_nil]
        by_cases hneg : (G.edges[k]'(by omega)).2.2 < 0
        · have h1 : encZ (G.edges[k]'(by omega)).2.2 % 2 = 1 := (encZ_mod2_eq1_iff _).mpr hneg
          simp [hneg, h1]
        · have h0 : encZ (G.edges[k]'(by omega)).2.2 % 2 = 0 := by
            have := mt (encZ_mod2_eq1_iff (G.edges[k]'(by omega)).2.2).mp hneg; omega
          simp [hneg, h0]
    simpa [negEdges] using hgen G.edges.length le_rfl
  have horig_eq : ((List.range G.N).flatMap fun q => [xs[5 + 2 * q]?.getD 0, xs[5 + 2 * q + 1]?.getD 0]) =
      G.sites.flatMap fun p => [encZ p.1, encZ p.2] := by
    have hgen : ∀ n (hn : n ≤ G.N),
        ((List.range n).flatMap fun q => [xs[5 + 2 * q]?.getD 0, xs[5 + 2 * q + 1]?.getD 0]) =
        (G.sites.take n).flatMap fun p => [encZ p.1, encZ p.2] := by
      intro n; induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.flatMap_append, ih (by omega),
            List.take_succ_eq_append_getElem (by omega), List.flatMap_append]
        congr 1
        have ⟨hx, hy⟩ := hxs_site k (by omega)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hx, hy]
    have h := hgen G.N le_rfl
    rw [List.take_of_length_le (le_of_eq hS_len)] at h; exact h
  have hapex_eq : ((List.range G.edges.length).flatMap fun j =>
      let base := 5 + 2 * G.N + 3 * j
      let ew := xs[base + 2]?.getD 0
      if ew % 2 == 1 then
        let u := xs[base]?.getD 0; let v := xs[base + 1]?.getD 0
        let exu := xs[5 + 2 * u]?.getD 0; let eyu := xs[5 + 2 * u + 1]?.getD 0
        let exv := xs[5 + 2 * v]?.getD 0; let eyv := xs[5 + 2 * v + 1]?.getD 0
        let t := orientTriApexEnc exu eyu exv eyv
        [t.1, t.2.1, t.2.2.1, t.2.2.2]
      else []) =
      (negEdges.flatMap fun e =>
        let pu := G.sites[e.1]?.getD (0, 0); let pv := G.sites[e.2.1]?.getD (0, 0)
        let bd := orientTriEdge pu pv; let a := ptAdd bd.1 (rot60 bd.2)
        [a, ptAdd a bd.2]).flatMap fun p => [encZ p.1, encZ p.2] := by
    have hgen : ∀ n (hn : n ≤ G.edges.length),
        ((List.range n).flatMap fun j =>
          let base := 5 + 2 * G.N + 3 * j
          let ew := xs[base + 2]?.getD 0
          if ew % 2 == 1 then
            let u := xs[base]?.getD 0; let v := xs[base + 1]?.getD 0
            let exu := xs[5 + 2 * u]?.getD 0; let eyu := xs[5 + 2 * u + 1]?.getD 0
            let exv := xs[5 + 2 * v]?.getD 0; let eyv := xs[5 + 2 * v + 1]?.getD 0
            let t := orientTriApexEnc exu eyu exv eyv
            [t.1, t.2.1, t.2.2.1, t.2.2.2]
          else []) =
        (((G.edges.take n).filter fun e => decide (e.2.2 < 0)).flatMap fun e =>
          let pu := G.sites[e.1]?.getD (0, 0); let pv := G.sites[e.2.1]?.getD (0, 0)
          let bd := orientTriEdge pu pv; let a := ptAdd bd.1 (rot60 bd.2)
          [a, ptAdd a bd.2]).flatMap fun p => [encZ p.1, encZ p.2] := by
      intro n; induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.flatMap_append, ih (by omega),
            List.take_succ_eq_append_getElem (by omega), List.filter_append, List.flatMap_append, List.flatMap_append]
        congr 1
        have he := hxs_edge k (by omega)
        have hok := hE_ok (G.edges[k]'(by omega)) (List.getElem_mem (by omega))
        have ht := htri (G.edges[k]'(by omega)) (List.getElem_mem (by omega))
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons, List.filter_nil, he.2.2]
        by_cases hneg : (G.edges[k]'(by omega)).2.2 < 0
        · have h1 : encZ (G.edges[k]'(by omega)).2.2 % 2 = 1 := (encZ_mod2_eq1_iff _).mpr hneg
          simp only [hneg, h1, beq_self_eq_true, ↓reduceIte, decide_true, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have hsu := hxs_site (G.edges[k]'(by omega)).1 (by omega)
          have hsv := hxs_site (G.edges[k]'(by omega)).2.1 hok.2.1
          rw [he.1, he.2.1, hsu.1, hsu.2, hsv.1, hsv.2]
          have hpu : G.sites[(G.edges[k]'(by omega)).1]?.getD (0, 0) = G.sites[(G.edges[k]'(by omega)).1]'(by omega) := by
            rw [List.getElem?_eq_getElem (by omega)]; rfl
          have hpv : G.sites[(G.edges[k]'(by omega)).2.1]?.getD (0, 0) = G.sites[(G.edges[k]'(by omega)).2.1]'(by omega) := by
            rw [List.getElem?_eq_getElem (by omega)]; rfl
          rw [hpu, hpv] at ht ⊢
          rw [orientTriApexEnc_eq ht]; rfl
        · have h0 : encZ (G.edges[k]'(by omega)).2.2 % 2 = 0 := by
            have := mt (encZ_mod2_eq1_iff (G.edges[k]'(by omega)).2.2).mp hneg; omega
          simp [hneg, h0]
    simpa [negEdges] using hgen G.edges.length le_rfl
  have hposW_eq : ((List.range G.edges.length).flatMap fun j =>
      let base := 5 + 2 * G.N + 3 * j
      let ew := xs[base + 2]?.getD 0
      if ew % 2 == 0 && ew != 0 then
        [xs[base]?.getD 0, xs[base + 1]?.getD 0, 4 * (ew / 2)]
      else []) =
      (posEdges.map fun e => (e.1, e.2.1, 4 * e.2.2.natAbs)).flatMap fun e => [e.1, e.2.1, e.2.2] := by
    have hgen : ∀ n (hn : n ≤ G.edges.length),
        ((List.range n).flatMap fun j =>
          let base := 5 + 2 * G.N + 3 * j
          let ew := xs[base + 2]?.getD 0
          if ew % 2 == 0 && ew != 0 then
            [xs[base]?.getD 0, xs[base + 1]?.getD 0, 4 * (ew / 2)]
          else []) =
        (((G.edges.take n).filter fun e => decide (0 < e.2.2)).map fun e => (e.1, e.2.1, 4 * e.2.2.natAbs)).flatMap
          fun e => [e.1, e.2.1, e.2.2] := by
      intro n; induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.flatMap_append, ih (by omega),
            List.take_succ_eq_append_getElem (by omega), List.filter_append, List.map_append, List.flatMap_append]
        congr 1
        have he := hxs_edge k (by omega)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons, List.filter_nil,
          he.1, he.2.1, he.2.2, encZ_pos_iff, encZ_div2]
        by_cases hpos : 0 < (G.edges[k]'(by omega)).2.2 <;> simp [hpos]
    simpa [posEdges] using hgen G.edges.length le_rfl
  set s0 := dimerS0 G.edges.length (dimerW G.constShift G.edges)
  have hnegW_eq : ((List.range G.edges.length).foldl (fun (acc : ℕ × List ℕ) j =>
      let base := 5 + 2 * G.N + 3 * j
      let ew := xs[base + 2]?.getD 0
      if ew % 2 == 1 then
        let k := acc.1
        let u := xs[base]?.getD 0; let v := xs[base + 1]?.getD 0
        (k + 1, acc.2 ++ [u, G.N + 2 * k, 4 * s0, v, G.N + 2 * k, 4 * s0 * (ew / 2), G.N + 2 * k, G.N + 2 * k + 1, 2 * (s0 * s0)])
      else acc) (0, [])).2 =
      ((List.range negEdges.length).flatMap fun k =>
        match negEdges[k]? with
        | some e => [(e.1, G.N + 2 * k, 4 * s0), (e.2.1, G.N + 2 * k, 4 * s0 * e.2.2.natAbs),
                     (G.N + 2 * k, G.N + 2 * k + 1, 2 * (s0 * s0))]
        | none => []).flatMap fun e => [e.1, e.2.1, e.2.2] := by
    have hgen : ∀ n (hn : n ≤ G.edges.length),
        let negN := (G.edges.take n).filter fun e => decide (e.2.2 < 0)
        (List.range n).foldl (fun (acc : ℕ × List ℕ) j =>
          let base := 5 + 2 * G.N + 3 * j
          let ew := xs[base + 2]?.getD 0
          if ew % 2 == 1 then
            let k := acc.1
            let u := xs[base]?.getD 0; let v := xs[base + 1]?.getD 0
            (k + 1, acc.2 ++ [u, G.N + 2 * k, 4 * s0, v, G.N + 2 * k, 4 * s0 * (ew / 2), G.N + 2 * k, G.N + 2 * k + 1, 2 * (s0 * s0)])
          else acc) (0, []) =
        (negN.length,
         ((List.range negN.length).flatMap fun k =>
           match negN[k]? with
           | some e => [(e.1, G.N + 2 * k, 4 * s0), (e.2.1, G.N + 2 * k, 4 * s0 * e.2.2.natAbs),
                        (G.N + 2 * k, G.N + 2 * k + 1, 2 * (s0 * s0))]
           | none => []).flatMap fun e => [e.1, e.2.1, e.2.2]) := by
      intro n; induction n with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hih := ih (by omega)
        set negJ := (G.edges.take j).filter fun e => decide (e.2.2 < 0)
        have htake : (G.edges.take (j + 1)).filter (fun e => decide (e.2.2 < 0)) =
            negJ ++ (([G.edges[j]'(by omega)] : List (ℕ × ℕ × ℤ)).filter fun e => decide (e.2.2 < 0)) := by
          dsimp only [negJ]; rw [List.take_succ_eq_append_getElem (by omega), List.filter_append]
        dsimp only
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hih, htake]
        have he := hxs_edge j (by omega)
        simp only [he.1, he.2.1, he.2.2, encZ_div2, List.filter_cons, List.filter_nil]
        by_cases hneg : (G.edges[j]'(by omega)).2.2 < 0
        · have h1 : encZ (G.edges[j]'(by omega)).2.2 % 2 = 1 := (encZ_mod2_eq1_iff _).mpr hneg
          simp only [hneg, h1, beq_self_eq_true, ↓reduceIte, decide_true, List.length_append, List.length_cons, List.length_nil]
          refine Prod.ext rfl ?_
          rw [List.range_succ, List.flatMap_append, List.flatMap_append]
          refine congrArg₂ (· ++ ·) ?_ ?_
          · apply congrArg (List.flatMap fun e : ℕ × ℕ × ℕ => [e.1, e.2.1, e.2.2])
            apply List.flatMap_congr; intro k hk
            rw [List.mem_range] at hk
            rw [List.getElem?_append_left hk]
          · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.getElem?_append_right (le_refl negJ.length), Nat.sub_self, List.getElem?_cons_zero]
            rfl
        · have h0 : encZ (G.edges[j]'(by omega)).2.2 % 2 = 0 := by
            have := mt (encZ_mod2_eq1_iff (G.edges[j]'(by omega)).2.2).mp hneg; omega
          simp [hneg, h0]
    have h := congrArg Prod.snd (hgen G.edges.length le_rfl)
    simpa [negEdges] using h
  have hS'_len : (negSubToTriStruct G).sites.length = G.N + 2 * negEdges.length := by
    dsimp only [negSubToTriStruct]; rw [List.length_append, hS_len, List.length_flatMap]; simp [negEdges, mul_comm]
  have hW'_len : (negSubToTriStruct G).weights.length = posEdges.length + 3 * negEdges.length := by
    dsimp only [negSubToTriStruct]; rw [List.length_append, List.length_map, List.length_flatMap]
    congr 1
    have hgen : ∀ n (hn : n ≤ negEdges.length),
        ((List.range n).map fun k =>
          (match negEdges[k]? with
           | some e => [(e.1, G.N + 2 * k, 4 * s0), (e.2.1, G.N + 2 * k, 4 * s0 * e.2.2.natAbs),
                        (G.N + 2 * k, G.N + 2 * k + 1, 2 * (s0 * s0))]
           | none => []).length).sum = 3 * n := by
      intro n; induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk; rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
        simp [List.getElem?_eq_getElem (by omega : k < negEdges.length)]; omega
    exact hgen negEdges.length le_rfl
  unfold negSubToTriFlat rawWeightedTriToNatList
  rw [hparse]
  dsimp only
  dsimp only [s0] at hnegW_eq
  dsimp only at hnegW_eq hM_eq hP_eq hSq_eq hapex_eq hposW_eq
  rw [hN_eq, hE_eq, hW_eq, hM_eq, hP_eq, hSq_eq, horig_eq, hapex_eq, hposW_eq, hnegW_eq,
      hxs_hdr.1, hxs_hdr.2.1, hxs_hdr.2.2, hS'_len, hW'_len]
  set addShift := 6 * (s0 * s0 * negEdges.length) + (negEdges.map fun e => 6 * (1 + e.2.2.natAbs * e.2.2.natAbs)).sum
  have h2a : 2 * (6 * (dimerS0 G.edges.length (dimerW G.constShift G.edges) * dimerS0 G.edges.length (dimerW G.constShift G.edges) * negEdges.length) +
      (negEdges.map fun e => 6 * (1 + e.2.2.natAbs * e.2.2.natAbs)).sum) = encZ (addShift : ℤ) := by
    have he : encZ (addShift : ℤ) = 2 * addShift := by unfold encZ; simp
    rw [he]
  have h2 : (2 : ℕ) = encZ (1 : ℤ) := rfl
  have h3 : (3 : ℕ) = encZ (-1 : ℤ) := rfl
  simp only [encZScaleNat_encZ]
  rw [h2a, encZAddNat_encZ, encZNegNat_encZ, h2, h3, encZAddNat_encZ, encZAddNat_encZ, encZAddNat_encZ, encZAddNat_encZ]
  dsimp only [negSubToTriStruct]
  simp only [List.flatMap_append, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, true_and]
  refine ⟨congrArg encZ (by dsimp only [addShift, s0, negEdges]; ring),
    congrArg encZ (by dsimp only [addShift, s0, negEdges]; ring), rfl⟩

lemma negSub_edge_sum_eq (N0 N s0 k : ℕ) (e : ℕ × ℕ × ℤ) :
    (((4 * s0 : ℕ) : ℝ) : ℂ) • heisOr0 N0 e.1 (N + 2 * k) +
    ((((4 * s0 * e.2.2.natAbs : ℕ) : ℝ) : ℂ) • heisOr0 N0 e.2.1 (N + 2 * k) +
    (((2 * (s0 * s0) : ℕ) : ℝ) : ℂ) • heisOr0 N0 (N + 2 * k) (N + 2 * k + 1)) =
    ((((2 * s0 : ℕ) : ℝ) ^ 2 * (1 / 2) : ℝ) : ℂ) • heisOr0 N0 (N + 2 * k) (N + 2 * k + 1) +
    (((((2 * s0 : ℕ) : ℝ) * 2 : ℝ) : ℂ) • heisOr0 N0 e.1 (N + 2 * k) +
     ((((2 * s0 : ℕ) : ℝ) * (2 * (e.2.2.natAbs : ℝ)) : ℝ) : ℂ) • heisOr0 N0 e.2.1 (N + 2 * k)) := by
  have hc1 : (((4 * s0 : ℕ) : ℝ) : ℂ) = (((((2 * s0 : ℕ) : ℝ) * 2 : ℝ) : ℂ)) := by push_cast; ring
  have hc2 : (((4 * s0 * e.2.2.natAbs : ℕ) : ℝ) : ℂ) = ((((2 * s0 : ℕ) : ℝ) * (2 * (e.2.2.natAbs : ℝ)) : ℝ) : ℂ) := by push_cast; ring
  have hc3 : (((2 * (s0 * s0) : ℕ) : ℝ) : ℂ) = (((((2 * s0 : ℕ) : ℝ) ^ 2 * (1 / 2) : ℝ) : ℂ)) := by push_cast; ring
  rw [hc1, hc2, hc3]; abel

set_option maxHeartbeats 1200000 in
/-- **Structural Specification for Stage 10B (`negSubToTriStruct`)**:
    maps any mod-9-separated `triAdj`-embedded `GridHeisInt` (the exact output of
    `scale3StepIter2_spec`!) to a well-formed positive-integer-weight `RawWeightedTriInstance`
    with linear site/weight counts, explicit polynomial weight & threshold bounds, gap `≥ 4`,
    and exact YES/NO ground-energy soundness on `(inst.toInstance hwf_inst).ham`! -/
theorem negSubToTriStruct_spec (G : GridHeisInt) (hwf : G.WellFormed)
    (htri : ∀ e ∈ G.edges, triAdj (G.sites[e.1]?.getD (0, 0)) (G.sites[e.2.1]?.getD (0, 0)))
    (hres9 : ∀ i < G.N,
      let pt := G.sites[i]?.getD (0, 0)
      ((pt.1 : ZMod 9), (pt.2 : ZMod 9)) ∈ pathResidues9)
    (hneg9 : ∀ e ∈ G.edges, e.2.2 < 0 →
      ∃ (p d : Point), d ∈ dirList ∧
        G.sites[e.1]?.getD (0, 0) = ptAdd (ptScale 9 p) (ptScale 6 d) ∧
        G.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 9 p) (ptScale 7 d))
    (hgap : G.alpha + 4 ≤ G.beta) :
    let inst := negSubToTriStruct G
    ∃ hwf' : inst.WellFormed,
      inst.sites.length ≤ G.N + 2 * G.edges.length ∧
      inst.weights.length ≤ 3 * G.edges.length ∧
      (∀ e ∈ inst.weights, 0 < e.2.2 ∧ e.2.2 ≤ 10 ^ 20 * ((G.edges.length + 1) * dimerW G.constShift G.edges) ^ 20) ∧
      inst.alpha + 4 ≤ inst.beta ∧
      inst.alpha.natAbs ≤ 4 * G.alpha.natAbs + 10 ^ 20 * ((G.edges.length + 1) * dimerW G.constShift G.edges) ^ 20 ∧
      inst.beta.natAbs ≤ 4 * G.beta.natAbs + 10 ^ 20 * ((G.edges.length + 1) * dimerW G.constShift G.edges) ^ 20 ∧
      (groundEnergy (G.toSignedHeisHam hwf).toMatrix ≤ (G.alpha : ℝ) →
        groundEnergy (inst.toInstance hwf').ham ≤ (inst.alpha : ℝ)) ∧
      ((G.beta : ℝ) ≤ groundEnergy (G.toSignedHeisHam hwf).toMatrix →
        (inst.beta : ℝ) ≤ groundEnergy (inst.toInstance hwf').ham) := by
  have ⟨hS_len, hS_nd, hE_ok, hE_nd⟩ := hwf
  set inst := negSubToTriStruct G
  set E := G.edges.length
  set W := dimerW G.constShift G.edges
  set s0 := dimerS0 E W
  set posEdges := G.edges.filter fun e => decide (0 < e.2.2)
  set negEdges := G.edges.filter fun e => decide (e.2.2 < 0)
  set M := negEdges.length
  have hM_le : M ≤ E := List.length_filter_le _ _
  have hP_le : posEdges.length ≤ E := List.length_filter_le _ _
  have hW_ge1 : 1 ≤ W := by dsimp only [W, dimerW]; omega
  have hs0_pos : 0 < s0 := by have := (dimerS0_ge_bound E W).2.1; dsimp only [s0]; omega
  have hS'_len : inst.sites.length = G.N + 2 * M := by
    dsimp only [inst, negSubToTriStruct]; rw [List.length_append, hS_len, List.length_flatMap]; simp [M, negEdges, mul_comm]
  have hW'_len : inst.weights.length = posEdges.length + 3 * M := by
    dsimp only [inst, negSubToTriStruct]; rw [List.length_append, List.length_map, List.length_flatMap]
    congr 1
    have hgen : ∀ n (hn : n ≤ M),
        ((List.range n).map fun k =>
          (match negEdges[k]? with
           | some e => [(e.1, G.N + 2 * k, 4 * s0), (e.2.1, G.N + 2 * k, 4 * s0 * e.2.2.natAbs),
                        (G.N + 2 * k, G.N + 2 * k + 1, 2 * (s0 * s0))]
           | none => []).length).sum = 3 * n := by
      intro n; induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk; rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
        simp [List.getElem?_eq_getElem (by omega : k < M)]; omega
    exact hgen M le_rfl
  -- Site lookup formulas
  have hsite_orig : ∀ q (hq : q < G.N), inst.sites[q]?.getD (0, 0) = G.sites[q]?.getD (0, 0) := fun q hq => by
    dsimp only [inst, negSubToTriStruct]; rw [List.getElem?_append_left (by omega)]
  have hsite_apex : ∀ k (hk : k < M),
      let e := negEdges[k]'hk
      let bd := orientTriEdge (G.sites[e.1]?.getD (0, 0)) (G.sites[e.2.1]?.getD (0, 0))
      let a := ptAdd bd.1 (rot60 bd.2)
      inst.sites[G.N + 2 * k]?.getD (0, 0) = a ∧
      inst.sites[G.N + 2 * k + 1]?.getD (0, 0) = ptAdd a bd.2 := fun k hk => by
    have hgen : ∀ (l : List (ℕ × ℕ × ℤ)) (i : ℕ) (hi : i < l.length) (o : ℕ) (ho : o < 2),
        (l.flatMap fun e =>
          let bd := orientTriEdge (G.sites[e.1]?.getD (0, 0)) (G.sites[e.2.1]?.getD (0, 0))
          let a := ptAdd bd.1 (rot60 bd.2)
          [a, ptAdd a bd.2])[2 * i + o]? =
        some (let bd := orientTriEdge (G.sites[(l[i]'hi).1]?.getD (0, 0)) (G.sites[(l[i]'hi).2.1]?.getD (0, 0))
              let a := ptAdd bd.1 (rot60 bd.2)
              [a, ptAdd a bd.2][o]'(by simp; omega)) := by
      intro l; induction l with
      | nil => intro i hi; simp at hi
      | cons e tl ih =>
        intro i hi o ho; cases i with
        | zero =>
          simp only [List.flatMap_cons, mul_zero, zero_add]
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]; rfl
        | succ i' =>
          simp only [List.flatMap_cons]
          rw [List.getElem?_append_right (by simp; omega)]
          simp only [List.length_cons, List.length_nil]
          rw [show 2 * (i' + 1) + o - (0 + 1 + 1) = 2 * i' + o by omega]
          simpa using ih i' (by simpa using hi) o ho
    refine ⟨?_, ?_⟩
    · dsimp only [inst, negSubToTriStruct]
      rw [List.getElem?_append_right (by rw [hS_len]; omega), hS_len,
          show G.N + 2 * k - G.N = 2 * k + 0 by omega, hgen negEdges k hk 0 (by decide)]; rfl
    · dsimp only [inst, negSubToTriStruct]
      rw [List.getElem?_append_right (by rw [hS_len]; omega), hS_len,
          show G.N + 2 * k + 1 - G.N = 2 * k + 1 by omega, hgen negEdges k hk 1 (by decide)]; rfl
  have hneg_mem : ∀ k (hk : k < M), (negEdges[k]'hk) ∈ G.edges ∧ (negEdges[k]'hk).2.2 < 0 := fun k hk => by
    have hm := List.mem_filter.mp (List.getElem_mem hk); exact ⟨hm.1, of_decide_eq_true hm.2⟩
  have hneg_nd : (negEdges.map fun e => (e.1, e.2.1)).Nodup :=
    hE_nd.sublist (List.filter_sublist.map _)
  have hsite_eq_imp : ∀ i j (hi : i < G.N) (hj : j < G.N),
      G.sites[i]?.getD (0, 0) = G.sites[j]?.getD (0, 0) → i = j := fun i j hi hj heq => by
    simp only [List.getElem?_eq_getElem (by omega : i < G.sites.length),
      List.getElem?_eq_getElem (by omega : j < G.sites.length), Option.getD_some] at heq
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hS_nd) (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) heq)
  have hdimer_mod9 : ∀ k (hk : k < M),
      ∃ (dIdx : Fin 3) (isTwo : Bool),
        let bd := orientTriEdge (G.sites[(negEdges[k]'hk).1]?.getD (0, 0)) (G.sites[(negEdges[k]'hk).2.1]?.getD (0, 0))
        bd.2 = (match dIdx with | ⟨0, _⟩ => (1, 0) | ⟨1, _⟩ => (0, 1) | ⟨2, _⟩ => (1, -1)) ∧
        (((ptAdd bd.1 (rot60 bd.2)).1 : ZMod 9), ((ptAdd bd.1 (rot60 bd.2)).2 : ZMod 9)) = negApexResidue9 dIdx isTwo false ∧
        (((ptAdd (ptAdd bd.1 (rot60 bd.2)) bd.2).1 : ZMod 9), ((ptAdd (ptAdd bd.1 (rot60 bd.2)) bd.2).2 : ZMod 9)) =
          negApexResidue9 dIdx isTwo true := fun k hk => by
    obtain ⟨hmem, hlt⟩ := hneg_mem k hk
    obtain ⟨p, d, hd, hu, hv⟩ := hneg9 _ hmem hlt
    rw [hu, hv]
    obtain ⟨dIdx, isTwo, hdir, ha1, ha2, hb1, hb2⟩ := orient_6d_7d_mod9 p d hd
    exact ⟨dIdx, isTwo, hdir, Prod.ext ha1 ha2, Prod.ext hb1 hb2⟩
  -- Site injectivity (`inst.sites.Nodup`) via mod-9 disjointness!
  have hS'_nd : inst.sites.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have heq' : inst.sites[i]?.getD (0, 0) = inst.sites[j]?.getD (0, 0) := by
      simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]; exact heq
    suffices i = j by exact Fin.ext this
    by_cases hiN : i < G.N <;> by_cases hjN : j < G.N
    · rw [hsite_orig i hiN, hsite_orig j hjN] at heq'
      exact hsite_eq_imp i j hiN hjN heq'
    · exfalso
      rw [hsite_orig i hiN] at heq'
      set k := (j - G.N) / 2; have hk : k < M := by omega
      obtain ⟨dIdx, isTwo, _, ha, hb⟩ := hdimer_mod9 k hk
      have hres := hres9 i hiN
      have hm9 := pt_mod9_eq_of_eq heq'
      by_cases hev : (j - G.N) % 2 = 0
      · rw [show j = G.N + 2 * k by omega, (hsite_apex k hk).1, ha] at hm9
        exact negApexResidues9_disjoint.1 dIdx isTwo false (hm9 ▸ hres)
      · rw [show j = G.N + 2 * k + 1 by omega, (hsite_apex k hk).2, hb] at hm9
        exact negApexResidues9_disjoint.1 dIdx isTwo true (hm9 ▸ hres)
    · exfalso
      rw [hsite_orig j hjN] at heq'
      set k := (i - G.N) / 2; have hk : k < M := by omega
      obtain ⟨dIdx, isTwo, _, ha, hb⟩ := hdimer_mod9 k hk
      have hres := hres9 j hjN
      have hm9 := pt_mod9_eq_of_eq heq'.symm
      by_cases hev : (i - G.N) % 2 = 0
      · rw [show i = G.N + 2 * k by omega, (hsite_apex k hk).1, ha] at hm9
        exact negApexResidues9_disjoint.1 dIdx isTwo false (hm9 ▸ hres)
      · rw [show i = G.N + 2 * k + 1 by omega, (hsite_apex k hk).2, hb] at hm9
        exact negApexResidues9_disjoint.1 dIdx isTwo true (hm9 ▸ hres)
    · set k1 := (i - G.N) / 2; set k2 := (j - G.N) / 2
      have hk1 : k1 < M := by omega
      have hk2 : k2 < M := by omega
      obtain ⟨d1, t1, hdir1, ha1, hb1⟩ := hdimer_mod9 k1 hk1
      obtain ⟨d2, t2, hdir2, ha2, hb2⟩ := hdimer_mod9 k2 hk2
      have hm9 := pt_mod9_eq_of_eq heq'
      have hbd_eq : ∀ (hsame : (i - G.N) % 2 = (j - G.N) % 2), k1 = k2 := fun hsame => by
        have hbd1 := orientTriEdge_spec (htri _ (hneg_mem k1 hk1).1)
        have hbd2 := orientTriEdge_spec (htri _ (hneg_mem k2 hk2).1)
        set bd1 := orientTriEdge (G.sites[(negEdges[k1]'hk1).1]?.getD (0, 0)) (G.sites[(negEdges[k1]'hk1).2.1]?.getD (0, 0))
        set bd2 := orientTriEdge (G.sites[(negEdges[k2]'hk2).1]?.getD (0, 0)) (G.sites[(negEdges[k2]'hk2).2.1]?.getD (0, 0))
        change isPosTriDir bd1.2 ∧ ((bd1.1 = G.sites[(negEdges[k1]'hk1).1]?.getD (0, 0) ∧ ptAdd bd1.1 bd1.2 = G.sites[(negEdges[k1]'hk1).2.1]?.getD (0, 0)) ∨
          (bd1.1 = G.sites[(negEdges[k1]'hk1).2.1]?.getD (0, 0) ∧ ptAdd bd1.1 bd1.2 = G.sites[(negEdges[k1]'hk1).1]?.getD (0, 0))) at hbd1
        change isPosTriDir bd2.2 ∧ ((bd2.1 = G.sites[(negEdges[k2]'hk2).1]?.getD (0, 0) ∧ ptAdd bd2.1 bd2.2 = G.sites[(negEdges[k2]'hk2).2.1]?.getD (0, 0)) ∨
          (bd2.1 = G.sites[(negEdges[k2]'hk2).2.1]?.getD (0, 0) ∧ ptAdd bd2.1 bd2.2 = G.sites[(negEdges[k2]'hk2).1]?.getD (0, 0))) at hbd2
        have hd_eq : bd1.2 = bd2.2 := by
          by_cases he1 : (i - G.N) % 2 = 0
          · have he2 : (j - G.N) % 2 = 0 := by omega
            rw [show i = G.N + 2 * k1 by omega, show j = G.N + 2 * k2 by omega, (hsite_apex k1 hk1).1, (hsite_apex k2 hk2).1] at hm9
            rw [ha1, ha2] at hm9; have := (negApexResidues9_disjoint.2 _ _ _ _ _ _ hm9).1; rw [hdir1, hdir2, this]
          · have he2 : (j - G.N) % 2 ≠ 0 := by omega
            rw [show i = G.N + 2 * k1 + 1 by omega, show j = G.N + 2 * k2 + 1 by omega, (hsite_apex k1 hk1).2, (hsite_apex k2 hk2).2] at hm9
            rw [hb1, hb2] at hm9; have := (negApexResidues9_disjoint.2 _ _ _ _ _ _ hm9).1; rw [hdir1, hdir2, this]
        have hbase_eq : bd1.1 = bd2.1 := by
          by_cases he1 : (i - G.N) % 2 = 0
          · have he2 : (j - G.N) % 2 = 0 := by omega
            rw [show i = G.N + 2 * k1 by omega, show j = G.N + 2 * k2 by omega, (hsite_apex k1 hk1).1, (hsite_apex k2 hk2).1] at heq'
            change ptAdd bd1.1 (rot60 bd1.2) = ptAdd bd2.1 (rot60 bd2.2) at heq'
            have hx := congrArg Prod.fst heq'; have hy := congrArg Prod.snd heq'
            have hr := congrArg rot60 hd_eq
            have hrx := congrArg Prod.fst hr; have hry := congrArg Prod.snd hr
            simp only [ptAdd] at hx hy; exact Prod.ext (by omega) (by omega)
          · have he2 : (j - G.N) % 2 ≠ 0 := by omega
            rw [show i = G.N + 2 * k1 + 1 by omega, show j = G.N + 2 * k2 + 1 by omega, (hsite_apex k1 hk1).2, (hsite_apex k2 hk2).2] at heq'
            change ptAdd (ptAdd bd1.1 (rot60 bd1.2)) bd1.2 = ptAdd (ptAdd bd2.1 (rot60 bd2.2)) bd2.2 at heq'
            have hx := congrArg Prod.fst heq'; have hy := congrArg Prod.snd heq'
            have hr := congrArg rot60 hd_eq
            have hdx := congrArg Prod.fst hd_eq; have hdy := congrArg Prod.snd hd_eq
            have hrx := congrArg Prod.fst hr; have hry := congrArg Prod.snd hr
            simp only [ptAdd] at hx hy; exact Prod.ext (by omega) (by omega)
        have hok1 := hE_ok _ (hneg_mem k1 hk1).1
        have hok2 := hE_ok _ (hneg_mem k2 hk2).1
        have hpair_eq : ((negEdges[k1]'hk1).1, (negEdges[k1]'hk1).2.1) = ((negEdges[k2]'hk2).1, (negEdges[k2]'hk2).2.1) := by
          rcases hbd1.2 with ⟨hu1, hv1⟩ | ⟨hv1, hu1⟩ <;> rcases hbd2.2 with ⟨hu2, hv2⟩ | ⟨hv2, hu2⟩
          · exact Prod.ext (hsite_eq_imp _ _ (by omega) (by omega) (hu1.symm.trans (hbase_eq.trans hu2)))
              (hsite_eq_imp _ _ hok1.2.1 hok2.2.1 (hv1.symm.trans (by rw [hbase_eq, hd_eq, hv2])))
          · exfalso
            have h1 := hsite_eq_imp _ _ (by omega) hok2.2.1 (hu1.symm.trans (hbase_eq.trans hv2))
            have h2 := hsite_eq_imp _ _ hok1.2.1 (by omega : (negEdges[k2]'hk2).1 < G.N) (hv1.symm.trans (by rw [hbase_eq, hd_eq, hu2]))
            omega
          · exfalso
            have h1 := hsite_eq_imp _ _ (by omega) hok2.2.1 (hu1.symm.trans (by rw [hbase_eq, hd_eq, hv2]))
            have h2 := hsite_eq_imp _ _ hok1.2.1 (by omega) (hv1.symm.trans (hbase_eq.trans hu2))
            omega
          · exact Prod.ext (hsite_eq_imp _ _ (by omega) (by omega) (hu1.symm.trans (by rw [hbase_eq, hd_eq, hu2])))
              (hsite_eq_imp _ _ hok1.2.1 hok2.2.1 (hv1.symm.trans (hbase_eq.trans hv2)))
        have hnd := List.nodup_iff_injective_getElem.mp hneg_nd
        have hm' : (negEdges.map fun e => (e.1, e.2.1))[k1]'(by simp [M]; omega) =
            (negEdges.map fun e => (e.1, e.2.1))[k2]'(by simp [M]; omega) := by simpa using hpair_eq
        exact congrArg Fin.val (hnd (a₁ := ⟨k1, by simp [M]; omega⟩) (a₂ := ⟨k2, by simp [M]; omega⟩) hm')
      by_cases he1 : (i - G.N) % 2 = 0 <;> by_cases he2 : (j - G.N) % 2 = 0
      · have := hbd_eq (by omega); omega
      · exfalso
        rw [show i = G.N + 2 * k1 by omega, show j = G.N + 2 * k2 + 1 by omega, (hsite_apex k1 hk1).1, (hsite_apex k2 hk2).2] at hm9
        rw [ha1, hb2] at hm9; exact Bool.false_ne_true (negApexResidues9_disjoint.2 _ _ _ _ _ _ hm9).2.2
      · exfalso
        rw [show i = G.N + 2 * k1 + 1 by omega, show j = G.N + 2 * k2 by omega, (hsite_apex k1 hk1).2, (hsite_apex k2 hk2).1] at hm9
        rw [hb1, ha2] at hm9; exact Bool.false_ne_true (negApexResidues9_disjoint.2 _ _ _ _ _ _ hm9).2.2.symm
      · have := hbd_eq (by omega); omega
  -- Weight bounds, positivity, and `triAdj`
  have hW_ok : ∀ e ∈ inst.weights, e.1 < inst.sites.length ∧ e.2.1 < inst.sites.length ∧ 0 < e.2.2 ∧
      ∀ (hu : e.1 < inst.sites.length) (hv : e.2.1 < inst.sites.length),
        triAdj (inst.sites[e.1]'hu) (inst.sites[e.2.1]'hv) := by
    intro e he
    dsimp only [inst, negSubToTriStruct] at he
    rcases List.mem_append.mp he with hpos | hneg
    · rcases List.mem_map.mp hpos with ⟨e0, he0, rfl⟩
      have hf := List.mem_filter.mp he0
      have hok := hE_ok e0 hf.1
      have hna_pos : 0 < e0.2.2.natAbs := Int.natAbs_pos.mpr hok.2.2
      have ht := htri e0 hf.1
      refine ⟨by rw [hS'_len]; omega, by rw [hS'_len]; exact lt_of_lt_of_le hok.2.1 (Nat.le_add_right _ _),
          by change 0 < 4 * e0.2.2.natAbs; omega, fun hu hv => ?_⟩
      have hpu : inst.sites[e0.1]'hu = G.sites[e0.1]?.getD (0, 0) := by
        have := hsite_orig e0.1 (by omega); rw [List.getElem?_eq_getElem hu, Option.getD_some] at this; exact this
      have hpv : inst.sites[e0.2.1]'hv = G.sites[e0.2.1]?.getD (0, 0) := by
        have := hsite_orig e0.2.1 hok.2.1; rw [List.getElem?_eq_getElem hv, Option.getD_some] at this; exact this
      rw [hpu, hpv]; exact ht
    · rcases List.mem_flatMap.mp hneg with ⟨k, hk, hek⟩
      rw [List.mem_range] at hk
      have hkM : k < M := hk
      have hk' : k < (G.edges.filter fun e => decide (e.2.2 < 0)).length := hk
      simp only [List.getElem?_eq_getElem hk', List.mem_cons, List.not_mem_nil, or_false] at hek
      obtain ⟨hmem, hlt⟩ := hneg_mem k hkM
      have hok := hE_ok _ hmem
      have hadj := orientTriEdge_adj (htri _ hmem)
      rcases hek with rfl | rfl | rfl <;> dsimp only
      · refine ⟨by rw [hS'_len]; change (negEdges[k]'hkM).1 < _; omega, by rw [hS'_len]; omega, by change 0 < 4 * s0; omega, fun hu hv => ?_⟩
        have hpu : inst.sites[(negEdges[k]'hkM).1]'hu = G.sites[(negEdges[k]'hkM).1]?.getD (0, 0) := by
          have := hsite_orig _ (by change (negEdges[k]'hkM).1 < G.N; omega); rw [List.getElem?_eq_getElem hu, Option.getD_some] at this; exact this
        have hpa : inst.sites[G.N + 2 * k]'hv = (inst.sites[G.N + 2 * k]?.getD (0, 0)) := by
          rw [List.getElem?_eq_getElem hv, Option.getD_some]
        rw [hpu, hpa, (hsite_apex k hkM).1]; exact hadj.1
      · refine ⟨by rw [hS'_len]; change (negEdges[k]'hkM).2.1 < _; omega, by rw [hS'_len]; omega,
            Nat.mul_pos (by change 0 < 4 * s0; omega) (Int.natAbs_pos.mpr hok.2.2), fun hu hv => ?_⟩
        have hpv : inst.sites[(negEdges[k]'hkM).2.1]'hu = G.sites[(negEdges[k]'hkM).2.1]?.getD (0, 0) := by
          have := hsite_orig _ hok.2.1; rw [List.getElem?_eq_getElem hu, Option.getD_some] at this; exact this
        have hpa : inst.sites[G.N + 2 * k]'hv = (inst.sites[G.N + 2 * k]?.getD (0, 0)) := by
          rw [List.getElem?_eq_getElem hv, Option.getD_some]
        rw [hpv, hpa, (hsite_apex k hkM).1]; exact hadj.2.1
      · refine ⟨by rw [hS'_len]; omega, by rw [hS'_len]; omega,
            by change 0 < 2 * (s0 * s0); have := Nat.mul_pos hs0_pos hs0_pos; omega, fun hu hv => ?_⟩
        have hpa : inst.sites[G.N + 2 * k]'hu = (inst.sites[G.N + 2 * k]?.getD (0, 0)) := by
          rw [List.getElem?_eq_getElem hu, Option.getD_some]
        have hpb : inst.sites[G.N + 2 * k + 1]'hv = (inst.sites[G.N + 2 * k + 1]?.getD (0, 0)) := by
          rw [List.getElem?_eq_getElem hv, Option.getD_some]
        rw [hpa, hpb, (hsite_apex k hkM).1, (hsite_apex k hkM).2]; exact hadj.2.2
  have hgap' : inst.alpha + 4 ≤ inst.beta := by dsimp only [inst, negSubToTriStruct]; omega
  have hwf' : inst.WellFormed := ⟨hS'_nd, hW_ok, by omega⟩
  -- Spectral BDL simulation (`H_keep3`, `gs3`)
  let posShe : List (SignedHeisEdge G.N) := posEdges.attach.map fun ⟨e, he⟩ =>
    have hok := hE_ok e (List.mem_filter.mp he).1
    { u := ⟨e.1, by omega⟩, v := ⟨e.2.1, hok.2.1⟩,
      hne := fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
      w := 4 * (e.2.2 : ℝ) }
  let H_keep3 : SignedHeisHam G.N := ⟨4 * (G.constShift : ℝ), posShe⟩
  let gs3 : Fin M → DimerGadget G.N := fun k =>
    let e := negEdges[k.val]
    let hok := hE_ok e (hneg_mem k.val k.isLt).1
    DimerGadget.negSub ⟨e.1, by omega⟩ ⟨e.2.1, hok.2.1⟩
      (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) 2 (2 * (e.2.2.natAbs : ℝ))
  have hW_real : (1 : ℝ) ≤ (W : ℝ) := Nat.one_le_cast.mpr hW_ge1
  have hcs_real : |(G.constShift : ℝ)| ≤ (W : ℝ) := by
    have : G.constShift.natAbs ≤ W := by dsimp only [W, dimerW]; omega
    rw [abs_intCast_eq_natAbs]; exact Nat.cast_le.mpr this
  have hE_w_le : ∀ e ∈ G.edges, |(e.2.2 : ℝ)| ≤ (W : ℝ) := fun e he => by
    have h1 : e.2.2.natAbs ≤ (G.edges.map fun x => x.2.2.natAbs).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨e, he, rfl⟩)
    have h2 : e.2.2.natAbs ≤ W := by dsimp only [W, dimerW]; omega
    rw [abs_intCast_eq_natAbs]; exact Nat.cast_le.mpr h2
  have hvm_le : (parallelDimerVmHam gs3).totNorm ≤ 12 * (E : ℝ) * (W : ℝ) := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerVmHam
    simp only [abs_zero, zero_add, List.map_flatMap]
    have hgen : ∀ l : List (Fin M),
        (l.flatMap fun k => ((gs3 k).vmEdges k).map fun e => 3 * |e.w|).sum ≤ 12 * (l.length : ℝ) * (W : ℝ) := by
      intro l; induction l with
      | nil => simp
      | cons k tl ih =>
        simp only [List.flatMap_cons, List.sum_append, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hkW := hE_w_le _ (hneg_mem k.val k.isLt).1
        rw [abs_intCast_eq_natAbs] at hkW
        have h1 : (((gs3 k).vmEdges k).map fun e => 3 * |e.w|).sum ≤ 12 * (W : ℝ) := by
          dsimp only [gs3, DimerGadget.vmEdges]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
          linarith only [hkW, hW_real]
        linarith only [h1, ih]
    have h1 : ((List.finRange M).flatMap fun k => ((gs3 k).vmEdges k).map fun e => 3 * |e.w|).sum ≤ 12 * (M : ℝ) * (W : ℝ) := by
      simpa using hgen (List.finRange M)
    have hME : (M : ℝ) ≤ (E : ℝ) := Nat.cast_le.mpr hM_le
    nlinarith only [h1, hME, hW_real]
  have hpos_norm : (posShe.map fun e => 3 * |e.w|).sum ≤ 12 * (E : ℝ) * (W : ℝ) := by
    have hgen : ∀ l : List (ℕ × ℕ × ℤ), (∀ e ∈ l, |(e.2.2 : ℝ)| ≤ (W : ℝ)) →
        (l.map fun e => 3 * |4 * (e.2.2 : ℝ)|).sum ≤ 12 * (l.length : ℝ) * (W : ℝ) := by
      intro l hl; induction l with
      | nil => simp
      | cons e tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have h1 := hl e (List.mem_cons_self ..)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith only [h1, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
    have hmap : (posShe.map fun e => 3 * |e.w|) = posEdges.map fun e => 3 * |4 * (e.2.2 : ℝ)| := by
      dsimp only [posShe]; rw [List.map_map]; apply List.ext_getElem (by simp)
      intro i hi _; simp
    rw [hmap]
    have h1 := hgen posEdges (fun e he => hE_w_le e (List.mem_filter.mp he).1)
    have hPE : (posEdges.length : ℝ) ≤ (E : ℝ) := Nat.cast_le.mpr hP_le
    nlinarith only [h1, hPE, hW_real]
  have hve_le : (parallelDimerVeHam H_keep3 gs3).totNorm ≤ 28 * ((E : ℝ) + 1) * (W : ℝ) ^ 2 := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerVeHam
    have hve_nil : ((List.finRange M).flatMap fun k => (gs3 k).veEdges) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro k _; rfl
    rw [hve_nil]; dsimp only [H_keep3]
    simp only [List.append_nil, List.map_map]
    have hself_sum : |∑ k : Fin M, (gs3 k).selfShift| ≤ 12 * (E : ℝ) * (W : ℝ) ^ 2 := by
      have h1 : ∀ k : Fin M, 0 ≤ (gs3 k).selfShift ∧ (gs3 k).selfShift ≤ 12 * (W : ℝ) ^ 2 := fun k => by
        dsimp only [gs3, DimerGadget.selfShift]
        have hkW := hE_w_le _ (hneg_mem k.val k.isLt).1
        rw [abs_intCast_eq_natAbs] at hkW
        have hsq : ((negEdges[k.val].2.2.natAbs : ℝ)) ^ 2 ≤ (W : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hkW 2
        have h1W : (1 : ℝ) ≤ (W : ℝ) ^ 2 := one_le_pow₀ hW_real
        exact ⟨by positivity, by nlinarith only [hsq, h1W]⟩
      have hnn : 0 ≤ ∑ k : Fin M, (gs3 k).selfShift := Finset.sum_nonneg fun k _ => (h1 k).1
      rw [abs_of_nonneg hnn]
      have hsum : ∑ k : Fin M, (gs3 k).selfShift ≤ 12 * (M : ℝ) * (W : ℝ) ^ 2 := by
        calc ∑ k : Fin M, (gs3 k).selfShift ≤ ∑ _k : Fin M, (12 * (W : ℝ) ^ 2) := Finset.sum_le_sum fun k _ => (h1 k).2
          _ = 12 * (M : ℝ) * (W : ℝ) ^ 2 := by simp [Finset.sum_const]; ring
      have hME : (M : ℝ) ≤ (E : ℝ) := Nat.cast_le.mpr hM_le
      have hW2 : (0 : ℝ) ≤ (W : ℝ) ^ 2 := sq_nonneg _
      nlinarith only [hsum, hME, hW2]
    have htri_abs := abs_add_le (4 * (G.constShift : ℝ)) (∑ k : Fin M, (gs3 k).selfShift)
    have h4c : |4 * (G.constShift : ℝ)| ≤ 4 * (W : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hW_sq : (W : ℝ) ≤ (W : ℝ) ^ 2 := by nlinarith only [hW_real]
      linarith only [hcs_real, hW_sq]
    have hlift_norm : ((posShe.map fun e => 3 * |(SignedHeisEdge.liftOrig (M := M) e).w|).sum) = (posShe.map fun e => 3 * |e.w|).sum := rfl
    have hW_sq : (W : ℝ) ≤ (W : ℝ) ^ 2 := by nlinarith only [hW_real]
    have hE0 : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg E
    have hW2 : (0 : ℝ) ≤ (W : ℝ) ^ 2 := sq_nonneg _
    change |4 * (G.constShift : ℝ) + ∑ k : Fin M, (gs3 k).selfShift| +
      (posShe.map fun e => 3 * |(SignedHeisEdge.liftOrig (M := M) e).w|).sum ≤ _
    rw [hlift_norm]
    nlinarith only [htri_abs, hself_sum, h4c, hpos_norm, hW_sq, hE0, hW2]
  have htgt_le : (parallelDimerTargetHam H_keep3 gs3).totNorm ≤ 28 * ((E : ℝ) + 1) * (W : ℝ) := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerTargetHam
    dsimp only [H_keep3]
    simp only [List.map_append, List.sum_append, List.map_flatMap]
    have h4c : |4 * (G.constShift : ℝ)| ≤ 4 * (W : ℝ) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith only [hcs_real]
    have hgen : ∀ l : List (Fin M),
        (l.flatMap fun k => (gs3 k).targetEdges.map fun e => 3 * |e.w|).sum ≤ 12 * (l.length : ℝ) * (W : ℝ) := by
      intro l; induction l with
      | nil => simp
      | cons k tl ih =>
        simp only [List.flatMap_cons, List.sum_append, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hkW := hE_w_le _ (hneg_mem k.val k.isLt).1
        rw [abs_intCast_eq_natAbs] at hkW
        have h1 : ((gs3 k).targetEdges.map fun e => 3 * |e.w|).sum ≤ 12 * (W : ℝ) := by
          dsimp only [gs3, DimerGadget.targetEdges]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_neg, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
          linarith only [hkW]
        linarith only [h1, ih]
    have h2 : ((List.finRange M).flatMap fun k => (gs3 k).targetEdges.map fun e => 3 * |e.w|).sum ≤ 12 * (M : ℝ) * (W : ℝ) := by
      simpa using hgen (List.finRange M)
    have hME : (M : ℝ) ≤ (E : ℝ) := Nat.cast_le.mpr hM_le
    have hE0 : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg E
    nlinarith only [h4c, hpos_norm, h2, hME, hE0, hW_real]
  set Λ_nat := 100 * (E + 1) * W * W + 1
  have hΛ_bound : max (max (parallelDimerVmHam gs3).totNorm (parallelDimerVeHam H_keep3 gs3).totNorm)
      (parallelDimerTargetHam H_keep3 gs3).totNorm + 1 ≤ (Λ_nat : ℝ) := by
    have hE0 : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg E
    have hW_sq : (W : ℝ) ≤ (W : ℝ) ^ 2 := by nlinarith only [hW_real]
    have hΛ_eq : (Λ_nat : ℝ) = 100 * ((E : ℝ) + 1) * (W : ℝ) ^ 2 + 1 := by dsimp only [Λ_nat]; push_cast; ring
    rw [hΛ_eq]
    have h1 : (parallelDimerVmHam gs3).totNorm ≤ 100 * ((E : ℝ) + 1) * (W : ℝ) ^ 2 := by nlinarith only [hvm_le, hE0, hW_real, hW_sq]
    have h2 : (parallelDimerVeHam H_keep3 gs3).totNorm ≤ 100 * ((E : ℝ) + 1) * (W : ℝ) ^ 2 := by nlinarith only [hve_le, hE0, hW_real, hW_sq]
    have h3 : (parallelDimerTargetHam H_keep3 gs3).totNorm ≤ 100 * ((E : ℝ) + 1) * (W : ℝ) ^ 2 := by nlinarith only [htgt_le, hE0, hW_real, hW_sq]
    linarith only [max_le (max_le h1 h2) h3]
  have hs0_bd := dimerS0_ge_bound E W
  have hbdl := parallel_dimer_bdl_simulation_of_le H_keep3 gs3 hΛ_bound hs0_bd.2.2
  have htgt_mat : (parallelDimerTargetHam H_keep3 gs3).toMatrix = (4 : ℂ) • (G.toSignedHeisHam hwf).toMatrix := by
    have hG4 := (signedHeisHam_smul4_groundEnergy (G.toSignedHeisHam hwf)).1
    rw [← hG4]
    dsimp only [parallelDimerTargetHam, H_keep3, SignedHeisHam.toMatrix, GridHeisInt.toSignedHeisHam]
    congr 1
    simp only [List.map_append, List.sum_append, List.map_flatMap]
    have hpos_m : (posShe.map fun e => (e.w : ℂ) • heisenberg G.N e.u e.v).sum =
        (posEdges.map fun e => ((4 * (e.2.2 : ℝ) : ℝ) : ℂ) • heisOr0 G.N e.1 e.2.1).sum := by
      dsimp only [posShe]; rw [List.map_map]; congr 1; apply List.ext_getElem (by simp)
      intro i hi _; have hi' : i < posEdges.length := by simpa using hi
      have hok := hE_ok _ (List.mem_filter.mp (List.getElem_mem hi')).1
      simp only [List.getElem_map, List.getElem_attach, Function.comp_apply]
      rw [heisOr0_of_lt (by omega) hok.2.1]
    have hneg_m : ((List.finRange M).flatMap fun k => (gs3 k).targetEdges.map fun e => (e.w : ℂ) • heisenberg G.N e.u e.v).sum =
        (negEdges.map fun e => ((4 * (e.2.2 : ℝ) : ℝ) : ℂ) • heisOr0 G.N e.1 e.2.1).sum := by
      have hgen : ∀ l : List (Fin M),
          (l.flatMap fun k => (gs3 k).targetEdges.map fun e => (e.w : ℂ) • heisenberg G.N e.u e.v).sum =
          (l.map fun k => ((4 * (negEdges[k.val].2.2 : ℝ) : ℝ) : ℂ) • heisOr0 G.N negEdges[k.val].1 negEdges[k.val].2.1).sum := by
        intro l; induction l with
        | nil => simp
        | cons k tl ih =>
          simp only [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
          congr 1
          obtain ⟨hmem, hlt⟩ := hneg_mem k.val k.isLt
          have hok := hE_ok _ hmem
          dsimp only [gs3, DimerGadget.targetEdges]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [heisOr0_of_lt (by omega) hok.2.1]
          have hna : (negEdges[k.val].2.2.natAbs : ℝ) = -(negEdges[k.val].2.2 : ℝ) := by
            rw [← abs_intCast_eq_natAbs, abs_of_neg (by exact_mod_cast hlt)]
          congr 1; rw [hna]; push_cast; ring
      rw [hgen (List.finRange M)]; congr 1; apply List.ext_getElem (by simp [M])
      intro i hi _; simp [M]
    have hG_m : ((G.edges.attach.map fun ⟨e, he⟩ =>
          ({ u := ⟨e.1, by have := hE_ok e he; omega⟩, v := ⟨e.2.1, (hE_ok e he).2.1⟩,
             hne := fun h => by have := congrArg Fin.val h; dsimp only at this; have := hE_ok e he; omega,
             w := (e.2.2 : ℝ) } : SignedHeisEdge G.N)).map
          (fun e => { e with w := 4 * e.w }) |>.map fun e => (e.w : ℂ) • heisenberg G.N e.u e.v).sum =
        (G.edges.map fun e => ((4 * (e.2.2 : ℝ) : ℝ) : ℂ) • heisOr0 G.N e.1 e.2.1).sum := by
      rw [List.map_map, List.map_map]; congr 1; apply List.ext_getElem (by simp)
      intro i hi _; have hi' : i < E := by simpa [E] using hi
      have hok := hE_ok _ (List.getElem_mem hi')
      simp only [List.getElem_map, List.getElem_attach, Function.comp_apply]
      rw [heisOr0_of_lt (by omega) hok.2.1]
    have hpart : ∀ l : List (ℕ × ℕ × ℤ), (∀ e ∈ l, e.2.2 ≠ 0) →
        ((l.filter fun e => decide (0 < e.2.2)).map fun e => ((4 * (e.2.2 : ℝ) : ℝ) : ℂ) • heisOr0 G.N e.1 e.2.1).sum +
        ((l.filter fun e => decide (e.2.2 < 0)).map fun e => ((4 * (e.2.2 : ℝ) : ℝ) : ℂ) • heisOr0 G.N e.1 e.2.1).sum =
        (l.map fun e => ((4 * (e.2.2 : ℝ) : ℝ) : ℂ) • heisOr0 G.N e.1 e.2.1).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons e tl ih =>
        have hne := hl e (List.mem_cons_self ..)
        have ihtl := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        simp only [List.filter_cons]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hnot : ¬(0 < e.2.2) := by omega
          simp only [decide_eq_false hnot, decide_eq_true hlt, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          rw [← ihtl]; abel
        · have hnot : ¬(e.2.2 < 0) := by omega
          simp only [decide_eq_true hgt, decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          rw [← ihtl]; abel
    rw [hpos_m, hneg_m, hG_m]; exact hpart G.edges (fun e he => (hE_ok e he).2.2)
  -- Relate `(parallelDimerSimHam H_keep3 gs3 ((2 * s0)^2)).toMatrix` to `(inst.toInstance hwf').ham + cs' • 1`
  set sumSqNeg := (negEdges.map fun e => 6 * (1 + e.2.2.natAbs * e.2.2.natAbs)).sum
  set cs' : ℤ := 4 * G.constShift + ((6 * (s0 * s0 * M) + sumSqNeg : ℕ) : ℤ)
  have hsim_const : (parallelDimerSimHam H_keep3 gs3 (((2 * s0 : ℕ) : ℝ) ^ 2)).const = (cs' : ℝ) := by
    dsimp only [parallelDimerSimHam, dimerH0Ham, parallelDimerVeHam, H_keep3]
    have hself_eq : (∑ k : Fin M, (gs3 k).selfShift) = (sumSqNeg : ℝ) := by
      have h1 : ∀ k : Fin M, (gs3 k).selfShift =
          ((6 * (1 + (negEdges[k.val]).2.2.natAbs * (negEdges[k.val]).2.2.natAbs) : ℕ) : ℝ) := fun k => by
        dsimp only [gs3, DimerGadget.selfShift]; push_cast; ring
      simp_rw [h1]; rw [← Nat.cast_sum]; congr 1; rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp [M]); intro i hi _; simp [List.getElem_ofFn, M]
    rw [hself_eq]; dsimp only [cs']; push_cast; ring
  have hsim_edges_eq : (((parallelDimerSimHam H_keep3 gs3 (((2 * s0 : ℕ) : ℝ) ^ 2)).edges).map
      fun e => (e.w : ℂ) • heisenberg (G.N + 2 * M) e.u e.v).sum =
      (inst.weights.map fun e => ((e.2.2 : ℝ) : ℂ) • heisOr0 (G.N + 2 * M) e.1 e.2.1).sum := by
    dsimp only [parallelDimerSimHam, dimerH0Ham, parallelDimerVeHam, parallelDimerVmHam]
    have hsqrt : Real.sqrt (((2 * s0 : ℕ) : ℝ) ^ 2) = ((2 * s0 : ℕ) : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
    rw [hsqrt]
    have hve_nil : ((List.finRange M).flatMap fun k => (gs3 k).veEdges) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro k _; rfl
    rw [hve_nil, List.append_nil]
    simp only [List.map_append, List.sum_append]
    have hsum_fm_M : ∀ {α : Type} (l : List α) (f : α → List (Matrix (Fin (2 ^ (G.N + 2 * M))) (Fin (2 ^ (G.N + 2 * M))) ℂ)),
        (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
      intro α l f; induction l with | nil => simp | cons a tl ih => simp [List.flatMap_cons, List.sum_append, ih]
    have hpos_eq : ((H_keep3.edges.map (SignedHeisEdge.liftOrig (M := M))).map
        fun e => (e.w : ℂ) • heisenberg (G.N + 2 * M) e.u e.v).sum =
        ((posEdges.map fun e => (e.1, e.2.1, (4 * e.2.2.natAbs : ℕ))).map
          fun e => ((e.2.2 : ℝ) : ℂ) • heisOr0 (G.N + 2 * M) e.1 e.2.1).sum := by
      dsimp only [H_keep3, posShe]; rw [List.map_map, List.map_map, List.map_map]
      congr 1; apply List.ext_getElem (by simp)
      intro i hi _; have hi' : i < posEdges.length := by simpa using hi
      have hf := List.mem_filter.mp (List.getElem_mem hi')
      have hok := hE_ok _ hf.1
      have hgt : 0 < (posEdges[i]'hi').2.2 := of_decide_eq_true hf.2
      simp only [List.getElem_map, List.getElem_attach, Function.comp_apply, SignedHeisEdge.liftOrig, origEmb]
      rw [heisOr0_of_lt (by omega) (by omega)]
      have hna : ((posEdges[i]'hi').2.2.natAbs : ℝ) = ((posEdges[i]'hi').2.2 : ℝ) := by
        rw [← abs_intCast_eq_natAbs, abs_of_pos (by exact_mod_cast hgt)]
      congr 1; rw [Nat.cast_mul, Nat.cast_ofNat, hna]
    let mH0 : Fin M → Matrix (Fin (2 ^ (G.N + 2 * M))) (Fin (2 ^ (G.N + 2 * M))) ℂ := fun k =>
      (((((2 * s0 : ℕ) : ℝ) ^ 2 * (1 / 2) : ℝ) : ℂ) • heisenberg (G.N + 2 * M) (dimerA G.N M k) (dimerB G.N M k))
    let mVm : Fin M → Matrix (Fin (2 ^ (G.N + 2 * M))) (Fin (2 ^ (G.N + 2 * M))) ℂ := fun k =>
      (((gs3 k).vmEdges k).map fun e => ((((2 * s0 : ℕ) : ℝ) * e.w : ℝ) : ℂ) • heisenberg (G.N + 2 * M) e.u e.v).sum
    have hH0_s : (((List.finRange M).map fun k =>
          ({ u := dimerA G.N M k, v := dimerB G.N M k, hne := dimerA_ne_dimerB G.N M k, w := (1 / 2 : ℝ) } :
            SignedHeisEdge (G.N + 2 * M))).map (fun e => { e with w := (((2 * s0 : ℕ) : ℝ) ^ 2) * e.w }) |>.map
          fun e => (e.w : ℂ) • heisenberg (G.N + 2 * M) e.u e.v).sum = ((List.finRange M).map mH0).sum := by
      rw [List.map_map, List.map_map]; rfl
    have hVm_s : ((((List.finRange M).flatMap fun k => (gs3 k).vmEdges k).map fun e =>
          { e with w := ((2 * s0 : ℕ) : ℝ) * e.w }).map
          fun e => (e.w : ℂ) • heisenberg (G.N + 2 * M) e.u e.v).sum = ((List.finRange M).map mVm).sum := by
      simp only [List.map_flatMap, hsum_fm_M, List.map_map]; rfl
    have hsum2 : ∀ (l : List (Fin M)) (f g : Fin M → Matrix (Fin (2 ^ (G.N + 2 * M))) (Fin (2 ^ (G.N + 2 * M))) ℂ),
        (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g; induction l with | nil => simp | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; abel
    have hneg_eq : ((List.finRange M).map mH0).sum + ((List.finRange M).map mVm).sum =
        (((List.range M).flatMap fun k =>
          match negEdges[k]? with
          | some e => [(e.1, G.N + 2 * k, 4 * s0), (e.2.1, G.N + 2 * k, 4 * s0 * e.2.2.natAbs),
                       (G.N + 2 * k, G.N + 2 * k + 1, 2 * (s0 * s0))]
          | none => []).map fun e => ((e.2.2 : ℝ) : ℂ) • heisOr0 (G.N + 2 * M) e.1 e.2.1).sum := by
      rw [← hsum2, List.map_flatMap, hsum_fm_M]
      congr 1; apply List.ext_getElem (by simp [M])
      intro k hk _; have hkM : k < M := by simpa [M] using hk
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, List.getElem?_eq_getElem hkM]
      set kf : Fin M := ⟨k, hkM⟩
      dsimp only [mH0, mVm, gs3, DimerGadget.vmEdges, origEmb, dimerA, dimerB, kf]
      have hheis : ∀ (u v : ℕ) (hu : u < G.N + 2 * M) (hv : v < G.N + 2 * M),
          heisenberg (G.N + 2 * M) ⟨u, hu⟩ ⟨v, hv⟩ = heisOr0 (G.N + 2 * M) u v := fun u v hu hv =>
        (heisOr0_of_lt hu hv).symm
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hheis, Fin.val_cast]
      exact (negSub_edge_sum_eq (G.N + 2 * M) G.N s0 k (negEdges[k]'hkM)).symm
    dsimp only [inst, negSubToTriStruct]
    rw [List.map_append, List.sum_append, hpos_eq, hH0_s, hVm_s, ← hneg_eq]
    abel
  have hham_ge : groundEnergy (parallelDimerSimHam H_keep3 gs3 (((2 * s0 : ℕ) : ℝ) ^ 2)).toMatrix =
      groundEnergy (inst.toInstance hwf').ham + (cs' : ℝ) := by
    have h1 : groundEnergy (parallelDimerSimHam H_keep3 gs3 (((2 * s0 : ℕ) : ℝ) ^ 2)).toMatrix =
        groundEnergy (((parallelDimerSimHam H_keep3 gs3 (((2 * s0 : ℕ) : ℝ) ^ 2)).edges).map
          fun e => (e.w : ℂ) • heisenberg (G.N + 2 * M) e.u e.v).sum + (cs' : ℝ) := by
      unfold SignedHeisHam.toMatrix
      rw [hsim_const, groundEnergy_add_const (Nat.two_pow_pos (G.N + 2 * M)), add_comm]
    rw [h1, hsim_edges_eq]
    refine congrArg (· + (cs' : ℝ)) ?_
    have hmat_eq : ∀ (N1 N2 : ℕ) (hN : N1 = N2) (l : List (ℕ × ℕ × ℕ))
        (hl : ∀ e ∈ l, e.1 < N2 ∧ e.2.1 < N2),
        groundEnergy ((l.map fun e => ((e.2.2 : ℝ) : ℂ) • heisOr0 N1 e.1 e.2.1).sum) =
        groundEnergy ((l.attach.map fun ⟨e, he⟩ =>
          (((e.2.2 : ℚ) : ℝ) : ℂ) • heisenberg N2 ⟨e.1, (hl e he).1⟩ ⟨e.2.1, (hl e he).2⟩).sum) := by
      intro N1 N2 hN l hl; subst hN; congr 2
      apply List.ext_getElem (by simp)
      intro i hi _; have hi' : i < l.length := by simpa using hi
      have he := hl _ (List.getElem_mem hi')
      simp only [List.getElem_map, List.getElem_attach, Rat.cast_natCast]
      rw [heisOr0_of_lt he.1 he.2]
    dsimp only [TriangularWeightedHeisenbergInstance.ham, RawWeightedTriInstance.toInstance]
    rw [List.map_map]
    exact hmat_eq (G.N + 2 * M) inst.sites.length hS'_len.symm inst.weights (fun e he => ⟨(hwf'.2.1 e he).1, (hwf'.2.1 e he).2.1⟩)
  have herr : |groundEnergy (inst.toInstance hwf').ham + (cs' : ℝ) -
      4 * groundEnergy (G.toSignedHeisHam hwf).toMatrix| ≤ 1 := by
    rw [← hham_ge]
    have hE4 := (signedHeisHam_smul4_groundEnergy (G.toSignedHeisHam hwf)).2
    have hE4' := (signedHeisHam_smul4_groundEnergy (G.toSignedHeisHam hwf)).1
    rw [← hE4, hE4', ← htgt_mat]
    exact hbdl
  have hY' : groundEnergy (G.toSignedHeisHam hwf).toMatrix ≤ (G.alpha : ℝ) →
      groundEnergy (inst.toInstance hwf').ham ≤ (inst.alpha : ℝ) := fun hY => by
    have h1 := (abs_le.mp herr).2
    have h2 : (inst.alpha : ℝ) = 4 * (G.alpha : ℝ) + 1 - (cs' : ℝ) := by
      dsimp only [inst, negSubToTriStruct, cs', sumSqNeg]; push_cast; ring
    linarith
  have hN' : (G.beta : ℝ) ≤ groundEnergy (G.toSignedHeisHam hwf).toMatrix →
      (inst.beta : ℝ) ≤ groundEnergy (inst.toInstance hwf').ham := fun hN => by
    have h1 := (abs_le.mp herr).1
    have h2 : (inst.beta : ℝ) = 4 * (G.beta : ℝ) - 1 - (cs' : ℝ) := by
      dsimp only [inst, negSubToTriStruct, cs', sumSqNeg]; push_cast; ring
    linarith
  -- Polynomial bounds on weights and thresholds
  set U := (E + 1) * W
  have hU_ge1 : 1 ≤ U := Nat.mul_pos (Nat.succ_pos _) hW_ge1
  have hW_U : W ≤ U := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hE_U : E + 1 ≤ U := Nat.le_mul_of_pos_right _ hW_ge1
  have hΛ_U : Λ_nat ≤ 101 * U ^ 3 := by
    have h1 : (E + 1) * W * W ≤ U ^ 3 := by
      rw [show U ^ 3 = U * U * U by ring]; exact Nat.mul_le_mul (Nat.mul_le_mul hE_U hW_U) hW_U
    have h2 : 1 ≤ U ^ 3 := one_le_pow₀ hU_ge1
    have h100 : 100 * (E + 1) * W * W = 100 * ((E + 1) * W * W) := by ring
    dsimp only [Λ_nat]; rw [h100]; clear * - h1 h2; omega
  have hs0_U : s0 ≤ 400 * 101 ^ 3 * U ^ 9 := by
    have h1 : Λ_nat ^ 3 ≤ (101 * U ^ 3) ^ 3 := Nat.pow_le_pow_left hΛ_U 3
    have h2 : (101 * U ^ 3) ^ 3 = 101 ^ 3 * U ^ 9 := by ring
    have h3 : s0 = 400 * Λ_nat ^ 3 := by dsimp only [s0, dimerS0, Λ_nat]; ring
    rw [h3]; nlinarith only [h1, h2]
  have hs0sq_U : s0 * s0 ≤ (400 * 101 ^ 3) ^ 2 * U ^ 18 := by
    have h1 := Nat.mul_le_mul hs0_U hs0_U
    have h2 : 400 * 101 ^ 3 * U ^ 9 * (400 * 101 ^ 3 * U ^ 9) = (400 * 101 ^ 3) ^ 2 * U ^ 18 := by ring
    linarith only [h1, h2]
  have hW_U20 : W ≤ U ^ 20 := le_trans hW_U (Nat.le_self_pow (by decide) _)
  have hs0_U20 : s0 ≤ 400 * 101 ^ 3 * U ^ 20 :=
    le_trans hs0_U (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hU_ge1 (by decide)))
  have hs0W_U20 : s0 * W ≤ 400 * 101 ^ 3 * U ^ 20 := by
    have h1 := Nat.mul_le_mul hs0_U hW_U
    have hU10 : U ^ 9 * U ≤ U ^ 20 := by
      have : U ^ 9 * U = U ^ 10 := by ring
      rw [this]; exact Nat.pow_le_pow_right hU_ge1 (by decide)
    nlinarith only [h1, hU10]
  have hs0sqE_U20 : s0 * s0 * E ≤ (400 * 101 ^ 3) ^ 2 * U ^ 20 := by
    have h1 := Nat.mul_le_mul hs0sq_U (show E ≤ U by omega)
    have hU19 : U ^ 18 * U ≤ U ^ 20 := by
      have : U ^ 18 * U = U ^ 19 := by ring
      rw [this]; exact Nat.pow_le_pow_right hU_ge1 (by decide)
    nlinarith only [h1, hU19]
  have hs0sq_U20 : s0 * s0 ≤ (400 * 101 ^ 3) ^ 2 * U ^ 20 :=
    le_trans hs0sq_U (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hU_ge1 (by decide)))
  have hwt_bd : ∀ e ∈ inst.weights, 0 < e.2.2 ∧ e.2.2 ≤ 10 ^ 20 * U ^ 20 := fun e he => by
    refine ⟨(hW_ok e he).2.2.1, ?_⟩
    have hc1 : 4 * (400 * 101 ^ 3) ≤ 10 ^ 20 := by decide
    have hc2 : 2 * (400 * 101 ^ 3) ^ 2 ≤ 10 ^ 20 := by decide
    dsimp only [inst, negSubToTriStruct] at he
    rcases List.mem_append.mp he with hpos | hneg
    · rcases List.mem_map.mp hpos with ⟨e0, he0, rfl⟩
      have he0_w : e0.2.2.natAbs ≤ W := by
        have h1 : e0.2.2.natAbs ≤ (G.edges.map fun x => x.2.2.natAbs).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨e0, (List.mem_filter.mp he0).1, rfl⟩)
        dsimp only [W, dimerW]; omega
      nlinarith only [he0_w, hW_U20]
    · rcases List.mem_flatMap.mp hneg with ⟨k, hk, hek⟩
      rw [List.mem_range] at hk
      simp only [List.getElem?_eq_getElem hk, List.mem_cons, List.not_mem_nil, or_false] at hek
      have hek_w : (negEdges[k]'hk).2.2.natAbs ≤ W := by
        have h1 : (negEdges[k]'hk).2.2.natAbs ≤ (G.edges.map fun x => x.2.2.natAbs).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨negEdges[k]'hk, (hneg_mem k hk).1, rfl⟩)
        dsimp only [W, dimerW]; omega
      rcases hek with rfl | rfl | rfl <;> dsimp only
      · nlinarith only [hs0_U20, hc1]
      · have hmul : 4 * s0 * (negEdges[k]'hk).2.2.natAbs ≤ 4 * (s0 * W) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left s0 hek_w)
        nlinarith only [hmul, hs0W_U20, hc1]
      · nlinarith only [hs0sq_U20, hc2]
  have hcs'_bd : cs'.natAbs + 1 ≤ 10 ^ 20 * U ^ 20 := by
    have hsq_le : sumSqNeg ≤ 12 * E * (W * W) := by
      have hgen : ∀ l : List (ℕ × ℕ × ℤ), (∀ e ∈ l, e.2.2.natAbs ≤ W) →
          (l.map fun e => 6 * (1 + e.2.2.natAbs * e.2.2.natAbs)).sum ≤ 12 * l.length * (W * W) := by
        intro l hl; induction l with
        | nil => simp
        | cons e tl ih =>
          have h1 := hl e (List.mem_cons_self ..)
          have h1sq := Nat.mul_le_mul h1 h1
          have h1w : 1 ≤ W * W := Nat.mul_pos hW_ge1 hW_ge1
          have ihtl := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          nlinarith only [h1sq, h1w, ihtl]
      have h1 := hgen negEdges (fun e he => by
        have h1 : e.2.2.natAbs ≤ (G.edges.map fun x => x.2.2.natAbs).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨e, (List.mem_filter.mp he).1, rfl⟩)
        dsimp only [W, dimerW]; omega)
      have hME' : 12 * M * (W * W) ≤ 12 * E * (W * W) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12 hM_le)
      exact le_trans h1 hME'
    have h1 := Int.natAbs_add_le (4 * G.constShift) (((6 * (s0 * s0 * M) + sumSqNeg : ℕ) : ℤ))
    have h2 : (4 * G.constShift).natAbs = 4 * G.constShift.natAbs := by rw [Int.natAbs_mul]; rfl
    have h3 : G.constShift.natAbs ≤ W := by dsimp only [W, dimerW]; omega
    rw [h2, Int.natAbs_natCast] at h1
    have hM_s0 : s0 * s0 * M ≤ s0 * s0 * E := Nat.mul_le_mul_left _ hM_le
    have hEW2 : E * (W * W) ≤ U ^ 20 := by
      have ha := Nat.mul_le_mul (show E ≤ U by omega) (Nat.mul_le_mul hW_U hW_U)
      have hb : U * (U * U) ≤ U ^ 20 := by
        have : U * (U * U) = U ^ 3 := by ring
        rw [this]; exact Nat.pow_le_pow_right hU_ge1 (by decide)
      linarith only [ha, hb]
    have h1_U20 : 1 ≤ U ^ 20 := one_le_pow₀ hU_ge1
    have htot_c : 1 + 4 + 6 * (400 * 101 ^ 3) ^ 2 + 12 ≤ 10 ^ 20 := by decide
    have hrew1 : 12 * E * (W * W) = 12 * (E * (W * W)) := by ring
    dsimp only [cs']
    nlinarith only [h1, h3, hM_s0, hsq_le, hrew1, h1_U20, hW_U20, hs0sqE_U20, hEW2, htot_c]
  have ha' : inst.alpha.natAbs ≤ 4 * G.alpha.natAbs + 10 ^ 20 * U ^ 20 := by
    dsimp only [inst, negSubToTriStruct]
    have h1 := Int.natAbs_sub_le (4 * G.alpha + 1) cs'
    have h2 := Int.natAbs_add_le (4 * G.alpha) 1
    have h3 : (4 * G.alpha).natAbs = 4 * G.alpha.natAbs := by rw [Int.natAbs_mul]; rfl
    change ((4 * G.alpha + 1) - cs').natAbs ≤ _; omega
  have hb' : inst.beta.natAbs ≤ 4 * G.beta.natAbs + 10 ^ 20 * U ^ 20 := by
    dsimp only [inst, negSubToTriStruct]
    have h1 := Int.natAbs_sub_le (4 * G.beta - 1) cs'
    have h2 := Int.natAbs_sub_le (4 * G.beta) 1
    have h3 : (4 * G.beta).natAbs = 4 * G.beta.natAbs := by rw [Int.natAbs_mul]; rfl
    change ((4 * G.beta - 1) - cs').natAbs ≤ _; omega
  have hPM_le : posEdges.length + M ≤ E := by
    have hgen : ∀ l : List (ℕ × ℕ × ℤ),
        (l.filter fun e => decide (0 < e.2.2)).length + (l.filter fun e => decide (e.2.2 < 0)).length ≤ l.length := by
      intro l; induction l with
      | nil => simp
      | cons e tl ih =>
        simp only [List.filter_cons, List.length_cons]
        by_cases h1 : 0 < e.2.2
        · have h2 : ¬(e.2.2 < 0) := by omega
          simp only [decide_eq_true h1, decide_eq_false h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · by_cases h2 : e.2.2 < 0
          · simp only [decide_eq_false h1, decide_eq_true h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          · simp only [decide_eq_false h1, decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]; omega
    exact hgen G.edges
  exact ⟨hwf', by omega, by omega, hwt_bd, hgap', ha', hb', hY', hN'⟩

/-- `BImp` subroutine computing `orientTriApexEnc` from `(r7=exu, r15=eyu, r10=exv, r4=eyv)` into `(r8, r9, r4, r10)`. -/
def orientTriApexBImp : BImp :=
  bSeq [
    encZNegBImp 7 8,
    encZAddBImp 10 8 8,
    encZNegBImp 15 9,
    encZAddBImp 4 9 9,
    .assign 0 (.eq (.reg 8) (.const 2)),
    .assign 1 (.mul (.eq (.reg 8) (.const 0)) (.eq (.reg 9) (.const 2))),
    .assign 0 (.add (.reg 0) (.reg 1)),
    .ifNz (.reg 0) .skip (bSeq [.assign 7 (.reg 10), .assign 15 (.reg 4)]),
    .ifNz (.reg 9)
      (.ifNz (.reg 8)
        (bSeq [.assign 0 (.const 2), .assign 1 (.const 0), .assign 4 (.const 4), .assign 10 (.const 3)])
        (bSeq [.assign 0 (.const 3), .assign 1 (.const 2), .assign 4 (.const 3), .assign 10 (.const 4)]))
      (bSeq [.assign 0 (.const 0), .assign 1 (.const 2), .assign 4 (.const 2), .assign 10 (.const 2)]),
    encZAddBImp 7 0 8,
    encZAddBImp 15 1 9,
    encZAddBImp 7 4 4,
    encZAddBImp 15 10 10
  ]

/-- Pass 1 of `negSubToTriBImp`: compute `W` (r4), `M` (r12), `P` (r11), `sumSqNeg` (r15), store `mem[outB+1] := P+3*M`, compute `s0` (r11). -/
def negSubPass1BImp : BImp :=
  bSeq [
    .assign 4 (.add (.const 1) (.div (.load (.const 2)) (.const 2))),
    .assign 11 (.const 0),
    .assign 12 (.const 0),
    .assign 15 (.const 0),
    .forLoop 5 6 (.reg 3) (bSeq [
      .assign 7 (.add (.const 7) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))),
      .assign 8 (.load (.reg 7)),
      .assign 9 (.div (.reg 8) (.const 2)),
      .assign 4 (.add (.reg 4) (.reg 9)),
      .ifNz (.mod (.reg 8) (.const 2))
        (bSeq [
          .assign 12 (.add (.reg 12) (.const 1)),
          .assign 15 (.add (.reg 15) (.mul (.const 6) (.add (.const 1) (.mul (.reg 9) (.reg 9)))))
        ])
        (.ifNz (.reg 8) (.assign 11 (.add (.reg 11) (.const 1))) .skip)
    ]),
    .store (.add (.reg 13) (.const 1)) (.add (.reg 11) (.mul (.const 3) (.reg 12))),
    dimerS0BImp 3 4 11 10
  ]

/-- Header pass of `negSubToTriBImp`: compute `addShift, ecs', negCs', ea', eb'`, store `mem[outB+0,2,3]`, set `r14 := 4`. -/
def negSubHdrBImp : BImp :=
  bSeq [
    .assign 10 (.mul (.reg 11) (.reg 11)),
    .assign 10 (.mul (.reg 10) (.reg 12)),
    .assign 10 (.add (.mul (.const 6) (.reg 10)) (.reg 15)),
    .assign 10 (.mul (.const 2) (.reg 10)),
    .assign 7 (.load (.const 2)),
    encZScaleConstBImp 4 7 8,
    encZAddBImp 8 10 8,
    encZNegBImp 8 10,
    .assign 7 (.load (.const 3)),
    encZScaleConstBImp 4 7 8,
    .assign 9 (.const 2),
    encZAddBImp 8 9 8,
    encZAddBImp 8 10 8,
    .assign 7 (.load (.const 4)),
    encZScaleConstBImp 4 7 9,
    .assign 7 (.const 3),
    encZAddBImp 9 7 9,
    encZAddBImp 9 10 9,
    .store (.reg 13) (.add (.reg 2) (.mul (.const 2) (.reg 12))),
    .store (.add (.reg 13) (.const 2)) (.reg 8),
    .store (.add (.reg 13) (.const 3)) (.reg 9),
    .assign 14 (.const 4)
  ]

/-- Pass 2 of `negSubToTriBImp`: copy `2 * N` original site coordinates. -/
def negSubPass2BImp : BImp :=
  .forLoop 5 6 (.reg 2) (bSeq [
    .assign 7 (.add (.const 5) (.mul (.const 2) (.reg 5))),
    .assign 8 (.load (.reg 7)),
    .assign 9 (.load (.add (.reg 7) (.const 1))),
    .store (.add (.reg 13) (.reg 14)) (.reg 8),
    .store (.add (.add (.reg 13) (.reg 14)) (.const 1)) (.reg 9),
    .assign 14 (.add (.reg 14) (.const 2))
  ])

/-- Pass 3 of `negSubToTriBImp`: emit `4 * M` apex site coordinates for negative edges. -/
def negSubPass3BImp : BImp :=
  .forLoop 5 6 (.reg 3) (bSeq [
    .assign 7 (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))),
    .assign 10 (.load (.add (.reg 7) (.const 2))),
    .ifNz (.mod (.reg 10) (.const 2)) (bSeq [
      .assign 8 (.load (.reg 7)),
      .assign 9 (.load (.add (.reg 7) (.const 1))),
      .assign 7 (.load (.add (.const 5) (.mul (.const 2) (.reg 8)))),
      .assign 15 (.load (.add (.const 6) (.mul (.const 2) (.reg 8)))),
      .assign 10 (.load (.add (.const 5) (.mul (.const 2) (.reg 9)))),
      .assign 4 (.load (.add (.const 6) (.mul (.const 2) (.reg 9)))),
      orientTriApexBImp,
      .store (.add (.reg 13) (.reg 14)) (.reg 8),
      .store (.add (.add (.reg 13) (.reg 14)) (.const 1)) (.reg 9),
      .store (.add (.add (.reg 13) (.reg 14)) (.const 2)) (.reg 4),
      .store (.add (.add (.reg 13) (.reg 14)) (.const 3)) (.reg 10),
      .assign 14 (.add (.reg 14) (.const 4))
    ]) .skip
  ])

/-- Pass 4 of `negSubToTriBImp`: emit `3 * P` positive edges. -/
def negSubPass4BImp : BImp :=
  .forLoop 5 6 (.reg 3) (bSeq [
    .assign 7 (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))),
    .assign 10 (.load (.add (.reg 7) (.const 2))),
    .ifNz (.mod (.reg 10) (.const 2)) .skip
      (.ifNz (.reg 10) (bSeq [
        .assign 8 (.load (.reg 7)),
        .assign 9 (.load (.add (.reg 7) (.const 1))),
        .store (.add (.reg 13) (.reg 14)) (.reg 8),
        .store (.add (.add (.reg 13) (.reg 14)) (.const 1)) (.reg 9),
        .store (.add (.add (.reg 13) (.reg 14)) (.const 2)) (.mul (.const 4) (.div (.reg 10) (.const 2))),
        .assign 14 (.add (.reg 14) (.const 3))
      ]) .skip)
  ])

/-- Pass 5 of `negSubToTriBImp`: emit `9 * M` positive dimer edges for negative edges. -/
def negSubPass5BImp : BImp :=
  .forLoop 5 6 (.reg 3) (bSeq [
    .assign 7 (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))),
    .assign 10 (.load (.add (.reg 7) (.const 2))),
    .ifNz (.mod (.reg 10) (.const 2)) (bSeq [
      .assign 8 (.load (.reg 7)),
      .assign 9 (.load (.add (.reg 7) (.const 1))),
      .assign 10 (.mul (.reg 12) (.div (.reg 10) (.const 2))),
      .assign 7 (.add (.reg 2) (.mul (.const 2) (.reg 4))),
      .store (.add (.reg 13) (.reg 14)) (.reg 8),
      .store (.add (.add (.reg 13) (.reg 14)) (.const 1)) (.reg 7),
      .store (.add (.add (.reg 13) (.reg 14)) (.const 2)) (.reg 12),
      .store (.add (.add (.reg 13) (.reg 14)) (.const 3)) (.reg 9),
      .store (.add (.add (.reg 13) (.reg 14)) (.const 4)) (.reg 7),
      .store (.add (.add (.reg 13) (.reg 14)) (.const 5)) (.reg 10),
      .store (.add (.add (.reg 13) (.reg 14)) (.const 6)) (.reg 7),
      .store (.add (.add (.reg 13) (.reg 14)) (.const 7)) (.add (.reg 7) (.const 1)),
      .store (.add (.add (.reg 13) (.reg 14)) (.const 8)) (.reg 15),
      .assign 4 (.add (.reg 4) (.const 1)),
      .assign 14 (.add (.reg 14) (.const 9))
    ]) .skip
  ])

/-- Valid-input body of `negSubToTriBImp`. -/
def negSubBodyBImp : BImp :=
  bSeq [
    negSubPass1BImp,
    negSubHdrBImp,
    negSubPass2BImp,
    negSubPass3BImp,
    negSubPass4BImp,
    .assign 12 (.mul (.const 4) (.reg 11)),
    .assign 15 (.mul (.reg 11) (.reg 11)),
    .assign 15 (.mul (.const 2) (.reg 15)),
    .assign 4 (.const 0),
    negSubPass5BImp
  ]

/-- `BImp` program implementing `negSubToTriFlat`. -/
def negSubToTriBImp : BImp :=
  bSeq [
    .assign 13 (.reg 0),
    .assign 14 (.const 0),
    gridHeisValidateBImp,
    .ifNz (.reg 1) negSubBodyBImp .skip
  ]

lemma negSubToTriBImp_ok : negSubToTriBImp.ok = true := by decide

lemma negSubToTriBImp_noWriteUnary : negSubToTriBImp.noWriteUnary = true := by decide

lemma encZNegNat_le (e : ℕ) : encZNegNat e ≤ e + 1 := by
  unfold encZNegNat; split_ifs <;> omega

lemma orientTriApexBImp_run {s : ImpState} {exu eyu exv eyv L V M : ℕ}
    (hr7 : s.regs 7 = exu) (hr15 : s.regs 15 = eyu) (hr10 : s.regs 10 = exv) (hr4 : s.regs 4 = eyv)
    (hbu : exu ≤ 2 ^ L) (hbyu : eyu ≤ 2 ^ L) (hbv : exv ≤ 2 ^ L) (hbyv : eyv ≤ 2 ^ L)
    (hV : 20 * L + 20 * 2 ^ L + 100 ≤ V) :
    let t := orientTriApexEnc exu eyu exv eyv
    ∃ s' : ImpState,
      orientTriApexBImp.Run s s' 420 V M ∧
      s'.mem = s.mem ∧
      s'.regs 8 = t.1 ∧ s'.regs 9 = t.2.1 ∧ s'.regs 4 = t.2.2.1 ∧ s'.regs 10 = t.2.2.2 ∧
      (∀ r : Fin 16, r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 6 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 →
        s'.regs r = s.regs r) := by
  set negExu := encZNegNat exu
  set edx := encZAddNat exv negExu
  set negEyu := encZNegNat eyu
  set edy := encZAddNat eyv negEyu
  have hnegExu_le : negExu ≤ 2 ^ L + 1 := le_trans (encZNegNat_le exu) (by omega)
  have hnegEyu_le : negEyu ≤ 2 ^ L + 1 := le_trans (encZNegNat_le eyu) (by omega)
  have hedx_le : edx ≤ 2 * 2 ^ L + 3 := le_trans (encZAddNat_le exv negExu) (by omega)
  have hedy_le : edy ≤ 2 * 2 ^ L + 3 := le_trans (encZAddNat_le eyv negEyu) (by omega)
  obtain ⟨q1, hq1_eq, _, hq1_m, hq1_s, hq1_u⟩ := exists_setReg s 8 negExu
  have h1 : (encZNegBImp 7 8).Run s q1 20 V M := by
    rw [hq1_eq]; exact encZNegBImp_run hr7 (by clear * - hbu hV; omega)
  have hq1_r10 : q1.regs 10 = exv := (hq1_u 10 (by decide)).trans hr10
  obtain ⟨q2, hq2_eq, _, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 8 edx
  have h2 : (encZAddBImp 10 8 8).Run q1 q2 50 V M := by
    rw [hq2_eq]; exact encZAddBImp_run hq1_r10 hq1_s (by clear * - hbv hnegExu_le hV; omega)
  have hq2_r15 : q2.regs 15 = eyu := (hq2_u 15 (by decide)).trans ((hq1_u 15 (by decide)).trans hr15)
  obtain ⟨q3, hq3_eq, _, hq3_m, hq3_s, hq3_u⟩ := exists_setReg q2 9 negEyu
  have h3 : (encZNegBImp 15 9).Run q2 q3 20 V M := by
    rw [hq3_eq]; exact encZNegBImp_run hq2_r15 (by clear * - hbyu hV; omega)
  have hq3_r4 : q3.regs 4 = eyv := (hq3_u 4 (by decide)).trans ((hq2_u 4 (by decide)).trans ((hq1_u 4 (by decide)).trans hr4))
  obtain ⟨q4, hq4_eq, _, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 9 edy
  have h4 : (encZAddBImp 4 9 9).Run q3 q4 50 V M := by
    rw [hq4_eq]; exact encZAddBImp_run hq3_r4 hq3_s (by clear * - hbyv hnegEyu_le hV; omega)
  have hq4_r8 : q4.regs 8 = edx := (hq4_u 8 (by decide)).trans ((hq3_u 8 (by decide)).trans hq2_s)
  have hq4_r7 : q4.regs 7 = exu := (hq4_u 7 (by decide)).trans ((hq3_u 7 (by decide)).trans ((hq2_u 7 (by decide)).trans ((hq1_u 7 (by decide)).trans hr7)))
  have hq4_r15 : q4.regs 15 = eyu := (hq4_u 15 (by decide)).trans ((hq3_u 15 (by decide)).trans hq2_r15)
  have hq4_r10 : q4.regs 10 = exv := (hq4_u 10 (by decide)).trans ((hq3_u 10 (by decide)).trans ((hq2_u 10 (by decide)).trans hq1_r10))
  have hq4_r4 : q4.regs 4 = eyv := (hq4_u 4 (by decide)).trans hq3_r4
  have hq4_m : q4.mem = s.mem := hq4_m.trans (hq3_m.trans (hq2_m.trans hq1_m))
  have hq4_pres : ∀ r : Fin 16, r ≠ 8 → r ≠ 9 → q4.regs r = s.regs r := fun r h8 h9 =>
    (hq4_u r h9).trans ((hq3_u r h9).trans ((hq2_u r h8).trans (hq1_u r h8)))
  set b0 : ℕ := if edx = 2 then 1 else 0
  set b1 : ℕ := (if edx = 0 then 1 else 0) * (if edy = 2 then 1 else 0)
  obtain ⟨q5, hq5_eq, _, hq5_m, hq5_s, hq5_u⟩ := exists_setReg q4 0 b0
  have h5 := imp_assign_step (dst := 0) (e := .eq (.reg 8) (.const 2)) (V := V) (M := M) hq5_eq
    (by simp [RExpr.eval, hq4_r8, b0])
    (by simp only [RExpr.maxVal, hq4_r8]; (repeat' apply max_le); all_goals (clear * - hedx_le hV; omega))
  have hq5_r8 : q5.regs 8 = edx := (hq5_u 8 (by decide)).trans hq4_r8
  have hq5_r9 : q5.regs 9 = edy := (hq5_u 9 (by decide)).trans hq4_s
  obtain ⟨q6, hq6_eq, _, hq6_m, hq6_s, hq6_u⟩ := exists_setReg q5 1 b1
  have h6 := imp_assign_step (dst := 1) (e := .mul (.eq (.reg 8) (.const 0)) (.eq (.reg 9) (.const 2))) (V := V) (M := M) hq6_eq
    (by simp [RExpr.eval, hq5_r8, hq5_r9, b1])
    (by simp only [RExpr.maxVal, RExpr.eval, hq5_r8, hq5_r9]
        have hb1_le : (if edx = 0 then 1 else 0) * (if edy = 2 then 1 else 0) ≤ 1 := by split_ifs <;> decide
        (repeat' apply max_le); all_goals (clear * - hedx_le hedy_le hb1_le hV; omega))
  have hq6_r0 : q6.regs 0 = b0 := (hq6_u 0 (by decide)).trans hq5_s
  obtain ⟨q7, hq7_eq, _, hq7_m, hq7_s, hq7_u⟩ := exists_setReg q6 0 (b0 + b1)
  have h7 := imp_assign_step (dst := 0) (e := .add (.reg 0) (.reg 1)) (V := V) (M := M) hq7_eq
    (by simp [RExpr.eval, hq6_r0, hq6_s])
    (by simp only [RExpr.maxVal, RExpr.eval, hq6_r0, hq6_s]
        have hb01 : b0 ≤ 1 ∧ b1 ≤ 1 := ⟨by dsimp only [b0]; split_ifs <;> decide, by dsimp only [b1]; split_ifs <;> decide⟩
        (repeat' apply max_le); all_goals (clear * - hb01 hV; omega))
  have hq7_m : q7.mem = s.mem := hq7_m.trans (hq6_m.trans (hq5_m.trans hq4_m))
  have hq7_pres : ∀ r : Fin 16, r ≠ 0 → r ≠ 1 → r ≠ 8 → r ≠ 9 → q7.regs r = s.regs r := fun r h0 h1 h8 h9 =>
    (hq7_u r h0).trans ((hq6_u r h1).trans ((hq5_u r h0).trans (hq4_pres r h8 h9)))
  have hq7_r8 : q7.regs 8 = edx := (hq7_u 8 (by decide)).trans ((hq6_u 8 (by decide)).trans hq5_r8)
  have hq7_r9 : q7.regs 9 = edy := (hq7_u 9 (by decide)).trans ((hq6_u 9 (by decide)).trans hq5_r9)
  set isPos : Bool := (edx == 2) || (edx == 0 && edy == 2)
  set bx0 : ℕ := if isPos then exu else exv
  set by0 : ℕ := if isPos then eyu else eyv
  have hbx0_le : bx0 ≤ 2 ^ L := by dsimp only [bx0]; split_ifs <;> assumption
  have hby0_le : by0 ≤ 2 ^ L := by dsimp only [by0]; split_ifs <;> assumption
  have hisPos_iff : b0 + b1 ≠ 0 ↔ isPos = true := by
    dsimp only [b0, b1, isPos]
    by_cases h1 : edx = 2 <;> by_cases h2 : edx = 0 <;> by_cases h3 : edy = 2 <;> simp [h1, h2, h3]
  obtain ⟨q8, h8_run, hq8_m, hq8_r7, hq8_r15, hq8_r8, hq8_r9, hq8_pres⟩ :
      ∃ q8 : ImpState,
        (BImp.ifNz (.reg 0) .skip (bSeq [.assign 7 (.reg 10), .assign 15 (.reg 4)])).Run q7 q8 10 V M ∧
        q8.mem = s.mem ∧ q8.regs 7 = bx0 ∧ q8.regs 15 = by0 ∧ q8.regs 8 = edx ∧ q8.regs 9 = edy ∧
        (∀ r : Fin 16, r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 6 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 → q8.regs r = s.regs r) := by
    by_cases hp : isPos = true
    · have hnz : b0 + b1 ≠ 0 := hisPos_iff.mpr hp
      have hb01 : b0 + b1 ≤ 2 := by dsimp only [b0, b1]; split_ifs <;> omega
      refine ⟨q7,
        (BImp.Run.ifNz_true (by simpa [RExpr.eval, hq7_s] using hnz) (by simp [RExpr.maxVal, hq7_s]; clear * - hb01 hV; omega)
          (BImp.Run.skip q7 V M)).mono (by simp [RExpr.steps]) le_rfl le_rfl,
        hq7_m, by simp only [bx0, hp, ↓reduceIte]; exact (hq7_pres 7 (by decide) (by decide) (by decide) (by decide)).trans hr7,
        by simp only [by0, hp, ↓reduceIte]; exact (hq7_pres 15 (by decide) (by decide) (by decide) (by decide)).trans hr15,
        hq7_r8, hq7_r9, fun r hr => hq7_pres r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)⟩
    · have hz : b0 + b1 = 0 := by by_contra hne; exact hp (hisPos_iff.mp hne)
      have hpf : isPos = false := Bool.eq_false_iff.mpr hp
      have hq7_r10 : q7.regs 10 = exv := (hq7_pres 10 (by decide) (by decide) (by decide) (by decide)).trans hr10
      have hq7_r4 : q7.regs 4 = eyv := (hq7_pres 4 (by decide) (by decide) (by decide) (by decide)).trans hr4
      obtain ⟨q8a, hq8a_eq, _, hq8a_m, hq8a_s, hq8a_u⟩ := exists_setReg q7 7 exv
      obtain ⟨q8b, hq8b_eq, _, hq8b_m, hq8b_s, hq8b_u⟩ := exists_setReg q8a 15 eyv
      have ha := imp_assign_step (dst := 7) (e := .reg 10) (V := V) (M := M) hq8a_eq
        (by simp [RExpr.eval, hq7_r10]) (by simp [RExpr.maxVal, hq7_r10]; clear * - hbv hV; omega)
      have hb := imp_assign_step (dst := 15) (e := .reg 4) (V := V) (M := M) hq8b_eq
        (by simp [RExpr.eval, hq8a_u 4 (by decide), hq7_r4]) (by simp [RExpr.maxVal, hq8a_u 4 (by decide), hq7_r4]; clear * - hbyv hV; omega)
      refine ⟨q8b,
        (BImp.Run.ifNz_false (by simp [RExpr.eval, hq7_s, hz]) (by simp [RExpr.maxVal, hq7_s, hz])
          (ha.seq (hb.seq (BImp.Run.skip _ V M)))).mono (by simp [RExpr.steps]) le_rfl le_rfl,
        hq8b_m.trans (hq8a_m.trans hq7_m),
        by simp only [bx0, hpf, Bool.false_eq_true, ↓reduceIte]; exact (hq8b_u 7 (by decide)).trans hq8a_s,
        by simp only [by0, hpf, Bool.false_eq_true, ↓reduceIte]; exact hq8b_s,
        (hq8b_u 8 (by decide)).trans ((hq8a_u 8 (by decide)).trans hq7_r8),
        (hq8b_u 9 (by decide)).trans ((hq8a_u 9 (by decide)).trans hq7_r9),
        fun r hr =>
          (hq8b_u r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
          ((hq8a_u r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
          (hq7_pres r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
            (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
            (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
            (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)))⟩
  set ds : ℕ × ℕ × ℕ × ℕ :=
    if edy == 0 then (0, 2, 2, 2)
    else if edx == 0 then (3, 2, 3, 4)
    else (2, 0, 4, 3)
  have hds_le : ds.1 ≤ 4 ∧ ds.2.1 ≤ 4 ∧ ds.2.2.1 ≤ 4 ∧ ds.2.2.2 ≤ 4 := by
    dsimp only [ds]; split_ifs <;> decide
  have h4set : ∀ (st : ImpState) (c0 c1 c4 c10 : ℕ), c0 ≤ 4 → c1 ≤ 4 → c4 ≤ 4 → c10 ≤ 4 →
      ∃ st' : ImpState,
        (bSeq [.assign 0 (.const c0), .assign 1 (.const c1), .assign 4 (.const c4), .assign 10 (.const c10)]).Run st st' 12 V M ∧
        st'.mem = st.mem ∧ st'.regs 0 = c0 ∧ st'.regs 1 = c1 ∧ st'.regs 4 = c4 ∧ st'.regs 10 = c10 ∧
        (∀ r : Fin 16, r ≠ 0 → r ≠ 1 → r ≠ 4 → r ≠ 10 → st'.regs r = st.regs r) := fun st c0 c1 c4 c10 hc0 hc1 hc4 hc10 => by
    obtain ⟨w1, hw1_eq, _, hw1_m, hw1_s, hw1_u⟩ := exists_setReg st 0 c0
    obtain ⟨w2, hw2_eq, _, hw2_m, hw2_s, hw2_u⟩ := exists_setReg w1 1 c1
    obtain ⟨w3, hw3_eq, _, hw3_m, hw3_s, hw3_u⟩ := exists_setReg w2 4 c4
    obtain ⟨w4, hw4_eq, _, hw4_m, hw4_s, hw4_u⟩ := exists_setReg w3 10 c10
    have ha := imp_assign_step (dst := 0) (e := .const c0) (V := V) (M := M) hw1_eq rfl (by simp [RExpr.maxVal]; clear * - hc0 hV; omega)
    have hb := imp_assign_step (dst := 1) (e := .const c1) (V := V) (M := M) hw2_eq rfl (by simp [RExpr.maxVal]; clear * - hc1 hV; omega)
    have hc := imp_assign_step (dst := 4) (e := .const c4) (V := V) (M := M) hw3_eq rfl (by simp [RExpr.maxVal]; clear * - hc4 hV; omega)
    have hd := imp_assign_step (dst := 10) (e := .const c10) (V := V) (M := M) hw4_eq rfl (by simp [RExpr.maxVal]; clear * - hc10 hV; omega)
    refine ⟨w4, (ha.seq (hb.seq (hc.seq (hd.seq (BImp.Run.skip _ V M))))).mono (by simp [RExpr.steps]) le_rfl le_rfl,
      hw4_m.trans (hw3_m.trans (hw2_m.trans hw1_m)),
      (hw4_u 0 (by decide)).trans ((hw3_u 0 (by decide)).trans ((hw2_u 0 (by decide)).trans hw1_s)),
      (hw4_u 1 (by decide)).trans ((hw3_u 1 (by decide)).trans hw2_s),
      (hw4_u 4 (by decide)).trans hw3_s, hw4_s,
      fun r h0 h1 h4 h10 => (hw4_u r h10).trans ((hw3_u r h4).trans ((hw2_u r h1).trans (hw1_u r h0)))⟩
  obtain ⟨q9, h9_run, hq9_m, hq9_r0, hq9_r1, hq9_r4, hq9_r10, hq9_r7, hq9_r15, hq9_pres⟩ :
      ∃ q9 : ImpState,
        (BImp.ifNz (.reg 9)
          (.ifNz (.reg 8)
            (bSeq [.assign 0 (.const 2), .assign 1 (.const 0), .assign 4 (.const 4), .assign 10 (.const 3)])
            (bSeq [.assign 0 (.const 3), .assign 1 (.const 2), .assign 4 (.const 3), .assign 10 (.const 4)]))
          (bSeq [.assign 0 (.const 0), .assign 1 (.const 2), .assign 4 (.const 2), .assign 10 (.const 2)])).Run q8 q9 20 V M ∧
        q9.mem = s.mem ∧ q9.regs 0 = ds.1 ∧ q9.regs 1 = ds.2.1 ∧ q9.regs 4 = ds.2.2.1 ∧ q9.regs 10 = ds.2.2.2 ∧
        q9.regs 7 = bx0 ∧ q9.regs 15 = by0 ∧
        (∀ r : Fin 16, r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 6 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 → q9.regs r = s.regs r) := by
    by_cases hdy : edy = 0
    · obtain ⟨w, hw_run, hw_m, hw0, hw1, hw4, hw10, hw_u⟩ := h4set q8 0 2 2 2 (by decide) (by decide) (by decide) (by decide)
      have hds : ds = (0, 2, 2, 2) := by simp [ds, hdy]
      refine ⟨w,
        (BImp.Run.ifNz_false (by simp [RExpr.eval, hq8_r9, hdy]) (by simp [RExpr.maxVal, hq8_r9, hdy]) hw_run).mono
          (by simp [RExpr.steps]) le_rfl le_rfl,
        hw_m.trans hq8_m, by rw [hds]; exact hw0, by rw [hds]; exact hw1, by rw [hds]; exact hw4, by rw [hds]; exact hw10,
        (hw_u 7 (by decide) (by decide) (by decide) (by decide)).trans hq8_r7,
        (hw_u 15 (by decide) (by decide) (by decide) (by decide)).trans hq8_r15,
        fun r hr => (hw_u r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hq8_pres r hr)⟩
    · by_cases hdx : edx = 0
      · obtain ⟨w, hw_run, hw_m, hw0, hw1, hw4, hw10, hw_u⟩ := h4set q8 3 2 3 4 (by decide) (by decide) (by decide) (by decide)
        have hds : ds = (3, 2, 3, 4) := by simp [ds, hdy, hdx]
        have hinner := BImp.Run.ifNz_false (c := .reg 8)
          (t := bSeq [.assign 0 (.const 2), .assign 1 (.const 0), .assign 4 (.const 4), .assign 10 (.const 3)])
          (by simp [RExpr.eval, hq8_r8, hdx]) (by simp [RExpr.maxVal, hq8_r8, hdx]) hw_run
        refine ⟨w,
          (BImp.Run.ifNz_true (by simp [RExpr.eval, hq8_r9, hdy])
            (by simp [RExpr.maxVal, hq8_r9]; clear * - hedy_le hV; omega) hinner).mono
            (by simp [RExpr.steps]) le_rfl le_rfl,
          hw_m.trans hq8_m, by rw [hds]; exact hw0, by rw [hds]; exact hw1, by rw [hds]; exact hw4, by rw [hds]; exact hw10,
          (hw_u 7 (by decide) (by decide) (by decide) (by decide)).trans hq8_r7,
          (hw_u 15 (by decide) (by decide) (by decide) (by decide)).trans hq8_r15,
          fun r hr => (hw_u r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
            (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
            (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
            (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hq8_pres r hr)⟩
      · obtain ⟨w, hw_run, hw_m, hw0, hw1, hw4, hw10, hw_u⟩ := h4set q8 2 0 4 3 (by decide) (by decide) (by decide) (by decide)
        have hds : ds = (2, 0, 4, 3) := by simp [ds, hdy, hdx]
        have hinner := BImp.Run.ifNz_true (c := .reg 8)
          (e := bSeq [.assign 0 (.const 3), .assign 1 (.const 2), .assign 4 (.const 3), .assign 10 (.const 4)])
          (by simp [RExpr.eval, hq8_r8, hdx])
          (by simp [RExpr.maxVal, hq8_r8]; clear * - hedx_le hV; omega) hw_run
        refine ⟨w,
          (BImp.Run.ifNz_true (by simp [RExpr.eval, hq8_r9, hdy])
            (by simp [RExpr.maxVal, hq8_r9]; clear * - hedy_le hV; omega) hinner).mono
            (by simp [RExpr.steps]) le_rfl le_rfl,
          hw_m.trans hq8_m, by rw [hds]; exact hw0, by rw [hds]; exact hw1, by rw [hds]; exact hw4, by rw [hds]; exact hw10,
          (hw_u 7 (by decide) (by decide) (by decide) (by decide)).trans hq8_r7,
          (hw_u 15 (by decide) (by decide) (by decide) (by decide)).trans hq8_r15,
          fun r hr => (hw_u r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
            (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
            (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
            (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hq8_pres r hr)⟩
  obtain ⟨r1, hr1_eq, _, hr1_m, hr1_s, hr1_u⟩ := exists_setReg q9 8 (encZAddNat bx0 ds.1)
  have ha1 : (encZAddBImp 7 0 8).Run q9 r1 50 V M := by
    rw [hr1_eq]; exact encZAddBImp_run hq9_r7 hq9_r0 (by clear * - hbx0_le hds_le hV; omega)
  obtain ⟨r2, hr2_eq, _, hr2_m, hr2_s, hr2_u⟩ := exists_setReg r1 9 (encZAddNat by0 ds.2.1)
  have ha2 : (encZAddBImp 15 1 9).Run r1 r2 50 V M := by
    rw [hr2_eq]; exact encZAddBImp_run ((hr1_u 15 (by decide)).trans hq9_r15) ((hr1_u 1 (by decide)).trans hq9_r1)
      (by clear * - hby0_le hds_le hV; omega)
  obtain ⟨r3, hr3_eq, _, hr3_m, hr3_s, hr3_u⟩ := exists_setReg r2 4 (encZAddNat bx0 ds.2.2.1)
  have ha3 : (encZAddBImp 7 4 4).Run r2 r3 50 V M := by
    rw [hr3_eq]; exact encZAddBImp_run ((hr2_u 7 (by decide)).trans ((hr1_u 7 (by decide)).trans hq9_r7))
      ((hr2_u 4 (by decide)).trans ((hr1_u 4 (by decide)).trans hq9_r4))
      (by clear * - hbx0_le hds_le hV; omega)
  obtain ⟨r4, hr4_eq, _, hr4_m, hr4_s, hr4_u⟩ := exists_setReg r3 10 (encZAddNat by0 ds.2.2.2)
  have ha4 : (encZAddBImp 15 10 10).Run r3 r4 50 V M := by
    rw [hr4_eq]; exact encZAddBImp_run
      ((hr3_u 15 (by decide)).trans ((hr2_u 15 (by decide)).trans ((hr1_u 15 (by decide)).trans hq9_r15)))
      ((hr3_u 10 (by decide)).trans ((hr2_u 10 (by decide)).trans ((hr1_u 10 (by decide)).trans hq9_r10)))
      (by clear * - hby0_le hds_le hV; omega)
  have ht_eq : orientTriApexEnc exu eyu exv eyv =
      (encZAddNat bx0 ds.1, encZAddNat by0 ds.2.1, encZAddNat bx0 ds.2.2.1, encZAddNat by0 ds.2.2.2) := by
    unfold orientTriApexEnc; dsimp only [ds, bx0, by0, isPos, edx, edy, negExu, negEyu]
    split_ifs <;> rfl
  refine ⟨r4,
    (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8_run.seq (h9_run.seq
      (ha1.seq (ha2.seq (ha3.seq (ha4.seq (BImp.Run.skip _ V M)))))))))))))).mono
      (by simp [RExpr.steps]) le_rfl le_rfl,
    hr4_m.trans (hr3_m.trans (hr2_m.trans (hr1_m.trans hq9_m))),
    by rw [ht_eq]; exact (hr4_u 8 (by decide)).trans ((hr3_u 8 (by decide)).trans ((hr2_u 8 (by decide)).trans hr1_s)),
    by rw [ht_eq]; exact (hr4_u 9 (by decide)).trans ((hr3_u 9 (by decide)).trans hr2_s),
    by rw [ht_eq]; exact (hr4_u 4 (by decide)).trans hr3_s,
    by rw [ht_eq]; exact hr4_s,
    fun r hr =>
      (hr4_u r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
      ((hr3_u r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
      ((hr2_u r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
      ((hr1_u r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
      (hq9_pres r hr))))⟩

lemma negSubPass1BImp_run {xs : List ℕ} {G : GridHeisInt} {L V M : ℕ} {sv : ImpState}
    (hparse : natListToGridHeisInt? xs = some G)
    (hlen_L : xs.length ≤ L) (hxs_getD_lt : ∀ (j : ℕ), xs[j]?.getD 0 < 2 ^ L)
    (hV_ge_base : 20 * L + 20 * 2 ^ L + 100 ≤ V)
    (hW_V : (L + 1) * 2 ^ L + 2 ^ L + 20 ≤ V)
    (hSq_V : 12 * L * 2 ^ (2 * L) + 12 * 2 ^ (2 * L) + 20 ≤ V)
    (hM_ge : 16 * L + 10 ≤ M)
    (hmem_in : ∀ j < xs.length, memRead sv.mem j = xs[j]?.getD 0)
    (hsv_r2 : sv.regs 2 = G.N) (hsv_r3 : sv.regs 3 = G.edges.length) (hsv_r13 : sv.regs 13 = xs.length)
    (hs0_V : dimerS0 G.edges.length (1 + (xs[2]?.getD 0) / 2 +
      ((List.range G.edges.length).map fun j => (xs[5 + 2 * G.N + 3 * j + 2]?.getD 0) / 2).sum) +
      G.edges.length + (1 + (xs[2]?.getD 0) / 2 +
      ((List.range G.edges.length).map fun j => (xs[5 + 2 * G.N + 3 * j + 2]?.getD 0) / 2).sum) + 100 ≤ V) :
    let W := 1 + (xs[2]?.getD 0) / 2 +
      ((List.range G.edges.length).map fun j => (xs[5 + 2 * G.N + 3 * j + 2]?.getD 0) / 2).sum
    let Mneg := ((List.range G.edges.length).map fun j => (xs[5 + 2 * G.N + 3 * j + 2]?.getD 0) % 2).sum
    let Ppos := ((List.range G.edges.length).map fun j =>
      let ew := xs[5 + 2 * G.N + 3 * j + 2]?.getD 0
      if ew % 2 == 0 && ew != 0 then 1 else 0).sum
    let sumSqNeg := ((List.range G.edges.length).map fun j =>
      let ew := xs[5 + 2 * G.N + 3 * j + 2]?.getD 0
      let mag := ew / 2; if ew % 2 == 1 then 6 * (1 + mag * mag) else 0).sum
    ∃ sS0 : ImpState,
      negSubPass1BImp.Run sv sS0 (G.edges.length * (60 + 10) + 100) V M ∧
      (∀ j < xs.length, memRead sS0.mem j = xs[j]?.getD 0) ∧
      memRead sS0.mem (xs.length + 1) = Ppos + 3 * Mneg ∧
      sS0.regs 2 = G.N ∧ sS0.regs 3 = G.edges.length ∧
      sS0.regs 11 = dimerS0 G.edges.length W ∧ sS0.regs 12 = Mneg ∧
      sS0.regs 13 = xs.length ∧ sS0.regs 15 = sumSqNeg := by
  obtain ⟨h5, hxs_len, _, _, _, _, _, _, _, _⟩ := natListToGridHeisInt?_eq_some hparse
  set N := G.N; set E := G.edges.length
  have hNE_le : 5 + 2 * N + 3 * E ≤ L := by clear * - hxs_len hlen_L; omega
  have h2L_pos : 0 < 2 ^ L := Nat.two_pow_pos L
  have h2L_le_22L : 2 ^ L ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by decide) (by omega)
  have hxs_getD_le : ∀ j, xs[j]?.getD 0 ≤ 2 ^ L := fun j => le_of_lt (hxs_getD_lt j)
  let Wk (k : ℕ) : ℕ := 1 + (xs[2]?.getD 0) / 2 +
    ((List.range k).map fun j => (xs[5 + 2 * N + 3 * j + 2]?.getD 0) / 2).sum
  let Mk (k : ℕ) : ℕ := ((List.range k).map fun j => (xs[5 + 2 * N + 3 * j + 2]?.getD 0) % 2).sum
  let Pk (k : ℕ) : ℕ := ((List.range k).map fun j =>
    let ew := xs[5 + 2 * N + 3 * j + 2]?.getD 0
    if ew % 2 == 0 && ew != 0 then 1 else 0).sum
  let Sqk (k : ℕ) : ℕ := ((List.range k).map fun j =>
    let ew := xs[5 + 2 * N + 3 * j + 2]?.getD 0
    let mag := ew / 2; if ew % 2 == 1 then 6 * (1 + mag * mag) else 0).sum
  have hWk_le : ∀ k ≤ E, Wk k ≤ (L + 1) * 2 ^ L := fun k hk => by
    have hsum_le : ∀ n, ((List.range n).map fun j => (xs[5 + 2 * N + 3 * j + 2]?.getD 0) / 2).sum ≤ n * 2 ^ L := fun n => by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have h1 : (xs[5 + 2 * N + 3 * m + 2]?.getD 0) / 2 ≤ 2 ^ L :=
          le_trans (Nat.div_le_self _ 2) (hxs_getD_le _)
        clear * - ih h1; nlinarith
    have h0_lt := hxs_getD_lt 2
    have h0 : 1 + (xs[2]?.getD 0) / 2 ≤ 2 ^ L := by clear * - h0_lt h2L_pos; omega
    have h1 := hsum_le k
    have h2 : k * 2 ^ L ≤ E * 2 ^ L := Nat.mul_le_mul_right _ hk
    have h3 : (E + 1) * 2 ^ L ≤ (L + 1) * 2 ^ L := Nat.mul_le_mul_right _ (by clear * - hNE_le; omega)
    dsimp only [Wk]; clear * - h0 h1 h2 h3; nlinarith
  have hMP_le : ∀ k, Mk k + Pk k ≤ k := fun k => by
    induction k with
    | zero => simp [Mk, Pk]
    | succ m ih =>
      dsimp only [Mk, Pk] at ih ⊢
      rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      generalize xs[5 + 2 * N + 3 * m + 2]?.getD 0 = ew
      have hstep : ew % 2 + (if (ew % 2 == 0 && ew != 0) = true then 1 else 0) ≤ 1 := by
        by_cases hm : ew % 2 = 0
        · by_cases hz : ew = 0
          · simp [hm, hz]
          · have hne_b : (ew != 0) = true := bne_iff_ne.mpr hz
            simp [hm, hne_b]
        · have hm1 : ew % 2 = 1 := by omega
          have hfalse : (ew % 2 == 0) = false := beq_false_of_ne (by omega)
          simp [hm1, hfalse]
      omega
  have hSqk_le : ∀ k ≤ E, Sqk k ≤ 12 * L * 2 ^ (2 * L) := fun k hk => by
    have hsum_le : ∀ n, Sqk n ≤ n * (12 * 2 ^ (2 * L)) := fun n => by
      induction n with
      | zero => simp [Sqk]
      | succ m ih =>
        dsimp only [Sqk] at ih ⊢
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have h1 := hxs_getD_le (5 + 2 * N + 3 * m + 2)
        have hsq : ((xs[5 + 2 * N + 3 * m + 2]?.getD 0) / 2) * ((xs[5 + 2 * N + 3 * m + 2]?.getD 0) / 2) ≤ 2 ^ (2 * L) := by
          rw [show 2 ^ (2 * L) = 2 ^ L * 2 ^ L by rw [← Nat.pow_add, two_mul]]
          exact Nat.mul_le_mul (by omega) (by omega)
        have h1p : 1 ≤ 2 ^ (2 * L) := Nat.two_pow_pos _
        split_ifs <;> (clear * - ih hsq h1p; nlinarith)
    have h1 := hsum_le k
    have h2 : k * (12 * 2 ^ (2 * L)) ≤ L * (12 * 2 ^ (2 * L)) := Nat.mul_le_mul_right _ (by clear * - hk hNE_le; omega)
    clear * - h1 h2; linarith
  obtain ⟨p1a, hp1a_eq, _, hp1a_m, hp1a_s, hp1a_u⟩ := exists_setReg sv 4 (1 + (xs[2]?.getD 0) / 2)
  obtain ⟨p1b, hp1b_eq, _, hp1b_m, hp1b_s, hp1b_u⟩ := exists_setReg p1a 11 0
  obtain ⟨p1c, hp1c_eq, _, hp1c_m, hp1c_s, hp1c_u⟩ := exists_setReg p1b 12 0
  obtain ⟨p1d, hp1d_eq, _, hp1d_m, hp1d_s, hp1d_u⟩ := exists_setReg p1c 15 0
  have ha := imp_assign_step (dst := 4) (e := .add (.const 1) (.div (.load (.const 2)) (.const 2))) (V := V) (M := M) hp1a_eq
    (by simp only [RExpr.eval, hmem_in 2 (by omega)])
    (by simp only [RExpr.maxVal, RExpr.eval, hmem_in 2 (by omega)]
        have h2 := hxs_getD_le 2; (repeat' apply max_le); all_goals (clear * - h2 hV_ge_base; omega))
  have hb := imp_assign_step (dst := 11) (e := .const 0) (V := V) (M := M) hp1b_eq rfl (by simp [RExpr.maxVal])
  have hc := imp_assign_step (dst := 12) (e := .const 0) (V := V) (M := M) hp1c_eq rfl (by simp [RExpr.maxVal])
  have hd := imp_assign_step (dst := 15) (e := .const 0) (V := V) (M := M) hp1d_eq rfl (by simp [RExpr.maxVal])
  have hp1d_m : p1d.mem = sv.mem := hp1d_m.trans (hp1c_m.trans (hp1b_m.trans hp1a_m))
  have hp1d_pres : ∀ r : Fin 16, r ≠ 4 → r ≠ 11 → r ≠ 12 → r ≠ 15 → p1d.regs r = sv.regs r := fun r h4 h11 h12 h15 =>
    (hp1d_u r h15).trans ((hp1c_u r h12).trans ((hp1b_u r h11).trans (hp1a_u r h4)))
  let Inv1 (k : ℕ) (s : ImpState) : Prop :=
    s.mem = sv.mem ∧ s.regs 2 = N ∧ s.regs 3 = E ∧ s.regs 13 = xs.length ∧
    s.regs 5 = k ∧ s.regs 4 = Wk k ∧ s.regs 11 = Pk k ∧ s.regs 12 = Mk k ∧ s.regs 15 = Sqk k
  obtain ⟨sL1, hsL1_inv, hsL1_run⟩ := BImp.Run.forLoop (i := 5) (limReg := 6) (lim := .reg 3)
    (body := bSeq [
      .assign 7 (.add (.const 7) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))),
      .assign 8 (.load (.reg 7)),
      .assign 9 (.div (.reg 8) (.const 2)),
      .assign 4 (.add (.reg 4) (.reg 9)),
      .ifNz (.mod (.reg 8) (.const 2))
        (bSeq [
          .assign 12 (.add (.reg 12) (.const 1)),
          .assign 15 (.add (.reg 15) (.mul (.const 6) (.add (.const 1) (.mul (.reg 9) (.reg 9)))))
        ])
        (.ifNz (.reg 8) (.assign 11 (.add (.reg 11) (.const 1))) .skip)])
    (s := p1d) (N := E) (K := 60) (V := V) (M := M) Inv1
    (by simp [RExpr.eval, hp1d_pres 3 (by decide) (by decide) (by decide) (by decide), hsv_r3])
    (by simp [RExpr.maxVal, hp1d_pres 3 (by decide) (by decide) (by decide) (by decide), hsv_r3]; clear * - hNE_le hV_ge_base; omega)
    (by clear * - hNE_le hV_ge_base; omega)
    (by refine ⟨hp1d_m,
          by simp [ImpState.setReg, hp1d_pres 2 (by decide) (by decide) (by decide) (by decide), hsv_r2],
          by simp [ImpState.setReg, hp1d_pres 3 (by decide) (by decide) (by decide) (by decide), hsv_r3],
          by simp [ImpState.setReg, hp1d_pres 13 (by decide) (by decide) (by decide) (by decide), hsv_r13],
          by simp [ImpState.setReg],
          by simp [ImpState.setReg, hp1d_u 4 (by decide), hp1c_u 4 (by decide), hp1b_u 4 (by decide), hp1a_s, Wk],
          by simp [ImpState.setReg, hp1d_u 11 (by decide), hp1c_u 11 (by decide), hp1b_s, Pk],
          by simp [ImpState.setReg, hp1d_u 12 (by decide), hp1c_s, Mk],
          by simp [ImpState.setReg, hp1d_s, Sqk]⟩)
    (fun k hk s hinv => by
      rcases hinv with ⟨hm, hr2, hr3, hr13, hr5, hr4, hr11, hr12, hr15⟩
      set addr := 5 + 2 * N + 3 * k + 2
      have haddr_lt : addr < xs.length := by dsimp only [addr]; clear * - hxs_len hk; omega
      set ew := xs[addr]?.getD 0
      set mag := ew / 2
      have hew_le : ew ≤ 2 ^ L := hxs_getD_le addr
      have hmag_le : mag ≤ 2 ^ L := le_trans (Nat.div_le_self _ _) hew_le
      have hmag2_le : mag * mag ≤ 2 ^ (2 * L) := by
        rw [show 2 ^ (2 * L) = 2 ^ L * 2 ^ L by rw [← Nat.pow_add, two_mul]]
        exact Nat.mul_le_mul hmag_le hmag_le
      have hWk1 : Wk (k + 1) = Wk k + mag := by
        dsimp only [Wk]; rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, addr, ew, mag]; omega
      have hWk_b := hWk_le k (by omega)
      have hSqk_b := hSqk_le k (by omega)
      have hMP_b := hMP_le k
      obtain ⟨q1, hq1_eq, _, hq1_m, hq1_s, hq1_u⟩ := exists_setReg s 7 addr
      obtain ⟨q2, hq2_eq, _, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 8 ew
      obtain ⟨q3, hq3_eq, _, hq3_m, hq3_s, hq3_u⟩ := exists_setReg q2 9 mag
      obtain ⟨q4, hq4_eq, _, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 4 (Wk k + mag)
      have ha1 := imp_assign_step (dst := 7) (e := .add (.const 7) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))) (V := V) (M := M) hq1_eq
        (by simp only [RExpr.eval, hr2, hr5, addr]; omega)
        (by simp only [RExpr.maxVal, RExpr.eval, hr2, hr5]; (repeat' apply max_le); all_goals (clear * - haddr_lt hlen_L hV_ge_base; dsimp only [addr] at haddr_lt; omega))
      have ha2 := imp_assign_step (dst := 8) (e := .load (.reg 7)) (V := V) (M := M) hq2_eq
        (by simp only [RExpr.eval, hq1_s, hq1_m, hm, hmem_in addr haddr_lt, ew])
        (by simp only [RExpr.maxVal, RExpr.eval, hq1_s, hq1_m, hm, hmem_in addr haddr_lt]
            (repeat' apply max_le); all_goals (change _ ≤ V; clear * - haddr_lt hlen_L hew_le hV_ge_base; omega))
      have ha3 := imp_assign_step (dst := 9) (e := .div (.reg 8) (.const 2)) (V := V) (M := M) hq3_eq
        (by simp only [RExpr.eval, hq2_s, mag])
        (by simp only [RExpr.maxVal, RExpr.eval, hq2_s]; (repeat' apply max_le); all_goals (clear * - hew_le hV_ge_base; omega))
      have hq3_r4 : q3.regs 4 = Wk k := (hq3_u 4 (by decide)).trans ((hq2_u 4 (by decide)).trans ((hq1_u 4 (by decide)).trans hr4))
      have ha4 := imp_assign_step (dst := 4) (e := .add (.reg 4) (.reg 9)) (V := V) (M := M) hq4_eq
        (by simp only [RExpr.eval, hq3_r4, hq3_s])
        (by simp only [RExpr.maxVal, RExpr.eval, hq3_r4, hq3_s]; (repeat' apply max_le); all_goals (clear * - hWk_b hmag_le hW_V; omega))
      have hq4_m : q4.mem = sv.mem := hq4_m.trans (hq3_m.trans (hq2_m.trans (hq1_m.trans hm)))
      have hq4_r8 : q4.regs 8 = ew := (hq4_u 8 (by decide)).trans ((hq3_u 8 (by decide)).trans hq2_s)
      have hq4_r9 : q4.regs 9 = mag := (hq4_u 9 (by decide)).trans hq3_s
      have hq4_unt : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 4 → q4.regs r = s.regs r := fun r h7 h8 h9 h4 =>
        (hq4_u r h4).trans ((hq3_u r h9).trans ((hq2_u r h8).trans (hq1_u r h7)))
      have hq4_r11 : q4.regs 11 = Pk k := (hq4_unt 11 (by decide) (by decide) (by decide) (by decide)).trans hr11
      have hq4_r12 : q4.regs 12 = Mk k := (hq4_unt 12 (by decide) (by decide) (by decide) (by decide)).trans hr12
      have hq4_r15 : q4.regs 15 = Sqk k := (hq4_unt 15 (by decide) (by decide) (by decide) (by decide)).trans hr15
      by_cases hodd : ew % 2 = 1
      · have hMk1 : Mk (k + 1) = Mk k + 1 := by
          dsimp only [Mk]; rw [List.range_succ, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, addr, ew, hodd]
        have hPk1 : Pk (k + 1) = Pk k := by
          dsimp only [Pk]; rw [List.range_succ, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, addr, ew, hodd]; simp
        have hSqk1 : Sqk (k + 1) = Sqk k + 6 * (1 + mag * mag) := by
          dsimp only [Sqk]; rw [List.range_succ, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, addr, ew, mag, hodd]; simp
        obtain ⟨q5, hq5_eq, _, hq5_m, hq5_s, hq5_u⟩ := exists_setReg q4 12 (Mk k + 1)
        obtain ⟨q6, hq6_eq, _, hq6_m, hq6_s, hq6_u⟩ := exists_setReg q5 15 (Sqk k + 6 * (1 + mag * mag))
        have hb1 := imp_assign_step (dst := 12) (e := .add (.reg 12) (.const 1)) (V := V) (M := M) hq5_eq
          (by simp [RExpr.eval, hq4_r12])
          (by simp [RExpr.maxVal, RExpr.eval, hq4_r12]; clear * - hMP_b hk hNE_le hV_ge_base; omega)
        have hq5_r15 : q5.regs 15 = Sqk k := (hq5_u 15 (by decide)).trans hq4_r15
        have hq5_r9 : q5.regs 9 = mag := (hq5_u 9 (by decide)).trans hq4_r9
        have hb2 := imp_assign_step (dst := 15) (e := .add (.reg 15) (.mul (.const 6) (.add (.const 1) (.mul (.reg 9) (.reg 9))))) (V := V) (M := M) hq6_eq
          (by simp [RExpr.eval, hq5_r15, hq5_r9])
          (by simp only [RExpr.maxVal, RExpr.eval, hq5_r15, hq5_r9]
              (repeat' apply max_le); all_goals (clear * - hSqk_b hmag_le hmag2_le h2L_le_22L hSq_V; omega))
        have hbr := BImp.Run.ifNz_true (c := .mod (.reg 8) (.const 2))
          (e := .ifNz (.reg 8) (.assign 11 (.add (.reg 11) (.const 1))) .skip)
          (by simp [RExpr.eval, hq4_r8, hodd])
          (by simp only [RExpr.maxVal, RExpr.eval, hq4_r8]; (repeat' apply max_le); all_goals (clear * - hew_le hV_ge_base; omega))
          (hb1.seq (hb2.seq (BImp.Run.skip _ V M)))
        have hq6_unt : ∀ r : Fin 16, r ≠ 12 → r ≠ 15 → q6.regs r = q4.regs r := fun r h12 h15 =>
          (hq6_u r h15).trans (hq5_u r h12)
        refine ⟨q6, (ha1.seq (ha2.seq (ha3.seq (ha4.seq (hbr.seq (BImp.Run.skip _ V M)))))).mono (by clear * -; simp [RExpr.steps]) le_rfl le_rfl,
          hq6_m.trans (hq5_m.trans hq4_m),
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (2 : Fin 16) ≠ 5)]; exact (hq6_unt 2 (by decide) (by decide)).trans ((hq4_unt 2 (by decide) (by decide) (by decide) (by decide)).trans hr2),
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (3 : Fin 16) ≠ 5)]; exact (hq6_unt 3 (by decide) (by decide)).trans ((hq4_unt 3 (by decide) (by decide) (by decide) (by decide)).trans hr3),
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 5)]; exact (hq6_unt 13 (by decide) (by decide)).trans ((hq4_unt 13 (by decide) (by decide) (by decide) (by decide)).trans hr13),
          by simp [ImpState.setReg],
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (4 : Fin 16) ≠ 5), hWk1]; exact (hq6_unt 4 (by decide) (by decide)).trans hq4_s,
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (11 : Fin 16) ≠ 5), hPk1]; exact (hq6_unt 11 (by decide) (by decide)).trans hq4_r11,
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (12 : Fin 16) ≠ 5), hMk1]; exact (hq6_u 12 (by decide)).trans hq5_s,
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (15 : Fin 16) ≠ 5), hSqk1]; exact hq6_s⟩
      · have hev : ew % 2 = 0 := by omega
        have hMk1 : Mk (k + 1) = Mk k := by
          dsimp only [Mk]; rw [List.range_succ, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, addr, ew, hev]
        have hSqk1 : Sqk (k + 1) = Sqk k := by
          dsimp only [Sqk]; rw [List.range_succ, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, addr, ew, hev]; simp
        by_cases hew0 : ew = 0
        · have hPk1 : Pk (k + 1) = Pk k := by
            dsimp only [Pk]; rw [List.range_succ, List.map_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, addr, ew, hew0]; simp
          have hbr_in := BImp.Run.ifNz_false (c := .reg 8) (t := .assign 11 (.add (.reg 11) (.const 1)))
            (by simp [RExpr.eval, hq4_r8, hew0]) (by simp [RExpr.maxVal, hq4_r8, hew0]) (BImp.Run.skip q4 V M)
          have hbr := BImp.Run.ifNz_false (c := .mod (.reg 8) (.const 2))
            (t := bSeq [.assign 12 (.add (.reg 12) (.const 1)), .assign 15 (.add (.reg 15) (.mul (.const 6) (.add (.const 1) (.mul (.reg 9) (.reg 9)))))])
            (by simp [RExpr.eval, hq4_r8, hev])
            (by simp only [RExpr.maxVal, RExpr.eval, hq4_r8]; (repeat' apply max_le); all_goals (clear * - hew_le hV_ge_base; omega))
            hbr_in
          refine ⟨q4, (ha1.seq (ha2.seq (ha3.seq (ha4.seq (hbr.seq (BImp.Run.skip _ V M)))))).mono (by clear * -; simp [RExpr.steps]) le_rfl le_rfl,
            hq4_m,
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (2 : Fin 16) ≠ 5)]; exact (hq4_unt 2 (by decide) (by decide) (by decide) (by decide)).trans hr2,
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (3 : Fin 16) ≠ 5)]; exact (hq4_unt 3 (by decide) (by decide) (by decide) (by decide)).trans hr3,
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 5)]; exact (hq4_unt 13 (by decide) (by decide) (by decide) (by decide)).trans hr13,
            by simp [ImpState.setReg],
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (4 : Fin 16) ≠ 5), hWk1]; exact hq4_s,
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (11 : Fin 16) ≠ 5), hPk1]; exact hq4_r11,
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (12 : Fin 16) ≠ 5), hMk1]; exact hq4_r12,
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (15 : Fin 16) ≠ 5), hSqk1]; exact hq4_r15⟩
        · have hPk1 : Pk (k + 1) = Pk k + 1 := by
            dsimp only [Pk]; rw [List.range_succ, List.map_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            have hne_b : (ew != 0) = true := bne_iff_ne.mpr hew0
            change Pk k + (if (ew % 2 == 0 && ew != 0) = true then 1 else 0) = Pk k + 1
            rw [hev, hne_b]; rfl
          obtain ⟨q5, hq5_eq, _, hq5_m, hq5_s, hq5_u⟩ := exists_setReg q4 11 (Pk k + 1)
          have hb1 := imp_assign_step (dst := 11) (e := .add (.reg 11) (.const 1)) (V := V) (M := M) hq5_eq
            (by simp [RExpr.eval, hq4_r11])
            (by simp [RExpr.maxVal, RExpr.eval, hq4_r11]; clear * - hMP_b hk hNE_le hV_ge_base; omega)
          have hbr_in := BImp.Run.ifNz_true (c := .reg 8) (e := .skip)
            (by simp [RExpr.eval, hq4_r8, hew0])
            (by simp [RExpr.maxVal, hq4_r8]; clear * - hew_le hV_ge_base; omega) hb1
          have hbr := BImp.Run.ifNz_false (c := .mod (.reg 8) (.const 2))
            (t := bSeq [.assign 12 (.add (.reg 12) (.const 1)), .assign 15 (.add (.reg 15) (.mul (.const 6) (.add (.const 1) (.mul (.reg 9) (.reg 9)))))])
            (by simp [RExpr.eval, hq4_r8, hev])
            (by simp only [RExpr.maxVal, RExpr.eval, hq4_r8]; (repeat' apply max_le); all_goals (clear * - hew_le hV_ge_base; omega))
            hbr_in
          refine ⟨q5, (ha1.seq (ha2.seq (ha3.seq (ha4.seq (hbr.seq (BImp.Run.skip _ V M)))))).mono (by clear * -; simp [RExpr.steps]) le_rfl le_rfl,
            hq5_m.trans hq4_m,
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (2 : Fin 16) ≠ 5)]; exact (hq5_u 2 (by decide)).trans ((hq4_unt 2 (by decide) (by decide) (by decide) (by decide)).trans hr2),
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (3 : Fin 16) ≠ 5)]; exact (hq5_u 3 (by decide)).trans ((hq4_unt 3 (by decide) (by decide) (by decide) (by decide)).trans hr3),
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 5)]; exact (hq5_u 13 (by decide)).trans ((hq4_unt 13 (by decide) (by decide) (by decide) (by decide)).trans hr13),
            by simp [ImpState.setReg],
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (4 : Fin 16) ≠ 5), hWk1]; exact (hq5_u 4 (by decide)).trans hq4_s,
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (11 : Fin 16) ≠ 5), hPk1]; exact hq5_s,
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (12 : Fin 16) ≠ 5), hMk1]; exact (hq5_u 12 (by decide)).trans hq4_r12,
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (15 : Fin 16) ≠ 5), hSqk1]; exact (hq5_u 15 (by decide)).trans hq4_r15⟩)
  rcases hsL1_inv with ⟨hsL1_mem, hsL1_r2, hsL1_r3, hsL1_r13, _, hsL1_r4, hsL1_r11, hsL1_r12, hsL1_r15⟩
  have hMPE := hMP_le E
  obtain ⟨sSt, hsSt_eq, _, hsSt_r, hsSt_m⟩ := exists_setMem sL1 (xs.length + 1) (Pk E + 3 * Mk E)
  have hst := imp_store_step (a := .add (.reg 13) (.const 1)) (v := .add (.reg 11) (.mul (.const 3) (.reg 12)))
    (V := V) (M := M) hsSt_eq
    (by simp [RExpr.eval, hsL1_r13]) (by simp [RExpr.eval, hsL1_r11, hsL1_r12])
    (by simp [RExpr.maxVal, RExpr.eval, hsL1_r13]; clear * - hlen_L hV_ge_base; omega)
    (by simp only [RExpr.maxVal, RExpr.eval, hsL1_r11, hsL1_r12]; (repeat' apply max_le); all_goals (clear * - hMPE hNE_le hV_ge_base; omega))
    (by clear * - hlen_L hM_ge; omega)
  have hW_ge1 : 1 ≤ Wk E := by dsimp only [Wk]; omega
  have hrun_s0 := dimerS0BImp_run (rE := 3) (rW := 4) (rOut := 11) (rTmp := 10) (s := sSt) (V := V) (M := M)
    (by decide) (by decide) (by rw [hsSt_r]; exact hsL1_r3) (by rw [hsSt_r]; exact hsL1_r4) hW_ge1 hs0_V
  obtain ⟨sS0a, hsS0a_eq, _, hsS0a_m, _, hsS0a_u⟩ := exists_setReg sSt 10 (100 * (E + 1) * Wk E * Wk E + 1)
  obtain ⟨sS0, hsS0_eq, _, hsS0_m, hsS0_r11, hsS0_u⟩ := exists_setReg sS0a 11 (dimerS0 E (Wk E))
  have hrun_s0' : (dimerS0BImp 3 4 11 10).Run sSt sS0 40 V M := by rw [hsS0_eq, hsS0a_eq]; exact hrun_s0
  have hsS0_mem : sS0.mem = memWrite sv.mem (xs.length + 1) (Pk E + 3 * Mk E) :=
    hsS0_m.trans (hsS0a_m.trans (hsSt_m.trans (by rw [hsL1_mem])))
  refine ⟨sS0,
    (ha.seq (hb.seq (hc.seq (hd.seq (hsL1_run.seq (hst.seq (hrun_s0'.seq (BImp.Run.skip _ V M)))))))).mono
      (by simp [RExpr.steps]; omega) le_rfl le_rfl,
    fun j hj => by rw [hsS0_mem, memRead_memWrite_ne _ (show j ≠ xs.length + 1 by omega)]; exact hmem_in j hj,
    by rw [hsS0_mem, memRead_memWrite_self],
    (hsS0_u 2 (by decide)).trans ((hsS0a_u 2 (by decide)).trans (by rw [hsSt_r]; exact hsL1_r2)),
    (hsS0_u 3 (by decide)).trans ((hsS0a_u 3 (by decide)).trans (by rw [hsSt_r]; exact hsL1_r3)),
    hsS0_r11,
    (hsS0_u 12 (by decide)).trans ((hsS0a_u 12 (by decide)).trans (by rw [hsSt_r]; exact hsL1_r12)),
    (hsS0_u 13 (by decide)).trans ((hsS0a_u 13 (by decide)).trans (by rw [hsSt_r]; exact hsL1_r13)),
    (hsS0_u 15 (by decide)).trans ((hsS0a_u 15 (by decide)).trans (by rw [hsSt_r]; exact hsL1_r15))⟩

lemma negSubHdrBImp_run {xs : List ℕ} {G : GridHeisInt} {s0 Mneg Ppos sumSqNeg L V M : ℕ} {sS0 : ImpState}
    (hparse : natListToGridHeisInt? xs = some G)
    (hlen_L : xs.length ≤ L) (hxs_getD_le : ∀ (j : ℕ), xs[j]?.getD 0 ≤ 2 ^ L)
    (hMneg_le : Mneg ≤ G.edges.length)
    (hV_ge_base : 20 * L + 20 * 2 ^ L + 100 ≤ V)
    (hV_big : 100 * (s0 * s0 * (G.edges.length + 1)) + 100 * (s0 * 2 ^ L) + 100 * (L + 1) * 2 ^ (2 * L) + 1000 ≤ V)
    (hs0_le_s0sq : s0 ≤ s0 * s0) (hs0sq_le_E : s0 * s0 ≤ s0 * s0 * (G.edges.length + 1))
    (haddShift_le : 2 * (6 * (s0 * s0 * Mneg) + sumSqNeg) + 20 * 2 ^ L + 200 ≤ V)
    (hM_ge : 16 * L + 10 ≤ M)
    (hmem_in : ∀ j < xs.length, memRead sS0.mem j = xs[j]?.getD 0)
    (hmem_hdr1 : memRead sS0.mem (xs.length + 1) = Ppos + 3 * Mneg)
    (hsS0_r2 : sS0.regs 2 = G.N) (hsS0_r3 : sS0.regs 3 = G.edges.length)
    (hsS0_r11 : sS0.regs 11 = s0) (hsS0_r12 : sS0.regs 12 = Mneg)
    (hsS0_r13 : sS0.regs 13 = xs.length) (hsS0_r15 : sS0.regs 15 = sumSqNeg) :
    let addShift := 6 * (s0 * s0 * Mneg) + sumSqNeg
    let ecs' := encZAddNat (encZScaleNat 4 (xs[2]?.getD 0)) (2 * addShift)
    let negCs' := encZNegNat ecs'
    let hdrList := [G.N + 2 * Mneg, Ppos + 3 * Mneg,
      encZAddNat (encZAddNat (encZScaleNat 4 (xs[3]?.getD 0)) 2) negCs',
      encZAddNat (encZAddNat (encZScaleNat 4 (xs[4]?.getD 0)) 3) negCs']
    ∃ sHdr : ImpState,
      negSubHdrBImp.Run sS0 sHdr 480 V M ∧
      (∀ j < xs.length, memRead sHdr.mem j = xs[j]?.getD 0) ∧
      (∀ j < hdrList.length, memRead sHdr.mem (xs.length + j) = hdrList[j]?.getD 0) ∧
      sHdr.regs 2 = G.N ∧ sHdr.regs 3 = G.edges.length ∧
      sHdr.regs 11 = s0 ∧ sHdr.regs 13 = xs.length ∧ sHdr.regs 14 = 4 := by
  obtain ⟨h5, hxs_len, _, _, _, _, _, _, _, _⟩ := natListToGridHeisInt?_eq_some hparse
  set N := G.N; set E := G.edges.length; set outB := xs.length
  have hNE_le : 5 + 2 * N + 3 * E ≤ L := by clear * - hxs_len hlen_L; omega
  have hMneg_s0 : s0 * s0 * Mneg ≤ s0 * s0 * (E + 1) := Nat.mul_le_mul_left _ (by omega)
  set addShift := 6 * (s0 * s0 * Mneg) + sumSqNeg
  set e2s := encZScaleNat 4 (xs[2]?.getD 0)
  set ecs' := encZAddNat e2s (2 * addShift)
  set negCs' := encZNegNat ecs'
  set e3s := encZScaleNat 4 (xs[3]?.getD 0)
  set e3p := encZAddNat e3s 2
  set ea' := encZAddNat e3p negCs'
  set e4s := encZScaleNat 4 (xs[4]?.getD 0)
  set e4p := encZAddNat e4s 3
  set eb' := encZAddNat e4p negCs'
  have hscale4_le : ∀ x ≤ 2 ^ L, encZScaleNat 4 x ≤ 4 * 2 ^ L + 1 := fun x hx => by
    unfold encZScaleNat; split_ifs <;> omega
  have he2s_le : e2s ≤ 4 * 2 ^ L + 1 := hscale4_le _ (hxs_getD_le 2)
  have he3s_le : e3s ≤ 4 * 2 ^ L + 1 := hscale4_le _ (hxs_getD_le 3)
  have he4s_le : e4s ≤ 4 * 2 ^ L + 1 := hscale4_le _ (hxs_getD_le 4)
  have hecs'_le : ecs' ≤ 4 * 2 ^ L + 2 * addShift + 3 := le_trans (encZAddNat_le _ _) (by omega)
  have hnegCs'_le : negCs' ≤ 4 * 2 ^ L + 2 * addShift + 4 := le_trans (encZNegNat_le _) (by omega)
  have he3p_le : e3p ≤ 4 * 2 ^ L + 5 := le_trans (encZAddNat_le _ _) (by omega)
  have he4p_le : e4p ≤ 4 * 2 ^ L + 6 := le_trans (encZAddNat_le _ _) (by omega)
  have hea'_le : ea' ≤ 8 * 2 ^ L + 2 * addShift + 11 := le_trans (encZAddNat_le _ _) (by omega)
  have heb'_le : eb' ≤ 8 * 2 ^ L + 2 * addShift + 12 := le_trans (encZAddNat_le _ _) (by omega)
  obtain ⟨h1, hh1_eq, _, hh1_m, hh1_s, hh1_u⟩ := exists_setReg sS0 10 (s0 * s0)
  obtain ⟨h2, hh2_eq, _, hh2_m, hh2_s, hh2_u⟩ := exists_setReg h1 10 (s0 * s0 * Mneg)
  obtain ⟨h3, hh3_eq, _, hh3_m, hh3_s, hh3_u⟩ := exists_setReg h2 10 addShift
  obtain ⟨h4, hh4_eq, _, hh4_m, hh4_s, hh4_u⟩ := exists_setReg h3 10 (2 * addShift)
  have hs1 := imp_assign_step (dst := 10) (e := .mul (.reg 11) (.reg 11)) (V := V) (M := M) hh1_eq
    (by simp [RExpr.eval, hsS0_r11])
    (by simp only [RExpr.maxVal, RExpr.eval, hsS0_r11]; (repeat' apply max_le); all_goals (clear * - hs0_le_s0sq hs0sq_le_E hV_big; omega))
  have hh1_r12 : h1.regs 12 = Mneg := (hh1_u 12 (by decide)).trans hsS0_r12
  have hs2 := imp_assign_step (dst := 10) (e := .mul (.reg 10) (.reg 12)) (V := V) (M := M) hh2_eq
    (by simp [RExpr.eval, hh1_s, hh1_r12])
    (by simp only [RExpr.maxVal, RExpr.eval, hh1_s, hh1_r12]; (repeat' apply max_le); all_goals (clear * - hs0sq_le_E hMneg_s0 hMneg_le hNE_le hV_ge_base hV_big; omega))
  have hh2_r15 : h2.regs 15 = sumSqNeg := (hh2_u 15 (by decide)).trans ((hh1_u 15 (by decide)).trans hsS0_r15)
  have hs3 := imp_assign_step (dst := 10) (e := .add (.mul (.const 6) (.reg 10)) (.reg 15)) (V := V) (M := M) hh3_eq
    (by simp [RExpr.eval, hh2_s, hh2_r15, addShift])
    (by simp only [RExpr.maxVal, RExpr.eval, hh2_s, hh2_r15]; (repeat' apply max_le); all_goals (clear * - haddShift_le hMneg_s0 hV_big; dsimp only [addShift] at haddShift_le; omega))
  have hs4 := imp_assign_step (dst := 10) (e := .mul (.const 2) (.reg 10)) (V := V) (M := M) hh4_eq
    (by simp [RExpr.eval, hh3_s])
    (by simp only [RExpr.maxVal, RExpr.eval, hh3_s]; (repeat' apply max_le); all_goals (clear * - haddShift_le; dsimp only [addShift] at haddShift_le; omega))
  have hh4_m : h4.mem = sS0.mem := hh4_m.trans (hh3_m.trans (hh2_m.trans hh1_m))
  have hh4_pres : ∀ r : Fin 16, r ≠ 10 → h4.regs r = sS0.regs r := fun r hr =>
    (hh4_u r hr).trans ((hh3_u r hr).trans ((hh2_u r hr).trans (hh1_u r hr)))
  obtain ⟨h5s, hh5_eq, _, hh5_m, hh5_s, hh5_u⟩ := exists_setReg h4 7 (xs[2]?.getD 0)
  have hs5 := imp_assign_step (dst := 7) (e := .load (.const 2)) (V := V) (M := M) hh5_eq
    (by simp [RExpr.eval, hh4_m, hmem_in 2 (by omega)])
    (by simp only [RExpr.maxVal, RExpr.eval, hh4_m, hmem_in 2 (by omega)]
        have hx := hxs_getD_le 2; (repeat' apply max_le); all_goals (clear * - hx hV_ge_base; omega))
  obtain ⟨h6s, hh6_eq, _, hh6_m, hh6_s, hh6_u⟩ := exists_setReg h5s 8 e2s
  have hs6 : (encZScaleConstBImp 4 7 8).Run h5s h6s 30 V M := by
    rw [hh6_eq]; exact encZScaleConstBImp_run hh5_s (by have hx := hxs_getD_le 2; clear * - hx hV_ge_base; omega)
  obtain ⟨h7s, hh7_eq, _, hh7_m, hh7_s, hh7_u⟩ := exists_setReg h6s 8 ecs'
  have hs7 : (encZAddBImp 8 10 8).Run h6s h7s 50 V M := by
    rw [hh7_eq]; exact encZAddBImp_run hh6_s ((hh6_u 10 (by decide)).trans ((hh5_u 10 (by decide)).trans hh4_s))
      (by clear * - he2s_le haddShift_le; dsimp only [addShift] at haddShift_le; omega)
  obtain ⟨h8s, hh8_eq, _, hh8_m, hh8_s, hh8_u⟩ := exists_setReg h7s 10 negCs'
  have hs8 : (encZNegBImp 8 10).Run h7s h8s 20 V M := by
    rw [hh8_eq]; exact encZNegBImp_run hh7_s (by clear * - hecs'_le haddShift_le; dsimp only [addShift] at haddShift_le; omega)
  have hh8_m : h8s.mem = sS0.mem := hh8_m.trans (hh7_m.trans (hh6_m.trans (hh5_m.trans hh4_m)))
  have hh8_pres : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 10 → h8s.regs r = sS0.regs r := fun r h7 h8 h10 =>
    (hh8_u r h10).trans ((hh7_u r h8).trans ((hh6_u r h8).trans ((hh5_u r h7).trans (hh4_pres r h10))))
  obtain ⟨h9s, hh9_eq, _, hh9_m, hh9_s, hh9_u⟩ := exists_setReg h8s 7 (xs[3]?.getD 0)
  have hs9 := imp_assign_step (dst := 7) (e := .load (.const 3)) (V := V) (M := M) hh9_eq
    (by simp [RExpr.eval, hh8_m, hmem_in 3 (by omega)])
    (by simp only [RExpr.maxVal, RExpr.eval, hh8_m, hmem_in 3 (by omega)]
        have hx := hxs_getD_le 3; (repeat' apply max_le); all_goals (clear * - hx hV_ge_base; omega))
  obtain ⟨h10s, hh10_eq, _, hh10_m, hh10_s, hh10_u⟩ := exists_setReg h9s 8 e3s
  have hs10 : (encZScaleConstBImp 4 7 8).Run h9s h10s 30 V M := by
    rw [hh10_eq]; exact encZScaleConstBImp_run hh9_s (by have hx := hxs_getD_le 3; clear * - hx hV_ge_base; omega)
  obtain ⟨h11s, hh11_eq, _, hh11_m, hh11_s, hh11_u⟩ := exists_setReg h10s 9 2
  have hs11 := imp_assign_step (dst := 9) (e := .const 2) (V := V) (M := M) hh11_eq rfl (by simp [RExpr.maxVal]; clear * - hV_ge_base; omega)
  obtain ⟨h12s, hh12_eq, _, hh12_m, hh12_s, hh12_u⟩ := exists_setReg h11s 8 e3p
  have hs12 : (encZAddBImp 8 9 8).Run h11s h12s 50 V M := by
    rw [hh12_eq]; exact encZAddBImp_run ((hh11_u 8 (by decide)).trans hh10_s) hh11_s (by clear * - he3s_le hV_ge_base; omega)
  have hh12_r10 : h12s.regs 10 = negCs' :=
    (hh12_u 10 (by decide)).trans ((hh11_u 10 (by decide)).trans ((hh10_u 10 (by decide)).trans ((hh9_u 10 (by decide)).trans hh8_s)))
  obtain ⟨h13s, hh13_eq, _, hh13_m, hh13_s, hh13_u⟩ := exists_setReg h12s 8 ea'
  have hs13 : (encZAddBImp 8 10 8).Run h12s h13s 50 V M := by
    rw [hh13_eq]; exact encZAddBImp_run hh12_s hh12_r10 (by clear * - he3p_le hnegCs'_le haddShift_le; dsimp only [addShift] at haddShift_le; omega)
  have hh13_m : h13s.mem = sS0.mem := hh13_m.trans (hh12_m.trans (hh11_m.trans (hh10_m.trans (hh9_m.trans hh8_m))))
  have hh13_r10 : h13s.regs 10 = negCs' := (hh13_u 10 (by decide)).trans hh12_r10
  have hh13_pres : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → h13s.regs r = sS0.regs r := fun r h7 h8 h9 h10 =>
    (hh13_u r h8).trans ((hh12_u r h8).trans ((hh11_u r h9).trans ((hh10_u r h8).trans ((hh9_u r h7).trans (hh8_pres r h7 h8 h10)))))
  obtain ⟨h14s, hh14_eq, _, hh14_m, hh14_s, hh14_u⟩ := exists_setReg h13s 7 (xs[4]?.getD 0)
  have hs14 := imp_assign_step (dst := 7) (e := .load (.const 4)) (V := V) (M := M) hh14_eq
    (by simp [RExpr.eval, hh13_m, hmem_in 4 (by omega)])
    (by simp only [RExpr.maxVal, RExpr.eval, hh13_m, hmem_in 4 (by omega)]
        have hx := hxs_getD_le 4; (repeat' apply max_le); all_goals (clear * - hx hV_ge_base; omega))
  obtain ⟨h15s, hh15_eq, _, hh15_m, hh15_s, hh15_u⟩ := exists_setReg h14s 9 e4s
  have hs15 : (encZScaleConstBImp 4 7 9).Run h14s h15s 30 V M := by
    rw [hh15_eq]; exact encZScaleConstBImp_run hh14_s (by have hx := hxs_getD_le 4; clear * - hx hV_ge_base; omega)
  obtain ⟨h16s, hh16_eq, _, hh16_m, hh16_s, hh16_u⟩ := exists_setReg h15s 7 3
  have hs16 := imp_assign_step (dst := 7) (e := .const 3) (V := V) (M := M) hh16_eq rfl (by simp [RExpr.maxVal]; clear * - hV_ge_base; omega)
  obtain ⟨h17s, hh17_eq, _, hh17_m, hh17_s, hh17_u⟩ := exists_setReg h16s 9 e4p
  have hs17 : (encZAddBImp 9 7 9).Run h16s h17s 50 V M := by
    rw [hh17_eq]; exact encZAddBImp_run ((hh16_u 9 (by decide)).trans hh15_s) hh16_s (by clear * - he4s_le hV_ge_base; omega)
  have hh17_r10 : h17s.regs 10 = negCs' :=
    (hh17_u 10 (by decide)).trans ((hh16_u 10 (by decide)).trans ((hh15_u 10 (by decide)).trans ((hh14_u 10 (by decide)).trans hh13_r10)))
  obtain ⟨h18s, hh18_eq, _, hh18_m, hh18_s, hh18_u⟩ := exists_setReg h17s 9 eb'
  have hs18 : (encZAddBImp 9 10 9).Run h17s h18s 50 V M := by
    rw [hh18_eq]; exact encZAddBImp_run hh17_s hh17_r10 (by clear * - he4p_le hnegCs'_le haddShift_le; dsimp only [addShift] at haddShift_le; omega)
  have hh18_m : h18s.mem = sS0.mem := hh18_m.trans (hh17_m.trans (hh16_m.trans (hh15_m.trans (hh14_m.trans hh13_m))))
  have hh18_r8 : h18s.regs 8 = ea' :=
    (hh18_u 8 (by decide)).trans ((hh17_u 8 (by decide)).trans ((hh16_u 8 (by decide)).trans ((hh15_u 8 (by decide)).trans ((hh14_u 8 (by decide)).trans hh13_s))))
  have hh18_pres : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → h18s.regs r = sS0.regs r := fun r h7 h8 h9 h10 =>
    (hh18_u r h9).trans ((hh17_u r h9).trans ((hh16_u r h7).trans ((hh15_u r h9).trans ((hh14_u r h7).trans (hh13_pres r h7 h8 h9 h10)))))
  have hh18_r2 : h18s.regs 2 = N := (hh18_pres 2 (by decide) (by decide) (by decide) (by decide)).trans hsS0_r2
  have hh18_r12 : h18s.regs 12 = Mneg := (hh18_pres 12 (by decide) (by decide) (by decide) (by decide)).trans hsS0_r12
  have hh18_r13 : h18s.regs 13 = outB := (hh18_pres 13 (by decide) (by decide) (by decide) (by decide)).trans hsS0_r13
  obtain ⟨m1, hm1_eq, _, hm1_r, hm1_m⟩ := exists_setMem h18s outB (N + 2 * Mneg)
  obtain ⟨m2, hm2_eq, _, hm2_r, hm2_m⟩ := exists_setMem m1 (outB + 2) ea'
  obtain ⟨m3, hm3_eq, _, hm3_r, hm3_m⟩ := exists_setMem m2 (outB + 3) eb'
  obtain ⟨sHdr, hsHdr_eq, _, hsHdr_m, hsHdr_s, hsHdr_u⟩ := exists_setReg m3 14 4
  have hst1 := imp_store_step (a := .reg 13) (v := .add (.reg 2) (.mul (.const 2) (.reg 12))) (V := V) (M := M) hm1_eq
    (by simp [RExpr.eval, hh18_r13]) (by simp [RExpr.eval, hh18_r2, hh18_r12])
    (by simp [RExpr.maxVal, hh18_r13]; clear * - hlen_L hV_ge_base; omega)
    (by simp only [RExpr.maxVal, RExpr.eval, hh18_r2, hh18_r12]; (repeat' apply max_le); all_goals (clear * - hMneg_le hNE_le hV_ge_base; omega))
    (by clear * - hlen_L hM_ge; omega)
  have hst2 := imp_store_step (a := .add (.reg 13) (.const 2)) (v := .reg 8) (V := V) (M := M) hm2_eq
    (by simp [RExpr.eval, hm1_r, hh18_r13]) (by simp [RExpr.eval, hm1_r, hh18_r8])
    (by simp [RExpr.maxVal, RExpr.eval, hm1_r, hh18_r13]; clear * - hlen_L hV_ge_base; omega)
    (by simp [RExpr.maxVal, hm1_r, hh18_r8]; clear * - hea'_le haddShift_le; dsimp only [addShift] at haddShift_le; omega)
    (by clear * - hlen_L hM_ge; omega)
  have hst3 := imp_store_step (a := .add (.reg 13) (.const 3)) (v := .reg 9) (V := V) (M := M) hm3_eq
    (by simp [RExpr.eval, hm2_r, hm1_r, hh18_r13]) (by simp [RExpr.eval, hm2_r, hm1_r, hh18_s])
    (by simp [RExpr.maxVal, RExpr.eval, hm2_r, hm1_r, hh18_r13]; clear * - hlen_L hV_ge_base; omega)
    (by simp [RExpr.maxVal, hm2_r, hm1_r, hh18_s]; clear * - heb'_le haddShift_le; dsimp only [addShift] at haddShift_le; omega)
    (by clear * - hlen_L hM_ge; omega)
  have hr14 := imp_assign_step (dst := 14) (e := .const 4) (V := V) (M := M) hsHdr_eq rfl (by simp [RExpr.maxVal]; clear * - hV_ge_base; omega)
  have hsHdr_mem : sHdr.mem = memWrite (memWrite (memWrite sS0.mem outB (N + 2 * Mneg)) (outB + 2) ea') (outB + 3) eb' :=
    hsHdr_m.trans (hm3_m.trans (by rw [hm2_m, hm1_m, hh18_m]))
  refine ⟨sHdr,
    (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hs7.seq (hs8.seq (hs9.seq (hs10.seq
      (hs11.seq (hs12.seq (hs13.seq (hs14.seq (hs15.seq (hs16.seq (hs17.seq (hs18.seq
      (hst1.seq (hst2.seq (hst3.seq (hr14.seq (BImp.Run.skip _ V M))))))))))))))))))))))).mono
      (by simp [RExpr.steps]) le_rfl le_rfl,
    fun j hj => by
      rw [hsHdr_mem, memRead_memWrite_ne _ (show j ≠ outB + 3 by omega),
        memRead_memWrite_ne _ (show j ≠ outB + 2 by omega),
        memRead_memWrite_ne _ (show j ≠ outB by omega)]
      exact hmem_in j hj,
    fun j hj => by
      have hj4 : j < 4 := by simpa using hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
      · rw [hsHdr_mem, memRead_memWrite_ne _ (show outB + 0 ≠ outB + 3 by omega),
          memRead_memWrite_ne _ (show outB + 0 ≠ outB + 2 by omega), add_zero, memRead_memWrite_self]; rfl
      · rw [hsHdr_mem, memRead_memWrite_ne _ (show outB + 1 ≠ outB + 3 by omega),
          memRead_memWrite_ne _ (show outB + 1 ≠ outB + 2 by omega),
          memRead_memWrite_ne _ (show outB + 1 ≠ outB by omega)]
        exact hmem_hdr1
      · rw [hsHdr_mem, memRead_memWrite_ne _ (show outB + 2 ≠ outB + 3 by omega), memRead_memWrite_self]; rfl
      · rw [hsHdr_mem, memRead_memWrite_self]; rfl,
    (hsHdr_u 2 (by decide)).trans (by rw [hm3_r, hm2_r, hm1_r]; exact hh18_r2),
    (hsHdr_u 3 (by decide)).trans (by rw [hm3_r, hm2_r, hm1_r]; exact (hh18_pres 3 (by decide) (by decide) (by decide) (by decide)).trans hsS0_r3),
    (hsHdr_u 11 (by decide)).trans (by rw [hm3_r, hm2_r, hm1_r]; exact (hh18_pres 11 (by decide) (by decide) (by decide) (by decide)).trans hsS0_r11),
    (hsHdr_u 13 (by decide)).trans (by rw [hm3_r, hm2_r, hm1_r]; exact hh18_r13),
    hsHdr_s⟩

lemma negSubPass2BImp_run {xs hdrList : List ℕ} {G : GridHeisInt} {s0 L V M : ℕ} {sHdr : ImpState}
    (hparse : natListToGridHeisInt? xs = some G)
    (hlen_L : xs.length ≤ L) (hxs_getD_le : ∀ (j : ℕ), xs[j]?.getD 0 ≤ 2 ^ L)
    (hV_ge_base : 20 * L + 20 * 2 ^ L + 100 ≤ V)
    (hM_ge : 16 * L + 10 ≤ M)
    (hhdr_len : hdrList.length = 4)
    (hmem_in : ∀ j < xs.length, memRead sHdr.mem j = xs[j]?.getD 0)
    (hmem_hdr : ∀ j < hdrList.length, memRead sHdr.mem (xs.length + j) = hdrList[j]?.getD 0)
    (hs_r2 : sHdr.regs 2 = G.N) (hs_r3 : sHdr.regs 3 = G.edges.length)
    (hs_r11 : sHdr.regs 11 = s0) (hs_r13 : sHdr.regs 13 = xs.length) (hs_r14 : sHdr.regs 14 = 4) :
    let origSites := (List.range G.N).flatMap fun q => [xs[5 + 2 * q]?.getD 0, xs[5 + 2 * q + 1]?.getD 0]
    let pref2 := hdrList ++ origSites
    ∃ sL2 : ImpState,
      negSubPass2BImp.Run sHdr sL2 (G.N * (35 + 10) + 10) V M ∧
      (∀ j < xs.length, memRead sL2.mem j = xs[j]?.getD 0) ∧
      (∀ j < pref2.length, memRead sL2.mem (xs.length + j) = pref2[j]?.getD 0) ∧
      sL2.regs 2 = G.N ∧ sL2.regs 3 = G.edges.length ∧
      sL2.regs 11 = s0 ∧ sL2.regs 13 = xs.length ∧ sL2.regs 14 = pref2.length := by
  obtain ⟨_, hxs_len, _, _, _, _, _, _, _, _⟩ := natListToGridHeisInt?_eq_some hparse
  set N := G.N; set E := G.edges.length; set outB := xs.length
  have hNE_le : 5 + 2 * N + 3 * E ≤ L := by clear * - hxs_len hlen_L; omega
  let out2 (k : ℕ) : List ℕ := hdrList ++ (List.range k).flatMap fun q => [xs[5 + 2 * q]?.getD 0, xs[5 + 2 * q + 1]?.getD 0]
  have hout2_len : ∀ k, (out2 k).length = 4 + 2 * k := fun k => by
    dsimp only [out2]; rw [List.length_append, hhdr_len, List.length_flatMap]
    simp [List.map_const', List.sum_replicate, mul_comm]
  let Inv2 (k : ℕ) (s : ImpState) : Prop :=
    (∀ j < outB, memRead s.mem j = xs[j]?.getD 0) ∧
    (∀ j < (out2 k).length, memRead s.mem (outB + j) = (out2 k)[j]?.getD 0) ∧
    s.regs 2 = N ∧ s.regs 3 = E ∧ s.regs 11 = s0 ∧ s.regs 13 = outB ∧ s.regs 5 = k ∧ s.regs 14 = 4 + 2 * k
  obtain ⟨sL2, hsL2_inv, hsL2_run⟩ := BImp.Run.forLoop (i := 5) (limReg := 6) (lim := .reg 2)
    (body := bSeq [
      .assign 7 (.add (.const 5) (.mul (.const 2) (.reg 5))),
      .assign 8 (.load (.reg 7)),
      .assign 9 (.load (.add (.reg 7) (.const 1))),
      .store (.add (.reg 13) (.reg 14)) (.reg 8),
      .store (.add (.add (.reg 13) (.reg 14)) (.const 1)) (.reg 9),
      .assign 14 (.add (.reg 14) (.const 2))])
    (s := sHdr) (N := N) (K := 35) (V := V) (M := M) Inv2
    (by simp [RExpr.eval, hs_r2]) (by simp [RExpr.maxVal, hs_r2]; clear * - hNE_le hV_ge_base; omega)
    (by clear * - hNE_le hV_ge_base; omega)
    (by refine ⟨hmem_in, fun j hj => by simpa [out2] using hmem_hdr j (by simpa [out2] using hj),
          by simp [ImpState.setReg, hs_r2], by simp [ImpState.setReg, hs_r3],
          by simp [ImpState.setReg, hs_r11], by simp [ImpState.setReg, hs_r13],
          by simp [ImpState.setReg], by simp [ImpState.setReg, hs_r14]⟩)
    (fun k hk s hinv => by
      rcases hinv with ⟨hmin, hmout, hr2, hr3, hr11, hr13, hr5, hr14⟩
      set pos := 4 + 2 * k
      have hpos_le : outB + pos + 1 < M := by clear * - hlen_L hNE_le hk hM_ge; dsimp only [outB, pos]; omega
      have ha1_lt : 5 + 2 * k < outB := by clear * - hxs_len hk; omega
      have ha2_lt : 5 + 2 * k + 1 < outB := by clear * - hxs_len hk; omega
      obtain ⟨q1, hq1_eq, _, hq1_m, hq1_s, hq1_u⟩ := exists_setReg s 7 (5 + 2 * k)
      obtain ⟨q2, hq2_eq, _, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 8 (xs[5 + 2 * k]?.getD 0)
      obtain ⟨q3, hq3_eq, _, hq3_m, hq3_s, hq3_u⟩ := exists_setReg q2 9 (xs[5 + 2 * k + 1]?.getD 0)
      obtain ⟨q4, hq4_eq, _, hq4_r, hq4_m⟩ := exists_setMem q3 (outB + pos) (xs[5 + 2 * k]?.getD 0)
      obtain ⟨q5, hq5_eq, _, hq5_r, hq5_m⟩ := exists_setMem q4 (outB + pos + 1) (xs[5 + 2 * k + 1]?.getD 0)
      obtain ⟨q6, hq6_eq, _, hq6_m, hq6_s, hq6_u⟩ := exists_setReg q5 14 (pos + 2)
      have ha1 := imp_assign_step (dst := 7) (e := .add (.const 5) (.mul (.const 2) (.reg 5))) (V := V) (M := M) hq1_eq
        (by simp [RExpr.eval, hr5])
        (by simp only [RExpr.maxVal, RExpr.eval, hr5]; (repeat' apply max_le); all_goals (clear * - hNE_le hk hV_ge_base; omega))
      have ha2 := imp_assign_step (dst := 8) (e := .load (.reg 7)) (V := V) (M := M) hq2_eq
        (by simp [RExpr.eval, hq1_s, hq1_m, hmin (5 + 2 * k) ha1_lt])
        (by simp only [RExpr.maxVal, RExpr.eval, hq1_s, hq1_m, hmin (5 + 2 * k) ha1_lt]
            have hx := hxs_getD_le (5 + 2 * k); (repeat' apply max_le); all_goals (clear * - hx hNE_le hk hV_ge_base; omega))
      have hq2_r7 : q2.regs 7 = 5 + 2 * k := (hq2_u 7 (by decide)).trans hq1_s
      have ha3 := imp_assign_step (dst := 9) (e := .load (.add (.reg 7) (.const 1))) (V := V) (M := M) hq3_eq
        (by simp [RExpr.eval, hq2_r7, hq2_m, hq1_m, hmin (5 + 2 * k + 1) ha2_lt])
        (by simp only [RExpr.maxVal, RExpr.eval, hq2_r7, hq2_m, hq1_m, hmin (5 + 2 * k + 1) ha2_lt]
            have hx := hxs_getD_le (5 + 2 * k + 1); (repeat' apply max_le); all_goals (clear * - hx hNE_le hk hV_ge_base; omega))
      have hq3_pres : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 9 → q3.regs r = s.regs r := fun r h7 h8 h9 =>
        (hq3_u r h9).trans ((hq2_u r h8).trans (hq1_u r h7))
      have hq3_r13 : q3.regs 13 = outB := (hq3_pres 13 (by decide) (by decide) (by decide)).trans hr13
      have hq3_r14 : q3.regs 14 = pos := (hq3_pres 14 (by decide) (by decide) (by decide)).trans hr14
      have hq3_r8 : q3.regs 8 = xs[5 + 2 * k]?.getD 0 := (hq3_u 8 (by decide)).trans hq2_s
      have hst1 := imp_store_step (a := .add (.reg 13) (.reg 14)) (v := .reg 8) (V := V) (M := M) hq4_eq
        (by simp [RExpr.eval, hq3_r13, hq3_r14]) (by simp [RExpr.eval, hq3_r8])
        (by simp only [RExpr.maxVal, RExpr.eval, hq3_r13, hq3_r14]; dsimp only [outB, pos]; (repeat' apply max_le); all_goals (clear * - hlen_L hNE_le hk hV_ge_base; omega))
        (by simp [RExpr.maxVal, hq3_r8]; have hx := hxs_getD_le (5 + 2 * k); clear * - hx hV_ge_base; omega)
        (by clear * - hpos_le; omega)
      have hst2 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 1)) (v := .reg 9) (V := V) (M := M) hq5_eq
        (by simp [RExpr.eval, hq4_r, hq3_r13, hq3_r14]) (by simp [RExpr.eval, hq4_r, hq3_s])
        (by simp only [RExpr.maxVal, RExpr.eval, hq4_r, hq3_r13, hq3_r14]; dsimp only [outB, pos]; (repeat' apply max_le); all_goals (clear * - hlen_L hNE_le hk hV_ge_base; omega))
        (by simp [RExpr.maxVal, hq4_r, hq3_s]; have hx := hxs_getD_le (5 + 2 * k + 1); clear * - hx hV_ge_base; omega)
        hpos_le
      have ha4 := imp_assign_step (dst := 14) (e := .add (.reg 14) (.const 2)) (V := V) (M := M) hq6_eq
        (by simp [RExpr.eval, hq5_r, hq4_r, hq3_r14])
        (by simp only [RExpr.maxVal, RExpr.eval, hq5_r, hq4_r, hq3_r14]; dsimp only [pos]; (repeat' apply max_le); all_goals (clear * - hNE_le hk hV_ge_base; omega))
      have hq6_mem : q6.mem = memWrite (memWrite s.mem (outB + pos) (xs[5 + 2 * k]?.getD 0)) (outB + pos + 1) (xs[5 + 2 * k + 1]?.getD 0) :=
        hq6_m.trans (hq5_m.trans (by rw [hq4_m, hq3_m, hq2_m, hq1_m]))
      have hout2_step : out2 (k + 1) = out2 k ++ [xs[5 + 2 * k]?.getD 0, xs[5 + 2 * k + 1]?.getD 0] := by
        dsimp only [out2]; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      refine ⟨q6, (ha1.seq (ha2.seq (ha3.seq (hst1.seq (hst2.seq (ha4.seq (BImp.Run.skip _ V M))))))).mono (by clear * -; simp [RExpr.steps]) le_rfl le_rfl,
        fun j hj => by
          rw [ImpState.setReg_mem, hq6_mem, memRead_memWrite_ne _ (show j ≠ outB + pos + 1 by omega),
            memRead_memWrite_ne _ (show j ≠ outB + pos by omega)]
          exact hmin j hj,
        fun j hj => by
          rw [ImpState.setReg_mem, hq6_mem, hout2_step]
          rw [hout2_len] at hj
          by_cases hj_old : j < (out2 k).length
          · rw [List.getElem?_append_left hj_old,
              memRead_memWrite_ne _ (show outB + j ≠ outB + pos + 1 by rw [hout2_len] at hj_old; omega),
              memRead_memWrite_ne _ (show outB + j ≠ outB + pos by rw [hout2_len] at hj_old; omega)]
            exact hmout j hj_old
          · rw [List.getElem?_append_right (by omega), hout2_len]
            have h01 : j = pos ∨ j = pos + 1 := by rw [hout2_len] at hj_old; dsimp only [pos]; omega
            rcases h01 with rfl | rfl
            · rw [memRead_memWrite_ne _ (show outB + pos ≠ outB + pos + 1 by omega), memRead_memWrite_self]
              simp [pos]
            · rw [show outB + (pos + 1) = outB + pos + 1 by omega, memRead_memWrite_self]
              simp [pos],
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (2 : Fin 16) ≠ 5)]; exact (hq6_u 2 (by decide)).trans (by rw [hq5_r, hq4_r]; exact (hq3_pres 2 (by decide) (by decide) (by decide)).trans hr2),
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (3 : Fin 16) ≠ 5)]; exact (hq6_u 3 (by decide)).trans (by rw [hq5_r, hq4_r]; exact (hq3_pres 3 (by decide) (by decide) (by decide)).trans hr3),
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (11 : Fin 16) ≠ 5)]; exact (hq6_u 11 (by decide)).trans (by rw [hq5_r, hq4_r]; exact (hq3_pres 11 (by decide) (by decide) (by decide)).trans hr11),
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 5)]; exact (hq6_u 13 (by decide)).trans (by rw [hq5_r, hq4_r]; exact hq3_r13),
        by simp [ImpState.setReg],
        by simp only [ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 5)]; rw [hq6_s]; dsimp only [pos]; omega⟩)
  exact ⟨sL2, hsL2_run.mono (by simp [RExpr.steps]; omega) le_rfl le_rfl, hsL2_inv.1, hsL2_inv.2.1, hsL2_inv.2.2.1, hsL2_inv.2.2.2.1,
    hsL2_inv.2.2.2.2.1, hsL2_inv.2.2.2.2.2.1, by rw [hout2_len]; exact hsL2_inv.2.2.2.2.2.2.2⟩

lemma negSubPass3BImp_run {xs pref2 : List ℕ} {G : GridHeisInt} {s0 L V M : ℕ} {sL2 : ImpState}
    (hparse : natListToGridHeisInt? xs = some G)
    (hlen_L : xs.length ≤ L) (hxs_getD_le : ∀ (j : ℕ), xs[j]?.getD 0 ≤ 2 ^ L)
    (hV_ge_base : 20 * L + 20 * 2 ^ L + 100 ≤ V)
    (hM_ge : 16 * L + 10 ≤ M)
    (hpref2_len : pref2.length = 4 + 2 * G.N)
    (hmem_in : ∀ j < xs.length, memRead sL2.mem j = xs[j]?.getD 0)
    (hmem_p2 : ∀ j < pref2.length, memRead sL2.mem (xs.length + j) = pref2[j]?.getD 0)
    (hs_r2 : sL2.regs 2 = G.N) (hs_r3 : sL2.regs 3 = G.edges.length)
    (hs_r11 : sL2.regs 11 = s0) (hs_r13 : sL2.regs 13 = xs.length) (hs_r14 : sL2.regs 14 = pref2.length) :
    let apexSites := (List.range G.edges.length).flatMap fun j =>
      let base := 5 + 2 * G.N + 3 * j
      let ew := xs[base + 2]?.getD 0
      if ew % 2 == 1 then
        let u := xs[base]?.getD 0; let v := xs[base + 1]?.getD 0
        let t := orientTriApexEnc (xs[5 + 2 * u]?.getD 0) (xs[5 + 2 * u + 1]?.getD 0)
          (xs[5 + 2 * v]?.getD 0) (xs[5 + 2 * v + 1]?.getD 0)
        [t.1, t.2.1, t.2.2.1, t.2.2.2]
      else []
    let pref3 := pref2 ++ apexSites
    ∃ sL3 : ImpState,
      negSubPass3BImp.Run sL2 sL3 (G.edges.length * (510 + 10) + 10) V M ∧
      (∀ j < xs.length, memRead sL3.mem j = xs[j]?.getD 0) ∧
      (∀ j < pref3.length, memRead sL3.mem (xs.length + j) = pref3[j]?.getD 0) ∧
      sL3.regs 2 = G.N ∧ sL3.regs 3 = G.edges.length ∧
      sL3.regs 11 = s0 ∧ sL3.regs 13 = xs.length ∧ sL3.regs 14 = pref3.length := by
  obtain ⟨_, hxs_len, _, _, _, _, _, _, _, hG_ok⟩ := natListToGridHeisInt?_eq_some hparse
  set N := G.N; set E := G.edges.length; set outB := xs.length
  have hNE_le : 5 + 2 * N + 3 * E ≤ L := by clear * - hxs_len hlen_L; omega
  let piece3 (j : ℕ) : List ℕ :=
    let base := 5 + 2 * N + 3 * j
    let ew := xs[base + 2]?.getD 0
    if ew % 2 == 1 then
      let u := xs[base]?.getD 0; let v := xs[base + 1]?.getD 0
      let t := orientTriApexEnc (xs[5 + 2 * u]?.getD 0) (xs[5 + 2 * u + 1]?.getD 0)
        (xs[5 + 2 * v]?.getD 0) (xs[5 + 2 * v + 1]?.getD 0)
      [t.1, t.2.1, t.2.2.1, t.2.2.2]
    else []
  let out3 (k : ℕ) : List ℕ := pref2 ++ (List.range k).flatMap piece3
  have hout3_len_le : ∀ k ≤ E, (out3 k).length ≤ 4 + 2 * N + 4 * k := fun k _ => by
    dsimp only [out3]; rw [List.length_append, hpref2_len, List.length_flatMap]
    have hgen : ∀ n, ((List.range n).map (fun j => (piece3 j).length)).sum ≤ 4 * n := fun n => by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hp : (piece3 m).length ≤ 4 := by dsimp only [piece3]; split_ifs <;> simp
        omega
    have := hgen k; omega
  let Inv3 (k : ℕ) (s : ImpState) : Prop :=
    (∀ j < outB, memRead s.mem j = xs[j]?.getD 0) ∧
    (∀ j < (out3 k).length, memRead s.mem (outB + j) = (out3 k)[j]?.getD 0) ∧
    s.regs 2 = N ∧ s.regs 3 = E ∧ s.regs 11 = s0 ∧ s.regs 13 = outB ∧ s.regs 5 = k ∧ s.regs 14 = (out3 k).length
  obtain ⟨sL3, hsL3_inv, hsL3_run⟩ := BImp.Run.forLoop (i := 5) (limReg := 6) (lim := .reg 3)
    (body := bSeq [
      .assign 7 (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))),
      .assign 10 (.load (.add (.reg 7) (.const 2))),
      .ifNz (.mod (.reg 10) (.const 2)) (bSeq [
        .assign 8 (.load (.reg 7)),
        .assign 9 (.load (.add (.reg 7) (.const 1))),
        .assign 7 (.load (.add (.const 5) (.mul (.const 2) (.reg 8)))),
        .assign 15 (.load (.add (.const 6) (.mul (.const 2) (.reg 8)))),
        .assign 10 (.load (.add (.const 5) (.mul (.const 2) (.reg 9)))),
        .assign 4 (.load (.add (.const 6) (.mul (.const 2) (.reg 9)))),
        orientTriApexBImp,
        .store (.add (.reg 13) (.reg 14)) (.reg 8),
        .store (.add (.add (.reg 13) (.reg 14)) (.const 1)) (.reg 9),
        .store (.add (.add (.reg 13) (.reg 14)) (.const 2)) (.reg 4),
        .store (.add (.add (.reg 13) (.reg 14)) (.const 3)) (.reg 10),
        .assign 14 (.add (.reg 14) (.const 4))
      ]) .skip])
    (s := sL2) (N := E) (K := 510) (V := V) (M := M) Inv3
    (by simp [RExpr.eval, hs_r3]) (by simp [RExpr.maxVal, hs_r3]; clear * - hNE_le hV_ge_base; omega)
    (by clear * - hNE_le hV_ge_base; omega)
    (by refine ⟨hmem_in, fun j hj => by simpa [out3] using hmem_p2 j (by simpa [out3] using hj),
          by simp [ImpState.setReg, hs_r2], by simp [ImpState.setReg, hs_r3],
          by simp [ImpState.setReg, hs_r11], by simp [ImpState.setReg, hs_r13],
          by simp [ImpState.setReg], by simp [ImpState.setReg, out3, hs_r14]⟩)
    (fun k hk s hinv => by
      rcases hinv with ⟨hmin, hmout, hr2, hr3, hr11, hr13, hr5, hr14⟩
      set base := 5 + 2 * N + 3 * k
      have hbase2_lt : base + 2 < outB := by clear * - hxs_len hk; dsimp only [base, outB]; omega
      set ew := xs[base + 2]?.getD 0
      have hew_le : ew ≤ 2 ^ L := hxs_getD_le (base + 2)
      obtain ⟨q1, hq1_eq, _, hq1_m, hq1_s, hq1_u⟩ := exists_setReg s 7 base
      obtain ⟨q2, hq2_eq, _, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 10 ew
      have ha1 := imp_assign_step (dst := 7) (e := .add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))) (V := V) (M := M) hq1_eq
        (by simp [RExpr.eval, hr2, hr5, base]; omega)
        (by simp only [RExpr.maxVal, RExpr.eval, hr2, hr5]; (repeat' apply max_le); all_goals (clear * - hbase2_lt hlen_L hV_ge_base; dsimp only [base, outB] at hbase2_lt; omega))
      have ha2 := imp_assign_step (dst := 10) (e := .load (.add (.reg 7) (.const 2))) (V := V) (M := M) hq2_eq
        (by simp [RExpr.eval, hq1_s, hq1_m, hmin (base + 2) hbase2_lt, ew])
        (by simp only [RExpr.maxVal, RExpr.eval, hq1_s, hq1_m, hmin (base + 2) hbase2_lt]
            (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hbase2_lt hlen_L hew_le hV_ge_base; dsimp only [base, outB] at hbase2_lt; omega))
      have hq2_m : q2.mem = s.mem := hq2_m.trans hq1_m
      have hq2_r7 : q2.regs 7 = base := (hq2_u 7 (by decide)).trans hq1_s
      have hq2_pres : ∀ r : Fin 16, r ≠ 7 → r ≠ 10 → q2.regs r = s.regs r := fun r h7 h10 =>
        (hq2_u r h10).trans (hq1_u r h7)
      have hout3_step : out3 (k + 1) = out3 k ++ piece3 k := by
        dsimp only [out3]; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      by_cases hodd : ew % 2 = 1
      · set u := xs[base]?.getD 0; set v := xs[base + 1]?.getD 0
        have huv_lt : u < N ∧ v < N := by
          have hmem : G.edges[k]'hk ∈ G.edges := List.getElem_mem hk
          have he := hG_ok _ hmem
          have hget : xs[base]?.getD 0 = (G.edges[k]'hk).1 ∧ xs[base + 1]?.getD 0 = (G.edges[k]'hk).2.1 := by
            have ⟨_, _, _, _, _, _, _, _, hge, _⟩ := natListToGridHeisInt?_eq_some hparse
            have hk' : k < G.edges.length := hk
            have h1 := congrArg (fun l => l[k]?) hge
            rw [List.getElem?_eq_getElem hk', List.getElem?_map,
              List.getElem?_eq_getElem (by rw [List.length_range]; exact hk'),
              List.getElem_range, Option.map_some, Option.some.injEq] at h1
            exact ⟨(congrArg Prod.fst h1).symm, (congrArg (fun p => p.2.1) h1).symm⟩
          rw [show u = (G.edges[k]'hk).1 from hget.1, show v = (G.edges[k]'hk).2.1 from hget.2]
          exact ⟨by omega, he.2⟩
        have hu_lt : 5 + 2 * u + 1 < outB := by clear * - huv_lt hxs_len; dsimp only [outB]; omega
        have hv_lt : 5 + 2 * v + 1 < outB := by clear * - huv_lt hxs_len; dsimp only [outB]; omega
        set exu := xs[5 + 2 * u]?.getD 0; set eyu := xs[5 + 2 * u + 1]?.getD 0
        set exv := xs[5 + 2 * v]?.getD 0; set eyv := xs[5 + 2 * v + 1]?.getD 0
        set t := orientTriApexEnc exu eyu exv eyv
        have hp3 : piece3 k = [t.1, t.2.1, t.2.2.1, t.2.2.2] := by
          dsimp only [piece3, ew, base, u, v, exu, eyu, exv, eyv, t] at hodd ⊢; simp [hodd]
        have ht_le : t.1 ≤ 2 ^ L + 6 ∧ t.2.1 ≤ 2 ^ L + 6 ∧ t.2.2.1 ≤ 2 ^ L + 6 ∧ t.2.2.2 ≤ 2 ^ L + 6 := by
          dsimp only [t, orientTriApexEnc]
          have h1 := hxs_getD_le (5 + 2 * u); have h2 := hxs_getD_le (5 + 2 * u + 1)
          have h3 := hxs_getD_le (5 + 2 * v); have h4 := hxs_getD_le (5 + 2 * v + 1)
          refine ⟨le_trans (encZAddNat_le _ _) ?_, le_trans (encZAddNat_le _ _) ?_,
            le_trans (encZAddNat_le _ _) ?_, le_trans (encZAddNat_le _ _) ?_⟩ <;>
            (split_ifs <;> omega)
        obtain ⟨q3, hq3_eq, _, hq3_m, hq3_s, hq3_u⟩ := exists_setReg q2 8 u
        obtain ⟨q4, hq4_eq, _, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 9 v
        obtain ⟨q5, hq5_eq, _, hq5_m, hq5_s, hq5_u⟩ := exists_setReg q4 7 exu
        obtain ⟨q6, hq6_eq, _, hq6_m, hq6_s, hq6_u⟩ := exists_setReg q5 15 eyu
        obtain ⟨q7, hq7_eq, _, hq7_m, hq7_s, hq7_u⟩ := exists_setReg q6 10 exv
        obtain ⟨q8, hq8_eq, _, hq8_m, hq8_s, hq8_u⟩ := exists_setReg q7 4 eyv
        have hb1 := imp_assign_step (dst := 8) (e := .load (.reg 7)) (V := V) (M := M) hq3_eq
          (by simp [RExpr.eval, hq2_r7, hq2_m, hmin base (by omega), u])
          (by simp only [RExpr.maxVal, RExpr.eval, hq2_r7, hq2_m, hmin base (by omega)]
              have hx := hxs_getD_le base; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hbase2_lt hlen_L hx hV_ge_base; dsimp only [base, outB] at hbase2_lt; omega))
        have hq3_r7 : q3.regs 7 = base := (hq3_u 7 (by decide)).trans hq2_r7
        have hb2 := imp_assign_step (dst := 9) (e := .load (.add (.reg 7) (.const 1))) (V := V) (M := M) hq4_eq
          (by simp [RExpr.eval, hq3_r7, hq3_m, hq2_m, hmin (base + 1) (by omega), v])
          (by simp only [RExpr.maxVal, RExpr.eval, hq3_r7, hq3_m, hq2_m, hmin (base + 1) (by omega)]
              have hx := hxs_getD_le (base + 1); (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hbase2_lt hlen_L hx hV_ge_base; dsimp only [base, outB] at hbase2_lt; omega))
        have hq4_r8 : q4.regs 8 = u := (hq4_u 8 (by decide)).trans hq3_s
        have hq4_m : q4.mem = s.mem := hq4_m.trans (hq3_m.trans hq2_m)
        have hb3 := imp_assign_step (dst := 7) (e := .load (.add (.const 5) (.mul (.const 2) (.reg 8)))) (V := V) (M := M) hq5_eq
          (by simp [RExpr.eval, hq4_r8, hq4_m, hmin (5 + 2 * u) (by omega), exu])
          (by simp only [RExpr.maxVal, RExpr.eval, hq4_r8, hq4_m, hmin (5 + 2 * u) (by omega)]
              have hx := hxs_getD_le (5 + 2 * u); (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hu_lt hlen_L hx hV_ge_base; dsimp only [outB] at hu_lt; omega))
        have hq5_r8 : q5.regs 8 = u := (hq5_u 8 (by decide)).trans hq4_r8
        have hb4 := imp_assign_step (dst := 15) (e := .load (.add (.const 6) (.mul (.const 2) (.reg 8)))) (V := V) (M := M) hq6_eq
          (by simp only [RExpr.eval, hq5_r8, hq5_m, hq4_m, show 6 + 2 * u = 5 + 2 * u + 1 by omega, hmin (5 + 2 * u + 1) hu_lt, eyu])
          (by simp only [RExpr.maxVal, RExpr.eval, hq5_r8, hq5_m, hq4_m, show 6 + 2 * u = 5 + 2 * u + 1 by omega, hmin (5 + 2 * u + 1) hu_lt]
              have hx := hxs_getD_le (5 + 2 * u + 1); (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hu_lt hlen_L hx hV_ge_base; dsimp only [outB] at hu_lt; omega))
        have hq6_r9 : q6.regs 9 = v := (hq6_u 9 (by decide)).trans ((hq5_u 9 (by decide)).trans hq4_s)
        have hq6_m : q6.mem = s.mem := hq6_m.trans (hq5_m.trans hq4_m)
        have hb5 := imp_assign_step (dst := 10) (e := .load (.add (.const 5) (.mul (.const 2) (.reg 9)))) (V := V) (M := M) hq7_eq
          (by simp [RExpr.eval, hq6_r9, hq6_m, hmin (5 + 2 * v) (by omega), exv])
          (by simp only [RExpr.maxVal, RExpr.eval, hq6_r9, hq6_m, hmin (5 + 2 * v) (by omega)]
              have hx := hxs_getD_le (5 + 2 * v); (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hv_lt hlen_L hx hV_ge_base; dsimp only [outB] at hv_lt; omega))
        have hq7_r9 : q7.regs 9 = v := (hq7_u 9 (by decide)).trans hq6_r9
        have hb6 := imp_assign_step (dst := 4) (e := .load (.add (.const 6) (.mul (.const 2) (.reg 9)))) (V := V) (M := M) hq8_eq
          (by simp only [RExpr.eval, hq7_r9, hq7_m, hq6_m, show 6 + 2 * v = 5 + 2 * v + 1 by omega, hmin (5 + 2 * v + 1) hv_lt, eyv])
          (by simp only [RExpr.maxVal, RExpr.eval, hq7_r9, hq7_m, hq6_m, show 6 + 2 * v = 5 + 2 * v + 1 by omega, hmin (5 + 2 * v + 1) hv_lt]
              have hx := hxs_getD_le (5 + 2 * v + 1); (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hv_lt hlen_L hx hV_ge_base; dsimp only [outB] at hv_lt; omega))
        have hq8_m : q8.mem = s.mem := hq8_m.trans (hq7_m.trans hq6_m)
        have hq8_r7 : q8.regs 7 = exu := (hq8_u 7 (by decide)).trans ((hq7_u 7 (by decide)).trans ((hq6_u 7 (by decide)).trans hq5_s))
        have hq8_r15 : q8.regs 15 = eyu := (hq8_u 15 (by decide)).trans ((hq7_u 15 (by decide)).trans hq6_s)
        have hq8_r10 : q8.regs 10 = exv := (hq8_u 10 (by decide)).trans hq7_s
        have hq8_pres : ∀ r : Fin 16, r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 6 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 → q8.regs r = s.regs r := fun r hr =>
          (hq8_u r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
          ((hq7_u r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
          ((hq6_u r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
          ((hq5_u r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
          ((hq4_u r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
          ((hq3_u r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
          (hq2_pres r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
            (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)))))))
        obtain ⟨q9, h9_run, hq9_m, hq9_r8, hq9_r9, hq9_r4, hq9_r10, hq9_pres⟩ :=
          orientTriApexBImp_run hq8_r7 hq8_r15 hq8_r10 hq8_s
            (hxs_getD_le (5 + 2 * u)) (hxs_getD_le (5 + 2 * u + 1))
            (hxs_getD_le (5 + 2 * v)) (hxs_getD_le (5 + 2 * v + 1)) hV_ge_base
        have hq9_r13 : q9.regs 13 = outB := (hq9_pres 13 (by decide)).trans ((hq8_pres 13 (by decide)).trans hr13)
        set pos := (out3 k).length
        have hpos_b : pos ≤ 4 + 2 * N + 4 * k := hout3_len_le k (by omega)
        have hpos_M : outB + pos + 3 < M := by clear * - hpos_b hlen_L hNE_le hk hM_ge; dsimp only [outB]; omega
        have hq9_r14 : q9.regs 14 = pos := (hq9_pres 14 (by decide)).trans ((hq8_pres 14 (by decide)).trans hr14)
        obtain ⟨m1, hm1_eq, _, hm1_r, hm1_m⟩ := exists_setMem q9 (outB + pos) t.1
        obtain ⟨m2, hm2_eq, _, hm2_r, hm2_m⟩ := exists_setMem m1 (outB + pos + 1) t.2.1
        obtain ⟨m3, hm3_eq, _, hm3_r, hm3_m⟩ := exists_setMem m2 (outB + pos + 2) t.2.2.1
        obtain ⟨m4, hm4_eq, _, hm4_r, hm4_m⟩ := exists_setMem m3 (outB + pos + 3) t.2.2.2
        obtain ⟨m5, hm5_eq, _, hm5_m, hm5_s, hm5_u⟩ := exists_setReg m4 14 (pos + 4)
        have hst1 := imp_store_step (a := .add (.reg 13) (.reg 14)) (v := .reg 8) (V := V) (M := M) hm1_eq
          (by simp [RExpr.eval, hq9_r13, hq9_r14]) (by simp [RExpr.eval, hq9_r8, t])
          (by simp only [RExpr.maxVal, RExpr.eval, hq9_r13, hq9_r14]; dsimp only [outB]; (repeat' apply max_le); all_goals (clear * - hpos_b hlen_L hNE_le hk hV_ge_base; omega))
          (by simp [RExpr.maxVal, hq9_r8]; change t.1 ≤ V; clear * - ht_le hV_ge_base; omega) (by clear * - hpos_M; omega)
        have hst2 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 1)) (v := .reg 9) (V := V) (M := M) hm2_eq
          (by simp [RExpr.eval, hm1_r, hq9_r13, hq9_r14]) (by simp [RExpr.eval, hm1_r, hq9_r9, t])
          (by simp only [RExpr.maxVal, RExpr.eval, hm1_r, hq9_r13, hq9_r14]; dsimp only [outB]; (repeat' apply max_le); all_goals (clear * - hpos_b hlen_L hNE_le hk hV_ge_base; omega))
          (by simp [RExpr.maxVal, hm1_r, hq9_r9]; change t.2.1 ≤ V; clear * - ht_le hV_ge_base; omega) (by clear * - hpos_M; omega)
        have hst3 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 2)) (v := .reg 4) (V := V) (M := M) hm3_eq
          (by simp [RExpr.eval, hm2_r, hm1_r, hq9_r13, hq9_r14]) (by simp [RExpr.eval, hm2_r, hm1_r, hq9_r4, t])
          (by simp only [RExpr.maxVal, RExpr.eval, hm2_r, hm1_r, hq9_r13, hq9_r14]; dsimp only [outB]; (repeat' apply max_le); all_goals (clear * - hpos_b hlen_L hNE_le hk hV_ge_base; omega))
          (by simp [RExpr.maxVal, hm2_r, hm1_r, hq9_r4]; change t.2.2.1 ≤ V; clear * - ht_le hV_ge_base; omega) (by clear * - hpos_M; omega)
        have hst4 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 3)) (v := .reg 10) (V := V) (M := M) hm4_eq
          (by simp [RExpr.eval, hm3_r, hm2_r, hm1_r, hq9_r13, hq9_r14]) (by simp [RExpr.eval, hm3_r, hm2_r, hm1_r, hq9_r10, t])
          (by simp only [RExpr.maxVal, RExpr.eval, hm3_r, hm2_r, hm1_r, hq9_r13, hq9_r14]; dsimp only [outB]; (repeat' apply max_le); all_goals (clear * - hpos_b hlen_L hNE_le hk hV_ge_base; omega))
          (by simp [RExpr.maxVal, hm3_r, hm2_r, hm1_r, hq9_r10]; change t.2.2.2 ≤ V; clear * - ht_le hV_ge_base; omega) hpos_M
        have hb7 := imp_assign_step (dst := 14) (e := .add (.reg 14) (.const 4)) (V := V) (M := M) hm5_eq
          (by simp [RExpr.eval, hm4_r, hm3_r, hm2_r, hm1_r, hq9_r14])
          (by simp only [RExpr.maxVal, RExpr.eval, hm4_r, hm3_r, hm2_r, hm1_r, hq9_r14]; (repeat' apply max_le); all_goals (clear * - hpos_b hNE_le hk hV_ge_base; omega))
        have hbr := BImp.Run.ifNz_true (c := .mod (.reg 10) (.const 2)) (e := .skip)
          (by simp [RExpr.eval, hq2_s, hodd])
          (by simp only [RExpr.maxVal, RExpr.eval, hq2_s]; (repeat' apply max_le); all_goals (clear * - hew_le hV_ge_base; omega))
          (hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq (hb6.seq (h9_run.seq (hst1.seq (hst2.seq (hst3.seq (hst4.seq (hb7.seq (BImp.Run.skip _ V M)))))))))))))
        have hm5_mem : m5.mem = memWrite (memWrite (memWrite (memWrite s.mem (outB + pos) t.1) (outB + pos + 1) t.2.1) (outB + pos + 2) t.2.2.1) (outB + pos + 3) t.2.2.2 :=
          hm5_m.trans (hm4_m.trans (by rw [hm3_m, hm2_m, hm1_m, hq9_m, hq8_m]))
        refine ⟨m5, (ha1.seq (ha2.seq (hbr.seq (BImp.Run.skip _ V M)))).mono (by clear * -; simp [RExpr.steps]) le_rfl le_rfl,
          fun j hj => by
            rw [ImpState.setReg_mem, hm5_mem,
              memRead_memWrite_ne _ (show j ≠ outB + pos + 3 by omega),
              memRead_memWrite_ne _ (show j ≠ outB + pos + 2 by omega),
              memRead_memWrite_ne _ (show j ≠ outB + pos + 1 by omega),
              memRead_memWrite_ne _ (show j ≠ outB + pos by omega)]
            exact hmin j hj,
          fun j hj => by
            rw [ImpState.setReg_mem, hm5_mem, hout3_step, hp3]
            rw [hout3_step, hp3, List.length_append] at hj
            by_cases hj_old : j < pos
            · rw [List.getElem?_append_left hj_old,
                memRead_memWrite_ne _ (show outB + j ≠ outB + pos + 3 by omega),
                memRead_memWrite_ne _ (show outB + j ≠ outB + pos + 2 by omega),
                memRead_memWrite_ne _ (show outB + j ≠ outB + pos + 1 by omega),
                memRead_memWrite_ne _ (show outB + j ≠ outB + pos by omega)]
              exact hmout j hj_old
            · rw [List.getElem?_append_right (by omega)]
              have h03 : j = pos ∨ j = pos + 1 ∨ j = pos + 2 ∨ j = pos + 3 := by simp at hj; omega
              rcases h03 with rfl | rfl | rfl | rfl
              · rw [memRead_memWrite_ne _ (show outB + pos ≠ outB + pos + 3 by omega),
                  memRead_memWrite_ne _ (show outB + pos ≠ outB + pos + 2 by omega),
                  memRead_memWrite_ne _ (show outB + pos ≠ outB + pos + 1 by omega), memRead_memWrite_self]; simp [pos]
              · rw [show outB + (pos + 1) = outB + pos + 1 by omega,
                  memRead_memWrite_ne _ (show outB + pos + 1 ≠ outB + pos + 3 by omega),
                  memRead_memWrite_ne _ (show outB + pos + 1 ≠ outB + pos + 2 by omega), memRead_memWrite_self]; simp [pos]
              · rw [show outB + (pos + 2) = outB + pos + 2 by omega,
                  memRead_memWrite_ne _ (show outB + pos + 2 ≠ outB + pos + 3 by omega), memRead_memWrite_self]; simp [pos]
              · rw [show outB + (pos + 3) = outB + pos + 3 by omega, memRead_memWrite_self]; simp [pos],
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (2 : Fin 16) ≠ 5)]; exact (hm5_u 2 (by decide)).trans (by rw [hm4_r, hm3_r, hm2_r, hm1_r]; exact (hq9_pres 2 (by decide)).trans ((hq8_pres 2 (by decide)).trans hr2)),
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (3 : Fin 16) ≠ 5)]; exact (hm5_u 3 (by decide)).trans (by rw [hm4_r, hm3_r, hm2_r, hm1_r]; exact (hq9_pres 3 (by decide)).trans ((hq8_pres 3 (by decide)).trans hr3)),
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (11 : Fin 16) ≠ 5)]; exact (hm5_u 11 (by decide)).trans (by rw [hm4_r, hm3_r, hm2_r, hm1_r]; exact (hq9_pres 11 (by decide)).trans ((hq8_pres 11 (by decide)).trans hr11)),
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 5)]; exact (hm5_u 13 (by decide)).trans (by rw [hm4_r, hm3_r, hm2_r, hm1_r]; exact hq9_r13),
          by simp [ImpState.setReg],
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 5), hm5_s, hout3_step, hp3, List.length_append]; simp [pos]⟩
      · have hev : ew % 2 = 0 := by omega
        have hp3 : piece3 k = [] := by dsimp only [piece3, ew, base] at hev ⊢; simp [hev]
        have hbr := BImp.Run.ifNz_false (c := .mod (.reg 10) (.const 2))
          (t := bSeq [
            .assign 8 (.load (.reg 7)), .assign 9 (.load (.add (.reg 7) (.const 1))),
            .assign 7 (.load (.add (.const 5) (.mul (.const 2) (.reg 8)))),
            .assign 15 (.load (.add (.const 6) (.mul (.const 2) (.reg 8)))),
            .assign 10 (.load (.add (.const 5) (.mul (.const 2) (.reg 9)))),
            .assign 4 (.load (.add (.const 6) (.mul (.const 2) (.reg 9)))),
            orientTriApexBImp,
            .store (.add (.reg 13) (.reg 14)) (.reg 8),
            .store (.add (.add (.reg 13) (.reg 14)) (.const 1)) (.reg 9),
            .store (.add (.add (.reg 13) (.reg 14)) (.const 2)) (.reg 4),
            .store (.add (.add (.reg 13) (.reg 14)) (.const 3)) (.reg 10),
            .assign 14 (.add (.reg 14) (.const 4))])
          (by simp [RExpr.eval, hq2_s, hev])
          (by simp only [RExpr.maxVal, RExpr.eval, hq2_s]; (repeat' apply max_le); all_goals (clear * - hew_le hV_ge_base; omega))
          (BImp.Run.skip q2 V M)
        refine ⟨q2, (ha1.seq (ha2.seq (hbr.seq (BImp.Run.skip _ V M)))).mono (by clear * -; simp [RExpr.steps]) le_rfl le_rfl,
          fun j hj => by rw [ImpState.setReg_mem, hq2_m]; exact hmin j hj,
          fun j hj => by rw [hout3_step, hp3, List.append_nil] at hj ⊢; rw [ImpState.setReg_mem, hq2_m]; exact hmout j hj,
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (2 : Fin 16) ≠ 5)]; exact (hq2_pres 2 (by decide) (by decide)).trans hr2,
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (3 : Fin 16) ≠ 5)]; exact (hq2_pres 3 (by decide) (by decide)).trans hr3,
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (11 : Fin 16) ≠ 5)]; exact (hq2_pres 11 (by decide) (by decide)).trans hr11,
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 5)]; exact (hq2_pres 13 (by decide) (by decide)).trans hr13,
          by simp [ImpState.setReg],
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 5), hout3_step, hp3, List.append_nil]; exact (hq2_pres 14 (by decide) (by decide)).trans hr14⟩)
  exact ⟨sL3, hsL3_run.mono (by simp [RExpr.steps]; omega) le_rfl le_rfl, hsL3_inv.1, hsL3_inv.2.1, hsL3_inv.2.2.1, hsL3_inv.2.2.2.1,
    hsL3_inv.2.2.2.2.1, hsL3_inv.2.2.2.2.2.1, hsL3_inv.2.2.2.2.2.2.2⟩

lemma negSubPass4BImp_run {xs pref3 : List ℕ} {G : GridHeisInt} {s0 L V M : ℕ} {sL3 : ImpState}
    (hparse : natListToGridHeisInt? xs = some G)
    (hlen_L : xs.length ≤ L) (hxs_getD_le : ∀ (j : ℕ), xs[j]?.getD 0 ≤ 2 ^ L)
    (hV_ge_base : 20 * L + 20 * 2 ^ L + 100 ≤ V)
    (hM_ge : 16 * L + 10 ≤ M)
    (hpref3_len : pref3.length ≤ 4 + 2 * G.N + 4 * G.edges.length)
    (hmem_in : ∀ j < xs.length, memRead sL3.mem j = xs[j]?.getD 0)
    (hmem_p3 : ∀ j < pref3.length, memRead sL3.mem (xs.length + j) = pref3[j]?.getD 0)
    (hs_r2 : sL3.regs 2 = G.N) (hs_r3 : sL3.regs 3 = G.edges.length)
    (hs_r11 : sL3.regs 11 = s0) (hs_r13 : sL3.regs 13 = xs.length) (hs_r14 : sL3.regs 14 = pref3.length) :
    let posWeights := (List.range G.edges.length).flatMap fun j =>
      let base := 5 + 2 * G.N + 3 * j
      let ew := xs[base + 2]?.getD 0
      if ew % 2 == 0 && ew != 0 then [xs[base]?.getD 0, xs[base + 1]?.getD 0, 4 * (ew / 2)] else []
    let pref4 := pref3 ++ posWeights
    ∃ sL4 : ImpState,
      negSubPass4BImp.Run sL3 sL4 (G.edges.length * (65 + 10) + 10) V M ∧
      (∀ j < xs.length, memRead sL4.mem j = xs[j]?.getD 0) ∧
      (∀ j < pref4.length, memRead sL4.mem (xs.length + j) = pref4[j]?.getD 0) ∧
      sL4.regs 2 = G.N ∧ sL4.regs 3 = G.edges.length ∧
      sL4.regs 11 = s0 ∧ sL4.regs 13 = xs.length ∧ sL4.regs 14 = pref4.length := by
  obtain ⟨_, hxs_len, _, _, _, _, _, _, _, _⟩ := natListToGridHeisInt?_eq_some hparse
  set N := G.N; set E := G.edges.length; set outB := xs.length
  have hNE_le : 5 + 2 * N + 3 * E ≤ L := by clear * - hxs_len hlen_L; omega
  let piece4 (j : ℕ) : List ℕ :=
    let base := 5 + 2 * N + 3 * j
    let ew := xs[base + 2]?.getD 0
    if ew % 2 == 0 && ew != 0 then [xs[base]?.getD 0, xs[base + 1]?.getD 0, 4 * (ew / 2)] else []
  let out4 (k : ℕ) : List ℕ := pref3 ++ (List.range k).flatMap piece4
  have hout4_len_le : ∀ k ≤ E, (out4 k).length ≤ 4 + 2 * N + 4 * E + 3 * k := fun k _ => by
    dsimp only [out4]; rw [List.length_append, List.length_flatMap]
    have hgen : ∀ n, ((List.range n).map (fun j => (piece4 j).length)).sum ≤ 3 * n := fun n => by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hp : (piece4 m).length ≤ 3 := by dsimp only [piece4]; split_ifs <;> simp
        omega
    have := hgen k; omega
  let Inv4 (k : ℕ) (s : ImpState) : Prop :=
    (∀ j < outB, memRead s.mem j = xs[j]?.getD 0) ∧
    (∀ j < (out4 k).length, memRead s.mem (outB + j) = (out4 k)[j]?.getD 0) ∧
    s.regs 2 = N ∧ s.regs 3 = E ∧ s.regs 11 = s0 ∧ s.regs 13 = outB ∧ s.regs 5 = k ∧ s.regs 14 = (out4 k).length
  obtain ⟨sL4, hsL4_inv, hsL4_run⟩ := BImp.Run.forLoop (i := 5) (limReg := 6) (lim := .reg 3)
    (body := bSeq [
      .assign 7 (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))),
      .assign 10 (.load (.add (.reg 7) (.const 2))),
      .ifNz (.mod (.reg 10) (.const 2)) .skip
        (.ifNz (.reg 10) (bSeq [
          .assign 8 (.load (.reg 7)),
          .assign 9 (.load (.add (.reg 7) (.const 1))),
          .store (.add (.reg 13) (.reg 14)) (.reg 8),
          .store (.add (.add (.reg 13) (.reg 14)) (.const 1)) (.reg 9),
          .store (.add (.add (.reg 13) (.reg 14)) (.const 2)) (.mul (.const 4) (.div (.reg 10) (.const 2))),
          .assign 14 (.add (.reg 14) (.const 3))
        ]) .skip)])
    (s := sL3) (N := E) (K := 65) (V := V) (M := M) Inv4
    (by simp [RExpr.eval, hs_r3]) (by simp [RExpr.maxVal, hs_r3]; clear * - hNE_le hV_ge_base; omega)
    (by clear * - hNE_le hV_ge_base; omega)
    (by refine ⟨hmem_in, fun j hj => by simpa [out4] using hmem_p3 j (by simpa [out4] using hj),
          by simp [ImpState.setReg, hs_r2], by simp [ImpState.setReg, hs_r3],
          by simp [ImpState.setReg, hs_r11], by simp [ImpState.setReg, hs_r13],
          by simp [ImpState.setReg], by simp [ImpState.setReg, out4, hs_r14]⟩)
    (fun k hk s hinv => by
      rcases hinv with ⟨hmin, hmout, hr2, hr3, hr11, hr13, hr5, hr14⟩
      set base := 5 + 2 * N + 3 * k
      have hbase2_lt : base + 2 < outB := by clear * - hxs_len hk; dsimp only [base, outB]; omega
      set ew := xs[base + 2]?.getD 0
      have hew_le : ew ≤ 2 ^ L := hxs_getD_le (base + 2)
      obtain ⟨q1, hq1_eq, _, hq1_m, hq1_s, hq1_u⟩ := exists_setReg s 7 base
      obtain ⟨q2, hq2_eq, _, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 10 ew
      have ha1 := imp_assign_step (dst := 7) (e := .add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))) (V := V) (M := M) hq1_eq
        (by simp [RExpr.eval, hr2, hr5, base]; omega)
        (by simp only [RExpr.maxVal, RExpr.eval, hr2, hr5]; (repeat' apply max_le); all_goals (clear * - hbase2_lt hlen_L hV_ge_base; dsimp only [base, outB] at hbase2_lt; omega))
      have ha2 := imp_assign_step (dst := 10) (e := .load (.add (.reg 7) (.const 2))) (V := V) (M := M) hq2_eq
        (by simp [RExpr.eval, hq1_s, hq1_m, hmin (base + 2) hbase2_lt, ew])
        (by simp only [RExpr.maxVal, RExpr.eval, hq1_s, hq1_m, hmin (base + 2) hbase2_lt]
            (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hbase2_lt hlen_L hew_le hV_ge_base; dsimp only [base, outB] at hbase2_lt; omega))
      have hq2_m : q2.mem = s.mem := hq2_m.trans hq1_m
      have hq2_r7 : q2.regs 7 = base := (hq2_u 7 (by decide)).trans hq1_s
      have hq2_pres : ∀ r : Fin 16, r ≠ 7 → r ≠ 10 → q2.regs r = s.regs r := fun r h7 h10 =>
        (hq2_u r h10).trans (hq1_u r h7)
      have hout4_step : out4 (k + 1) = out4 k ++ piece4 k := by
        dsimp only [out4]; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      by_cases hodd : ew % 2 = 1
      · have hp4 : piece4 k = [] := by dsimp only [piece4, ew, base] at hodd ⊢; simp [hodd]
        have hbr := BImp.Run.ifNz_true (c := .mod (.reg 10) (.const 2))
          (e := .ifNz (.reg 10) (bSeq [
            .assign 8 (.load (.reg 7)), .assign 9 (.load (.add (.reg 7) (.const 1))),
            .store (.add (.reg 13) (.reg 14)) (.reg 8),
            .store (.add (.add (.reg 13) (.reg 14)) (.const 1)) (.reg 9),
            .store (.add (.add (.reg 13) (.reg 14)) (.const 2)) (.mul (.const 4) (.div (.reg 10) (.const 2))),
            .assign 14 (.add (.reg 14) (.const 3))]) .skip)
          (by simp [RExpr.eval, hq2_s, hodd])
          (by simp only [RExpr.maxVal, RExpr.eval, hq2_s]; (repeat' apply max_le); all_goals (clear * - hew_le hV_ge_base; omega))
          (BImp.Run.skip q2 V M)
        refine ⟨q2, (ha1.seq (ha2.seq (hbr.seq (BImp.Run.skip _ V M)))).mono (by clear * -; simp [RExpr.steps]) le_rfl le_rfl,
          fun j hj => by rw [ImpState.setReg_mem, hq2_m]; exact hmin j hj,
          fun j hj => by rw [hout4_step, hp4, List.append_nil] at hj ⊢; rw [ImpState.setReg_mem, hq2_m]; exact hmout j hj,
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (2 : Fin 16) ≠ 5)]; exact (hq2_pres 2 (by decide) (by decide)).trans hr2,
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (3 : Fin 16) ≠ 5)]; exact (hq2_pres 3 (by decide) (by decide)).trans hr3,
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (11 : Fin 16) ≠ 5)]; exact (hq2_pres 11 (by decide) (by decide)).trans hr11,
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 5)]; exact (hq2_pres 13 (by decide) (by decide)).trans hr13,
          by simp [ImpState.setReg],
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 5), hout4_step, hp4, List.append_nil]; exact (hq2_pres 14 (by decide) (by decide)).trans hr14⟩
      · have hev : ew % 2 = 0 := by omega
        by_cases hew0 : ew = 0
        · have hp4 : piece4 k = [] := by dsimp only [piece4, ew, base] at hew0 ⊢; simp [hew0]
          have hbr_in := BImp.Run.ifNz_false (c := .reg 10)
            (t := bSeq [
              .assign 8 (.load (.reg 7)), .assign 9 (.load (.add (.reg 7) (.const 1))),
              .store (.add (.reg 13) (.reg 14)) (.reg 8),
              .store (.add (.add (.reg 13) (.reg 14)) (.const 1)) (.reg 9),
              .store (.add (.add (.reg 13) (.reg 14)) (.const 2)) (.mul (.const 4) (.div (.reg 10) (.const 2))),
              .assign 14 (.add (.reg 14) (.const 3))])
            (by simp [RExpr.eval, hq2_s, hew0]) (by simp [RExpr.maxVal, hq2_s, hew0]) (BImp.Run.skip q2 V M)
          have hbr := BImp.Run.ifNz_false (c := .mod (.reg 10) (.const 2)) (t := .skip)
            (by simp [RExpr.eval, hq2_s, hev])
            (by simp only [RExpr.maxVal, RExpr.eval, hq2_s]; (repeat' apply max_le); all_goals (clear * - hew_le hV_ge_base; omega))
            hbr_in
          refine ⟨q2, (ha1.seq (ha2.seq (hbr.seq (BImp.Run.skip _ V M)))).mono (by clear * -; simp [RExpr.steps]) le_rfl le_rfl,
            fun j hj => by rw [ImpState.setReg_mem, hq2_m]; exact hmin j hj,
            fun j hj => by rw [hout4_step, hp4, List.append_nil] at hj ⊢; rw [ImpState.setReg_mem, hq2_m]; exact hmout j hj,
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (2 : Fin 16) ≠ 5)]; exact (hq2_pres 2 (by decide) (by decide)).trans hr2,
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (3 : Fin 16) ≠ 5)]; exact (hq2_pres 3 (by decide) (by decide)).trans hr3,
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (11 : Fin 16) ≠ 5)]; exact (hq2_pres 11 (by decide) (by decide)).trans hr11,
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 5)]; exact (hq2_pres 13 (by decide) (by decide)).trans hr13,
            by simp [ImpState.setReg],
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 5), hout4_step, hp4, List.append_nil]; exact (hq2_pres 14 (by decide) (by decide)).trans hr14⟩
        · have hp4 : piece4 k = [xs[base]?.getD 0, xs[base + 1]?.getD 0, 4 * (ew / 2)] := by
            dsimp only [piece4, ew, base] at hev hew0 ⊢; simp [hev, hew0]
          set pos := (out4 k).length
          have hpos_b : pos ≤ 4 + 2 * N + 4 * E + 3 * k := hout4_len_le k (by omega)
          have hpos_M : outB + pos + 2 < M := by clear * - hpos_b hlen_L hNE_le hk hM_ge; dsimp only [outB]; omega
          obtain ⟨q3, hq3_eq, _, hq3_m, hq3_s, hq3_u⟩ := exists_setReg q2 8 (xs[base]?.getD 0)
          obtain ⟨q4, hq4_eq, _, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 9 (xs[base + 1]?.getD 0)
          obtain ⟨m1, hm1_eq, _, hm1_r, hm1_m⟩ := exists_setMem q4 (outB + pos) (xs[base]?.getD 0)
          obtain ⟨m2, hm2_eq, _, hm2_r, hm2_m⟩ := exists_setMem m1 (outB + pos + 1) (xs[base + 1]?.getD 0)
          obtain ⟨m3, hm3_eq, _, hm3_r, hm3_m⟩ := exists_setMem m2 (outB + pos + 2) (4 * (ew / 2))
          obtain ⟨m4, hm4_eq, _, hm4_m, hm4_s, hm4_u⟩ := exists_setReg m3 14 (pos + 3)
          have hb1 := imp_assign_step (dst := 8) (e := .load (.reg 7)) (V := V) (M := M) hq3_eq
            (by simp [RExpr.eval, hq2_r7, hq2_m, hmin base (by omega)])
            (by simp only [RExpr.maxVal, RExpr.eval, hq2_r7, hq2_m, hmin base (by omega)]
                have hx := hxs_getD_le base; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hbase2_lt hlen_L hx hV_ge_base; dsimp only [base, outB] at hbase2_lt; omega))
          have hq3_r7 : q3.regs 7 = base := (hq3_u 7 (by decide)).trans hq2_r7
          have hb2 := imp_assign_step (dst := 9) (e := .load (.add (.reg 7) (.const 1))) (V := V) (M := M) hq4_eq
            (by simp [RExpr.eval, hq3_r7, hq3_m, hq2_m, hmin (base + 1) (by omega)])
            (by simp only [RExpr.maxVal, RExpr.eval, hq3_r7, hq3_m, hq2_m, hmin (base + 1) (by omega)]
                have hx := hxs_getD_le (base + 1); (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hbase2_lt hlen_L hx hV_ge_base; dsimp only [base, outB] at hbase2_lt; omega))
          have hq4_pres : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → q4.regs r = s.regs r := fun r h7 h8 h9 h10 =>
            (hq4_u r h9).trans ((hq3_u r h8).trans (hq2_pres r h7 h10))
          have hq4_r13 : q4.regs 13 = outB := (hq4_pres 13 (by decide) (by decide) (by decide) (by decide)).trans hr13
          have hq4_r14 : q4.regs 14 = pos := (hq4_pres 14 (by decide) (by decide) (by decide) (by decide)).trans hr14
          have hq4_r8 : q4.regs 8 = xs[base]?.getD 0 := (hq4_u 8 (by decide)).trans hq3_s
          have hq4_r10 : q4.regs 10 = ew := (hq4_u 10 (by decide)).trans ((hq3_u 10 (by decide)).trans hq2_s)
          have hst1 := imp_store_step (a := .add (.reg 13) (.reg 14)) (v := .reg 8) (V := V) (M := M) hm1_eq
            (by simp [RExpr.eval, hq4_r13, hq4_r14]) (by simp [RExpr.eval, hq4_r8])
            (by simp only [RExpr.maxVal, RExpr.eval, hq4_r13, hq4_r14]; dsimp only [outB]; (repeat' apply max_le); all_goals (clear * - hpos_b hlen_L hNE_le hk hV_ge_base; omega))
            (by simp [RExpr.maxVal, hq4_r8]; have hx := hxs_getD_le base; clear * - hx hV_ge_base; omega) (by clear * - hpos_M; omega)
          have hst2 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 1)) (v := .reg 9) (V := V) (M := M) hm2_eq
            (by simp [RExpr.eval, hm1_r, hq4_r13, hq4_r14]) (by simp [RExpr.eval, hm1_r, hq4_s])
            (by simp only [RExpr.maxVal, RExpr.eval, hm1_r, hq4_r13, hq4_r14]; dsimp only [outB]; (repeat' apply max_le); all_goals (clear * - hpos_b hlen_L hNE_le hk hV_ge_base; omega))
            (by simp [RExpr.maxVal, hm1_r, hq4_s]; have hx := hxs_getD_le (base + 1); clear * - hx hV_ge_base; omega) (by clear * - hpos_M; omega)
          have hst3 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 2)) (v := .mul (.const 4) (.div (.reg 10) (.const 2))) (V := V) (M := M) hm3_eq
            (by simp [RExpr.eval, hm2_r, hm1_r, hq4_r13, hq4_r14]) (by simp [RExpr.eval, hm2_r, hm1_r, hq4_r10])
            (by simp only [RExpr.maxVal, RExpr.eval, hm2_r, hm1_r, hq4_r13, hq4_r14]; dsimp only [outB]; (repeat' apply max_le); all_goals (clear * - hpos_b hlen_L hNE_le hk hV_ge_base; omega))
            (by simp only [RExpr.maxVal, RExpr.eval, hm2_r, hm1_r, hq4_r10]; (repeat' apply max_le); all_goals (clear * - hew_le hV_ge_base; omega)) hpos_M
          have hb3 := imp_assign_step (dst := 14) (e := .add (.reg 14) (.const 3)) (V := V) (M := M) hm4_eq
            (by simp [RExpr.eval, hm3_r, hm2_r, hm1_r, hq4_r14])
            (by simp only [RExpr.maxVal, RExpr.eval, hm3_r, hm2_r, hm1_r, hq4_r14]; (repeat' apply max_le); all_goals (clear * - hpos_b hNE_le hk hV_ge_base; omega))
          have hbr_in := BImp.Run.ifNz_true (c := .reg 10) (e := .skip)
            (by simp [RExpr.eval, hq2_s, hew0]) (by simp [RExpr.maxVal, hq2_s]; clear * - hew_le hV_ge_base; omega)
            (hb1.seq (hb2.seq (hst1.seq (hst2.seq (hst3.seq (hb3.seq (BImp.Run.skip _ V M)))))))
          have hbr := BImp.Run.ifNz_false (c := .mod (.reg 10) (.const 2)) (t := .skip)
            (by simp [RExpr.eval, hq2_s, hev])
            (by simp only [RExpr.maxVal, RExpr.eval, hq2_s]; (repeat' apply max_le); all_goals (clear * - hew_le hV_ge_base; omega))
            hbr_in
          have hm4_mem : m4.mem = memWrite (memWrite (memWrite s.mem (outB + pos) (xs[base]?.getD 0)) (outB + pos + 1) (xs[base + 1]?.getD 0)) (outB + pos + 2) (4 * (ew / 2)) :=
            hm4_m.trans (hm3_m.trans (by rw [hm2_m, hm1_m, hq4_m, hq3_m, hq2_m]))
          refine ⟨m4, (ha1.seq (ha2.seq (hbr.seq (BImp.Run.skip _ V M)))).mono (by clear * -; simp [RExpr.steps]) le_rfl le_rfl,
            fun j hj => by
              rw [ImpState.setReg_mem, hm4_mem,
                memRead_memWrite_ne _ (show j ≠ outB + pos + 2 by omega),
                memRead_memWrite_ne _ (show j ≠ outB + pos + 1 by omega),
                memRead_memWrite_ne _ (show j ≠ outB + pos by omega)]
              exact hmin j hj,
            fun j hj => by
              rw [ImpState.setReg_mem, hm4_mem, hout4_step, hp4]
              rw [hout4_step, hp4, List.length_append] at hj
              by_cases hj_old : j < pos
              · rw [List.getElem?_append_left hj_old,
                  memRead_memWrite_ne _ (show outB + j ≠ outB + pos + 2 by omega),
                  memRead_memWrite_ne _ (show outB + j ≠ outB + pos + 1 by omega),
                  memRead_memWrite_ne _ (show outB + j ≠ outB + pos by omega)]
                exact hmout j hj_old
              · rw [List.getElem?_append_right (by omega)]
                have h02 : j = pos ∨ j = pos + 1 ∨ j = pos + 2 := by simp at hj; omega
                rcases h02 with rfl | rfl | rfl
                · rw [memRead_memWrite_ne _ (show outB + pos ≠ outB + pos + 2 by omega),
                    memRead_memWrite_ne _ (show outB + pos ≠ outB + pos + 1 by omega), memRead_memWrite_self]; simp [pos]
                · rw [show outB + (pos + 1) = outB + pos + 1 by omega,
                    memRead_memWrite_ne _ (show outB + pos + 1 ≠ outB + pos + 2 by omega), memRead_memWrite_self]; simp [pos]
                · rw [show outB + (pos + 2) = outB + pos + 2 by omega, memRead_memWrite_self]; simp [pos],
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (2 : Fin 16) ≠ 5)]; exact (hm4_u 2 (by decide)).trans (by rw [hm3_r, hm2_r, hm1_r]; exact (hq4_pres 2 (by decide) (by decide) (by decide) (by decide)).trans hr2),
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (3 : Fin 16) ≠ 5)]; exact (hm4_u 3 (by decide)).trans (by rw [hm3_r, hm2_r, hm1_r]; exact (hq4_pres 3 (by decide) (by decide) (by decide) (by decide)).trans hr3),
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (11 : Fin 16) ≠ 5)]; exact (hm4_u 11 (by decide)).trans (by rw [hm3_r, hm2_r, hm1_r]; exact (hq4_pres 11 (by decide) (by decide) (by decide) (by decide)).trans hr11),
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 5)]; exact (hm4_u 13 (by decide)).trans (by rw [hm3_r, hm2_r, hm1_r]; exact hq4_r13),
            by simp [ImpState.setReg],
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 5), hm4_s, hout4_step, hp4, List.length_append]; simp [pos]⟩)
  exact ⟨sL4, hsL4_run.mono (by simp [RExpr.steps]; omega) le_rfl le_rfl, hsL4_inv.1, hsL4_inv.2.1, hsL4_inv.2.2.1, hsL4_inv.2.2.2.1,
    hsL4_inv.2.2.2.2.1, hsL4_inv.2.2.2.2.2.1, hsL4_inv.2.2.2.2.2.2.2⟩

lemma negSubPass5BImp_run {xs pref4 : List ℕ} {G : GridHeisInt} {s0 L V M : ℕ} {p5d : ImpState}
    (hparse : natListToGridHeisInt? xs = some G)
    (hlen_L : xs.length ≤ L) (hxs_getD_le : ∀ (j : ℕ), xs[j]?.getD 0 ≤ 2 ^ L)
    (hV_ge_base : 20 * L + 20 * 2 ^ L + 100 ≤ V)
    (hV_big : 100 * (s0 * s0 * (G.edges.length + 1)) + 100 * (s0 * 2 ^ L) + 100 * (L + 1) * 2 ^ (2 * L) + 1000 ≤ V)
    (hs0_le_s0sq : s0 ≤ s0 * s0) (hs0sq_le_E : s0 * s0 ≤ s0 * s0 * (G.edges.length + 1))
    (hM_ge : 16 * L + 10 ≤ M)
    (hpref4_len : pref4.length ≤ 4 + 2 * G.N + 7 * G.edges.length)
    (hmem_in : ∀ j < xs.length, memRead p5d.mem j = xs[j]?.getD 0)
    (hmem_p4 : ∀ j < pref4.length, memRead p5d.mem (xs.length + j) = pref4[j]?.getD 0)
    (hp_r2 : p5d.regs 2 = G.N) (hp_r3 : p5d.regs 3 = G.edges.length)
    (hp_r4 : p5d.regs 4 = 0) (hp_r12 : p5d.regs 12 = 4 * s0)
    (hp_r13 : p5d.regs 13 = xs.length) (hp_r14 : p5d.regs 14 = pref4.length) (hp_r15 : p5d.regs 15 = 2 * (s0 * s0)) :
    let fold5 (n : ℕ) := (List.range n).foldl (fun (acc : ℕ × List ℕ) j =>
      let base := 5 + 2 * G.N + 3 * j
      let ew := xs[base + 2]?.getD 0
      if ew % 2 == 1 then
        let k := acc.1
        (k + 1, acc.2 ++ [xs[base]?.getD 0, G.N + 2 * k, 4 * s0, xs[base + 1]?.getD 0, G.N + 2 * k,
          4 * s0 * (ew / 2), G.N + 2 * k, G.N + 2 * k + 1, 2 * (s0 * s0)])
      else acc) (0, [])
    let fullOut := pref4 ++ (fold5 G.edges.length).2
    ∃ sL5 : ImpState,
      negSubPass5BImp.Run p5d sL5 (G.edges.length * (130 + 10) + 10) V M ∧
      (∀ j < fullOut.length, memRead sL5.mem (xs.length + j) = fullOut[j]?.getD 0) ∧
      sL5.regs 13 = xs.length ∧ sL5.regs 14 = fullOut.length := by
  obtain ⟨_, hxs_len, _, _, _, _, _, _, _, _⟩ := natListToGridHeisInt?_eq_some hparse
  set N := G.N; set E := G.edges.length; set outB := xs.length
  have hNE_le : 5 + 2 * N + 3 * E ≤ L := by clear * - hxs_len hlen_L; omega
  let step5 (acc : ℕ × List ℕ) (j : ℕ) : ℕ × List ℕ :=
    let base := 5 + 2 * N + 3 * j
    let ew := xs[base + 2]?.getD 0
    if ew % 2 == 1 then
      let k := acc.1
      (k + 1, acc.2 ++ [xs[base]?.getD 0, N + 2 * k, 4 * s0, xs[base + 1]?.getD 0, N + 2 * k,
        4 * s0 * (ew / 2), N + 2 * k, N + 2 * k + 1, 2 * (s0 * s0)])
    else acc
  let fold5 (n : ℕ) : ℕ × List ℕ := (List.range n).foldl step5 (0, [])
  have hfold5_le : ∀ n, (fold5 n).1 ≤ n ∧ (fold5 n).2.length = 9 * (fold5 n).1 := fun n => by
    induction n with
    | zero => simp [fold5]
    | succ m ih =>
      have hst : fold5 (m + 1) = step5 (fold5 m) m := by
        dsimp only [fold5]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hst]
      set q := fold5 m
      dsimp only [step5]; split_ifs
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · omega
  let Inv5 (k : ℕ) (s : ImpState) : Prop :=
    (∀ j < outB, memRead s.mem j = xs[j]?.getD 0) ∧
    (∀ j < (pref4 ++ (fold5 k).2).length, memRead s.mem (outB + j) = (pref4 ++ (fold5 k).2)[j]?.getD 0) ∧
    s.regs 2 = N ∧ s.regs 3 = E ∧ s.regs 4 = (fold5 k).1 ∧ s.regs 12 = 4 * s0 ∧
    s.regs 13 = outB ∧ s.regs 15 = 2 * (s0 * s0) ∧ s.regs 5 = k ∧ s.regs 14 = (pref4 ++ (fold5 k).2).length
  obtain ⟨sL5, hsL5_inv, hsL5_run⟩ := BImp.Run.forLoop (i := 5) (limReg := 6) (lim := .reg 3)
    (body := bSeq [
      .assign 7 (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))),
      .assign 10 (.load (.add (.reg 7) (.const 2))),
      .ifNz (.mod (.reg 10) (.const 2)) (bSeq [
        .assign 8 (.load (.reg 7)),
        .assign 9 (.load (.add (.reg 7) (.const 1))),
        .assign 10 (.mul (.reg 12) (.div (.reg 10) (.const 2))),
        .assign 7 (.add (.reg 2) (.mul (.const 2) (.reg 4))),
        .store (.add (.reg 13) (.reg 14)) (.reg 8),
        .store (.add (.add (.reg 13) (.reg 14)) (.const 1)) (.reg 7),
        .store (.add (.add (.reg 13) (.reg 14)) (.const 2)) (.reg 12),
        .store (.add (.add (.reg 13) (.reg 14)) (.const 3)) (.reg 9),
        .store (.add (.add (.reg 13) (.reg 14)) (.const 4)) (.reg 7),
        .store (.add (.add (.reg 13) (.reg 14)) (.const 5)) (.reg 10),
        .store (.add (.add (.reg 13) (.reg 14)) (.const 6)) (.reg 7),
        .store (.add (.add (.reg 13) (.reg 14)) (.const 7)) (.add (.reg 7) (.const 1)),
        .store (.add (.add (.reg 13) (.reg 14)) (.const 8)) (.reg 15),
        .assign 4 (.add (.reg 4) (.const 1)),
        .assign 14 (.add (.reg 14) (.const 9))
      ]) .skip])
    (s := p5d) (N := E) (K := 130) (V := V) (M := M) Inv5
    (by simp [RExpr.eval, hp_r3]) (by simp [RExpr.maxVal, hp_r3]; clear * - hNE_le hV_ge_base; omega)
    (by clear * - hNE_le hV_ge_base; omega)
    (by refine ⟨hmem_in, fun j hj => by simpa [fold5] using hmem_p4 j (by simpa [fold5] using hj),
          by simp [ImpState.setReg, hp_r2], by simp [ImpState.setReg, hp_r3],
          by simp [ImpState.setReg, fold5, hp_r4], by simp [ImpState.setReg, hp_r12],
          by simp [ImpState.setReg, hp_r13], by simp [ImpState.setReg, hp_r15],
          by simp [ImpState.setReg], by simp [ImpState.setReg, fold5, hp_r14]⟩)
    (fun k hk s hinv => by
      rcases hinv with ⟨hmin, hmout, hr2, hr3, hr4, hr12, hr13, hr15, hr5, hr14⟩
      set base := 5 + 2 * N + 3 * k
      have hbase2_lt : base + 2 < outB := by clear * - hxs_len hk; dsimp only [base, outB]; omega
      set ew := xs[base + 2]?.getD 0
      have hew_le : ew ≤ 2 ^ L := hxs_getD_le (base + 2)
      obtain ⟨q1, hq1_eq, _, hq1_m, hq1_s, hq1_u⟩ := exists_setReg s 7 base
      obtain ⟨q2, hq2_eq, _, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 10 ew
      have ha1 := imp_assign_step (dst := 7) (e := .add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))) (V := V) (M := M) hq1_eq
        (by simp [RExpr.eval, hr2, hr5, base]; omega)
        (by simp only [RExpr.maxVal, RExpr.eval, hr2, hr5]; (repeat' apply max_le); all_goals (clear * - hbase2_lt hlen_L hV_ge_base; dsimp only [base, outB] at hbase2_lt; omega))
      have ha2 := imp_assign_step (dst := 10) (e := .load (.add (.reg 7) (.const 2))) (V := V) (M := M) hq2_eq
        (by simp [RExpr.eval, hq1_s, hq1_m, hmin (base + 2) hbase2_lt, ew])
        (by simp only [RExpr.maxVal, RExpr.eval, hq1_s, hq1_m, hmin (base + 2) hbase2_lt]
            (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hbase2_lt hlen_L hew_le hV_ge_base; dsimp only [base, outB] at hbase2_lt; omega))
      have hq2_m : q2.mem = s.mem := hq2_m.trans hq1_m
      have hq2_r7 : q2.regs 7 = base := (hq2_u 7 (by decide)).trans hq1_s
      have hq2_pres : ∀ r : Fin 16, r ≠ 7 → r ≠ 10 → q2.regs r = s.regs r := fun r h7 h10 =>
        (hq2_u r h10).trans (hq1_u r h7)
      have hfold_step : fold5 (k + 1) = step5 (fold5 k) k := by
        dsimp only [fold5]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hodd : ew % 2 = 1
      · set cnt := (fold5 k).1
        have hcnt_le : cnt ≤ k := (hfold5_le k).1
        have hlen5_eq : (fold5 k).2.length = 9 * cnt := (hfold5_le k).2
        set pos := (pref4 ++ (fold5 k).2).length
        have hpos_b : pos ≤ 4 + 2 * N + 7 * E + 9 * k := by
          dsimp only [pos]; rw [List.length_append, hlen5_eq]; clear * - hpref4_len hcnt_le; omega
        have hpos_M : outB + pos + 8 < M := by clear * - hpos_b hlen_L hNE_le hk hM_ge; dsimp only [outB]; omega
        set aIdx := N + 2 * cnt
        set w2 := 4 * s0 * (ew / 2)
        have hw2_le : w2 ≤ 4 * (s0 * 2 ^ L) := by
          dsimp only [w2]; rw [mul_assoc]; exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left s0 (le_trans (Nat.div_le_self _ _) hew_le))
        have hs5_eq : step5 (fold5 k) k = (cnt + 1, (fold5 k).2 ++ [xs[base]?.getD 0, aIdx, 4 * s0, xs[base + 1]?.getD 0, aIdx, w2, aIdx, aIdx + 1, 2 * (s0 * s0)]) := by
          dsimp only [step5, ew, base, cnt, aIdx, w2] at hodd ⊢; simp [hodd]
        obtain ⟨q3, hq3_eq, _, hq3_m, hq3_s, hq3_u⟩ := exists_setReg q2 8 (xs[base]?.getD 0)
        obtain ⟨q4, hq4_eq, _, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 9 (xs[base + 1]?.getD 0)
        obtain ⟨q5, hq5_eq, _, hq5_m, hq5_s, hq5_u⟩ := exists_setReg q4 10 w2
        obtain ⟨q6, hq6_eq, _, hq6_m, hq6_s, hq6_u⟩ := exists_setReg q5 7 aIdx
        have hb1 := imp_assign_step (dst := 8) (e := .load (.reg 7)) (V := V) (M := M) hq3_eq
          (by simp [RExpr.eval, hq2_r7, hq2_m, hmin base (by omega)])
          (by simp only [RExpr.maxVal, RExpr.eval, hq2_r7, hq2_m, hmin base (by omega)]
              have hx := hxs_getD_le base; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hbase2_lt hlen_L hx hV_ge_base; dsimp only [base, outB] at hbase2_lt; omega))
        have hq3_r7 : q3.regs 7 = base := (hq3_u 7 (by decide)).trans hq2_r7
        have hb2 := imp_assign_step (dst := 9) (e := .load (.add (.reg 7) (.const 1))) (V := V) (M := M) hq4_eq
          (by simp [RExpr.eval, hq3_r7, hq3_m, hq2_m, hmin (base + 1) (by omega)])
          (by simp only [RExpr.maxVal, RExpr.eval, hq3_r7, hq3_m, hq2_m, hmin (base + 1) (by omega)]
              have hx := hxs_getD_le (base + 1); (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hbase2_lt hlen_L hx hV_ge_base; dsimp only [base, outB] at hbase2_lt; omega))
        have hq4_r12 : q4.regs 12 = 4 * s0 := (hq4_u 12 (by decide)).trans ((hq3_u 12 (by decide)).trans ((hq2_pres 12 (by decide) (by decide)).trans hr12))
        have hq4_r10 : q4.regs 10 = ew := (hq4_u 10 (by decide)).trans ((hq3_u 10 (by decide)).trans hq2_s)
        have hb3 := imp_assign_step (dst := 10) (e := .mul (.reg 12) (.div (.reg 10) (.const 2))) (V := V) (M := M) hq5_eq
          (by simp [RExpr.eval, hq4_r12, hq4_r10, w2])
          (by simp only [RExpr.maxVal, RExpr.eval, hq4_r12, hq4_r10]
              (repeat' apply max_le); all_goals (clear * - hw2_le hew_le hs0_le_s0sq hs0sq_le_E hV_ge_base hV_big; dsimp only [w2] at hw2_le; omega))
        have hq5_r2 : q5.regs 2 = N := (hq5_u 2 (by decide)).trans ((hq4_u 2 (by decide)).trans ((hq3_u 2 (by decide)).trans ((hq2_pres 2 (by decide) (by decide)).trans hr2)))
        have hq5_r4 : q5.regs 4 = cnt := (hq5_u 4 (by decide)).trans ((hq4_u 4 (by decide)).trans ((hq3_u 4 (by decide)).trans ((hq2_pres 4 (by decide) (by decide)).trans hr4)))
        have hb4 := imp_assign_step (dst := 7) (e := .add (.reg 2) (.mul (.const 2) (.reg 4))) (V := V) (M := M) hq6_eq
          (by simp [RExpr.eval, hq5_r2, hq5_r4, aIdx])
          (by simp only [RExpr.maxVal, RExpr.eval, hq5_r2, hq5_r4]; (repeat' apply max_le); all_goals (clear * - hcnt_le hk hNE_le hV_ge_base; omega))
        have hq6_pres : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → q6.regs r = s.regs r := fun r h7 h8 h9 h10 =>
          (hq6_u r h7).trans ((hq5_u r h10).trans ((hq4_u r h9).trans ((hq3_u r h8).trans (hq2_pres r h7 h10))))
        have hq6_r8 : q6.regs 8 = xs[base]?.getD 0 := (hq6_u 8 (by decide)).trans ((hq5_u 8 (by decide)).trans ((hq4_u 8 (by decide)).trans hq3_s))
        have hq6_r9 : q6.regs 9 = xs[base + 1]?.getD 0 := (hq6_u 9 (by decide)).trans ((hq5_u 9 (by decide)).trans hq4_s)
        have hq6_r10 : q6.regs 10 = w2 := (hq6_u 10 (by decide)).trans hq5_s
        have hq6_r12 : q6.regs 12 = 4 * s0 := (hq6_pres 12 (by decide) (by decide) (by decide) (by decide)).trans hr12
        have hq6_r13 : q6.regs 13 = outB := (hq6_pres 13 (by decide) (by decide) (by decide) (by decide)).trans hr13
        have hq6_r14 : q6.regs 14 = pos := (hq6_pres 14 (by decide) (by decide) (by decide) (by decide)).trans hr14
        have hq6_r15 : q6.regs 15 = 2 * (s0 * s0) := (hq6_pres 15 (by decide) (by decide) (by decide) (by decide)).trans hr15
        have hq6_r4 : q6.regs 4 = cnt := (hq6_pres 4 (by decide) (by decide) (by decide) (by decide)).trans hr4
        have hq6_m : q6.mem = s.mem := hq6_m.trans (hq5_m.trans (hq4_m.trans (hq3_m.trans hq2_m)))
        obtain ⟨m0, hm0_eq, _, hm0_r, hm0_m⟩ := exists_setMem q6 (outB + pos) (xs[base]?.getD 0)
        obtain ⟨m1, hm1_eq, _, hm1_r, hm1_m⟩ := exists_setMem m0 (outB + pos + 1) aIdx
        obtain ⟨m2, hm2_eq, _, hm2_r, hm2_m⟩ := exists_setMem m1 (outB + pos + 2) (4 * s0)
        obtain ⟨m3, hm3_eq, _, hm3_r, hm3_m⟩ := exists_setMem m2 (outB + pos + 3) (xs[base + 1]?.getD 0)
        obtain ⟨m4, hm4_eq, _, hm4_r, hm4_m⟩ := exists_setMem m3 (outB + pos + 4) aIdx
        obtain ⟨m5, hm5_eq, _, hm5_r, hm5_m⟩ := exists_setMem m4 (outB + pos + 5) w2
        obtain ⟨m6, hm6_eq, _, hm6_r, hm6_m⟩ := exists_setMem m5 (outB + pos + 6) aIdx
        obtain ⟨m7, hm7_eq, _, hm7_r, hm7_m⟩ := exists_setMem m6 (outB + pos + 7) (aIdx + 1)
        obtain ⟨m8, hm8_eq, _, hm8_r, hm8_m⟩ := exists_setMem m7 (outB + pos + 8) (2 * (s0 * s0))
        obtain ⟨m9, hm9_eq, _, hm9_m, hm9_s, hm9_u⟩ := exists_setReg m8 4 (cnt + 1)
        obtain ⟨m10, hm10_eq, _, hm10_m, hm10_s, hm10_u⟩ := exists_setReg m9 14 (pos + 9)
        have haddr_V : outB + pos + 8 ≤ V := by clear * - hpos_b hlen_L hNE_le hk hV_ge_base; dsimp only [outB]; omega
        have haIdx_V : aIdx + 1 ≤ V := by clear * - hcnt_le hk hNE_le hV_ge_base; dsimp only [aIdx]; omega
        have hs0_4_V : 4 * s0 ≤ V := by clear * - hs0_le_s0sq hs0sq_le_E hV_big; omega
        have hs0_2sq_V : 2 * (s0 * s0) ≤ V := by clear * - hs0sq_le_E hV_big; omega
        have hw2_V : w2 ≤ V := by clear * - hw2_le hV_big; omega
        have hst0 := imp_store_step (a := .add (.reg 13) (.reg 14)) (v := .reg 8) (V := V) (M := M) hm0_eq
          (by simp [RExpr.eval, hq6_r13, hq6_r14]) (by simp [RExpr.eval, hq6_r8])
          (by simp only [RExpr.maxVal, RExpr.eval, hq6_r13, hq6_r14]; (repeat' apply max_le); all_goals (clear * - haddr_V; omega))
          (by simp [RExpr.maxVal, hq6_r8]; have hx := hxs_getD_le base; clear * - hx hV_ge_base; omega) (by clear * - hpos_M; omega)
        have hst1 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 1)) (v := .reg 7) (V := V) (M := M) hm1_eq
          (by simp [RExpr.eval, hm0_r, hq6_r13, hq6_r14]) (by simp [RExpr.eval, hm0_r, hq6_s])
          (by simp only [RExpr.maxVal, RExpr.eval, hm0_r, hq6_r13, hq6_r14]; (repeat' apply max_le); all_goals (clear * - haddr_V; omega))
          (by simp [RExpr.maxVal, hm0_r, hq6_s]; clear * - haIdx_V; omega) (by clear * - hpos_M; omega)
        have hst2 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 2)) (v := .reg 12) (V := V) (M := M) hm2_eq
          (by simp [RExpr.eval, hm1_r, hm0_r, hq6_r13, hq6_r14]) (by simp [RExpr.eval, hm1_r, hm0_r, hq6_r12])
          (by simp only [RExpr.maxVal, RExpr.eval, hm1_r, hm0_r, hq6_r13, hq6_r14]; (repeat' apply max_le); all_goals (clear * - haddr_V; omega))
          (by simp [RExpr.maxVal, hm1_r, hm0_r, hq6_r12]; exact hs0_4_V) (by clear * - hpos_M; omega)
        have hst3 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 3)) (v := .reg 9) (V := V) (M := M) hm3_eq
          (by simp [RExpr.eval, hm2_r, hm1_r, hm0_r, hq6_r13, hq6_r14]) (by simp [RExpr.eval, hm2_r, hm1_r, hm0_r, hq6_r9])
          (by simp only [RExpr.maxVal, RExpr.eval, hm2_r, hm1_r, hm0_r, hq6_r13, hq6_r14]; (repeat' apply max_le); all_goals (clear * - haddr_V; omega))
          (by simp [RExpr.maxVal, hm2_r, hm1_r, hm0_r, hq6_r9]; have hx := hxs_getD_le (base + 1); clear * - hx hV_ge_base; omega) (by clear * - hpos_M; omega)
        have hst4 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 4)) (v := .reg 7) (V := V) (M := M) hm4_eq
          (by simp [RExpr.eval, hm3_r, hm2_r, hm1_r, hm0_r, hq6_r13, hq6_r14]) (by simp [RExpr.eval, hm3_r, hm2_r, hm1_r, hm0_r, hq6_s])
          (by simp only [RExpr.maxVal, RExpr.eval, hm3_r, hm2_r, hm1_r, hm0_r, hq6_r13, hq6_r14]; (repeat' apply max_le); all_goals (clear * - haddr_V; omega))
          (by simp [RExpr.maxVal, hm3_r, hm2_r, hm1_r, hm0_r, hq6_s]; clear * - haIdx_V; omega) (by clear * - hpos_M; omega)
        have hst5 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 5)) (v := .reg 10) (V := V) (M := M) hm5_eq
          (by simp [RExpr.eval, hm4_r, hm3_r, hm2_r, hm1_r, hm0_r, hq6_r13, hq6_r14]) (by simp [RExpr.eval, hm4_r, hm3_r, hm2_r, hm1_r, hm0_r, hq6_r10])
          (by simp only [RExpr.maxVal, RExpr.eval, hm4_r, hm3_r, hm2_r, hm1_r, hm0_r, hq6_r13, hq6_r14]; (repeat' apply max_le); all_goals (clear * - haddr_V; omega))
          (by simp [RExpr.maxVal, hm4_r, hm3_r, hm2_r, hm1_r, hm0_r, hq6_r10]; exact hw2_V) (by clear * - hpos_M; omega)
        have hst6 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 6)) (v := .reg 7) (V := V) (M := M) hm6_eq
          (by simp [RExpr.eval, hm5_r, hm4_r, hm3_r, hm2_r, hm1_r, hm0_r, hq6_r13, hq6_r14]) (by simp [RExpr.eval, hm5_r, hm4_r, hm3_r, hm2_r, hm1_r, hm0_r, hq6_s])
          (by simp only [RExpr.maxVal, RExpr.eval, hm5_r, hm4_r, hm3_r, hm2_r, hm1_r, hm0_r, hq6_r13, hq6_r14]; (repeat' apply max_le); all_goals (clear * - haddr_V; omega))
          (by simp [RExpr.maxVal, hm5_r, hm4_r, hm3_r, hm2_r, hm1_r, hm0_r, hq6_s]; clear * - haIdx_V; omega) (by clear * - hpos_M; omega)
        have hst7 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 7)) (v := .add (.reg 7) (.const 1)) (V := V) (M := M) hm7_eq
          (by simp [RExpr.eval, hm6_r, hm5_r, hm4_r, hm3_r, hm2_r, hm1_r, hm0_r, hq6_r13, hq6_r14])
          (by simp [RExpr.eval, hm6_r, hm5_r, hm4_r, hm3_r, hm2_r, hm1_r, hm0_r, hq6_s])
          (by simp only [RExpr.maxVal, RExpr.eval, hm6_r, hm5_r, hm4_r, hm3_r, hm2_r, hm1_r, hm0_r, hq6_r13, hq6_r14]; (repeat' apply max_le); all_goals (clear * - haddr_V; omega))
          (by simp only [RExpr.maxVal, RExpr.eval, hm6_r, hm5_r, hm4_r, hm3_r, hm2_r, hm1_r, hm0_r, hq6_s]; (repeat' apply max_le); all_goals (clear * - haIdx_V; omega)) (by clear * - hpos_M; omega)
        have hst8 := imp_store_step (a := .add (.add (.reg 13) (.reg 14)) (.const 8)) (v := .reg 15) (V := V) (M := M) hm8_eq
          (by simp [RExpr.eval, hm7_r, hm6_r, hm5_r, hm4_r, hm3_r, hm2_r, hm1_r, hm0_r, hq6_r13, hq6_r14])
          (by simp [RExpr.eval, hm7_r, hm6_r, hm5_r, hm4_r, hm3_r, hm2_r, hm1_r, hm0_r, hq6_r15])
          (by simp only [RExpr.maxVal, RExpr.eval, hm7_r, hm6_r, hm5_r, hm4_r, hm3_r, hm2_r, hm1_r, hm0_r, hq6_r13, hq6_r14]; (repeat' apply max_le); all_goals (clear * - haddr_V; omega))
          (by simp [RExpr.maxVal, hm7_r, hm6_r, hm5_r, hm4_r, hm3_r, hm2_r, hm1_r, hm0_r, hq6_r15]; exact hs0_2sq_V) hpos_M
        have hm8_r : m8.regs = q6.regs := by rw [hm8_r, hm7_r, hm6_r, hm5_r, hm4_r, hm3_r, hm2_r, hm1_r, hm0_r]
        have hb5 := imp_assign_step (dst := 4) (e := .add (.reg 4) (.const 1)) (V := V) (M := M) hm9_eq
          (by simp [RExpr.eval, hm8_r, hq6_r4])
          (by simp only [RExpr.maxVal, RExpr.eval, hm8_r, hq6_r4]; (repeat' apply max_le); all_goals (clear * - hcnt_le hk hNE_le hV_ge_base; omega))
        have hb6 := imp_assign_step (dst := 14) (e := .add (.reg 14) (.const 9)) (V := V) (M := M) hm10_eq
          (by simp [RExpr.eval, hm9_u 14 (by decide), hm8_r, hq6_r14])
          (by simp only [RExpr.maxVal, RExpr.eval, hm9_u 14 (by decide), hm8_r, hq6_r14]; (repeat' apply max_le); all_goals (clear * - hpos_b hNE_le hk hV_ge_base; omega))
        have hbr := BImp.Run.ifNz_true (c := .mod (.reg 10) (.const 2)) (e := .skip)
          (by simp [RExpr.eval, hq2_s, hodd])
          (by simp only [RExpr.maxVal, RExpr.eval, hq2_s]; (repeat' apply max_le); all_goals (clear * - hew_le hV_ge_base; omega))
          (hb1.seq (hb2.seq (hb3.seq (hb4.seq (hst0.seq (hst1.seq (hst2.seq (hst3.seq (hst4.seq (hst5.seq (hst6.seq (hst7.seq (hst8.seq (hb5.seq (hb6.seq (BImp.Run.skip _ V M))))))))))))))))
        have hm10_mem : m10.mem =
            memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite s.mem
              (outB + pos) (xs[base]?.getD 0)) (outB + pos + 1) aIdx) (outB + pos + 2) (4 * s0))
              (outB + pos + 3) (xs[base + 1]?.getD 0)) (outB + pos + 4) aIdx) (outB + pos + 5) w2)
              (outB + pos + 6) aIdx) (outB + pos + 7) (aIdx + 1)) (outB + pos + 8) (2 * (s0 * s0)) :=
          hm10_m.trans (hm9_m.trans (hm8_m.trans (by rw [hm7_m, hm6_m, hm5_m, hm4_m, hm3_m, hm2_m, hm1_m, hm0_m, hq6_m])))
        refine ⟨m10, (ha1.seq (ha2.seq (hbr.seq (BImp.Run.skip _ V M)))).mono (by clear * -; simp [RExpr.steps]) le_rfl le_rfl,
          fun j hj => by
            rw [ImpState.setReg_mem, hm10_mem,
              memRead_memWrite_ne _ (show j ≠ outB + pos + 8 by omega),
              memRead_memWrite_ne _ (show j ≠ outB + pos + 7 by omega),
              memRead_memWrite_ne _ (show j ≠ outB + pos + 6 by omega),
              memRead_memWrite_ne _ (show j ≠ outB + pos + 5 by omega),
              memRead_memWrite_ne _ (show j ≠ outB + pos + 4 by omega),
              memRead_memWrite_ne _ (show j ≠ outB + pos + 3 by omega),
              memRead_memWrite_ne _ (show j ≠ outB + pos + 2 by omega),
              memRead_memWrite_ne _ (show j ≠ outB + pos + 1 by omega),
              memRead_memWrite_ne _ (show j ≠ outB + pos by omega)]
            exact hmin j hj,
          fun j hj => by
            rw [ImpState.setReg_mem, hm10_mem, hfold_step, hs5_eq, ← List.append_assoc]
            rw [hfold_step, hs5_eq, ← List.append_assoc, List.length_append] at hj
            by_cases hj_old : j < pos
            · rw [List.getElem?_append_left hj_old,
                memRead_memWrite_ne _ (show outB + j ≠ outB + pos + 8 by omega),
                memRead_memWrite_ne _ (show outB + j ≠ outB + pos + 7 by omega),
                memRead_memWrite_ne _ (show outB + j ≠ outB + pos + 6 by omega),
                memRead_memWrite_ne _ (show outB + j ≠ outB + pos + 5 by omega),
                memRead_memWrite_ne _ (show outB + j ≠ outB + pos + 4 by omega),
                memRead_memWrite_ne _ (show outB + j ≠ outB + pos + 3 by omega),
                memRead_memWrite_ne _ (show outB + j ≠ outB + pos + 2 by omega),
                memRead_memWrite_ne _ (show outB + j ≠ outB + pos + 1 by omega),
                memRead_memWrite_ne _ (show outB + j ≠ outB + pos by omega)]
              exact hmout j hj_old
            · rw [List.getElem?_append_right (by omega)]
              have h08 : j = pos ∨ j = pos + 1 ∨ j = pos + 2 ∨ j = pos + 3 ∨ j = pos + 4 ∨
                  j = pos + 5 ∨ j = pos + 6 ∨ j = pos + 7 ∨ j = pos + 8 := by
                simp only [List.length_cons, List.length_nil] at hj; dsimp only [pos] at hj ⊢; omega
              rcases h08 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rw [memRead_memWrite_ne _ (show outB + pos ≠ outB + pos + 8 by omega),
                  memRead_memWrite_ne _ (show outB + pos ≠ outB + pos + 7 by omega),
                  memRead_memWrite_ne _ (show outB + pos ≠ outB + pos + 6 by omega),
                  memRead_memWrite_ne _ (show outB + pos ≠ outB + pos + 5 by omega),
                  memRead_memWrite_ne _ (show outB + pos ≠ outB + pos + 4 by omega),
                  memRead_memWrite_ne _ (show outB + pos ≠ outB + pos + 3 by omega),
                  memRead_memWrite_ne _ (show outB + pos ≠ outB + pos + 2 by omega),
                  memRead_memWrite_ne _ (show outB + pos ≠ outB + pos + 1 by omega), memRead_memWrite_self]; simp [pos]
              · rw [show outB + (pos + 1) = outB + pos + 1 by omega,
                  memRead_memWrite_ne _ (show outB + pos + 1 ≠ outB + pos + 8 by omega),
                  memRead_memWrite_ne _ (show outB + pos + 1 ≠ outB + pos + 7 by omega),
                  memRead_memWrite_ne _ (show outB + pos + 1 ≠ outB + pos + 6 by omega),
                  memRead_memWrite_ne _ (show outB + pos + 1 ≠ outB + pos + 5 by omega),
                  memRead_memWrite_ne _ (show outB + pos + 1 ≠ outB + pos + 4 by omega),
                  memRead_memWrite_ne _ (show outB + pos + 1 ≠ outB + pos + 3 by omega),
                  memRead_memWrite_ne _ (show outB + pos + 1 ≠ outB + pos + 2 by omega), memRead_memWrite_self]; simp [pos]
              · rw [show outB + (pos + 2) = outB + pos + 2 by omega,
                  memRead_memWrite_ne _ (show outB + pos + 2 ≠ outB + pos + 8 by omega),
                  memRead_memWrite_ne _ (show outB + pos + 2 ≠ outB + pos + 7 by omega),
                  memRead_memWrite_ne _ (show outB + pos + 2 ≠ outB + pos + 6 by omega),
                  memRead_memWrite_ne _ (show outB + pos + 2 ≠ outB + pos + 5 by omega),
                  memRead_memWrite_ne _ (show outB + pos + 2 ≠ outB + pos + 4 by omega),
                  memRead_memWrite_ne _ (show outB + pos + 2 ≠ outB + pos + 3 by omega), memRead_memWrite_self]; simp [pos]
              · rw [show outB + (pos + 3) = outB + pos + 3 by omega,
                  memRead_memWrite_ne _ (show outB + pos + 3 ≠ outB + pos + 8 by omega),
                  memRead_memWrite_ne _ (show outB + pos + 3 ≠ outB + pos + 7 by omega),
                  memRead_memWrite_ne _ (show outB + pos + 3 ≠ outB + pos + 6 by omega),
                  memRead_memWrite_ne _ (show outB + pos + 3 ≠ outB + pos + 5 by omega),
                  memRead_memWrite_ne _ (show outB + pos + 3 ≠ outB + pos + 4 by omega), memRead_memWrite_self]; simp [pos]
              · rw [show outB + (pos + 4) = outB + pos + 4 by omega,
                  memRead_memWrite_ne _ (show outB + pos + 4 ≠ outB + pos + 8 by omega),
                  memRead_memWrite_ne _ (show outB + pos + 4 ≠ outB + pos + 7 by omega),
                  memRead_memWrite_ne _ (show outB + pos + 4 ≠ outB + pos + 6 by omega),
                  memRead_memWrite_ne _ (show outB + pos + 4 ≠ outB + pos + 5 by omega), memRead_memWrite_self]; simp [pos]
              · rw [show outB + (pos + 5) = outB + pos + 5 by omega,
                  memRead_memWrite_ne _ (show outB + pos + 5 ≠ outB + pos + 8 by omega),
                  memRead_memWrite_ne _ (show outB + pos + 5 ≠ outB + pos + 7 by omega),
                  memRead_memWrite_ne _ (show outB + pos + 5 ≠ outB + pos + 6 by omega), memRead_memWrite_self]; simp [pos]
              · rw [show outB + (pos + 6) = outB + pos + 6 by omega,
                  memRead_memWrite_ne _ (show outB + pos + 6 ≠ outB + pos + 8 by omega),
                  memRead_memWrite_ne _ (show outB + pos + 6 ≠ outB + pos + 7 by omega), memRead_memWrite_self]; simp [pos]
              · rw [show outB + (pos + 7) = outB + pos + 7 by omega,
                  memRead_memWrite_ne _ (show outB + pos + 7 ≠ outB + pos + 8 by omega), memRead_memWrite_self]; simp [pos]
              · rw [show outB + (pos + 8) = outB + pos + 8 by omega, memRead_memWrite_self]; simp [pos],
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (2 : Fin 16) ≠ 5)]; exact (hm10_u 2 (by decide)).trans ((hm9_u 2 (by decide)).trans (by rw [hm8_r]; exact (hq6_pres 2 (by decide) (by decide) (by decide) (by decide)).trans hr2)),
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (3 : Fin 16) ≠ 5)]; exact (hm10_u 3 (by decide)).trans ((hm9_u 3 (by decide)).trans (by rw [hm8_r]; exact (hq6_pres 3 (by decide) (by decide) (by decide) (by decide)).trans hr3)),
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (4 : Fin 16) ≠ 5), hfold_step, hs5_eq]; exact (hm10_u 4 (by decide)).trans hm9_s,
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (12 : Fin 16) ≠ 5)]; exact (hm10_u 12 (by decide)).trans ((hm9_u 12 (by decide)).trans (by rw [hm8_r]; exact hq6_r12)),
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 5)]; exact (hm10_u 13 (by decide)).trans ((hm9_u 13 (by decide)).trans (by rw [hm8_r]; exact hq6_r13)),
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (15 : Fin 16) ≠ 5)]; exact (hm10_u 15 (by decide)).trans ((hm9_u 15 (by decide)).trans (by rw [hm8_r]; exact hq6_r15)),
          by simp [ImpState.setReg],
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 5), hm10_s, hfold_step, hs5_eq, ← List.append_assoc, List.length_append]; simp [pos]⟩
      · have hev : ew % 2 = 0 := by omega
        have hs5_eq : step5 (fold5 k) k = fold5 k := by dsimp only [step5, ew, base] at hev ⊢; simp [hev]
        have hbr := BImp.Run.ifNz_false (c := .mod (.reg 10) (.const 2))
          (t := bSeq [
            .assign 8 (.load (.reg 7)), .assign 9 (.load (.add (.reg 7) (.const 1))),
            .assign 10 (.mul (.reg 12) (.div (.reg 10) (.const 2))),
            .assign 7 (.add (.reg 2) (.mul (.const 2) (.reg 4))),
            .store (.add (.reg 13) (.reg 14)) (.reg 8),
            .store (.add (.add (.reg 13) (.reg 14)) (.const 1)) (.reg 7),
            .store (.add (.add (.reg 13) (.reg 14)) (.const 2)) (.reg 12),
            .store (.add (.add (.reg 13) (.reg 14)) (.const 3)) (.reg 9),
            .store (.add (.add (.reg 13) (.reg 14)) (.const 4)) (.reg 7),
            .store (.add (.add (.reg 13) (.reg 14)) (.const 5)) (.reg 10),
            .store (.add (.add (.reg 13) (.reg 14)) (.const 6)) (.reg 7),
            .store (.add (.add (.reg 13) (.reg 14)) (.const 7)) (.add (.reg 7) (.const 1)),
            .store (.add (.add (.reg 13) (.reg 14)) (.const 8)) (.reg 15),
            .assign 4 (.add (.reg 4) (.const 1)), .assign 14 (.add (.reg 14) (.const 9))])
          (by simp [RExpr.eval, hq2_s, hev])
          (by simp only [RExpr.maxVal, RExpr.eval, hq2_s]; (repeat' apply max_le); all_goals (clear * - hew_le hV_ge_base; omega))
          (BImp.Run.skip q2 V M)
        refine ⟨q2, (ha1.seq (ha2.seq (hbr.seq (BImp.Run.skip _ V M)))).mono (by clear * -; simp [RExpr.steps]) le_rfl le_rfl,
          fun j hj => by rw [ImpState.setReg_mem, hq2_m]; exact hmin j hj,
          fun j hj => by rw [hfold_step, hs5_eq] at hj ⊢; rw [ImpState.setReg_mem, hq2_m]; exact hmout j hj,
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (2 : Fin 16) ≠ 5)]; exact (hq2_pres 2 (by decide) (by decide)).trans hr2,
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (3 : Fin 16) ≠ 5)]; exact (hq2_pres 3 (by decide) (by decide)).trans hr3,
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (4 : Fin 16) ≠ 5), hfold_step, hs5_eq]; exact (hq2_pres 4 (by decide) (by decide)).trans hr4,
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (12 : Fin 16) ≠ 5)]; exact (hq2_pres 12 (by decide) (by decide)).trans hr12,
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 5)]; exact (hq2_pres 13 (by decide) (by decide)).trans hr13,
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (15 : Fin 16) ≠ 5)]; exact (hq2_pres 15 (by decide) (by decide)).trans hr15,
          by simp [ImpState.setReg],
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 5), hfold_step, hs5_eq]; exact (hq2_pres 14 (by decide) (by decide)).trans hr14⟩)
  exact ⟨sL5, hsL5_run.mono (by simp [RExpr.steps]; omega) le_rfl le_rfl, hsL5_inv.2.1, hsL5_inv.2.2.2.2.2.2.1, hsL5_inv.2.2.2.2.2.2.2.2.2⟩

set_option maxHeartbeats 1600000 in
/-- **Polynomial-Time TM2 Computability of `negSubToTriFlat`** via `bimpNatListStage`! -/
theorem negSubToTriFlat_polyTimeComputable : PolyTimeComputable (liftNatListFn negSubToTriFlat) := by
  let pSteps : Polynomial ℕ := Polynomial.C 1400 * Polynomial.X + Polynomial.C 1400
  let pBits : Polynomial ℕ := Polynomial.C 36 * Polynomial.X + Polynomial.C 120
  let pMem : Polynomial ℕ := Polynomial.C 20 * Polynomial.X + Polynomial.C 40
  let valBound : ℕ → ℕ := fun L => 2 ^ (32 * L + 80)
  refine bimpNatListStage_run_polyTimeComputable negSubToTriFlat negSubToTriBImp negSubToTriBImp_ok
    pSteps pBits pMem valBound ?_ ?_ ?_ ?_
  · intro L
    dsimp only [valBound]
    have h1 : 2 ^ (L + 1) ≤ 2 ^ (32 * L + 79) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ≤ 2 ^ (32 * L + 79) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have h3 : 2 ^ (32 * L + 80) = 2 * 2 ^ (32 * L + 79) := by
      rw [show 32 * L + 80 = (32 * L + 79) + 1 by omega, Nat.pow_succ]; ring
    omega
  · intro L
    simp only [pMem, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega
  · intro L v hv
    have hlt : v < 2 ^ (32 * L + 81) := lt_of_le_of_lt hv (Nat.pow_lt_pow_right (by decide) (by omega))
    have hbl := bitsOfNat_length_le_of_lt_two_pow hlt
    simp only [pBits, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    clear * - hbl; omega
  · intro L xs st hlen_L hxs_L hr0 _ hout_nil hmem_in _
    generalize hV_def : valBound L = V
    set M := pMem.eval L
    have hL_2L : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
    have h2L_pos : 0 < 2 ^ L := Nat.two_pow_pos L
    have hpow_le_V : ∀ e ≤ 32 * L + 80, 2 ^ e ≤ V := fun e he => by
      rw [← hV_def]; exact Nat.pow_le_pow_right (by decide) he
    have hxs_le : ∀ x ∈ xs, x ≤ 2 ^ L := fun x hx => le_of_lt (hxs_L x hx)
    have hV_ge_base : 20 * L + 20 * 2 ^ L + 100 ≤ V := by
      have h1 : 20 * L + 20 * 2 ^ L + 100 ≤ 2 ^ (L + 8) := by
        have h256 : 2 ^ (L + 8) = 256 * 2 ^ L := by rw [Nat.pow_add]; ring
        clear * - hL_2L h2L_pos h256; omega
      exact le_trans h1 (hpow_le_V (L + 8) (by omega))
    have hV_xs : ∀ x ∈ xs, 6 * x + 20 ≤ V := fun x hx => by
      have hx' := hxs_le x hx; clear * - hx' hV_ge_base; omega
    have hV_len : 3 * xs.length + 20 ≤ V := by clear * - hlen_L hV_ge_base; omega
    have hM_ge : 16 * L + 10 ≤ M := by
      simp only [M, pMem, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega
    obtain ⟨s1, hs1_eq, hs1_o, hs1_m, hs1_s, hs1_u⟩ := exists_setReg st 13 xs.length
    obtain ⟨s2, hs2_eq, hs2_o, hs2_m, hs2_s, hs2_u⟩ := exists_setReg s1 14 0
    have hp1 := imp_assign_step (dst := 13) (e := .reg 0) (V := V) (M := M) hs1_eq hr0
      (by simp [RExpr.maxVal, hr0]; clear * - hV_len; omega)
    have hp2 := imp_assign_step (dst := 14) (e := .const 0) (V := V) (M := M) hs2_eq rfl (by simp [RExpr.maxVal])
    have hs2_r0 : s2.regs 0 = xs.length := (hs2_u 0 (ne_of_beq_false rfl)).trans ((hs1_u 0 (ne_of_beq_false rfl)).trans hr0)
    have hs2_r13 : s2.regs 13 = xs.length := (hs2_u 13 (ne_of_beq_false rfl)).trans hs1_s
    have hs2_mem : s2.mem = st.mem := hs2_m.trans hs1_m
    obtain ⟨sv, hsv_run, _, hsv_m, _, hsv_r14, hsv_res⟩ :=
      gridHeisValidateBImp_run (st := s2) (V := V) (M := M) hs2_r0
        (fun j hj => by rw [hs2_mem]; exact hmem_in j hj) hV_xs hV_len
    have hsv_r13 : sv.regs 13 = xs.length := by
      have hnw : gridHeisValidateBImp.writesReg 13 = false := by decide
      exact (hsv_run.exec_eq ▸ BImp.writesReg_false_eq gridHeisValidateBImp 13 hnw s2).trans hs2_r13
    have hsv_mem : sv.mem = st.mem := hsv_m.trans hs2_mem
    cases hparse : natListToGridHeisInt? xs with
    | none =>
      rw [hparse] at hsv_res
      have hres_nil : negSubToTriFlat xs = [] := by unfold negSubToTriFlat; rw [hparse]
      have hbr := BImp.Run.ifNz_false (c := .reg 1) (t := negSubBodyBImp) (by simp [RExpr.eval, hsv_res])
        (by simp [RExpr.maxVal, hsv_res]) (BImp.Run.skip sv V M)
      have htot_run : negSubToTriBImp.Run st sv (pSteps.eval L) V M :=
        (hp1.seq (hp2.seq (hsv_run.seq (hbr.seq (BImp.Run.skip sv V M))))).mono
          (by simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, RExpr.steps]; clear * - hlen_L; omega)
          le_rfl le_rfl
      refine ⟨sv, htot_run, (bimpRun_out_eq negSubToTriBImp_noWriteUnary htot_run).trans hout_nil,
        by rw [hres_nil]; exact hsv_r14,
        by rw [hres_nil, hsv_r13]; simp only [List.length_nil, add_zero]; clear * - hV_len; omega,
        by rw [hres_nil, hsv_r13]; simp only [List.length_nil, add_zero]; clear * - hlen_L hM_ge; omega,
        by rw [hres_nil]; simp,
        fun j hj => by rw [hres_nil] at hj; simp at hj⟩
    | some G =>
      rw [hparse] at hsv_res
      obtain ⟨h5, hxs_len, hN_eq, hE_eq, _, _, _, _, _, _⟩ := natListToGridHeisInt?_eq_some hparse
      obtain ⟨hsv_r1, hsv_r2, hsv_r3⟩ := hsv_res
      set N := G.N; set E := G.edges.length; set outB := xs.length
      have hNE_le : 5 + 2 * N + 3 * E ≤ L := by clear * - hxs_len hlen_L; omega
      have hmem_getD : ∀ j < xs.length, memRead sv.mem j = xs[j]?.getD 0 := fun j hj => by
        rw [hsv_mem, hmem_in j hj, List.getElem?_eq_getElem hj]; rfl
      have hxs_getD_lt : ∀ (j : ℕ), xs[j]?.getD 0 < 2 ^ L := fun j => by
        by_cases hj : j < xs.length
        · rw [List.getElem?_eq_getElem hj, Option.getD_some]; exact hxs_L _ (List.getElem_mem hj)
        · rw [List.getElem?_eq_none (by omega)]; exact h2L_pos
      have hxs_getD_le : ∀ (j : ℕ), xs[j]?.getD 0 ≤ 2 ^ L := fun j => le_of_lt (hxs_getD_lt j)
      have hW_V : (L + 1) * 2 ^ L + 2 ^ L + 20 ≤ V := by
        have h1 : (L + 1) * 2 ^ L ≤ 2 ^ (2 * L) := by
          rw [show 2 ^ (2 * L) = 2 ^ L * 2 ^ L by rw [← Nat.pow_add, two_mul]]; exact Nat.mul_le_mul_right _ hL_2L
        have h2 : 2 ^ (2 * L) + 2 ^ L + 20 ≤ 2 ^ (2 * L + 6) := by
          have h64 : 2 ^ (2 * L + 6) = 64 * 2 ^ (2 * L) := by rw [Nat.pow_add]; ring
          have h2le : 2 ^ L ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by decide) (by omega)
          have hp : 1 ≤ 2 ^ (2 * L) := Nat.two_pow_pos _
          clear * - h64 h2le hp; omega
        exact le_trans (by clear * - h1 h2; omega) (hpow_le_V (2 * L + 6) (by omega))
      have hSq_V : 12 * L * 2 ^ (2 * L) + 12 * 2 ^ (2 * L) + 20 ≤ V := by
        have h1 : (L + 1) * 2 ^ (2 * L) ≤ 2 ^ (3 * L) := by
          have heq3 : 2 ^ (3 * L) = 2 ^ L * 2 ^ (2 * L) := by
            rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by clear * -; omega)
          rw [heq3]; exact Nat.mul_le_mul_right _ hL_2L
        have h2 : 12 * (L + 1) * 2 ^ (2 * L) + 20 ≤ 2 ^ (3 * L + 6) := by
          have h64 : 2 ^ (3 * L + 6) = 64 * 2 ^ (3 * L) := by rw [Nat.pow_add]; ring
          have hp : 1 ≤ 2 ^ (3 * L) := Nat.two_pow_pos _
          have hrw : 12 * (L + 1) * 2 ^ (2 * L) = 12 * ((L + 1) * 2 ^ (2 * L)) := by ring
          clear * - h1 h64 hp hrw; nlinarith
        have h3 : 12 * L * 2 ^ (2 * L) + 12 * 2 ^ (2 * L) = 12 * (L + 1) * 2 ^ (2 * L) := by ring
        exact le_trans (by clear * - h2 h3; omega) (hpow_le_V (3 * L + 6) (by clear * -; omega))
      set W := 1 + (xs[2]?.getD 0) / 2 +
        ((List.range E).map fun j => (xs[5 + 2 * N + 3 * j + 2]?.getD 0) / 2).sum
      set Mneg := ((List.range E).map fun j => (xs[5 + 2 * N + 3 * j + 2]?.getD 0) % 2).sum
      set Ppos := ((List.range E).map fun j =>
        let ew := xs[5 + 2 * N + 3 * j + 2]?.getD 0; if ew % 2 == 0 && ew != 0 then 1 else 0).sum
      set sumSqNeg := ((List.range E).map fun j =>
        let ew := xs[5 + 2 * N + 3 * j + 2]?.getD 0
        let mag := ew / 2; if ew % 2 == 1 then 6 * (1 + mag * mag) else 0).sum
      have hW_le : W ≤ (L + 1) * 2 ^ L := by
        have hsum_le : ∀ n, ((List.range n).map fun j => (xs[5 + 2 * N + 3 * j + 2]?.getD 0) / 2).sum ≤ n * 2 ^ L := fun n => by
          induction n with
          | zero => simp
          | succ m ih =>
            rw [List.range_succ, List.map_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            have h1 : (xs[5 + 2 * N + 3 * m + 2]?.getD 0) / 2 ≤ 2 ^ L := le_trans (Nat.div_le_self _ 2) (hxs_getD_le _)
            clear * - ih h1; nlinarith
        have h0_lt := hxs_getD_lt 2
        have h0 : 1 + (xs[2]?.getD 0) / 2 ≤ 2 ^ L := by clear * - h0_lt h2L_pos; omega
        have h1 := hsum_le E
        have h2 : (E + 1) * 2 ^ L ≤ (L + 1) * 2 ^ L := Nat.mul_le_mul_right _ (by clear * - hNE_le; omega)
        dsimp only [W]; clear * - h0 h1 h2; nlinarith
      have hMneg_le : Mneg ≤ E := by
        have hgen : ∀ n, ((List.range n).map fun j => (xs[5 + 2 * N + 3 * j + 2]?.getD 0) % 2).sum ≤ n := fun n => by
          induction n with
          | zero => simp
          | succ m ih =>
            rw [List.range_succ, List.map_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; omega
        exact hgen E
      have hSq_le : sumSqNeg ≤ 12 * L * 2 ^ (2 * L) := by
        have hsum_le : ∀ n, ((List.range n).map fun j =>
            let ew := xs[5 + 2 * N + 3 * j + 2]?.getD 0
            let mag := ew / 2; if ew % 2 == 1 then 6 * (1 + mag * mag) else 0).sum ≤ n * (12 * 2 ^ (2 * L)) := fun n => by
          induction n with
          | zero => simp
          | succ m ih =>
            rw [List.range_succ, List.map_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            have h1 := hxs_getD_le (5 + 2 * N + 3 * m + 2)
            have hsq : ((xs[5 + 2 * N + 3 * m + 2]?.getD 0) / 2) * ((xs[5 + 2 * N + 3 * m + 2]?.getD 0) / 2) ≤ 2 ^ (2 * L) := by
              rw [show 2 ^ (2 * L) = 2 ^ L * 2 ^ L by rw [← Nat.pow_add, two_mul]]; exact Nat.mul_le_mul (by omega) (by omega)
            have h1p : 1 ≤ 2 ^ (2 * L) := Nat.two_pow_pos _
            split_ifs <;> (clear * - ih hsq h1p; nlinarith)
        have h1 := hsum_le E
        have h2 : E * (12 * 2 ^ (2 * L)) ≤ L * (12 * 2 ^ (2 * L)) := Nat.mul_le_mul_right _ (by clear * - hNE_le; omega)
        dsimp only [sumSqNeg]; clear * - h1 h2; linarith
      set s0 := dimerS0 E W
      have hs0_le_pow : s0 ≤ 2 ^ (15 * L + 30) := by
        have hdimS0 : ∀ a b : ℕ, dimerS0 a b = 400 * (100 * (a + 1) * b * b + 1) ^ 3 := fun a b => by
          unfold dimerS0; dsimp only; ring
        have hEW : (E + 1) * W ≤ 2 ^ (3 * L) := by
          have hE1 : E + 1 ≤ 2 ^ L := le_trans (by clear * - hNE_le; omega) hL_2L
          have hW2 : W ≤ 2 ^ (2 * L) := by
            have h2L : 2 ^ (2 * L) = 2 ^ L * 2 ^ L := by rw [← Nat.pow_add, two_mul]
            rw [h2L]; exact le_trans hW_le (Nat.mul_le_mul_right _ hL_2L)
          have h3L : 2 ^ (3 * L) = 2 ^ L * 2 ^ (2 * L) := by
            rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by clear * -; omega)
          rw [h3L]; exact Nat.mul_le_mul hE1 hW2
        have hW2 : W ≤ 2 ^ (2 * L) := by
          have h2L : 2 ^ (2 * L) = 2 ^ L * 2 ^ L := by rw [← Nat.pow_add, two_mul]
          rw [h2L]; exact le_trans hW_le (Nat.mul_le_mul_right _ hL_2L)
        have hΛ_le : 100 * (E + 1) * W * W + 1 ≤ 2 ^ (5 * L + 7) := by
          have h1 : (E + 1) * W * W ≤ 2 ^ (5 * L) := by
            have h5L : 2 ^ (5 * L) = 2 ^ (3 * L) * 2 ^ (2 * L) := by
              rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by clear * -; omega)
            rw [h5L]; exact Nat.mul_le_mul hEW hW2
          have h128 : 2 ^ (5 * L + 7) = 128 * 2 ^ (5 * L) := by rw [Nat.pow_add, mul_comm]
          have hp : 1 ≤ 2 ^ (5 * L) := Nat.two_pow_pos _
          have hrw : 100 * (E + 1) * W * W = 100 * ((E + 1) * W * W) := by clear * -; ring
          clear * - h1 h128 hp hrw; nlinarith
        have hΛ3 : (100 * (E + 1) * W * W + 1) ^ 3 ≤ 2 ^ (15 * L + 21) := by
          have h1 := Nat.pow_le_pow_left hΛ_le 3
          have h2 : (2 ^ (5 * L + 7)) ^ 3 = 2 ^ (15 * L + 21) := by
            rw [← Nat.pow_mul]; exact congrArg (2 ^ ·) (by clear * -; omega)
          exact le_trans h1 (le_of_eq h2)
        have h512 : 2 ^ (15 * L + 30) = 512 * 2 ^ (15 * L + 21) := by
          rw [show 15 * L + 30 = (15 * L + 21) + 9 by clear * -; omega, Nat.pow_add, mul_comm]
        have hs0_eq : s0 = 400 * (100 * (E + 1) * W * W + 1) ^ 3 := hdimS0 E W
        rw [hs0_eq, h512]; exact Nat.mul_le_mul (by decide : 400 ≤ 512) hΛ3
      have hV_big : 100 * (s0 * s0 * (E + 1)) + 100 * (s0 * 2 ^ L) + 100 * (L + 1) * 2 ^ (2 * L) + 1000 ≤ V := by
        have h1 : s0 * s0 * (E + 1) ≤ 2 ^ (31 * L + 60) := by
          have hs2 : s0 * s0 ≤ 2 ^ (30 * L + 60) := by
            have h30 : 2 ^ (30 * L + 60) = 2 ^ (15 * L + 30) * 2 ^ (15 * L + 30) := by
              rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by clear * -; omega)
            rw [h30]; exact Nat.mul_le_mul hs0_le_pow hs0_le_pow
          have hE1 : E + 1 ≤ 2 ^ L := le_trans (by clear * - hNE_le; omega) hL_2L
          have h31 : 2 ^ (31 * L + 60) = 2 ^ (30 * L + 60) * 2 ^ L := by
            rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by clear * -; omega)
          rw [h31]; exact Nat.mul_le_mul hs2 hE1
        have h2 : s0 * 2 ^ L ≤ 2 ^ (31 * L + 60) := by
          have ha : s0 * 2 ^ L ≤ 2 ^ (16 * L + 30) := by
            have h16 : 2 ^ (16 * L + 30) = 2 ^ (15 * L + 30) * 2 ^ L := by
              rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by clear * -; omega)
            rw [h16]; exact Nat.mul_le_mul_right _ hs0_le_pow
          exact le_trans ha (Nat.pow_le_pow_right (by decide) (by clear * -; omega))
        have h3 : (L + 1) * 2 ^ (2 * L) ≤ 2 ^ (31 * L + 60) := by
          have ha : (L + 1) * 2 ^ (2 * L) ≤ 2 ^ (3 * L) := by
            have h3L : 2 ^ (3 * L) = 2 ^ L * 2 ^ (2 * L) := by
              rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by clear * -; omega)
            rw [h3L]; exact Nat.mul_le_mul_right _ hL_2L
          exact le_trans ha (Nat.pow_le_pow_right (by decide) (by clear * -; omega))
        have h400 : 100 * (s0 * s0 * (E + 1)) + 100 * (s0 * 2 ^ L) + 100 * (L + 1) * 2 ^ (2 * L) + 1000 ≤ 2 ^ (32 * L + 80) := by
          have h1000 : 1000 ≤ 2 ^ (31 * L + 60) := le_trans (by decide : 1000 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by decide) (by clear * -; omega))
          have hmul : 100 * (L + 1) * 2 ^ (2 * L) = 100 * ((L + 1) * 2 ^ (2 * L)) := by clear * -; ring
          have h301 : 301 * 2 ^ (31 * L + 60) ≤ 2 ^ (32 * L + 80) := by
            have hlt' : 2 ^ (31 * L + 60) ≤ 2 ^ (32 * L + 71) := Nat.pow_le_pow_right (by decide) (by clear * -; omega)
            have h512' : 2 ^ (32 * L + 80) = 512 * 2 ^ (32 * L + 71) := by
              rw [show 32 * L + 80 = (32 * L + 71) + 9 by clear * -; omega, Nat.pow_add, mul_comm]
            exact le_trans (Nat.mul_le_mul (by decide : 301 ≤ 512) hlt') (le_of_eq h512'.symm)
          clear * - h1 h2 h3 h1000 hmul h301; omega
        exact le_trans h400 (hpow_le_V (32 * L + 80) le_rfl)
      have hs0_ge1 : 1 ≤ s0 := by
        dsimp only [s0, dimerS0]
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 400) (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.succ_pos _)
      have hs0_le_s0sq : s0 ≤ s0 * s0 := Nat.le_mul_of_pos_right s0 hs0_ge1
      have hs0sq_le_E : s0 * s0 ≤ s0 * s0 * (E + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have h100_L2 : 100 * (L + 1) * 2 ^ (2 * L) = 100 * ((L + 1) * 2 ^ (2 * L)) := by clear * -; ring
      have hs0_V : s0 + E + W + 100 ≤ V := by
        have hW_b : W ≤ (L + 1) * 2 ^ (2 * L) := le_trans hW_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
        clear * - hs0_le_s0sq hs0sq_le_E hW_b hNE_le hV_ge_base hV_big h100_L2; omega
      have haddShift_le : 2 * (6 * (s0 * s0 * Mneg) + sumSqNeg) + 20 * 2 ^ L + 200 ≤ V := by
        have hM_s0 : s0 * s0 * Mneg ≤ s0 * s0 * (E + 1) := Nat.mul_le_mul_left _ (by omega)
        have h2L_b : 2 ^ L ≤ (L + 1) * 2 ^ (2 * L) := by
          have h1 : 2 ^ L ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by decide) (by omega)
          exact le_trans h1 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
        have hL2 : 12 * L * 2 ^ (2 * L) ≤ 12 * ((L + 1) * 2 ^ (2 * L)) := by
          have h1 : L * 2 ^ (2 * L) ≤ (L + 1) * 2 ^ (2 * L) := Nat.mul_le_mul_right _ (Nat.le_succ _)
          have h2 : 12 * L * 2 ^ (2 * L) = 12 * (L * 2 ^ (2 * L)) := by clear * -; ring
          clear * - h1 h2; omega
        clear * - hM_s0 hSq_le h2L_b hL2 hV_big h100_L2; omega
      -- Pass 1
      obtain ⟨sS0, hsS0_run, hsS0_mem, hsS0_hdr1, hsS0_r2, hsS0_r3, hsS0_r11, hsS0_r12, hsS0_r13, hsS0_r15⟩ :=
        negSubPass1BImp_run hparse hlen_L hxs_getD_lt hV_ge_base hW_V hSq_V hM_ge hmem_getD hsv_r2 hsv_r3 hsv_r13 hs0_V
      -- Header Pass
      set addShift := 6 * (s0 * s0 * Mneg) + sumSqNeg
      set ecs' := encZAddNat (encZScaleNat 4 (xs[2]?.getD 0)) (2 * addShift)
      set negCs' := encZNegNat ecs'
      set hdrList := [N + 2 * Mneg, Ppos + 3 * Mneg,
        encZAddNat (encZAddNat (encZScaleNat 4 (xs[3]?.getD 0)) 2) negCs',
        encZAddNat (encZAddNat (encZScaleNat 4 (xs[4]?.getD 0)) 3) negCs']
      obtain ⟨sHdr, hsHdr_run, hsHdr_min, hsHdr_mout, hsHdr_r2, hsHdr_r3, hsHdr_r11, hsHdr_r13, hsHdr_r14⟩ :=
        negSubHdrBImp_run hparse hlen_L hxs_getD_le hMneg_le hV_ge_base hV_big hs0_le_s0sq hs0sq_le_E haddShift_le hM_ge
          hsS0_mem hsS0_hdr1 hsS0_r2 hsS0_r3 hsS0_r11 hsS0_r12 hsS0_r13 hsS0_r15
      -- Pass 2
      set origSites := (List.range N).flatMap fun q => [xs[5 + 2 * q]?.getD 0, xs[5 + 2 * q + 1]?.getD 0]
      set pref2 := hdrList ++ origSites
      have hpref2_len : pref2.length = 4 + 2 * N := by
        dsimp only [pref2, hdrList, origSites]; rw [List.length_append, List.length_flatMap]
        simp [List.map_const', List.sum_replicate, mul_comm]
      obtain ⟨sL2, hsL2_run, hsL2_min, hsL2_mout, hsL2_r2, hsL2_r3, hsL2_r11, hsL2_r13, hsL2_r14⟩ :=
        negSubPass2BImp_run hparse hlen_L hxs_getD_le hV_ge_base hM_ge rfl hsHdr_min hsHdr_mout
          hsHdr_r2 hsHdr_r3 hsHdr_r11 hsHdr_r13 hsHdr_r14
      -- Pass 3
      set apexSites := (List.range E).flatMap fun j =>
        let base := 5 + 2 * N + 3 * j
        let ew := xs[base + 2]?.getD 0
        if ew % 2 == 1 then
          let u := xs[base]?.getD 0; let v := xs[base + 1]?.getD 0
          let t := orientTriApexEnc (xs[5 + 2 * u]?.getD 0) (xs[5 + 2 * u + 1]?.getD 0)
            (xs[5 + 2 * v]?.getD 0) (xs[5 + 2 * v + 1]?.getD 0)
          [t.1, t.2.1, t.2.2.1, t.2.2.2]
        else []
      set pref3 := pref2 ++ apexSites
      have hpref3_len : pref3.length ≤ 4 + 2 * N + 4 * E := by
        dsimp only [pref3]; rw [List.length_append, hpref2_len]
        have hap : apexSites.length ≤ 4 * E := by
          dsimp only [apexSites]; rw [List.length_flatMap]
          have hgen : ∀ n, ((List.range n).map fun j =>
              (let base := 5 + 2 * N + 3 * j; let ew := xs[base + 2]?.getD 0
               if ew % 2 == 1 then
                 let u := xs[base]?.getD 0; let v := xs[base + 1]?.getD 0
                 let t := orientTriApexEnc (xs[5 + 2 * u]?.getD 0) (xs[5 + 2 * u + 1]?.getD 0)
                   (xs[5 + 2 * v]?.getD 0) (xs[5 + 2 * v + 1]?.getD 0)
                 [t.1, t.2.1, t.2.2.1, t.2.2.2]
               else []).length).sum ≤ 4 * n := fun n => by
            induction n with
            | zero => simp
            | succ m ih =>
              rw [List.range_succ, List.map_append, List.sum_append]
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              have hstep : (let base := 5 + 2 * N + 3 * m; let ew := xs[base + 2]?.getD 0
                if ew % 2 == 1 then
                  let u := xs[base]?.getD 0; let v := xs[base + 1]?.getD 0
                  let t := orientTriApexEnc (xs[5 + 2 * u]?.getD 0) (xs[5 + 2 * u + 1]?.getD 0)
                    (xs[5 + 2 * v]?.getD 0) (xs[5 + 2 * v + 1]?.getD 0)
                  [t.1, t.2.1, t.2.2.1, t.2.2.2]
                else []).length ≤ 4 := by dsimp only; split_ifs <;> simp
              dsimp only at ih hstep ⊢; clear * - ih hstep; omega
          exact hgen E
        omega
      obtain ⟨sL3, hsL3_run, hsL3_min, hsL3_mout, hsL3_r2, hsL3_r3, hsL3_r11, hsL3_r13, hsL3_r14⟩ :=
        negSubPass3BImp_run hparse hlen_L hxs_getD_le hV_ge_base hM_ge hpref2_len hsL2_min hsL2_mout
          hsL2_r2 hsL2_r3 hsL2_r11 hsL2_r13 hsL2_r14
      -- Pass 4
      set posWeights := (List.range E).flatMap fun j =>
        let base := 5 + 2 * N + 3 * j
        let ew := xs[base + 2]?.getD 0
        if ew % 2 == 0 && ew != 0 then [xs[base]?.getD 0, xs[base + 1]?.getD 0, 4 * (ew / 2)] else []
      set pref4 := pref3 ++ posWeights
      have hpref4_len : pref4.length ≤ 4 + 2 * N + 7 * E := by
        dsimp only [pref4]; rw [List.length_append]
        have hp4 : posWeights.length ≤ 3 * E := by
          dsimp only [posWeights]; rw [List.length_flatMap]
          have hgen : ∀ n, ((List.range n).map fun j =>
              (let base := 5 + 2 * N + 3 * j; let ew := xs[base + 2]?.getD 0
               if ew % 2 == 0 && ew != 0 then [xs[base]?.getD 0, xs[base + 1]?.getD 0, 4 * (ew / 2)] else []).length).sum ≤ 3 * n := fun n => by
            induction n with
            | zero => simp
            | succ m ih =>
              rw [List.range_succ, List.map_append, List.sum_append]
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              have hstep : (let base := 5 + 2 * N + 3 * m; let ew := xs[base + 2]?.getD 0
                if ew % 2 == 0 && ew != 0 then [xs[base]?.getD 0, xs[base + 1]?.getD 0, 4 * (ew / 2)] else []).length ≤ 3 := by
                dsimp only; split_ifs <;> simp
              dsimp only at ih hstep ⊢; clear * - ih hstep; omega
          exact hgen E
        omega
      obtain ⟨sL4, hsL4_run, hsL4_min, hsL4_mout, hsL4_r2, hsL4_r3, hsL4_r11, hsL4_r13, hsL4_r14⟩ :=
        negSubPass4BImp_run hparse hlen_L hxs_getD_le hV_ge_base hM_ge hpref3_len hsL3_min hsL3_mout
          hsL3_r2 hsL3_r3 hsL3_r11 hsL3_r13 hsL3_r14
      -- Setup before Pass 5
      obtain ⟨p5a, hp5a_eq, _, hp5a_m, hp5a_s, hp5a_u⟩ := exists_setReg sL4 12 (4 * s0)
      obtain ⟨p5b, hp5b_eq, _, hp5b_m, hp5b_s, hp5b_u⟩ := exists_setReg p5a 15 (s0 * s0)
      obtain ⟨p5c, hp5c_eq, _, hp5c_m, hp5c_s, hp5c_u⟩ := exists_setReg p5b 15 (2 * (s0 * s0))
      obtain ⟨p5d, hp5d_eq, _, hp5d_m, hp5d_s, hp5d_u⟩ := exists_setReg p5c 4 0
      have hst_p5a := imp_assign_step (dst := 12) (e := .mul (.const 4) (.reg 11)) (V := V) (M := M) hp5a_eq
        (by simp [RExpr.eval, hsL4_r11])
        (by simp only [RExpr.maxVal, RExpr.eval, hsL4_r11]; (repeat' apply max_le); all_goals (clear * - hs0_le_s0sq hs0sq_le_E hV_big; omega))
      have hp5a_r11 : p5a.regs 11 = s0 := (hp5a_u 11 (by decide)).trans hsL4_r11
      have hst_p5b := imp_assign_step (dst := 15) (e := .mul (.reg 11) (.reg 11)) (V := V) (M := M) hp5b_eq
        (by simp [RExpr.eval, hp5a_r11])
        (by simp only [RExpr.maxVal, RExpr.eval, hp5a_r11]; (repeat' apply max_le); all_goals (clear * - hs0_le_s0sq hs0sq_le_E hV_big; omega))
      have hst_p5c := imp_assign_step (dst := 15) (e := .mul (.const 2) (.reg 15)) (V := V) (M := M) hp5c_eq
        (by simp [RExpr.eval, hp5b_s])
        (by simp only [RExpr.maxVal, RExpr.eval, hp5b_s]; (repeat' apply max_le); all_goals (clear * - hs0sq_le_E hV_big; omega))
      have hst_p5d := imp_assign_step (dst := 4) (e := .const 0) (V := V) (M := M) hp5d_eq rfl (by simp [RExpr.maxVal])
      have hp5d_m : p5d.mem = sL4.mem := hp5d_m.trans (hp5c_m.trans (hp5b_m.trans hp5a_m))
      have hp5d_pres : ∀ r : Fin 16, r ≠ 4 → r ≠ 12 → r ≠ 15 → p5d.regs r = sL4.regs r := fun r h4 h12 h15 =>
        (hp5d_u r h4).trans ((hp5c_u r h15).trans ((hp5b_u r h15).trans (hp5a_u r h12)))
      -- Pass 5
      obtain ⟨sL5, hsL5_run, hsL5_mout, hsL5_r13, hsL5_r14⟩ :=
        negSubPass5BImp_run hparse hlen_L hxs_getD_le hV_ge_base hV_big hs0_le_s0sq hs0sq_le_E hM_ge hpref4_len
          (fun j hj => by rw [hp5d_m]; exact hsL4_min j hj)
          (fun j hj => by rw [hp5d_m]; exact hsL4_mout j hj)
          ((hp5d_pres 2 (by decide) (by decide) (by decide)).trans hsL4_r2)
          ((hp5d_pres 3 (by decide) (by decide) (by decide)).trans hsL4_r3)
          hp5d_s
          ((hp5d_u 12 (by decide)).trans ((hp5c_u 12 (by decide)).trans ((hp5b_u 12 (by decide)).trans hp5a_s)))
          ((hp5d_pres 13 (by decide) (by decide) (by decide)).trans hsL4_r13)
          ((hp5d_pres 14 (by decide) (by decide) (by decide)).trans hsL4_r14)
          ((hp5d_u 15 (by decide)).trans hp5c_s)
      -- Assemble full run
      have hres_eq : negSubToTriFlat xs = pref4 ++ ((List.range E).foldl (fun (acc : ℕ × List ℕ) j =>
          let base := 5 + 2 * N + 3 * j; let ew := xs[base + 2]?.getD 0
          if ew % 2 == 1 then
            let k := acc.1
            (k + 1, acc.2 ++ [xs[base]?.getD 0, N + 2 * k, 4 * s0, xs[base + 1]?.getD 0, N + 2 * k,
              4 * s0 * (ew / 2), N + 2 * k, N + 2 * k + 1, 2 * (s0 * s0)])
          else acc) (0, [])).2 := by
        unfold negSubToTriFlat; rw [hparse]
        dsimp only
        rw [hN_eq, hE_eq]
      have hbody_run : negSubBodyBImp.Run sv sL5 (N * 45 + E * 820 + 700) V M :=
        (hsS0_run.seq (hsHdr_run.seq (hsL2_run.seq (hsL3_run.seq (hsL4_run.seq
          (hst_p5a.seq (hst_p5b.seq (hst_p5c.seq (hst_p5d.seq (hsL5_run.seq (BImp.Run.skip _ V M))))))))))).mono
          (by clear * -; simp [RExpr.steps]; omega) le_rfl le_rfl
      have hbr := BImp.Run.ifNz_true (c := .reg 1) (e := .skip)
        (by simp [RExpr.eval, hsv_r1]) (by simp [RExpr.maxVal, hsv_r1]; clear * - hV_ge_base; omega) hbody_run
      have htot_run : negSubToTriBImp.Run st sL5 (pSteps.eval L) V M :=
        (hp1.seq (hp2.seq (hsv_run.seq (hbr.seq (BImp.Run.skip _ V M))))).mono
          (by simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, RExpr.steps]
              clear * - hlen_L hNE_le; omega) le_rfl le_rfl
      have hfold_len : (((List.range E).foldl (fun (acc : ℕ × List ℕ) j =>
          let base := 5 + 2 * N + 3 * j; let ew := xs[base + 2]?.getD 0
          if ew % 2 == 1 then
            let k := acc.1
            (k + 1, acc.2 ++ [xs[base]?.getD 0, N + 2 * k, 4 * s0, xs[base + 1]?.getD 0, N + 2 * k,
              4 * s0 * (ew / 2), N + 2 * k, N + 2 * k + 1, 2 * (s0 * s0)])
          else acc) (0, [])).2).length ≤ 9 * E := by
        let f5 (n : ℕ) : ℕ × List ℕ := (List.range n).foldl (fun (acc : ℕ × List ℕ) j =>
          let base := 5 + 2 * N + 3 * j; let ew := xs[base + 2]?.getD 0
          if ew % 2 == 1 then
            let k := acc.1
            (k + 1, acc.2 ++ [xs[base]?.getD 0, N + 2 * k, 4 * s0, xs[base + 1]?.getD 0, N + 2 * k,
              4 * s0 * (ew / 2), N + 2 * k, N + 2 * k + 1, 2 * (s0 * s0)])
          else acc) (0, [])
        have hgen : ∀ n, (f5 n).1 ≤ n ∧ (f5 n).2.length = 9 * (f5 n).1 := fun n => by
          induction n with
          | zero => simp [f5]
          | succ m ih =>
            dsimp only [f5] at ih ⊢
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            split_ifs
            · simp only [List.length_append, List.length_cons, List.length_nil]; omega
            · omega
        exact le_trans (le_of_eq (hgen E).2) (Nat.mul_le_mul_left 9 (hgen E).1)
      have hres_len : (negSubToTriFlat xs).length ≤ 4 + 2 * N + 16 * E := by
        rw [hres_eq, List.length_append]; clear * - hpref4_len hfold_len; omega
      refine ⟨sL5, htot_run, (bimpRun_out_eq negSubToTriBImp_noWriteUnary htot_run).trans hout_nil,
        by rw [hres_eq]; exact hsL5_r14,
        by rw [hsL5_r13]; clear * - hres_len hlen_L hNE_le hV_ge_base; omega,
        by rw [hsL5_r13]; clear * - hres_len hlen_L hNE_le hM_ge; omega,
        by simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
           clear * - hres_len hNE_le; omega,
        fun j hj => by
          have hj' : j < (pref4 ++ ((List.range E).foldl (fun (acc : ℕ × List ℕ) j =>
            let base := 5 + 2 * N + 3 * j; let ew := xs[base + 2]?.getD 0
            if ew % 2 == 1 then
              let k := acc.1
              (k + 1, acc.2 ++ [xs[base]?.getD 0, N + 2 * k, 4 * s0, xs[base + 1]?.getD 0, N + 2 * k,
                4 * s0 * (ew / 2), N + 2 * k, N + 2 * k + 1, 2 * (s0 * s0)])
            else acc) (0, [])).2).length := by rw [← hres_eq]; exact hj
          rw [hsL5_r13, hsL5_mout j hj', ← hres_eq, List.getElem?_eq_getElem hj]; rfl⟩

/-! ### 6E.4 Complete Stage 10 & Combined Stages 7–10 Pipeline (`stage10`, `stage7to10`) -/

/-- Structural Stage 10 transform: two `scale3Step` rounds (giving mod-9 separation)
    followed by `negSubToTri` (replacing all negative edges with positive-weight triangles). -/
def stage10Struct (G : GridHeisInt) : RawWeightedTriInstance :=
  negSubToTriStruct (scale3StepStruct (scale3StepStruct G))

/-- Flat `List ℕ → List ℕ` implementation of Stage 10. -/
def stage10Flat (xs : List ℕ) : List ℕ :=
  negSubToTriFlat (scale3StepFlat (scale3StepFlat xs))

/-- **Polynomial-Time TM2 Computability of `stage10Flat`**. -/
theorem stage10Flat_polyTimeComputable : PolyTimeComputable (liftNatListFn stage10Flat) :=
  liftNatListFn_comp_polyTimeComputable
    (liftNatListFn_comp_polyTimeComputable scale3StepFlat_polyTimeComputable scale3StepFlat_polyTimeComputable)
    negSubToTriFlat_polyTimeComputable

/-- **Master Stage 10 Specification**: maps any `triAdj`-embedded `GridHeisInt` with gap `≥ 4`
    to a canonical positive-integer-weight `RawWeightedTriInstance` with exact flat agreement,
    linear site/edge blowup, polynomial weights and thresholds, gap `≥ 4`, and exact YES/NO soundness! -/
theorem stage10Struct_spec (G : GridHeisInt) (hwf : G.WellFormed)
    (htri : ∀ e ∈ G.edges, triAdj (G.sites[e.1]?.getD (0, 0)) (G.sites[e.2.1]?.getD (0, 0)))
    (hgap : G.alpha + 4 ≤ G.beta) :
    let inst := stage10Struct G
    let U0 := (G.edges.length + 1) * dimerW G.constShift G.edges
    stage10Flat (gridHeisIntToNatList G) = rawWeightedTriToNatList inst ∧
    ∃ hwf' : inst.WellFormed,
      inst.sites.length ≤ G.N + 26 * G.edges.length ∧
      inst.weights.length ≤ 27 * G.edges.length ∧
      (∀ e ∈ inst.weights, 0 < e.2.2 ∧ e.2.2 ≤ dimerWIter 3 U0) ∧
      inst.alpha + 4 ≤ inst.beta ∧
      inst.alpha.natAbs ≤ 64 * (G.alpha.natAbs + 1) + dimerWIter 3 U0 ∧
      inst.beta.natAbs ≤ 64 * (G.beta.natAbs + 1) + dimerWIter 3 U0 ∧
      (groundEnergy (G.toSignedHeisHam hwf).toMatrix ≤ (G.alpha : ℝ) →
        groundEnergy (inst.toInstance hwf').ham ≤ (inst.alpha : ℝ)) ∧
      ((G.beta : ℝ) ≤ groundEnergy (G.toSignedHeisHam hwf).toMatrix →
        (inst.beta : ℝ) ≤ groundEnergy (inst.toInstance hwf').ham) := by
  intro inst U0
  set G2 := scale3StepStruct (scale3StepStruct G)
  obtain ⟨hflat2, hwf2, hN2, hE2, htri2, hres2, hneg2, hW2, hgap2, ha2, hb2, hY2, hN2_sp⟩ :=
    scale3StepIter2_spec G hwf htri hgap
  have hflat10 : stage10Flat (gridHeisIntToNatList G) = rawWeightedTriToNatList inst := by
    unfold stage10Flat; dsimp only [inst, stage10Struct]
    rw [hflat2, negSubToTriFlat_eq G2 hwf2 htri2]
  obtain ⟨hwf', hS', hW', hwt', hgap', ha', hb', hY', hN'⟩ :=
    negSubToTriStruct_spec G2 hwf2 htri2 hres2 hneg2 hgap2
  have hU2_pos : 1 ≤ (G2.edges.length + 1) * dimerW G2.constShift G2.edges :=
    Nat.mul_pos (Nat.succ_pos _) (by unfold dimerW; omega)
  have hdim3_eq : dimerWIter 3 U0 = scale3WStep (scale3WStep (scale3WStep U0)) := rfl
  have hbound_U2 : 10 ^ 20 * ((G2.edges.length + 1) * dimerW G2.constShift G2.edges) ^ 20 ≤ dimerWIter 3 U0 := by
    rw [hdim3_eq]
    have h1 : 10 ^ 20 * ((G2.edges.length + 1) * dimerW G2.constShift G2.edges) ^ 20 ≤
        10 ^ 21 * ((G2.edges.length + 1) * dimerW G2.constShift G2.edges) ^ 21 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hU2_pos (by decide))
    have h2 : 10 ^ 21 * ((G2.edges.length + 1) * dimerW G2.constShift G2.edges) ^ 21 ≤
        10 ^ 21 * (scale3WStep (scale3WStep U0)) ^ 21 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW2 21)
    exact le_trans h1 h2
  change G2.N = G.N + 8 * G.edges.length at hN2
  change G2.edges.length = 9 * G.edges.length at hE2
  change G2.alpha.natAbs ≤ 16 * G.alpha.natAbs + 5 at ha2
  change G2.beta.natAbs ≤ 16 * G.beta.natAbs + 5 at hb2
  dsimp only [inst, stage10Struct]
  have hG2_eq : scale3StepStruct (scale3StepStruct G) = G2 := rfl
  rw [hG2_eq]
  refine ⟨hflat10, hwf', by clear * - hS' hN2 hE2; omega, by clear * - hW' hE2; omega,
    fun e he => ⟨(hwt' e he).1, le_trans (hwt' e he).2 hbound_U2⟩,
    hgap', by clear * - ha' ha2 hbound_U2; omega, by clear * - hb' hb2 hbound_U2; omega,
    fun h => hY' (hY2 h), fun h => hN' (hN2_sp h)⟩

/-- Structural Stages 7–10 compiler: any `R`-local `GridHeisInt` → positive-weight `RawWeightedTriInstance`. -/
def stage7to10Struct (R : ℕ) (G : GridHeisInt) : RawWeightedTriInstance :=
  stage10Struct (stage9Struct (stage8Struct (deg3Radius R) (stage7Struct R G)))

/-- Flat `List ℕ → List ℕ` implementation of Stages 7–10. -/
def stage7to10Flat (R : ℕ) : List ℕ → List ℕ :=
  stage10Flat ∘ stage9Flat ∘ stage8Flat (deg3Radius R) ∘ stage7Flat R

/-- **Polynomial-Time TM2 Computability of `stage7to10Flat R`** for any fixed locality radius `R`. -/
theorem stage7to10Flat_polyTimeComputable (R : ℕ) :
    PolyTimeComputable (liftNatListFn (stage7to10Flat R)) :=
  liftNatListFn_comp_polyTimeComputable
    (liftNatListFn_comp_polyTimeComputable
      (liftNatListFn_comp_polyTimeComputable (stage7Flat_polyTimeComputable R)
        (stage8Flat_polyTimeComputable (deg3Radius R)))
      stage9Flat_polyTimeComputable)
    stage10Flat_polyTimeComputable

lemma nat_poly_step {a C1 D1 C2 D2 B : ℕ} (ha : a ≤ C1 * B ^ D1) :
    C2 * a ^ D2 ≤ (C2 * C1 ^ D2) * B ^ (D1 * D2) := by
  calc C2 * a ^ D2 ≤ C2 * (C1 * B ^ D1) ^ D2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha D2)
    _ = (C2 * C1 ^ D2) * B ^ (D1 * D2) := by rw [mul_pow, ← pow_mul, mul_assoc]

set_option maxHeartbeats 800000 in
/-- **MASTER STAGES 7–10 SPECIFICATION**: maps any `R`-local `GridHeisInt` with gap `≥ 4`
    to a canonical positive-integer-weight `RawWeightedTriInstance` with exact flat agreement,
    linear site/edge blowup, explicit polynomial weight and threshold bounds, gap `≥ 4`,
    and exact YES/NO ground-energy soundness! -/
theorem stage7to10_spec (R : ℕ) :
    ∃ (C D : ℕ), 1 ≤ C ∧
      ∀ (G : GridHeisInt) (hwf : G.WellFormed),
        (∀ e (he : e ∈ G.edges),
          |(G.sites[e.1]'(by have h0 := hwf.2.2.1 e he; have hs : G.sites.length = G.N := hwf.1; omega)).1 -
            (G.sites[e.2.1]'(by have h0 := hwf.2.2.1 e he; have hs : G.sites.length = G.N := hwf.1; omega)).1| ≤ (R : ℤ) ∧
          |(G.sites[e.1]'(by have h0 := hwf.2.2.1 e he; have hs : G.sites.length = G.N := hwf.1; omega)).2 -
            (G.sites[e.2.1]'(by have h0 := hwf.2.2.1 e he; have hs : G.sites.length = G.N := hwf.1; omega)).2| ≤ (R : ℤ)) →
        G.alpha + 4 ≤ G.beta →
        let inst := stage7to10Struct R G
        let B := G.N + G.edges.length + dimerW G.constShift G.edges + G.alpha.natAbs + G.beta.natAbs + 1
        stage7to10Flat R (gridHeisIntToNatList G) = rawWeightedTriToNatList inst ∧
        ∃ hwf' : inst.WellFormed,
          inst.sites.length ≤ C * (G.N + G.edges.length + 1) ∧
          inst.weights.length ≤ C * (G.edges.length + 1) ∧
          (∀ e ∈ inst.weights, 0 < e.2.2 ∧ e.2.2 ≤ C * B ^ D) ∧
          inst.alpha + 4 ≤ inst.beta ∧
          inst.alpha.natAbs ≤ C * B ^ D ∧
          inst.beta.natAbs ≤ C * B ^ D ∧
          (groundEnergy (G.toSignedHeisHam hwf).toMatrix ≤ (G.alpha : ℝ) →
            groundEnergy (inst.toInstance hwf').ham ≤ (inst.alpha : ℝ)) ∧
          ((G.beta : ℝ) ≤ groundEnergy (G.toSignedHeisHam hwf).toMatrix →
            (inst.beta : ℝ) ≤ groundEnergy (inst.toInstance hwf').ham) := by
  obtain ⟨K7, hK7⟩ : ∃ x : ℕ, x = deg3Rounds R := ⟨_, rfl⟩
  obtain ⟨K8, hK8⟩ : ∃ x : ℕ, x = routeSubdivRounds (deg3Radius R) := ⟨_, rfl⟩
  obtain ⟨c7, hc7⟩ := dimerWIter_poly (K7 + 1)
  obtain ⟨c8, hc8⟩ := dimerWIter_poly K8
  obtain ⟨c9, hc9⟩ := dimerWIter_poly 4
  obtain ⟨c10, hc10⟩ := dimerWIter_poly 3
  -- Keep all giant stage constants opaque so `whnf` never expands `21 ^ 4` or `10 ^ 21`!
  obtain ⟨p7, hp7⟩ : ∃ x : ℕ, x = 21 ^ (K7 + 1) := ⟨_, rfl⟩
  obtain ⟨p8, hp8⟩ : ∃ x : ℕ, x = 21 ^ K8 := ⟨_, rfl⟩
  obtain ⟨p9, hp9⟩ : ∃ x : ℕ, x = 21 ^ 4 := ⟨_, rfl⟩
  obtain ⟨p10, hp10⟩ : ∃ x : ℕ, x = 21 ^ 3 := ⟨_, rfl⟩
  obtain ⟨C7, hC7⟩ : ∃ x : ℕ, x = (3 ^ (K7 + 1) + 1) * (c7 + 1) := ⟨_, rfl⟩
  obtain ⟨D7, hD7⟩ : ∃ x : ℕ, x = 2 * p7 + 1 := ⟨_, rfl⟩
  obtain ⟨C8, hC8⟩ : ∃ x : ℕ, x = (3 ^ (K7 + 1 + K8) + 1) * ((c8 + 1) * C7 ^ p8) := ⟨_, rfl⟩
  obtain ⟨D8, hD8⟩ : ∃ x : ℕ, x = D7 * p8 + 1 := ⟨_, rfl⟩
  obtain ⟨C9, hC9⟩ : ∃ x : ℕ, x = (135 * 3 ^ (K7 + 1 + K8) + 1) * ((c9 + 1) * C8 ^ p9) := ⟨_, rfl⟩
  obtain ⟨D9, hD9⟩ : ∃ x : ℕ, x = D8 * p9 + 1 := ⟨_, rfl⟩
  obtain ⟨C10, hC10⟩ : ∃ x : ℕ, x = (c10 + 1) * C9 ^ p10 := ⟨_, rfl⟩
  obtain ⟨D10, hD10⟩ : ∃ x : ℕ, x = D9 * p10 := ⟨_, rfl⟩
  obtain ⟨Cthr, hCthr⟩ : ∃ x : ℕ, x = 64 * 256 * 4 ^ K8 * 4 ^ (K7 + 1) * 16 + 100000 := ⟨_, rfl⟩
  obtain ⟨Csite, hCsite⟩ : ∃ x : ℕ, x = 1 + 3 ^ (K7 + 1) + 3 ^ (K7 + 1 + K8) + 131 * 3 ^ (K7 + 1 + K8) + 26 * 135 * 3 ^ (K7 + 1 + K8) + 27 * 135 * 3 ^ (K7 + 1 + K8) := ⟨_, rfl⟩
  obtain ⟨Ctot, hCtot⟩ : ∃ x : ℕ, x = C10 + Cthr + Csite + 1 := ⟨_, rfl⟩
  obtain ⟨Dtot, hDtot⟩ : ∃ x : ℕ, x = D10 + 1 := ⟨_, rfl⟩
  refine ⟨Ctot, Dtot, by omega, ?_⟩
  intro G hwf hrad hgap inst B
  have hB1 : 1 ≤ B := by clear * -; dsimp only [B]; omega
  -- Stage 7 (keep intermediate structs opaque so `whnf` never unfolds `Nat.clog` / `stage8Struct`)
  obtain ⟨G7, hG7⟩ : ∃ x : StarGridInt, x = stage7Struct R G := ⟨_, rfl⟩
  obtain ⟨hfl7, hinv7, hdeg7, hN7, hE7, hW7, hgap7, ha7, hb7, hsp7⟩ := stage7Struct_spec R G hwf hrad hgap
  rw [← hG7] at hfl7 hinv7 hdeg7 hN7 hE7 hW7 hgap7 ha7 hb7 hsp7
  rw [← hK7] at hN7 hE7 hW7 ha7 hb7
  -- Stage 8
  obtain ⟨P8, hP8⟩ : ∃ x : GridPathInt, x = stage8Struct (deg3Radius R) G7 := ⟨_, rfl⟩
  set H7 := G7.toGridSignedHeis (deg3Radius R) hinv7
  have hfl8 := stage8Flat_eq (deg3Radius R) G7 hinv7 hdeg7
  obtain ⟨_, hpath8, hN8, hE8, hW8, hgap8, ha8, hb8, hch8, hhv8, hbox8, hsp8⟩ :=
    stage8Struct_spec (deg3Radius R) G7 hinv7 hdeg7
  rw [← hP8] at hfl8 hpath8 hN8 hE8 hW8 hgap8 ha8 hb8 hch8 hhv8 hbox8 hsp8
  rw [← hK8] at hN8 hE8 hW8 ha8 hb8
  -- Build `CrossingInv` for `(allCrossPts H7).dedup`
  set cs8 := (allCrossPts H7).dedup
  have hcross8 : P8.toGridHeisInt.CrossingInv cs8 := by
    refine ⟨hpath8.1, List.nodup_dedup _, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_map.mp he with ⟨it, hit, rfl⟩
      rcases hch8 it hit with htri | ⟨c, hc, hhv⟩
      · exact Or.inl htri
      · exact Or.inr ⟨c, List.mem_dedup.mpr hc, hhv⟩
    · intro c hc
      have hc' : c ∈ allCrossPts H7 := List.mem_dedup.mp hc
      obtain ⟨⟨itH, hitH, hH⟩, ⟨itV, hitV, hV⟩⟩ := hhv8 c hc'
      exact ⟨⟨itH.1, List.mem_map.mpr ⟨itH, hitH, rfl⟩, hH⟩,
             ⟨itV.1, List.mem_map.mpr ⟨itV, hitV, rfl⟩, hV⟩⟩
    · intro c hc d hd hW hE hN hS
      exact hbox8 c (List.mem_dedup.mp hc) d hd hW hE hN hS
  -- Stage 9
  obtain ⟨G9, hG9⟩ : ∃ x : GridHeisInt, x = stage9Struct P8 := ⟨_, rfl⟩
  obtain ⟨hfl9, hwf9, htri9, hN9, hE9, hW9, hgap9, ha9, hb9, hsp9⟩ :=
    stage9Struct_spec P8 cs8 hpath8 hcross8 hgap8
  rw [← hG9] at hfl9 hwf9 htri9 hN9 hE9 hW9 hgap9 ha9 hb9 hsp9
  -- Stage 10
  obtain ⟨inst', hinst'⟩ : ∃ x : RawWeightedTriInstance, x = stage10Struct G9 := ⟨_, rfl⟩
  have hspec10 := stage10Struct_spec G9 hwf9 htri9 hgap9
  dsimp only at hspec10
  rw [← hinst'] at hspec10
  obtain ⟨hfl10, hwf10, hN10, hW10_len, hwt10, hgap10, ha10, hb10, hY10, hN10_sp⟩ := hspec10
  have hinst_eq : inst = inst' := by
    dsimp only [inst, stage7to10Struct]; rw [← hG7, ← hP8, ← hG9, ← hinst']
  rw [hinst_eq]
  -- Flat agreement
  have hflat : stage7to10Flat R (gridHeisIntToNatList G) = rawWeightedTriToNatList inst' := by
    unfold stage7to10Flat; dsimp only [Function.comp_apply]
    rw [hfl7, hfl8, hfl9, hfl10]
  -- Spectral soundness
  have hY : groundEnergy (G.toSignedHeisHam hwf).toMatrix ≤ (G.alpha : ℝ) →
      groundEnergy (inst'.toInstance hwf10).ham ≤ (inst'.alpha : ℝ) := fun h =>
    hY10 ((hsp9 hwf9).1 ((hsp8 hpath8.1).1 ((hsp7 hinv7.1.1).1 h)))
  have hN_sp : (G.beta : ℝ) ≤ groundEnergy (G.toSignedHeisHam hwf).toMatrix →
      (inst'.beta : ℝ) ≤ groundEnergy (inst'.toInstance hwf10).ham := fun h =>
    hN10_sp ((hsp9 hwf9).2 ((hsp8 hpath8.1).2 ((hsp7 hinv7.1.1).2 h)))
  -- Edge and site counts
  have hE8_bd : P8.items.length ≤ 3 ^ (K7 + 1 + K8) * G.edges.length := by
    calc P8.items.length ≤ 3 ^ K8 * G7.edges.length := hE8
      _ ≤ 3 ^ K8 * (3 ^ (K7 + 1) * G.edges.length) := Nat.mul_le_mul_left _ hE7
      _ = 3 ^ (K7 + 1 + K8) * G.edges.length := by rw [← mul_assoc, ← pow_add, add_comm K8]
  have hE9_bd : G9.edges.length ≤ 135 * 3 ^ (K7 + 1 + K8) * G.edges.length := by
    calc G9.edges.length ≤ 135 * P8.items.length := hE9
      _ ≤ 135 * (3 ^ (K7 + 1 + K8) * G.edges.length) := Nat.mul_le_mul_left _ hE8_bd
      _ = 135 * 3 ^ (K7 + 1 + K8) * G.edges.length := by ring
  have hN8_bd : P8.N ≤ G.N + (3 ^ (K7 + 1) + 3 ^ (K7 + 1 + K8)) * G.edges.length := by
    have h1 : (3 ^ K8 - 1) * G7.edges.length ≤ 3 ^ K8 * (3 ^ (K7 + 1) * G.edges.length) :=
      Nat.mul_le_mul (Nat.sub_le _ _) hE7
    have h2 : 3 ^ K8 * (3 ^ (K7 + 1) * G.edges.length) = 3 ^ (K7 + 1 + K8) * G.edges.length := by
      rw [← mul_assoc, ← pow_add, add_comm K8]
    have h3 : (3 ^ (K7 + 1) + 3 ^ (K7 + 1 + K8)) * G.edges.length =
        3 ^ (K7 + 1) * G.edges.length + 3 ^ (K7 + 1 + K8) * G.edges.length := Nat.add_mul _ _ _
    clear * - hN7 hN8 h1 h2 h3; omega
  have hN10_bd : inst'.sites.length ≤ Ctot * (G.N + G.edges.length + 1) := by
    have h1 : inst'.sites.length ≤ G.N + (3 ^ (K7 + 1) + 3 ^ (K7 + 1 + K8) + 131 * 3 ^ (K7 + 1 + K8) +
        26 * (135 * 3 ^ (K7 + 1 + K8))) * G.edges.length := by
      have ha : 131 * P8.items.length ≤ 131 * (3 ^ (K7 + 1 + K8) * G.edges.length) := Nat.mul_le_mul_left _ hE8_bd
      have hb : 26 * G9.edges.length ≤ 26 * (135 * 3 ^ (K7 + 1 + K8) * G.edges.length) := Nat.mul_le_mul_left _ hE9_bd
      have hc : (3 ^ (K7 + 1) + 3 ^ (K7 + 1 + K8) + 131 * 3 ^ (K7 + 1 + K8) +
          26 * (135 * 3 ^ (K7 + 1 + K8))) * G.edges.length =
          (3 ^ (K7 + 1) + 3 ^ (K7 + 1 + K8)) * G.edges.length + 131 * (3 ^ (K7 + 1 + K8) * G.edges.length) +
          26 * (135 * 3 ^ (K7 + 1 + K8) * G.edges.length) := by ring
      clear * - hN10 hN9 hN8_bd ha hb hc; omega
    have h2 : 3 ^ (K7 + 1) + 3 ^ (K7 + 1 + K8) + 131 * 3 ^ (K7 + 1 + K8) +
        26 * (135 * 3 ^ (K7 + 1 + K8)) ≤ Ctot := by
      clear * - hCtot hCsite; rw [hCtot, hCsite]; omega
    have h3 : G.N + (3 ^ (K7 + 1) + 3 ^ (K7 + 1 + K8) + 131 * 3 ^ (K7 + 1 + K8) +
        26 * (135 * 3 ^ (K7 + 1 + K8))) * G.edges.length ≤
        Ctot * G.N + Ctot * G.edges.length :=
      Nat.add_le_add (Nat.le_mul_of_pos_left _ (by clear * - hCtot; omega)) (Nat.mul_le_mul_right _ h2)
    have h4 : Ctot * G.N + Ctot * G.edges.length ≤ Ctot * (G.N + G.edges.length + 1) := by
      rw [mul_add, mul_add]; clear * -; omega
    exact le_trans h1 (le_trans h3 h4)
  have hW10_bd : inst'.weights.length ≤ Ctot * (G.edges.length + 1) := by
    have h1 : inst'.weights.length ≤ 27 * (135 * 3 ^ (K7 + 1 + K8) * G.edges.length) :=
      le_trans hW10_len (Nat.mul_le_mul_left _ hE9_bd)
    have h2 : 27 * 135 * 3 ^ (K7 + 1 + K8) ≤ Ctot :=
      le_trans (b := Csite) (by rw [hCsite]; exact Nat.le_add_left _ _) (by clear * - hCtot; omega)
    calc inst'.weights.length ≤ (27 * 135 * 3 ^ (K7 + 1 + K8)) * G.edges.length := by
          have : 27 * (135 * 3 ^ (K7 + 1 + K8) * G.edges.length) = (27 * 135 * 3 ^ (K7 + 1 + K8)) * G.edges.length := by ring
          exact this ▸ h1
      _ ≤ Ctot * (G.edges.length + 1) := Nat.mul_le_mul h2 (Nat.le_succ _)
  -- Weight and threshold polynomial bounds via `dimerWIter_poly`
  set U0 := (G.edges.length + 1) * dimerW G.constShift G.edges
  have hU0_pos : 1 ≤ U0 := Nat.mul_pos (Nat.succ_pos _) (by clear * -; unfold dimerW; omega)
  have hU0_B : U0 ≤ B ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by clear * -; dsimp only [B]; omega) (by clear * -; dsimp only [B]; omega)
  set U7 := (G7.edges.length + 1) * dimerW G7.constShift G7.edges
  have hU7_pos : 1 ≤ U7 := Nat.mul_pos (Nat.succ_pos _) (by clear * -; unfold dimerW; omega)
  have hU7_B : U7 ≤ C7 * B ^ D7 := by
    have hW7' : dimerW G7.constShift G7.edges ≤ (c7 + 1) * B ^ (2 * p7) := by
      have h1 := le_trans hW7 (hc7 U0 hU0_pos)
      rw [← hp7] at h1
      have h2 := Nat.mul_le_mul (Nat.le_succ c7) (Nat.pow_le_pow_left hU0_B p7)
      rw [← pow_mul] at h2
      exact le_trans h1 h2
    have hE7' : G7.edges.length + 1 ≤ (3 ^ (K7 + 1) + 1) * B := by
      have h1 : 3 ^ (K7 + 1) * G.edges.length + 1 ≤ 3 ^ (K7 + 1) * B + B :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by clear * -; dsimp only [B]; omega)) hB1
      have h2 : (3 ^ (K7 + 1) + 1) * B = 3 ^ (K7 + 1) * B + B := by ring
      clear * - hE7 h1 h2; omega
    calc U7 ≤ ((3 ^ (K7 + 1) + 1) * B) * ((c7 + 1) * B ^ (2 * p7)) := Nat.mul_le_mul hE7' hW7'
      _ = C7 * B ^ D7 := by rw [hC7, hD7, pow_succ]; ring
  set U8 := (P8.items.length + 1) * dimerW P8.constShift (P8.items.map Prod.fst)
  have hU8_pos : 1 ≤ U8 := Nat.mul_pos (Nat.succ_pos _) (by clear * -; unfold dimerW; omega)
  have hU8_B : U8 ≤ C8 * B ^ D8 := by
    have hW8' : dimerW P8.constShift (P8.items.map Prod.fst) ≤ ((c8 + 1) * C7 ^ p8) * B ^ (D7 * p8) := by
      have h1 := le_trans hW8 (hc8 U7 hU7_pos)
      rw [← hp8] at h1
      have h2 : c8 * U7 ^ p8 ≤ (c8 + 1) * U7 ^ p8 := Nat.mul_le_mul_right _ (Nat.le_succ _)
      exact le_trans (le_trans h1 h2) (nat_poly_step hU7_B)
    have hE8' : P8.items.length + 1 ≤ (3 ^ (K7 + 1 + K8) + 1) * B := by
      have h1 : 3 ^ (K7 + 1 + K8) * G.edges.length + 1 ≤ 3 ^ (K7 + 1 + K8) * B + B :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by clear * -; dsimp only [B]; omega)) hB1
      have h2 : (3 ^ (K7 + 1 + K8) + 1) * B = 3 ^ (K7 + 1 + K8) * B + B := by ring
      clear * - hE8_bd h1 h2; omega
    calc U8 ≤ ((3 ^ (K7 + 1 + K8) + 1) * B) * (((c8 + 1) * C7 ^ p8) * B ^ (D7 * p8)) := Nat.mul_le_mul hE8' hW8'
      _ = C8 * B ^ D8 := by rw [hC8, hD8, pow_succ]; ring
  set U9 := (G9.edges.length + 1) * dimerW G9.constShift G9.edges
  have hU9_pos : 1 ≤ U9 := Nat.mul_pos (Nat.succ_pos _) (by clear * -; unfold dimerW; omega)
  have hU9_B : U9 ≤ C9 * B ^ D9 := by
    have hW9' : dimerW G9.constShift G9.edges ≤ ((c9 + 1) * C8 ^ p9) * B ^ (D8 * p9) := by
      have h1 := le_trans hW9 (hc9 U8 hU8_pos)
      rw [← hp9] at h1
      have h2 : c9 * U8 ^ p9 ≤ (c9 + 1) * U8 ^ p9 := Nat.mul_le_mul_right _ (Nat.le_succ _)
      exact le_trans (le_trans h1 h2) (nat_poly_step hU8_B)
    have hE9' : G9.edges.length + 1 ≤ (135 * 3 ^ (K7 + 1 + K8) + 1) * B := by
      have h1 : 135 * 3 ^ (K7 + 1 + K8) * G.edges.length + 1 ≤ 135 * 3 ^ (K7 + 1 + K8) * B + B :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by clear * -; dsimp only [B]; omega)) hB1
      have h2 : (135 * 3 ^ (K7 + 1 + K8) + 1) * B = 135 * 3 ^ (K7 + 1 + K8) * B + B := by ring
      clear * - hE9_bd h1 h2; omega
    calc U9 ≤ ((135 * 3 ^ (K7 + 1 + K8) + 1) * B) * (((c9 + 1) * C8 ^ p9) * B ^ (D8 * p9)) := Nat.mul_le_mul hE9' hW9'
      _ = C9 * B ^ D9 := by rw [hC9, hD9, pow_succ]; ring
  have hdim10_B : dimerWIter 3 U9 ≤ C10 * B ^ Dtot := by
    have h1 := le_trans (hc10 U9 hU9_pos) (Nat.mul_le_mul_right _ (Nat.le_succ c10))
    rw [← hp10] at h1
    have h2 := le_trans h1 (nat_poly_step hU9_B)
    rw [← hC10, ← hD10] at h2
    exact le_trans h2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 (by clear * - hDtot; omega)))
  have hB_pow : B ≤ B ^ Dtot := Nat.le_self_pow (by clear * - hDtot; omega) B
  have hthr_chain : ∀ x0 x7 x8 x9 x10 : ℕ,
      x0 + 1 ≤ B → x7 ≤ 4 ^ (K7 + 1) * (x0 + 1) → x8 ≤ 4 ^ K8 * (x7 + 1) →
      x9 ≤ 256 * (x8 + 1) → x10 ≤ 64 * (x9 + 1) + dimerWIter 3 U9 →
      x10 ≤ Ctot * B ^ Dtot := fun x0 x7 x8 x9 x10 hx0 hx7 hx8 hx9 hx10 => by
    have h7' : x7 + 1 ≤ 2 * 4 ^ (K7 + 1) * B := by
      have h4pos : 1 ≤ 4 ^ (K7 + 1) := one_le_pow₀ (by decide)
      have hmul : 4 ^ (K7 + 1) * (x0 + 1) ≤ 4 ^ (K7 + 1) * B := Nat.mul_le_mul_left _ hx0
      have h2 : 2 * 4 ^ (K7 + 1) * B = 4 ^ (K7 + 1) * B + 4 ^ (K7 + 1) * B := by ring
      have h1b : 1 ≤ 4 ^ (K7 + 1) * B := Nat.mul_pos h4pos hB1
      clear * - hx7 hmul h2 h1b; omega
    have h8' : x8 + 1 ≤ 4 * 4 ^ K8 * 4 ^ (K7 + 1) * B := by
      have h4pos : 1 ≤ 4 ^ K8 * 4 ^ (K7 + 1) := Nat.mul_pos (Nat.one_le_pow _ 4 (by decide)) (Nat.one_le_pow _ 4 (by decide))
      have hmul : 4 ^ K8 * (x7 + 1) ≤ 2 * 4 ^ K8 * 4 ^ (K7 + 1) * B := by
        have := Nat.mul_le_mul_left (4 ^ K8) h7'
        have heq : 4 ^ K8 * (2 * 4 ^ (K7 + 1) * B) = 2 * 4 ^ K8 * 4 ^ (K7 + 1) * B := by ring
        exact heq ▸ this
      have h1b : 1 ≤ 4 ^ K8 * 4 ^ (K7 + 1) * B := Nat.mul_pos h4pos hB1
      have h2 : 4 * 4 ^ K8 * 4 ^ (K7 + 1) * B = 2 * 4 ^ K8 * 4 ^ (K7 + 1) * B + 2 * (4 ^ K8 * 4 ^ (K7 + 1) * B) := by ring
      clear * - hx8 hmul h1b h2; omega
    have h9' : x9 + 1 ≤ 8 * 256 * 4 ^ K8 * 4 ^ (K7 + 1) * B := by
      have hpos : 1 ≤ 256 * 4 ^ K8 * 4 ^ (K7 + 1) * B :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.one_le_pow _ 4 (by decide))) (Nat.one_le_pow _ 4 (by decide))) hB1
      have hmul : 256 * (x8 + 1) ≤ 4 * 256 * 4 ^ K8 * 4 ^ (K7 + 1) * B := by
        have := Nat.mul_le_mul_left 256 h8'
        have heq : 256 * (4 * 4 ^ K8 * 4 ^ (K7 + 1) * B) = 4 * 256 * 4 ^ K8 * 4 ^ (K7 + 1) * B := by ring
        exact heq ▸ this
      have h2 : 8 * 256 * 4 ^ K8 * 4 ^ (K7 + 1) * B = 4 * 256 * 4 ^ K8 * 4 ^ (K7 + 1) * B + 4 * (256 * 4 ^ K8 * 4 ^ (K7 + 1) * B) := by ring
      clear * - hx9 hmul hpos h2; omega
    have h10' : 64 * (x9 + 1) ≤ Cthr * B ^ Dtot := by
      have hmul : 64 * (x9 + 1) ≤ (64 * 256 * 4 ^ K8 * 4 ^ (K7 + 1) * 16) * B := by
        have := Nat.mul_le_mul_left 64 h9'
        have heq : 64 * (8 * 256 * 4 ^ K8 * 4 ^ (K7 + 1) * B) = (64 * 256 * 4 ^ K8 * 4 ^ (K7 + 1) * 8) * B := by ring
        have h816 : (64 * 256 * 4 ^ K8 * 4 ^ (K7 + 1) * 8) * B ≤ (64 * 256 * 4 ^ K8 * 4 ^ (K7 + 1) * 16) * B :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))
        exact le_trans (heq ▸ this) h816
      exact le_trans hmul (Nat.mul_le_mul (by clear * - hCthr; omega) hB_pow)
    have hsum : Cthr * B ^ Dtot + C10 * B ^ Dtot ≤ Ctot * B ^ Dtot := by
      rw [← add_mul]; exact Nat.mul_le_mul_right _ (by clear * - hCtot; omega)
    exact le_trans hx10 (le_trans (Nat.add_le_add h10' hdim10_B) hsum)
  refine ⟨hflat, hwf10, hN10_bd, hW10_bd,
    fun e he => ⟨(hwt10 e he).1, le_trans (hwt10 e he).2
      (le_trans hdim10_B (Nat.mul_le_mul_right _ (by clear * - hCtot; omega)))⟩,
    hgap10,
    hthr_chain G.alpha.natAbs G7.alpha.natAbs P8.alpha.natAbs G9.alpha.natAbs inst'.alpha.natAbs
      (by clear * -; dsimp only [B]; omega) ha7 ha8 ha9 ha10,
    hthr_chain G.beta.natAbs G7.beta.natAbs P8.beta.natAbs G9.beta.natAbs inst'.beta.natAbs
      (by clear * -; dsimp only [B]; omega) hb7 hb8 hb9 hb10,
    hY, hN_sp⟩


end Stage10

end QMC.QMA
