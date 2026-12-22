import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import QMC.QMA.PolyRAM
import QMC.QMA.GateCompilers
import QMC.QMA.QMCProblem
import QMC.Preconditions.PiddockFull
import QMC.Preconditions.PiddockGadgets
import QMC.Reduction.MainTheorem

import QMC.QMA.ComputablePiddock_Stage8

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


section Stage9

open Matrix BigOperators Finset
open QAlgorithms.Complexity QMC.QMA.PolyRAM
open QMC.Spin QMC.Routing QMC.Reduction
open QMC.Preconditions.BDL QMC.Preconditions.Mediator QMC.Preconditions.SingletDimer
open QMC.Preconditions.SignedToPosTri QMC.Preconditions.SubdivideGrid
open QMC.Preconditions.CrossBoxTri QMC.Preconditions.OrthoRoute13 QMC.Preconditions.GridToSignedTri


/-! ### 6D. Stage 9 — Crossing-Box Resolution (`CrossBoxTri` + 3× `subdivPathStep` + `stripEmptyPaths`) -/

/-! #### Stage 9.0: `stripEmptyPathsFlat` (`GridPathInt` with `PathInv 0` → `GridHeisInt`) -/

/-- Pure `ℕ`-list stripping of `plen = 0` from every item of a `PathInv 0` `GridPathInt` flat encoding,
    producing the exact `gridHeisIntToNatList` encoding! -/
def stripEmptyPathsFlat (xs : List ℕ) : List ℕ :=
  if 5 ≤ xs.length then
    let N := xs[0]?.getD 0
    let E := xs[1]?.getD 0
    if xs.length = 5 + 2 * N + 4 * E then
      if (List.range E).all (fun k => xs[5 + 2 * N + 4 * k + 3]?.getD 1 == 0) then
        xs.take (5 + 2 * N) ++
        (List.range E).flatMap fun k =>
          let b := 5 + 2 * N + 4 * k
          [xs[b]?.getD 0, xs[b + 1]?.getD 0, xs[b + 2]?.getD 0]
      else []
    else []
  else []

def stripEmptyPathsBImp : BImp :=
  bSeq [
    .assign 13 (.reg 0),
    .assign 14 (.const 0),
    .ifNz (.eq (.lt (.reg 13) (.const 5)) (.const 0)) (bSeq [
      .assign 1 (.load (.const 0)),
      .assign 2 (.load (.const 1)),
      .assign 3 (.add (.const 5) (.mul (.const 2) (.reg 1))),
      .ifNz (.eq (.reg 13) (.add (.reg 3) (.mul (.const 4) (.reg 2)))) (bSeq [
        .assign 4 (.const 1),
        .forLoop 6 7 (.reg 2) (
          .ifNz (.load (.add (.add (.reg 3) (.mul (.const 4) (.reg 6))) (.const 3)))
            (.assign 4 (.const 0)) .skip
        ),
        .ifNz (.reg 4) (bSeq [
          .forLoop 6 7 (.reg 3) (pushOut (.load (.reg 6))),
          .forLoop 6 7 (.reg 2) (bSeq [
            .assign 5 (.add (.reg 3) (.mul (.const 4) (.reg 6))),
            pushOut (.load (.reg 5)),
            pushOut (.load (.add (.reg 5) (.const 1))),
            pushOut (.load (.add (.reg 5) (.const 2)))
          ])
        ]) .skip
      ]) .skip
    ]) .skip
  ]

lemma stripEmptyPathsBImp_ok : stripEmptyPathsBImp.ok = true := by
  have hp0 := pushOut_ok (.load (.reg 6)) (by simp [RExpr.depth])
  have hp1 := pushOut_ok (.load (.reg 5)) (by simp [RExpr.depth])
  have hp2 := pushOut_ok (.load (.add (.reg 5) (.const 1))) (by simp [RExpr.depth])
  have hp3 := pushOut_ok (.load (.add (.reg 5) (.const 2))) (by simp [RExpr.depth])
  simp [stripEmptyPathsBImp, bSeq, BImp.ok, BImp.writesReg, RExpr.depth, pushOut_writesReg, hp0, hp1, hp2, hp3]

set_option maxHeartbeats 800000 in
theorem stripEmptyPathsFlat_polyTimeComputable :
    PolyTimeComputable (liftNatListFn stripEmptyPathsFlat) := by
  let pSteps : Polynomial ℕ := Polynomial.C 180 * Polynomial.X + Polynomial.C 400
  let pBits  : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 31
  let pMem   : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 30
  let valBound : ℕ → ℕ := fun L => 2 ^ (4 * L + 30)
  refine bimpNatListStage_run_polyTimeComputable stripEmptyPathsFlat stripEmptyPathsBImp
    stripEmptyPathsBImp_ok pSteps pBits pMem valBound ?_ ?_ ?_ ?_
  · intro L; dsimp only [valBound]
    have h1 : 2 ^ (L + 1) ≤ 2 ^ (4 * L + 29) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ≤ 2 ^ (4 * L + 29) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have h3 : 2 ^ (4 * L + 29) + 2 ^ (4 * L + 29) = 2 ^ (4 * L + 30) := by
      have he : 4 * L + 30 = (4 * L + 29) + 1 := by omega
      rw [he, Nat.pow_succ]; ring
    omega
  · intro L; simp only [pMem, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega
  · intro L v hv
    have hv_lt : v < 2 ^ (4 * L + 31) :=
      lt_of_le_of_lt hv (Nat.pow_lt_pow_right (by decide) (by omega))
    simp only [pBits, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact bitsOfNat_length_le_of_lt_two_pow hv_lt
  intro L xs st hlen hxsV hr0_len _ hout hmem _
  set V := valBound L
  set M := pMem.eval L
  have hxs_le : ∀ x ∈ xs, x ≤ 2 ^ L := fun x hx => le_of_lt (hxsV x hx)
  have h2L_V : 2 ^ L + 4 * L + 30 ≤ V := by
    dsimp only [V, valBound]
    have h1 : 2 ^ L + 4 * L + 30 ≤ 2 ^ (L + 1) + 2 ^ (4 * L + 29) := by
      have h2 := Nat.lt_two_pow_self (n := 4 * L + 29)
      have h3 : 2 ^ L ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h4 : 2 ^ (L + 1) ≤ 2 ^ (4 * L + 29) := Nat.pow_le_pow_right (by decide) (by omega)
    have h5 : 2 ^ (4 * L + 29) + 2 ^ (4 * L + 29) = 2 ^ (4 * L + 30) := by
      have he : 4 * L + 30 = (4 * L + 29) + 1 := by omega
      rw [he, Nat.pow_succ]; ring
    omega
  have hM_eq : M = 4 * L + 30 := by
    simp only [M, pMem, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hL_le_V : L + 20 ≤ V := by have := Nat.one_le_two_pow (n := L); omega
  have hS_ge : 180 * L + 400 ≤ pSteps.eval L := by
    simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega
  obtain ⟨st13, hst13_eq, hst13_out, hst13_mem, hst13_r13, hst13_o⟩ := exists_setReg st 13 xs.length
  have hp13 : (BImp.assign 13 (.reg 0)).Run st st13 10 V M :=
    (imp_assign_step hst13_eq (by simp [RExpr.eval, hr0_len])
      (by simp only [RExpr.maxVal, RExpr.eval, hr0_len]; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  obtain ⟨s0, hs0_eq, hs0_out, hs0_mem, hs0_r14, hs0_o⟩ := exists_setReg st13 14 0
  have hp0 : (BImp.assign 14 (.const 0)).Run st13 s0 10 V M :=
    (imp_assign_step hs0_eq (by simp [RExpr.eval]) (by simp only [RExpr.maxVal]; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  have hs0_r13 : s0.regs 13 = xs.length := by rw [hs0_o 13 (ne_of_beq_false rfl), hst13_r13]
  have hs0_out' : s0.out = st.out := hs0_out.trans hst13_out
  have hs0_mem' : s0.mem = st.mem := hs0_mem.trans hst13_mem
  have hc0_max : (RExpr.eq (.lt (.reg 13) (.const 5)) (.const 0)).maxVal s0.regs s0.mem ≤ V := by
    simp only [RExpr.maxVal, RExpr.eval, hs0_r13, max_le_iff]; omega
  by_cases h5 : 5 ≤ xs.length
  · have hlt5 : ¬ (xs.length < 5) := by omega
    have hmem0 : ∀ j (hj : j < xs.length), memRead s0.mem j = xs[j] := fun j hj => by rw [hs0_mem']; exact hmem j hj
    set N := xs[0]?.getD 0
    set E := xs[1]?.getD 0
    have h0lt : 0 < xs.length := by omega
    have h1lt : 1 < xs.length := by omega
    have hN_eq : xs[0]'h0lt = N := by simp [N, List.getElem?_eq_getElem h0lt]
    have hE_eq : xs[1]'h1lt = E := by simp [E, List.getElem?_eq_getElem h1lt]
    have hN_V : N ≤ 2 ^ L := by rw [← hN_eq]; exact hxs_le _ (List.getElem_mem h0lt)
    have hE_V : E ≤ 2 ^ L := by rw [← hE_eq]; exact hxs_le _ (List.getElem_mem h1lt)
    obtain ⟨s1, hs1_eq, hs1_out, hs1_mem, hs1_r1, hs1_o⟩ := exists_setReg s0 1 N
    have hp1 : (BImp.assign 1 (.load (.const 0))).Run s0 s1 10 V M :=
      (imp_assign_step hs1_eq (by simp [RExpr.eval, hmem0 0 h0lt, hN_eq])
        (by simp only [RExpr.maxVal, RExpr.eval, hmem0 0 h0lt, hN_eq, max_le_iff]; omega)).mono
        (by simp [RExpr.steps]) le_rfl le_rfl
    obtain ⟨s2, hs2_eq, hs2_out, hs2_mem, hs2_r2, hs2_o⟩ := exists_setReg s1 2 E
    have hp2 : (BImp.assign 2 (.load (.const 1))).Run s1 s2 10 V M :=
      (imp_assign_step hs2_eq (by simp [RExpr.eval, hs1_mem, hmem0 1 h1lt, hE_eq])
        (by simp only [RExpr.maxVal, RExpr.eval, hs1_mem, hmem0 1 h1lt, hE_eq, max_le_iff]; omega)).mono
        (by simp [RExpr.steps]) le_rfl le_rfl
    obtain ⟨s3, hs3_eq, hs3_out, hs3_mem, hs3_r3, hs3_o⟩ := exists_setReg s2 3 (5 + 2 * N)
    have hs2_r1 : s2.regs 1 = N := by rw [hs2_o 1 (ne_of_beq_false rfl), hs1_r1]
    have hs2_r13 : s2.regs 13 = xs.length := by rw [hs2_o 13 (ne_of_beq_false rfl), hs1_o 13 (ne_of_beq_false rfl), hs0_r13]
    have hs2_r14 : s2.regs 14 = 0 := by rw [hs2_o 14 (ne_of_beq_false rfl), hs1_o 14 (ne_of_beq_false rfl), hs0_r14]
    have hN2_V : 5 + 2 * N + 4 * E ≤ V := by
      have h1 : 2 * N + 4 * E ≤ 6 * 2 ^ L := by omega
      have h2 : 6 * 2 ^ L + 5 ≤ 2 ^ (L + 3) := by
        have hpow : 2 ^ (L + 3) = 8 * 2 ^ L := by rw [Nat.pow_add]; ring
        have h1L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
        have h3 : 5 ≤ 2 * 2 ^ L ∨ L ≤ 1 := by
          by_cases hL : L ≤ 1
          · exact Or.inr hL
          · left; have : 4 ≤ 2 ^ L := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega)); omega
        rcases h3 with h3 | hL
        · omega
        · have : 2 ^ L ≤ 2 := by interval_cases L <;> decide
          have : 6 * 2 ^ L + 5 ≤ 2 ^ (L + 3) := by interval_cases L <;> omega
          omega
      have h3 : 2 ^ (L + 3) ≤ V := by
        dsimp only [V, valBound]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hp3 : (BImp.assign 3 (.add (.const 5) (.mul (.const 2) (.reg 1)))).Run s2 s3 15 V M :=
      (imp_assign_step hs3_eq (by simp [RExpr.eval, hs2_r1])
        (by simp only [RExpr.maxVal, RExpr.eval, hs2_r1, max_le_iff]; omega)).mono
        (by simp [RExpr.steps]) le_rfl le_rfl
    have hs3_r2 : s3.regs 2 = E := by rw [hs3_o 2 (ne_of_beq_false rfl), hs2_r2]
    have hs3_r13 : s3.regs 13 = xs.length := by rw [hs3_o 13 (ne_of_beq_false rfl), hs2_r13]
    have hs3_r14 : s3.regs 14 = 0 := by rw [hs3_o 14 (ne_of_beq_false rfl), hs2_r14]
    have hc1_max : (RExpr.eq (.reg 13) (.add (.reg 3) (.mul (.const 4) (.reg 2)))).maxVal s3.regs s3.mem ≤ V := by
      simp only [RExpr.maxVal, RExpr.eval, hs3_r13, hs3_r3, hs3_r2, max_le_iff]; omega
    by_cases hshape : xs.length = 5 + 2 * N + 4 * E
    · have hN_L : 5 + 2 * N ≤ L := by omega
      have hE_L : 4 * E ≤ L := by omega
      have hmem3 : ∀ j (hj : j < xs.length), memRead s3.mem j = xs[j] := fun j hj => by
        rw [hs3_mem, hs2_mem, hs1_mem]; exact hmem0 j hj
      obtain ⟨s4, hs4_eq, hs4_out, hs4_mem, hs4_r4, hs4_o⟩ := exists_setReg s3 4 1
      have hp4 : (BImp.assign 4 (.const 1)).Run s3 s4 10 V M :=
        (imp_assign_step hs4_eq (by simp [RExpr.eval]) (by simp only [RExpr.maxVal]; omega)).mono
          (by simp [RExpr.steps]) le_rfl le_rfl
      -- Validation loop over `k < E`
      set valBody : BImp := .ifNz (.load (.add (.add (.reg 3) (.mul (.const 4) (.reg 6))) (.const 3)))
        (.assign 4 (.const 0)) .skip
      have hval := BImp.Run.forLoop (i := 6) (limReg := 7) (lim := .reg 2) (body := valBody)
        (s := s4) (N := E) (K := 30) (V := V) (M := M)
        (fun k sk => sk.out = st.out ∧ sk.mem = s3.mem ∧
          sk.regs 2 = E ∧ sk.regs 3 = 5 + 2 * N ∧ sk.regs 13 = xs.length ∧ sk.regs 14 = 0 ∧
          sk.regs 6 = k ∧
          sk.regs 4 = (if (List.range k).all (fun j => xs[5 + 2 * N + 4 * j + 3]?.getD 1 == 0) then 1 else 0))
        (by simp [RExpr.eval, hs4_o 2 (ne_of_beq_false rfl), hs3_r2])
        (by simp [RExpr.maxVal, hs4_o 2 (ne_of_beq_false rfl), hs3_r2]; omega)
        (by omega)
        (by refine ⟨hs4_out.trans (hs3_out.trans (hs2_out.trans (hs1_out.trans hs0_out'))), hs4_mem,
              by simp [ImpState.setReg, hs4_o 2 (ne_of_beq_false rfl), hs3_r2],
              by simp [ImpState.setReg, hs4_o 3 (ne_of_beq_false rfl), hs3_r3],
              by simp [ImpState.setReg, hs4_o 13 (ne_of_beq_false rfl), hs3_r13],
              by simp [ImpState.setReg, hs4_o 14 (ne_of_beq_false rfl), hs3_r14],
              by simp [ImpState.setReg], by simp [ImpState.setReg, hs4_r4]⟩)
        (fun k hk sk ⟨ho, hm, hr2, hr3, hr13k, hr14k, hr6, hr4⟩ => by
          have hidx : 5 + 2 * N + 4 * k + 3 < xs.length := by omega
          have hv_rd : memRead sk.mem (5 + 2 * N + 4 * k + 3) = xs[5 + 2 * N + 4 * k + 3]'hidx := by
            rw [hm]; exact hmem3 _ hidx
          have hv_le : xs[5 + 2 * N + 4 * k + 3]'hidx ≤ 2 ^ L := hxs_le _ (List.getElem_mem hidx)
          have hcv : (RExpr.load (.add (.add (.reg 3) (.mul (.const 4) (.reg 6))) (.const 3))).maxVal sk.regs sk.mem ≤ V := by
            simp only [RExpr.maxVal, RExpr.eval, hr3, hr6, hv_rd, max_le_iff]; omega
          have hget : xs[5 + 2 * N + 4 * k + 3]?.getD 1 = xs[5 + 2 * N + 4 * k + 3]'hidx := by
            rw [List.getElem?_eq_getElem hidx, Option.getD_some]
          by_cases h0 : xs[5 + 2 * N + 4 * k + 3]'hidx = 0
          · refine ⟨sk, (BImp.Run.ifNz_false (by simp [RExpr.eval, hr3, hr6, hv_rd, h0]) hcv (BImp.Run.skip sk V M)).mono
                (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
              ⟨ho, hm, by simp [ImpState.setReg, hr2], by simp [ImpState.setReg, hr3],
               by simp [ImpState.setReg, hr13k], by simp [ImpState.setReg, hr14k],
               by simp [ImpState.setReg, hr6], ?_⟩⟩
            simp only [ImpState.setReg, Function.update_of_ne (by decide : (4 : Fin 16) ≠ 6), hr4,
              List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, hget, h0, beq_self_eq_true]
          · obtain ⟨sn, hsn_eq, hsn_out, hsn_mem, hsn_r4, hsn_o⟩ := exists_setReg sk 4 0
            have hrun : valBody.Run sk sn 30 V M :=
              (BImp.Run.ifNz_true (by simp [RExpr.eval, hr3, hr6, hv_rd, h0]) hcv
                (imp_assign_step hsn_eq (by simp [RExpr.eval]) (by simp only [RExpr.maxVal]; omega))).mono
                (by simp only [RExpr.steps]; omega) le_rfl le_rfl
            refine ⟨sn, hrun, ⟨hsn_out.trans ho, hsn_mem.trans hm,
              by simp [ImpState.setReg, hsn_o 2 (ne_of_beq_false rfl), hr2],
              by simp [ImpState.setReg, hsn_o 3 (ne_of_beq_false rfl), hr3],
              by simp [ImpState.setReg, hsn_o 13 (ne_of_beq_false rfl), hr13k],
              by simp [ImpState.setReg, hsn_o 14 (ne_of_beq_false rfl), hr14k],
              by simp [ImpState.setReg, hsn_o 6 (ne_of_beq_false rfl), hr6], ?_⟩⟩
            simp only [ImpState.setReg, Function.update_of_ne (by decide : (4 : Fin 16) ≠ 6), hsn_r4,
              List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, hget,
              beq_false_of_ne h0, Bool.and_false, Bool.false_eq_true, ↓reduceIte])
      obtain ⟨s5, ⟨hs5_out, hs5_mem, hs5_r2, hs5_r3, hs5_r13, hs5_r14, _, hs5_r4⟩, hs5_run⟩ := hval
      have hc2_max : (RExpr.reg 4).maxVal s5.regs s5.mem ≤ V := by
        simp only [RExpr.maxVal, RExpr.eval, hs5_r4]; split_ifs <;> omega
      by_cases hall : (List.range E).all (fun j => xs[5 + 2 * N + 4 * j + 3]?.getD 1 == 0) = true
      · rw [if_pos hall] at hs5_r4
        -- Copy loop 1: `xs.take (5 + 2 * N)`
        have hcp1 := BImp.Run.forLoop (i := 6) (limReg := 7) (lim := .reg 3) (body := pushOut (.load (.reg 6)))
          (s := s5) (N := 5 + 2 * N) (K := 30) (V := V) (M := M)
          (fun k sk => sk.out = st.out ∧ sk.regs 2 = E ∧ sk.regs 3 = 5 + 2 * N ∧
            sk.regs 13 = xs.length ∧ sk.regs 14 = k ∧ sk.regs 6 = k ∧
            (∀ j (hj : j < xs.length), memRead sk.mem j = xs[j]) ∧
            (∀ j (hj : j < k) (hj2 : j < xs.length), memRead sk.mem (xs.length + j) = xs[j]'hj2))
          (by simp [RExpr.eval, hs5_r3]) (by simp [RExpr.maxVal, hs5_r3]; omega) (by omega)
          (by refine ⟨hs5_out, by simp [ImpState.setReg, hs5_r2], by simp [ImpState.setReg, hs5_r3],
                by simp [ImpState.setReg, hs5_r13], by simp [ImpState.setReg, hs5_r14], by simp [ImpState.setReg],
                fun j hj => by simp only [ImpState.setReg, hs5_mem]; exact hmem3 j hj, fun j hj => by omega⟩)
          (fun k hk sk ⟨ho, hr2, hr3, hr13k, hr14k, hr6, hlo, hhi⟩ => by
            have hk_lt : k < xs.length := by omega
            have hxk_le : xs[k]'hk_lt ≤ 2 ^ L := hxs_le _ (List.getElem_mem hk_lt)
            obtain ⟨sn, hrun, houtn, h14n, hon, hm1, hmo⟩ := exists_pushOut (e := .load (.reg 6))
              (s := sk) (base := xs.length) (len := k) (val := xs[k]'hk_lt) (V := V) (M := M)
              hr13k hr14k (by simp [RExpr.eval, hr6, hlo k hk_lt])
              (by simp only [RExpr.maxVal, RExpr.eval, hr6, hlo k hk_lt, max_le_iff]; omega)
              (by omega) (by omega)
            refine ⟨sn, hrun.mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
              ⟨houtn.trans ho, by simp [ImpState.setReg, hon 2 (ne_of_beq_false rfl), hr2],
               by simp [ImpState.setReg, hon 3 (ne_of_beq_false rfl), hr3],
               by simp [ImpState.setReg, hon 13 (ne_of_beq_false rfl), hr13k],
               by simp [ImpState.setReg, h14n], by simp [ImpState.setReg, hon 6 (ne_of_beq_false rfl), hr6],
               fun j hj => by simp only [ImpState.setReg]; rw [hmo j (by omega)]; exact hlo j hj,
               fun j hj hj2 => by
                 simp only [ImpState.setReg]
                 by_cases hjk : j = k
                 · subst hjk; exact hm1
                 · rw [hmo _ (by omega)]; exact hhi j (by omega) hj2⟩⟩)
        obtain ⟨s6, ⟨hs6_out, hs6_r2, hs6_r3, hs6_r13, hs6_r14, _, hs6_lo, hs6_hi⟩, hs6_run⟩ := hcp1
        -- Emit loop 2: 3 words per edge `k < E`
        set eBody : BImp := bSeq [
          .assign 5 (.add (.reg 3) (.mul (.const 4) (.reg 6))),
          pushOut (.load (.reg 5)),
          pushOut (.load (.add (.reg 5) (.const 1))),
          pushOut (.load (.add (.reg 5) (.const 2)))]
        let emitEdge (k : ℕ) : List ℕ :=
          let b := 5 + 2 * N + 4 * k
          [xs[b]?.getD 0, xs[b + 1]?.getD 0, xs[b + 2]?.getD 0]
        have hcp2 := BImp.Run.forLoop (i := 6) (limReg := 7) (lim := .reg 2) (body := eBody)
          (s := s6) (N := E) (K := 90) (V := V) (M := M)
          (fun k sk => sk.out = st.out ∧ sk.regs 2 = E ∧ sk.regs 3 = 5 + 2 * N ∧
            sk.regs 13 = xs.length ∧ sk.regs 14 = 5 + 2 * N + 3 * k ∧ sk.regs 6 = k ∧
            (∀ j (hj : j < xs.length), memRead sk.mem j = xs[j]) ∧
            (∀ j (hj : j < 5 + 2 * N), memRead sk.mem (xs.length + j) = xs[j]'(by omega)) ∧
            (∀ m (hm : m < k) (hmE : m < E) (o : ℕ) (ho : o < 3),
              memRead sk.mem (xs.length + (5 + 2 * N) + 3 * m + o) = xs[5 + 2 * N + 4 * m + o]'(by omega)))
          (by simp [RExpr.eval, hs6_r2]) (by simp [RExpr.maxVal, hs6_r2]; omega) (by omega)
          (by refine ⟨hs6_out, by simp [ImpState.setReg, hs6_r2], by simp [ImpState.setReg, hs6_r3],
                by simp [ImpState.setReg, hs6_r13], by simp [ImpState.setReg, hs6_r14], by simp [ImpState.setReg],
                hs6_lo, fun j hj => hs6_hi j hj (by omega), fun m hm => by omega⟩)
          (fun k hk sk ⟨ho, hr2, hr3, hr13k, hr14k, hr6, hlo, hhi1, hhi2⟩ => by
            set b := 5 + 2 * N + 4 * k
            have hb0 : b < xs.length := by omega
            have hb1 : b + 1 < xs.length := by omega
            have hb2 : b + 2 < xs.length := by omega
            have hle0 : xs[b]'hb0 ≤ 2 ^ L := hxs_le _ (List.getElem_mem hb0)
            have hle1 : xs[b + 1]'hb1 ≤ 2 ^ L := hxs_le _ (List.getElem_mem hb1)
            have hle2 : xs[b + 2]'hb2 ≤ 2 ^ L := hxs_le _ (List.getElem_mem hb2)
            obtain ⟨t0, ht0_eq, ht0_out, ht0_mem, ht0_r5, ht0_o⟩ := exists_setReg sk 5 b
            have hp_b : (BImp.assign 5 (.add (.reg 3) (.mul (.const 4) (.reg 6)))).Run sk t0 15 V M :=
              (imp_assign_step ht0_eq (by simp [RExpr.eval, hr3, hr6, b])
                (by simp only [RExpr.maxVal, RExpr.eval, hr3, hr6, max_le_iff]; omega)).mono
                (by simp [RExpr.steps]) le_rfl le_rfl
            have hlo0 : ∀ j (hj : j < xs.length), memRead t0.mem j = xs[j] := fun j hj => by rw [ht0_mem]; exact hlo j hj
            obtain ⟨t1, h1, ho1, h14_1, hi1, hm1, hmo1⟩ := exists_pushOut (e := .load (.reg 5))
              (s := t0) (base := xs.length) (len := 5 + 2 * N + 3 * k) (val := xs[b]'hb0) (V := V) (M := M)
              (by rw [ht0_o 13 (ne_of_beq_false rfl), hr13k]) (by rw [ht0_o 14 (ne_of_beq_false rfl), hr14k])
              (by simp [RExpr.eval, ht0_r5, hlo0 b hb0])
              (by simp only [RExpr.maxVal, RExpr.eval, ht0_r5, hlo0 b hb0, max_le_iff]; omega)
              (by omega) (by omega)
            have hlo1 : ∀ j (hj : j < xs.length), memRead t1.mem j = xs[j] := fun j hj => by rw [hmo1 j (by omega)]; exact hlo0 j hj
            obtain ⟨t2, h2, ho2, h14_2, hi2, hm2, hmo2⟩ := exists_pushOut (e := .load (.add (.reg 5) (.const 1)))
              (s := t1) (base := xs.length) (len := 5 + 2 * N + 3 * k + 1) (val := xs[b + 1]'hb1) (V := V) (M := M)
              (by rw [hi1 13 (ne_of_beq_false rfl), ht0_o 13 (ne_of_beq_false rfl), hr13k]) h14_1
              (by simp [RExpr.eval, hi1 5 (ne_of_beq_false rfl), ht0_r5, hlo1 (b + 1) hb1])
              (by simp only [RExpr.maxVal, RExpr.eval, hi1 5 (ne_of_beq_false rfl), ht0_r5, hlo1 (b + 1) hb1, max_le_iff]; omega)
              (by omega) (by omega)
            have hlo2 : ∀ j (hj : j < xs.length), memRead t2.mem j = xs[j] := fun j hj => by rw [hmo2 j (by omega)]; exact hlo1 j hj
            obtain ⟨t3, h3, ho3, h14_3, hi3, hm3, hmo3⟩ := exists_pushOut (e := .load (.add (.reg 5) (.const 2)))
              (s := t2) (base := xs.length) (len := 5 + 2 * N + 3 * k + 2) (val := xs[b + 2]'hb2) (V := V) (M := M)
              (by rw [hi2 13 (ne_of_beq_false rfl), hi1 13 (ne_of_beq_false rfl), ht0_o 13 (ne_of_beq_false rfl), hr13k]) h14_2
              (by simp [RExpr.eval, hi2 5 (ne_of_beq_false rfl), hi1 5 (ne_of_beq_false rfl), ht0_r5, hlo2 (b + 2) hb2])
              (by simp only [RExpr.maxVal, RExpr.eval, hi2 5 (ne_of_beq_false rfl), hi1 5 (ne_of_beq_false rfl), ht0_r5, hlo2 (b + 2) hb2, max_le_iff]; omega)
              (by omega) (by omega)
            have hfull : eBody.Run sk t3 90 V M :=
              (hp_b.seq (h1.seq (h2.seq (h3.seq (BImp.Run.skip t3 V M))))).mono
                (by simp only [RExpr.steps]; omega) le_rfl le_rfl
            refine ⟨t3, hfull, ⟨ho3.trans (ho2.trans (ho1.trans (ht0_out.trans ho))),
              by simp [ImpState.setReg, hi3 2 (ne_of_beq_false rfl), hi2 2 (ne_of_beq_false rfl), hi1 2 (ne_of_beq_false rfl), ht0_o 2 (ne_of_beq_false rfl), hr2],
              by simp [ImpState.setReg, hi3 3 (ne_of_beq_false rfl), hi2 3 (ne_of_beq_false rfl), hi1 3 (ne_of_beq_false rfl), ht0_o 3 (ne_of_beq_false rfl), hr3],
              by simp [ImpState.setReg, hi3 13 (ne_of_beq_false rfl), hi2 13 (ne_of_beq_false rfl), hi1 13 (ne_of_beq_false rfl), ht0_o 13 (ne_of_beq_false rfl), hr13k],
              by simp [ImpState.setReg, h14_3]; omega,
              by simp [ImpState.setReg, hi3 6 (ne_of_beq_false rfl), hi2 6 (ne_of_beq_false rfl), hi1 6 (ne_of_beq_false rfl), ht0_o 6 (ne_of_beq_false rfl), hr6],
               fun j hj => by simp only [ImpState.setReg]; rw [hmo3 j (by omega)]; exact hlo2 j hj,
               fun j hj => by simp only [ImpState.setReg]; rw [hmo3 _ (by omega), hmo2 _ (by omega), hmo1 _ (by omega), ht0_mem]; exact hhi1 j hj,
               fun m hm hmE o ho_lt => by
                 simp only [ImpState.setReg]
                 by_cases hmk : m = k
                 · subst hmk
                   have ho3c : o = 0 ∨ o = 1 ∨ o = 2 := by omega
                   rcases ho3c with rfl | rfl | rfl
                   · rw [show xs.length + (5 + 2 * N) + 3 * m + 0 = xs.length + (5 + 2 * N + 3 * m) by omega,
                         hmo3 _ (by omega), hmo2 _ (by omega)]; exact hm1
                   · rw [show xs.length + (5 + 2 * N) + 3 * m + 1 = xs.length + (5 + 2 * N + 3 * m + 1) by omega,
                         hmo3 _ (by omega)]; exact hm2
                   · rw [show xs.length + (5 + 2 * N) + 3 * m + 2 = xs.length + (5 + 2 * N + 3 * m + 2) by omega]
                     exact hm3
                 · rw [hmo3 _ (by omega), hmo2 _ (by omega), hmo1 _ (by omega), ht0_mem]
                   exact hhi2 m (by omega) hmE o ho_lt⟩⟩)
        obtain ⟨s7, ⟨hs7_out, _, _, hs7_r13, hs7_r14, _, _, hs7_hi1, hs7_hi2⟩, hs7_run⟩ := hcp2
        have hflat_eq : stripEmptyPathsFlat xs = xs.take (5 + 2 * N) ++ (List.range E).flatMap emitEdge := by
          unfold stripEmptyPathsFlat; rw [if_pos h5, if_pos hshape, if_pos hall]
        have hlen_fm : ((List.range E).flatMap emitEdge).length = 3 * E := by
          have : ∀ (l : List ℕ) (f : ℕ → List ℕ), (∀ a ∈ l, (f a).length = 3) → (l.flatMap f).length = 3 * l.length := fun l f hf => by
            induction l with | nil => simp | cons a tl ih => simp [List.flatMap_cons, hf a (List.mem_cons_self ..), ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))]; omega
          rw [this _ _ (fun _ _ => rfl), List.length_range]
        have hlen_out : (stripEmptyPathsFlat xs).length = 5 + 2 * N + 3 * E := by
          rw [hflat_eq, List.length_append, List.length_take, Nat.min_eq_left (by omega), hlen_fm]
        have hrun_inner := hs6_run.seq (hs7_run.seq (BImp.Run.skip s7 V M))
        have hif2 := BImp.Run.ifNz_true (c := .reg 4) (e := .skip) (by simp [RExpr.eval, hs5_r4]) hc2_max hrun_inner
        have hseq45 := hp4.seq (hs5_run.seq (hif2.seq (BImp.Run.skip s7 V M)))
        have hif1 := BImp.Run.ifNz_true (c := .eq (.reg 13) (.add (.reg 3) (.mul (.const 4) (.reg 2)))) (e := .skip)
          (by simp [RExpr.eval, hs3_r13, hs3_r3, hs3_r2, hshape]) hc1_max hseq45
        have hseq13 := hp1.seq (hp2.seq (hp3.seq (hif1.seq (BImp.Run.skip s7 V M))))
        have hif0 := BImp.Run.ifNz_true (c := .eq (.lt (.reg 13) (.const 5)) (.const 0)) (e := .skip)
          (by simp [RExpr.eval, hs0_r13, hlt5]) hc0_max hseq13
        have hfull : stripEmptyPathsBImp.Run st s7 (pSteps.eval L) V M :=
          (hp13.seq (hp0.seq (hif0.seq (BImp.Run.skip s7 V M)))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl
        refine ⟨s7, hfull, hs7_out.trans hout, by rw [hs7_r14, hlen_out], by rw [hs7_r13]; omega,
          by rw [hs7_r13]; omega, by omega, fun j hj => ?_⟩
        rw [hs7_r13]
        have hj' : j < 5 + 2 * N + 3 * E := by omega
        by_cases hj1 : j < 5 + 2 * N
        · rw [hs7_hi1 j hj1]
          have hget : (stripEmptyPathsFlat xs)[j]'hj = (xs.take (5 + 2 * N) ++ (List.range E).flatMap emitEdge)[j]'(by rw [← hflat_eq]; exact hj) := by
            congr 1
          rw [hget, List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
        · set rem := j - (5 + 2 * N)
          set m := rem / 3
          set o := rem % 3
          have hmE : m < E := by omega
          have ho3 : o < 3 := by omega
          have hj_eq : xs.length + j = xs.length + (5 + 2 * N) + 3 * m + o := by omega
          rw [hj_eq, hs7_hi2 m hmE hmE o ho3]
          have hget : (stripEmptyPathsFlat xs)[j]'hj = (xs.take (5 + 2 * N) ++ (List.range E).flatMap emitEdge)[j]'(by rw [← hflat_eq]; exact hj) := by
            congr 1
          rw [hget, List.getElem_append_right (by rw [List.length_take]; omega)]
          have htk : (xs.take (5 + 2 * N)).length = 5 + 2 * N := by rw [List.length_take]; omega
          have hfm_get := flatMap_getElem_const_len (List.range E) emitEdge 3 (fun _ _ => rfl) m o (by simp [hmE]) ho3
          have h1 : ((List.range E).flatMap emitEdge)[j - (xs.take (5 + 2 * N)).length]'(by rw [htk, hlen_fm]; omega) =
              (((List.range E).flatMap emitEdge)[3 * m + o]?.getD 0) := by
            rw [List.getElem?_eq_getElem (by rw [hlen_fm]; omega), Option.getD_some]
            congr 1; omega
          rw [h1, hfm_get]
          simp only [List.getElem_range]
          have hget_o : xs[5 + 2 * N + 4 * m + o]'(by omega) = xs[5 + 2 * N + 4 * m + o]?.getD 0 := by
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          rw [hget_o]
          have ho3c : o = 0 ∨ o = 1 ∨ o = 2 := by omega
          rcases ho3c with ho0 | ho1 | ho2
          · rw [ho0]; simp [emitEdge]
          · rw [ho1]; simp [emitEdge]
          · rw [ho2]; simp [emitEdge]
      · have hnot : ¬ ((List.range E).all (fun j => xs[5 + 2 * N + 4 * j + 3]?.getD 1 == 0) = true) := hall
        rw [if_neg hnot] at hs5_r4
        have hflat_eq : stripEmptyPathsFlat xs = [] := by
          unfold stripEmptyPathsFlat; rw [if_pos h5, if_pos hshape, if_neg hnot]
        have hif2 := BImp.Run.ifNz_false (c := .reg 4) (t := bSeq [
            .forLoop 6 7 (.reg 3) (pushOut (.load (.reg 6))),
            .forLoop 6 7 (.reg 2) (bSeq [
              .assign 5 (.add (.reg 3) (.mul (.const 4) (.reg 6))),
              pushOut (.load (.reg 5)),
              pushOut (.load (.add (.reg 5) (.const 1))),
              pushOut (.load (.add (.reg 5) (.const 2)))])])
          (by simp [RExpr.eval, hs5_r4]) hc2_max (BImp.Run.skip s5 V M)
        have hseq45 := hp4.seq (hs5_run.seq (hif2.seq (BImp.Run.skip s5 V M)))
        have hif1 := BImp.Run.ifNz_true (c := .eq (.reg 13) (.add (.reg 3) (.mul (.const 4) (.reg 2)))) (e := .skip)
          (by simp [RExpr.eval, hs3_r13, hs3_r3, hs3_r2, hshape]) hc1_max hseq45
        have hseq13 := hp1.seq (hp2.seq (hp3.seq (hif1.seq (BImp.Run.skip s5 V M))))
        have hif0 := BImp.Run.ifNz_true (c := .eq (.lt (.reg 13) (.const 5)) (.const 0)) (e := .skip)
          (by simp [RExpr.eval, hs0_r13, hlt5]) hc0_max hseq13
        have hfull : stripEmptyPathsBImp.Run st s5 (pSteps.eval L) V M :=
          (hp13.seq (hp0.seq (hif0.seq (BImp.Run.skip s5 V M)))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl
        exact ⟨s5, hfull, hs5_out.trans hout, by rw [hs5_r14, hflat_eq]; rfl, by rw [hflat_eq]; simp; omega,
          by rw [hflat_eq]; simp; omega, by rw [hflat_eq]; simp, fun j hj => by rw [hflat_eq] at hj; simp at hj⟩
    · have hflat_eq : stripEmptyPathsFlat xs = [] := by
        unfold stripEmptyPathsFlat; rw [if_pos h5, if_neg hshape]
      have hif1 := BImp.Run.ifNz_false (c := .eq (.reg 13) (.add (.reg 3) (.mul (.const 4) (.reg 2))))
        (t := bSeq [.assign 4 (.const 1),
          .forLoop 6 7 (.reg 2) (.ifNz (.load (.add (.add (.reg 3) (.mul (.const 4) (.reg 6))) (.const 3))) (.assign 4 (.const 0)) .skip),
          .ifNz (.reg 4) (bSeq [
            .forLoop 6 7 (.reg 3) (pushOut (.load (.reg 6))),
            .forLoop 6 7 (.reg 2) (bSeq [
              .assign 5 (.add (.reg 3) (.mul (.const 4) (.reg 6))),
              pushOut (.load (.reg 5)), pushOut (.load (.add (.reg 5) (.const 1))),
              pushOut (.load (.add (.reg 5) (.const 2)))])]) .skip])
        (by simp [RExpr.eval, hs3_r13, hs3_r3, hs3_r2, hshape]) hc1_max (BImp.Run.skip s3 V M)
      have hseq13 := hp1.seq (hp2.seq (hp3.seq (hif1.seq (BImp.Run.skip s3 V M))))
      have hif0 := BImp.Run.ifNz_true (c := .eq (.lt (.reg 13) (.const 5)) (.const 0)) (e := .skip)
        (by simp [RExpr.eval, hs0_r13, hlt5]) hc0_max hseq13
      have hfull : stripEmptyPathsBImp.Run st s3 (pSteps.eval L) V M :=
        (hp13.seq (hp0.seq (hif0.seq (BImp.Run.skip s3 V M)))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl
      exact ⟨s3, hfull, hs3_out.trans (hs2_out.trans (hs1_out.trans (hs0_out'.trans hout))),
        by rw [hs3_r14, hflat_eq]; rfl, by rw [hflat_eq]; simp; omega, by rw [hflat_eq]; simp; omega,
        by rw [hflat_eq]; simp, fun j hj => by rw [hflat_eq] at hj; simp at hj⟩
  · have hflat_eq : stripEmptyPathsFlat xs = [] := by unfold stripEmptyPathsFlat; rw [if_neg h5]
    have hlt5 : xs.length < 5 := by omega
    have hif0 := BImp.Run.ifNz_false (c := .eq (.lt (.reg 13) (.const 5)) (.const 0))
      (t := bSeq [.assign 1 (.load (.const 0)), .assign 2 (.load (.const 1)),
        .assign 3 (.add (.const 5) (.mul (.const 2) (.reg 1))),
        .ifNz (.eq (.reg 13) (.add (.reg 3) (.mul (.const 4) (.reg 2)))) (bSeq [
          .assign 4 (.const 1),
          .forLoop 6 7 (.reg 2) (.ifNz (.load (.add (.add (.reg 3) (.mul (.const 4) (.reg 6))) (.const 3))) (.assign 4 (.const 0)) .skip),
          .ifNz (.reg 4) (bSeq [
            .forLoop 6 7 (.reg 3) (pushOut (.load (.reg 6))),
            .forLoop 6 7 (.reg 2) (bSeq [
              .assign 5 (.add (.reg 3) (.mul (.const 4) (.reg 6))),
              pushOut (.load (.reg 5)), pushOut (.load (.add (.reg 5) (.const 1))),
              pushOut (.load (.add (.reg 5) (.const 2)))])]) .skip]) .skip])
      (by simp [RExpr.eval, hs0_r13, hlt5]) hc0_max (BImp.Run.skip s0 V M)
    have hfull : stripEmptyPathsBImp.Run st s0 (pSteps.eval L) V M :=
      (hp13.seq (hp0.seq (hif0.seq (BImp.Run.skip s0 V M)))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl
    exact ⟨s0, hfull, hs0_out'.trans hout, by rw [hs0_r14, hflat_eq]; rfl, by rw [hflat_eq]; simp; omega,
      by rw [hflat_eq]; simp; omega, by rw [hflat_eq]; simp, fun j hj => by rw [hflat_eq] at hj; simp at hj⟩

/-- Equivalence of `stripEmptyPathsFlat` on any `PathInv 0` `GridPathInt`. -/
lemma stripEmptyPathsFlat_eq (G : GridPathInt) (hinv : G.PathInv 0) :
    stripEmptyPathsFlat (gridPathIntToNatList G) = gridHeisIntToNatList G.toGridHeisInt := by
  have hwf := hinv.1
  have hlenS : G.sites.length = G.N := hwf.1
  have hpts0 : ∀ it ∈ G.items, it.2 = [] := fun it hit => by
    have hle := (hinv.2.1 it hit).2; exact List.eq_nil_of_length_eq_zero (by omega)
  have hlen_sites : (G.sites.flatMap fun p => [encZ p.1, encZ p.2]).length = 2 * G.N := by
    have : ∀ l : List Point, (l.flatMap fun p => [encZ p.1, encZ p.2]).length = 2 * l.length := fun l => by
      induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    rw [this, hlenS]
  have hitem_eq : ∀ it ∈ G.items,
      [it.1.1, it.1.2.1, encZ it.1.2.2, it.2.length] ++ (it.2.flatMap fun p => [encZ p.1, encZ p.2]) =
      [it.1.1, it.1.2.1, encZ it.1.2.2, 0] := fun it hit => by rw [hpts0 it hit]; simp
  set xs := gridPathIntToNatList G
  have hxs_eq : xs = [G.N, G.items.length, encZ G.constShift, encZ G.alpha, encZ G.beta] ++
      G.sites.flatMap (fun p => [encZ p.1, encZ p.2]) ++
      G.items.flatMap (fun it => [it.1.1, it.1.2.1, encZ it.1.2.2, 0]) := by
    dsimp only [xs, gridPathIntToNatList]
    congr 1
    have hcongr : ∀ {α : Type} (l : List α) (f g : α → List ℕ), (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g := fun l f g h => by
      induction l with | nil => rfl | cons a tl ih =>
        simp [List.flatMap_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    exact hcongr G.items _ _ hitem_eq
  have hlen_items : (G.items.flatMap fun it => [it.1.1, it.1.2.1, encZ it.1.2.2, 0]).length = 4 * G.items.length := by
    have : ∀ (l : List ((ℕ × ℕ × ℤ) × List Point)), (l.flatMap fun it => [it.1.1, it.1.2.1, encZ it.1.2.2, 0]).length = 4 * l.length := fun l => by
      induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    exact this G.items
  have hlen_xs : xs.length = 5 + 2 * G.N + 4 * G.items.length := by
    rw [hxs_eq, List.length_append, List.length_append, hlen_sites, hlen_items]; simp
  have hhdr : xs[0]?.getD 0 = G.N ∧ xs[1]?.getD 0 = G.items.length := by
    rw [hxs_eq, List.append_assoc]; exact ⟨rfl, rfl⟩
  have hget_it : ∀ k (hk : k < G.items.length) (o : ℕ) (ho : o < 4),
      xs[5 + 2 * G.N + 4 * k + o]?.getD 0 =
      ([(G.items[k]'hk).1.1, (G.items[k]'hk).1.2.1, encZ (G.items[k]'hk).1.2.2, 0])[o]?.getD 0 := fun k hk o ho => by
    rw [hxs_eq]
    have hpre : ([G.N, G.items.length, encZ G.constShift, encZ G.alpha, encZ G.beta] ++
        G.sites.flatMap fun p => [encZ p.1, encZ p.2]).length = 5 + 2 * G.N := by
      rw [List.length_append, hlen_sites]; rfl
    rw [List.getElem?_append_right (by rw [hpre]; omega), hpre,
        show 5 + 2 * G.N + 4 * k + o - (5 + 2 * G.N) = 4 * k + o by omega]
    exact flatMap_getElem_const_len G.items (fun it => [it.1.1, it.1.2.1, encZ it.1.2.2, 0]) 4
      (fun _ _ => rfl) k o hk ho
  have hall : (List.range G.items.length).all (fun k => xs[5 + 2 * G.N + 4 * k + 3]?.getD 1 == 0) = true := by
    rw [List.all_eq_true]; intro k hk
    have hkl : k < G.items.length := List.mem_range.mp hk
    have h3 := hget_it k hkl 3 (by decide)
    have hlt : 5 + 2 * G.N + 4 * k + 3 < xs.length := by omega
    rw [List.getElem?_eq_getElem hlt] at h3 ⊢
    simpa using h3
  unfold stripEmptyPathsFlat
  change (if 5 ≤ xs.length then _ else []) = _
  rw [if_pos (by omega), hhdr.1, hhdr.2, if_pos hlen_xs, if_pos hall]
  have htake : xs.take (5 + 2 * G.N) = [G.N, G.items.length, encZ G.constShift, encZ G.alpha, encZ G.beta] ++
      G.sites.flatMap (fun p => [encZ p.1, encZ p.2]) := by
    rw [hxs_eq, List.take_left' (by rw [List.length_append, hlen_sites]; rfl)]
  rw [htake]
  unfold gridHeisIntToNatList GridPathInt.toGridHeisInt
  simp only [List.length_map, List.flatMap_map]
  congr 1
  have hrange_eq : G.items = (List.range G.items.length).map fun k => G.items[k]?.getD ((0, 0, 0), []) := by
    apply List.ext_getElem (by simp)
    intro i hi _; simp [List.getElem?_eq_getElem (by simpa using hi)]
  conv_rhs => rw [hrange_eq, List.flatMap_map]
  have hcongr : ∀ (l : List ℕ) (f g : ℕ → List ℕ), (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g := fun l f g h => by
    induction l with | nil => rfl | cons a tl ih =>
      simp [List.flatMap_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
  apply hcongr; intro k hk
  have hkl : k < G.items.length := List.mem_range.mp hk
  have h0 := hget_it k hkl 0 (by decide)
  have h1 := hget_it k hkl 1 (by decide)
  have h2 := hget_it k hkl 2 (by decide)
  simp only [add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at h0 h1 h2
  simp only [Function.comp_apply, h0, h1, h2, List.getElem?_eq_getElem hkl, Option.getD_some]

/-! #### Stage 9A-1: `crossPairFlat` (`GridHeisInt` → paired crossing intermediate) -/

/-- Pure `ℕ` coordinate bound `C ≥ 20` so every shifted site coord `shiftDecZNat C (encZ z) ≥ 20`. -/
def crossCoordMax (xs : List ℕ) : ℕ → ℕ
  | 0 => 20
  | n + 1 => max (crossCoordMax xs n) (xs[5 + n]?.getD 0 / 2 + 20)

lemma crossCoordMax_ge20 (xs : List ℕ) (n : ℕ) : 20 ≤ crossCoordMax xs n := by
  induction n with
  | zero => exact le_rfl
  | succ k ih => exact le_trans ih (le_max_left _ _)

lemma crossCoordMax_ge (xs : List ℕ) (n t : ℕ) (ht : t < n) :
    xs[5 + t]?.getD 0 / 2 + 20 ≤ crossCoordMax xs n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases htk : t = k
    · subst htk; exact le_max_right _ _
    · exact le_trans (ih (by omega)) (le_max_left _ _)

lemma crossCoordMax_le (xs : List ℕ) (n B : ℕ) (hB : ∀ x ∈ xs, x ≤ B) :
    crossCoordMax xs n ≤ B + 20 := by
  induction n with
  | zero => dsimp only [crossCoordMax]; omega
  | succ k ih =>
    dsimp only [crossCoordMax]; apply max_le ih
    cases h : xs[5 + k]? with
    | none => simp
    | some v =>
      have hv := hB v (List.mem_of_getElem? h)
      simp only [Option.getD_some]; omega

/-- Pure `ℕ` weight sum `1 + |cs| + ∑_{j < k} |w_j|`. -/
def crossW (xs : List ℕ) (edgeBase : ℕ) : ℕ → ℕ
  | 0 => 1 + xs[2]?.getD 0 / 2
  | k + 1 => crossW xs edgeBase k + xs[edgeBase + 3 * k + 2]?.getD 0 / 2

lemma crossW_pos (xs : List ℕ) (edgeBase k : ℕ) : 1 ≤ crossW xs edgeBase k := by
  induction k with
  | zero => dsimp only [crossW]; omega
  | succ n ih => dsimp only [crossW]; omega

lemma crossW_le (xs : List ℕ) (edgeBase k B : ℕ) (hB : ∀ x ∈ xs, x ≤ B) :
    crossW xs edgeBase k ≤ 1 + (k + 1) * B := by
  induction k with
  | zero =>
    dsimp only [crossW]
    cases h : xs[2]? with
    | none => simp
    | some v => have := hB v (List.mem_of_getElem? h); simp only [Option.getD_some]; omega
  | succ n ih =>
    dsimp only [crossW]
    have h1 : xs[edgeBase + 3 * n + 2]?.getD 0 / 2 ≤ B := by
      cases h : xs[edgeBase + 3 * n + 2]? with
      | none => simp
      | some v => have := hB v (List.mem_of_getElem? h); simp only [Option.getD_some]; omega
    calc crossW xs edgeBase n + xs[edgeBase + 3 * n + 2]?.getD 0 / 2
        ≤ (1 + (n + 1) * B) + B := Nat.add_le_add ih h1
      _ = 1 + (n + 1 + 1) * B := by ring

/-- Edge classifier in shifted coordinates: `1` = H-crossing (`|dx|=10, dy=0`),
    `2` = V-crossing (`dx=0, |dy|=10`), `0` = tri-edge. -/
def crossEdgeKind (xs : List ℕ) (C edgeBase k : ℕ) : ℕ :=
  let u := xs[edgeBase + 3 * k]?.getD 0
  let v := xs[edgeBase + 3 * k + 1]?.getD 0
  let xu := shiftDecZNat C (xs[5 + 2 * u]?.getD 0)
  let yu := shiftDecZNat C (xs[5 + 2 * u + 1]?.getD 0)
  let xv := shiftDecZNat C (xs[5 + 2 * v]?.getD 0)
  let yv := shiftDecZNat C (xs[5 + 2 * v + 1]?.getD 0)
  if yu = yv ∧ (xu + 10 = xv ∨ xv + 10 = xu) then 1
  else if xu = xv ∧ (yu + 10 = yv ∨ yv + 10 = yu) then 2
  else 0

/-- Check whether edge `j` is a V-crossing edge centered at `(mx, my)`. -/
def crossIsMatchV (xs : List ℕ) (C edgeBase mx my j : ℕ) : Bool :=
  let u := xs[edgeBase + 3 * j]?.getD 0
  let v := xs[edgeBase + 3 * j + 1]?.getD 0
  let xu := shiftDecZNat C (xs[5 + 2 * u]?.getD 0)
  let yu := shiftDecZNat C (xs[5 + 2 * u + 1]?.getD 0)
  let xv := shiftDecZNat C (xs[5 + 2 * v]?.getD 0)
  let yv := shiftDecZNat C (xs[5 + 2 * v + 1]?.getD 0)
  decide (xu = mx ∧ xv = mx ∧ ((yu + 10 = yv ∧ yu + 5 = my) ∨ (yv + 10 = yu ∧ yv + 5 = my)))

/-- Forward scan `0..k-1` returning the first matching V-crossing edge index, or `E` if none. -/
def crossFindVLoop (xs : List ℕ) (C edgeBase E mx my : ℕ) : ℕ → ℕ
  | 0 => E
  | j + 1 =>
    let prev := crossFindVLoop xs C edgeBase E mx my j
    if prev < E then prev
    else if crossIsMatchV xs C edgeBase mx my j then j
    else E

lemma crossFindVLoop_le_of_le (xs : List ℕ) (C edgeBase E mx my k : ℕ) (hk : k ≤ E) :
    crossFindVLoop xs C edgeBase E mx my k ≤ E := by
  induction k with
  | zero => exact le_rfl
  | succ j ih =>
    dsimp only [crossFindVLoop]; split_ifs <;> omega

/-- 8-word crossing-pair record `[vW, vE, vS, vN, mx, my, ewH, ewV]` for H-crossing edge `k`. -/
def crossPairRec (xs : List ℕ) (C edgeBase E k : ℕ) : List ℕ :=
  let u := xs[edgeBase + 3 * k]?.getD 0
  let v := xs[edgeBase + 3 * k + 1]?.getD 0
  let ewH := xs[edgeBase + 3 * k + 2]?.getD 0
  let xu := shiftDecZNat C (xs[5 + 2 * u]?.getD 0)
  let yu := shiftDecZNat C (xs[5 + 2 * u + 1]?.getD 0)
  let xv := shiftDecZNat C (xs[5 + 2 * v]?.getD 0)
  let vW := if xu < xv then u else v
  let vE := if xu < xv then v else u
  let mx := (if xu < xv then xu else xv) + 5
  let my := yu
  let j2 := crossFindVLoop xs C edgeBase E mx my E
  let u2 := xs[edgeBase + 3 * j2]?.getD 0
  let v2 := xs[edgeBase + 3 * j2 + 1]?.getD 0
  let ewV := xs[edgeBase + 3 * j2 + 2]?.getD 0
  let yu2 := shiftDecZNat C (xs[5 + 2 * u2 + 1]?.getD 0)
  let yv2 := shiftDecZNat C (xs[5 + 2 * v2 + 1]?.getD 0)
  let vS := if yu2 < yv2 then u2 else v2
  let vN := if yu2 < yv2 then v2 else u2
  [vW, vE, vS, vN, mx, my, ewH, ewV]

/-- **Pass 9A-1 (`crossPairFlat`)**: validates a `GridHeisInt` flat encoding, computes shift `C ≥ 20`
    and `s0 = dimerS0 M W_tot`, separates `triEdges` (`3*nTri` words) and matched H/V crossing pairs
    (`8*M` words), emitting `[N, E, ecs, ealpha, ebeta, C, s0, nTri, M] ++ sites ++ triEdges ++ crossPairs`. -/
def crossPairFlat (xs : List ℕ) : List ℕ :=
  if 5 ≤ xs.length then
    let N := xs[0]?.getD 0
    let E := xs[1]?.getD 0
    let edgeBase := 5 + 2 * N
    if xs.length = edgeBase + 3 * E then
      let C := crossCoordMax xs (2 * N)
      let okEdges := (List.range E).all fun k =>
        let u := xs[edgeBase + 3 * k]?.getD 0
        let v := xs[edgeBase + 3 * k + 1]?.getD 0
        let ew := xs[edgeBase + 3 * k + 2]?.getD 0
        decide (u < v ∧ v < N ∧ ew ≠ 0)
      let okMatch := (List.range E).all fun k =>
        if crossEdgeKind xs C edgeBase k = 1 then
          let u := xs[edgeBase + 3 * k]?.getD 0
          let v := xs[edgeBase + 3 * k + 1]?.getD 0
          let xu := shiftDecZNat C (xs[5 + 2 * u]?.getD 0)
          let yu := shiftDecZNat C (xs[5 + 2 * u + 1]?.getD 0)
          let xv := shiftDecZNat C (xs[5 + 2 * v]?.getD 0)
          let mx := (if xu < xv then xu else xv) + 5
          decide (crossFindVLoop xs C edgeBase E mx yu E < E)
        else true
      let nTri := ((List.range E).filter fun k => crossEdgeKind xs C edgeBase k == 0).length
      let M := ((List.range E).filter fun k => crossEdgeKind xs C edgeBase k == 1).length
      if okEdges = true ∧ okMatch = true ∧ nTri + 2 * M = E then
        let W := crossW xs edgeBase E
        let s0 := dimerS0 M W
        [N, E, xs[2]?.getD 0, xs[3]?.getD 0, xs[4]?.getD 0, C, s0, nTri, M] ++
        (xs.drop 5).take (2 * N) ++
        ((List.range E).flatMap fun k =>
          if crossEdgeKind xs C edgeBase k = 0 then
            [xs[edgeBase + 3 * k]?.getD 0, xs[edgeBase + 3 * k + 1]?.getD 0, xs[edgeBase + 3 * k + 2]?.getD 0]
          else []) ++
        ((List.range E).flatMap fun k =>
          if crossEdgeKind xs C edgeBase k = 1 then crossPairRec xs C edgeBase E k else [])
      else []
    else []
  else []

/-! ##### `BImp` Subroutines for Pass 9A-1 (`crossPairBImp`) -/

/-- Load shifted endpoints `(xu, yu, xv, yv)` of edge `regs rIdx` into `(r8, r9, r10, r15)`.
    Reads `r0 = edgeBase`, `r3 = C`, `rIdx`; writes ONLY `r8, r9, r10, r15`. -/
def loadEdgeEndsBImp (rIdx : Fin 16) : BImp :=
  let b := RExpr.add (.reg 0) (.mul (.const 3) (.reg rIdx))
  bSeq [
    .assign 8 (.load (.add (.const 5) (.mul (.const 2) (.load b)))),
    shiftDecZInPlaceBImp 8 3,
    .assign 9 (.load (.add (.const 6) (.mul (.const 2) (.load b)))),
    shiftDecZInPlaceBImp 9 3,
    .assign 10 (.load (.add (.const 5) (.mul (.const 2) (.load (.add b (.const 1)))))),
    shiftDecZInPlaceBImp 10 3,
    .assign 15 (.load (.add (.const 6) (.mul (.const 2) (.load (.add b (.const 1)))))),
    shiftDecZInPlaceBImp 15 3
  ]

lemma loadEdgeEndsBImp_ok (rIdx : Fin 16) : (loadEdgeEndsBImp rIdx).ok = true := by
  simp [loadEdgeEndsBImp, bSeq, BImp.ok, RExpr.depth, shiftDecZInPlaceBImp_ok]

lemma loadEdgeEndsBImp_writesReg (rIdx r : Fin 16) :
    (loadEdgeEndsBImp rIdx).writesReg r = ((8 == r) || (9 == r) || (10 == r) || (15 == r)) := by
  simp only [loadEdgeEndsBImp, bSeq, BImp.writesReg, shiftDecZInPlaceBImp_writesReg, Bool.or_false]
  cases r with | mk rv hlt => interval_cases rv <;> rfl

lemma loadEdgeEndsBImp_run {rIdx : Fin 16} (h8 : rIdx ≠ 8) (h9 : rIdx ≠ 9) (h10 : rIdx ≠ 10) (h15 : rIdx ≠ 15)
    {xs : List ℕ} {s : ImpState} {N E C k B V M : ℕ}
    (hshape : xs.length = 5 + 2 * N + 3 * E) (hk : k < E)
    (hxsB : ∀ x ∈ xs, x ≤ B) (hV_b : 2 * C + 5 + 2 * N + 3 * E + B + 50 ≤ V)
    (huN : xs[5 + 2 * N + 3 * k]?.getD 0 < N) (hvN : xs[5 + 2 * N + 3 * k + 1]?.getD 0 < N)
    (hr0 : s.regs 0 = 5 + 2 * N) (hr3 : s.regs 3 = C) (hrI : s.regs rIdx = k)
    (hmem : ∀ j (hj : j < xs.length), memRead s.mem j = xs[j]) :
    let u := xs[5 + 2 * N + 3 * k]?.getD 0
    let v := xs[5 + 2 * N + 3 * k + 1]?.getD 0
    ∃ sf : ImpState,
      (loadEdgeEndsBImp rIdx).Run s sf 240 V M ∧
      sf.out = s.out ∧ sf.mem = s.mem ∧
      sf.regs 8 = shiftDecZNat C (xs[5 + 2 * u]?.getD 0) ∧
      sf.regs 9 = shiftDecZNat C (xs[5 + 2 * u + 1]?.getD 0) ∧
      sf.regs 10 = shiftDecZNat C (xs[5 + 2 * v]?.getD 0) ∧
      sf.regs 15 = shiftDecZNat C (xs[5 + 2 * v + 1]?.getD 0) ∧
      (∀ r : Fin 16, r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 15 → sf.regs r = s.regs r) := by
  intro u v
  have hb0 : 5 + 2 * N + 3 * k < xs.length := by clear * - hshape hk; omega
  have hb1 : 5 + 2 * N + 3 * k + 1 < xs.length := by clear * - hshape hk; omega
  have hu_eq : xs[5 + 2 * N + 3 * k]'hb0 = u := by simp [u, List.getElem?_eq_getElem hb0]
  have hv_eq : xs[5 + 2 * N + 3 * k + 1]'hb1 = v := by simp [v, List.getElem?_eq_getElem hb1]
  have hux : 5 + 2 * u < xs.length := by clear * - hshape huN; omega
  have huy : 5 + 2 * u + 1 < xs.length := by clear * - hshape huN; omega
  have hvx : 5 + 2 * v < xs.length := by clear * - hshape hvN; omega
  have hvy : 5 + 2 * v + 1 < xs.length := by clear * - hshape hvN; omega
  set exu := xs[5 + 2 * u]?.getD 0; set eyu := xs[5 + 2 * u + 1]?.getD 0
  set exv := xs[5 + 2 * v]?.getD 0; set eyv := xs[5 + 2 * v + 1]?.getD 0
  have hexu_eq : xs[5 + 2 * u]'hux = exu := by simp [exu, List.getElem?_eq_getElem hux]
  have heyu_eq : xs[5 + 2 * u + 1]'huy = eyu := by simp [eyu, List.getElem?_eq_getElem huy]
  have hexv_eq : xs[5 + 2 * v]'hvx = exv := by simp [exv, List.getElem?_eq_getElem hvx]
  have heyv_eq : xs[5 + 2 * v + 1]'hvy = eyv := by simp [eyv, List.getElem?_eq_getElem hvy]
  have hle_xu : exu ≤ B := by rw [← hexu_eq]; exact hxsB _ (List.getElem_mem hux)
  have hle_yu : eyu ≤ B := by rw [← heyu_eq]; exact hxsB _ (List.getElem_mem huy)
  have hle_xv : exv ≤ B := by rw [← hexv_eq]; exact hxsB _ (List.getElem_mem hvx)
  have hle_yv : eyv ≤ B := by rw [← heyv_eq]; exact hxsB _ (List.getElem_mem hvy)
  let b := RExpr.add (.reg 0) (.mul (.const 3) (.reg rIdx))
  -- 1. r8 := exu, then shiftDecZ
  obtain ⟨s1, hs1_eq, hs1_out, hs1_mem, hs1_r8, hs1_o⟩ := exists_setReg s 8 exu
  have hp1 : (BImp.assign 8 (.load (.add (.const 5) (.mul (.const 2) (.load b))))).Run s s1 25 V M :=
    (imp_assign_step hs1_eq (by simp [RExpr.eval, b, hr0, hrI, hmem _ hb0, hu_eq, hmem _ hux, hexu_eq])
      (by simp only [RExpr.maxVal, RExpr.eval, b, hr0, hrI, hmem _ hb0, hu_eq, hmem _ hux, hexu_eq, max_le_iff]
          clear * - hshape hk huN hle_xu hV_b; omega)).mono (by simp [RExpr.steps, b]) le_rfl le_rfl
  obtain ⟨s2, hp2, hs2_out, hs2_mem, hs2_r8, hs2_o⟩ :=
    shiftDecZInPlaceBImp_run (rVal := 8) (rB := 3) (s := s1) (B := C) (x := exu) (V := V) (M := M)
      hs1_r8 (by rw [hs1_o 3 (ne_of_beq_false rfl), hr3]) (by clear * - hle_xu hV_b; omega)
  have hs2_r0 : s2.regs 0 = 5 + 2 * N := by rw [hs2_o 0 (ne_of_beq_false rfl), hs1_o 0 (ne_of_beq_false rfl), hr0]
  have hs2_r3 : s2.regs 3 = C := by rw [hs2_o 3 (ne_of_beq_false rfl), hs1_o 3 (ne_of_beq_false rfl), hr3]
  have hs2_rI : s2.regs rIdx = k := by rw [hs2_o rIdx h8, hs1_o rIdx h8, hrI]
  have hmem2 : ∀ j (hj : j < xs.length), memRead s2.mem j = xs[j] := fun j hj => by rw [hs2_mem, hs1_mem]; exact hmem j hj
  -- 2. r9 := eyu, then shiftDecZ
  obtain ⟨s3, hs3_eq, hs3_out, hs3_mem, hs3_r9, hs3_o⟩ := exists_setReg s2 9 eyu
  have h6u : 6 + 2 * u = 5 + 2 * u + 1 := by omega
  have hp3 : (BImp.assign 9 (.load (.add (.const 6) (.mul (.const 2) (.load b))))).Run s2 s3 25 V M :=
    (imp_assign_step hs3_eq (by simp [RExpr.eval, b, hs2_r0, hs2_rI, hmem2 _ hb0, hu_eq, h6u, hmem2 _ huy, heyu_eq])
      (by simp only [RExpr.maxVal, RExpr.eval, b, hs2_r0, hs2_rI, hmem2 _ hb0, hu_eq, h6u, hmem2 _ huy, heyu_eq, max_le_iff]
          clear * - hshape hk huN hle_yu hV_b; omega)).mono (by simp [RExpr.steps, b]) le_rfl le_rfl
  obtain ⟨s4, hp4, hs4_out, hs4_mem, hs4_r9, hs4_o⟩ :=
    shiftDecZInPlaceBImp_run (rVal := 9) (rB := 3) (s := s3) (B := C) (x := eyu) (V := V) (M := M)
      hs3_r9 (by rw [hs3_o 3 (ne_of_beq_false rfl), hs2_r3]) (by clear * - hle_yu hV_b; omega)
  have hs4_r0 : s4.regs 0 = 5 + 2 * N := by rw [hs4_o 0 (ne_of_beq_false rfl), hs3_o 0 (ne_of_beq_false rfl), hs2_r0]
  have hs4_r3 : s4.regs 3 = C := by rw [hs4_o 3 (ne_of_beq_false rfl), hs3_o 3 (ne_of_beq_false rfl), hs2_r3]
  have hs4_rI : s4.regs rIdx = k := by rw [hs4_o rIdx h9, hs3_o rIdx h9, hs2_rI]
  have hmem4 : ∀ j (hj : j < xs.length), memRead s4.mem j = xs[j] := fun j hj => by rw [hs4_mem, hs3_mem]; exact hmem2 j hj
  -- 3. r10 := exv, then shiftDecZ
  obtain ⟨s5, hs5_eq, hs5_out, hs5_mem, hs5_r10, hs5_o⟩ := exists_setReg s4 10 exv
  have hp5 : (BImp.assign 10 (.load (.add (.const 5) (.mul (.const 2) (.load (.add b (.const 1))))))).Run s4 s5 25 V M :=
    (imp_assign_step hs5_eq (by simp [RExpr.eval, b, hs4_r0, hs4_rI, hmem4 _ hb1, hv_eq, hmem4 _ hvx, hexv_eq])
      (by simp only [RExpr.maxVal, RExpr.eval, b, hs4_r0, hs4_rI, hmem4 _ hb1, hv_eq, hmem4 _ hvx, hexv_eq, max_le_iff]
          clear * - hshape hk hvN hle_xv hV_b; omega)).mono (by simp [RExpr.steps, b]) le_rfl le_rfl
  obtain ⟨s6, hp6, hs6_out, hs6_mem, hs6_r10, hs6_o⟩ :=
    shiftDecZInPlaceBImp_run (rVal := 10) (rB := 3) (s := s5) (B := C) (x := exv) (V := V) (M := M)
      hs5_r10 (by rw [hs5_o 3 (ne_of_beq_false rfl), hs4_r3]) (by clear * - hle_xv hV_b; omega)
  have hs6_r0 : s6.regs 0 = 5 + 2 * N := by rw [hs6_o 0 (ne_of_beq_false rfl), hs5_o 0 (ne_of_beq_false rfl), hs4_r0]
  have hs6_r3 : s6.regs 3 = C := by rw [hs6_o 3 (ne_of_beq_false rfl), hs5_o 3 (ne_of_beq_false rfl), hs4_r3]
  have hs6_rI : s6.regs rIdx = k := by rw [hs6_o rIdx h10, hs5_o rIdx h10, hs4_rI]
  have hmem6 : ∀ j (hj : j < xs.length), memRead s6.mem j = xs[j] := fun j hj => by rw [hs6_mem, hs5_mem]; exact hmem4 j hj
  -- 4. r15 := eyv, then shiftDecZ
  obtain ⟨s7, hs7_eq, hs7_out, hs7_mem, hs7_r15, hs7_o⟩ := exists_setReg s6 15 eyv
  have h6v : 6 + 2 * v = 5 + 2 * v + 1 := by omega
  have hp7 : (BImp.assign 15 (.load (.add (.const 6) (.mul (.const 2) (.load (.add b (.const 1))))))).Run s6 s7 25 V M :=
    (imp_assign_step hs7_eq (by simp [RExpr.eval, b, hs6_r0, hs6_rI, hmem6 _ hb1, hv_eq, h6v, hmem6 _ hvy, heyv_eq])
      (by simp only [RExpr.maxVal, RExpr.eval, b, hs6_r0, hs6_rI, hmem6 _ hb1, hv_eq, h6v, hmem6 _ hvy, heyv_eq, max_le_iff]
          clear * - hshape hk hvN hle_yv hV_b; omega)).mono (by simp [RExpr.steps, b]) le_rfl le_rfl
  obtain ⟨s8, hp8, hs8_out, hs8_mem, hs8_r15, hs8_o⟩ :=
    shiftDecZInPlaceBImp_run (rVal := 15) (rB := 3) (s := s7) (B := C) (x := eyv) (V := V) (M := M)
      hs7_r15 (by rw [hs7_o 3 (ne_of_beq_false rfl), hs6_r3]) (by clear * - hle_yv hV_b; omega)
  have hfull : (loadEdgeEndsBImp rIdx).Run s s8 240 V M :=
    (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq (hp7.seq (hp8.seq (BImp.Run.skip s8 V M))))))))).mono
      (by omega) le_rfl le_rfl
  refine ⟨s8, hfull,
    hs8_out.trans (hs7_out.trans (hs6_out.trans (hs5_out.trans (hs4_out.trans (hs3_out.trans (hs2_out.trans hs1_out)))))),
    hs8_mem.trans (hs7_mem.trans (hs6_mem.trans (hs5_mem.trans (hs4_mem.trans (hs3_mem.trans (hs2_mem.trans hs1_mem)))))),
    by rw [hs8_o 8 (ne_of_beq_false rfl), hs7_o 8 (ne_of_beq_false rfl), hs6_o 8 (ne_of_beq_false rfl),
           hs5_o 8 (ne_of_beq_false rfl), hs4_o 8 (ne_of_beq_false rfl), hs3_o 8 (ne_of_beq_false rfl), hs2_r8],
    by rw [hs8_o 9 (ne_of_beq_false rfl), hs7_o 9 (ne_of_beq_false rfl), hs6_o 9 (ne_of_beq_false rfl),
           hs5_o 9 (ne_of_beq_false rfl), hs4_r9],
    by rw [hs8_o 10 (ne_of_beq_false rfl), hs7_o 10 (ne_of_beq_false rfl), hs6_r10],
    hs8_r15,
    fun r hr8 hr9 hr10 hr15 => by
      rw [hs8_o r hr15, hs7_o r hr15, hs6_o r hr10, hs5_o r hr10, hs4_o r hr9, hs3_o r hr9, hs2_o r hr8, hs1_o r hr8]⟩

/-- Inner scan for Pass 9A-1: finds first V-crossing edge `j < E` matching `(r1 = mx, r5 = my)` into `rFound`.
    Uses `r11` (counter), `r12` (limit), `r8, r9, r10, r15` (scratch); preserves `r0, r1, r2, r3, r4, r5, r6, r7, r13`. -/
def crossFindVBImp (rMy rFound : Fin 16) : BImp :=
  let matchCond : RExpr :=
    .mul (.mul (.eq (.reg 8) (.reg 1)) (.eq (.reg 10) (.reg 1)))
      (.add (.mul (.eq (.add (.reg 9) (.const 10)) (.reg 15)) (.eq (.add (.reg 9) (.const 5)) (.reg rMy)))
            (.mul (.eq (.add (.reg 15) (.const 10)) (.reg 9)) (.eq (.add (.reg 15) (.const 5)) (.reg rMy))))
  bSeq [
    .assign rFound (.reg 2),
    .forLoop 11 12 (.reg 2) (
      .ifNz (.eq (.reg rFound) (.reg 2)) (bSeq [
        loadEdgeEndsBImp 11,
        .ifNz matchCond (.assign rFound (.reg 11)) .skip
      ]) .skip
    )
  ]

lemma crossFindVBImp_ok (rMy rFound : Fin 16) (hF11 : rFound ≠ 11) (hF12 : rFound ≠ 12) :
    (crossFindVBImp rMy rFound).ok = true := by
  have h1 : (rFound == 11) = false := beq_false_of_ne hF11
  have h2 : (rFound == 12) = false := beq_false_of_ne hF12
  simp [crossFindVBImp, bSeq, BImp.ok, BImp.writesReg, RExpr.depth, loadEdgeEndsBImp_ok, loadEdgeEndsBImp_writesReg, h1, h2]

lemma crossFindVBImp_writesReg (rMy rFound r : Fin 16) :
    (crossFindVBImp rMy rFound).writesReg r =
    ((rFound == r) || (11 == r) || (12 == r) || (8 == r) || (9 == r) || (10 == r) || (15 == r)) := by
  simp only [crossFindVBImp, bSeq, BImp.writesReg, loadEdgeEndsBImp_writesReg, Bool.or_false]
  cases r with | mk rv hlt => cases rFound with | mk fv hflt => interval_cases rv <;> interval_cases fv <;> rfl

lemma shiftDecZNat_getD_le (xs : List ℕ) (C B idx : ℕ) (hi : idx < xs.length)
    (hB : ∀ x ∈ xs, x ≤ B) : shiftDecZNat C (xs[idx]?.getD 0) ≤ C + B := by
  have h1 := shiftDecZNat_le C (xs[idx]?.getD 0)
  have h2 := hB _ (List.getElem_mem hi)
  rw [List.getElem?_eq_getElem hi, Option.getD_some] at h1 ⊢; omega

set_option maxHeartbeats 800000 in
lemma crossFindVBImp_run {rMy rFound : Fin 16}
    (hMy_ne : rMy ≠ rFound ∧ rMy ≠ 8 ∧ rMy ≠ 9 ∧ rMy ≠ 10 ∧ rMy ≠ 11 ∧ rMy ≠ 12 ∧ rMy ≠ 15)
    (hF_ne : rFound ≠ 0 ∧ rFound ≠ 1 ∧ rFound ≠ 2 ∧ rFound ≠ 3 ∧ rFound ≠ 8 ∧ rFound ≠ 9 ∧ rFound ≠ 10 ∧ rFound ≠ 11 ∧ rFound ≠ 12 ∧ rFound ≠ 15)
    {xs : List ℕ} {s : ImpState} {N E C mx my B V M : ℕ}
    (hshape : xs.length = 5 + 2 * N + 3 * E)
    (hxsB : ∀ x ∈ xs, x ≤ B) (hV_b : 2 * C + 5 + 2 * N + 3 * E + B + mx + my + 80 ≤ V)
    (hokE : ∀ j < E, xs[5 + 2 * N + 3 * j]?.getD 0 < N ∧ xs[5 + 2 * N + 3 * j + 1]?.getD 0 < N)
    (hr0 : s.regs 0 = 5 + 2 * N) (hr1 : s.regs 1 = mx) (hr2 : s.regs 2 = E)
    (hr3 : s.regs 3 = C) (hrMy : s.regs rMy = my)
    (hmem : ∀ j (hj : j < xs.length), memRead s.mem j = xs[j]) :
    ∃ sf : ImpState,
      (crossFindVBImp rMy rFound).Run s sf (330 * E + 30) V M ∧
      sf.out = s.out ∧ sf.mem = s.mem ∧
      sf.regs rFound = crossFindVLoop xs C (5 + 2 * N) E mx my E ∧
      (∀ r : Fin 16, r ≠ rFound → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 15 → sf.regs r = s.regs r) := by
  obtain ⟨s0, hs0_eq, hs0_out, hs0_mem, hs0_rF, hs0_o⟩ := exists_setReg s rFound E
  have hp0 : (BImp.assign rFound (.reg 2)).Run s s0 10 V M :=
    (imp_assign_step hs0_eq (by simp [RExpr.eval, hr2]) (by simp only [RExpr.maxVal, RExpr.eval, hr2]; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  let matchCond : RExpr :=
    .mul (.mul (.eq (.reg 8) (.reg 1)) (.eq (.reg 10) (.reg 1)))
      (.add (.mul (.eq (.add (.reg 9) (.const 10)) (.reg 15)) (.eq (.add (.reg 9) (.const 5)) (.reg rMy)))
            (.mul (.eq (.add (.reg 15) (.const 10)) (.reg 9)) (.eq (.add (.reg 15) (.const 5)) (.reg rMy))))
  set body : BImp := .ifNz (.eq (.reg rFound) (.reg 2))
    (bSeq [loadEdgeEndsBImp 11, .ifNz matchCond (.assign rFound (.reg 11)) .skip]) .skip
  have hfl := BImp.Run.forLoop (i := 11) (limReg := 12) (lim := .reg 2) (body := body)
    (s := s0) (N := E) (K := 320) (V := V) (M := M)
    (fun j sj => sj.out = s.out ∧ sj.mem = s.mem ∧ sj.regs 11 = j ∧
      sj.regs rFound = crossFindVLoop xs C (5 + 2 * N) E mx my j ∧
      ∀ r : Fin 16, r ≠ rFound → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 15 → sj.regs r = s.regs r)
    (by simp [RExpr.eval, hs0_o 2 hF_ne.2.2.1.symm, hr2])
    (by simp [RExpr.maxVal, hs0_o 2 hF_ne.2.2.1.symm, hr2]; omega) (by omega)
    (by refine ⟨hs0_out, hs0_mem, by simp [ImpState.setReg],
          by simp [ImpState.setReg, Function.update_of_ne hF_ne.2.2.2.2.2.2.2.1, Function.update_of_ne hF_ne.2.2.2.2.2.2.2.2.1, hs0_rF, crossFindVLoop],
          fun r hrF _ _ _ hr11 hr12 _ => by
            simp only [ImpState.setReg, Function.update_of_ne hr11, Function.update_of_ne hr12]
            exact hs0_o r hrF⟩)
    (fun j hj sj ⟨ho, hm, hr11, hrF, hpres⟩ => by
      have h0j : sj.regs 0 = 5 + 2 * N := by rw [hpres 0 hF_ne.1.symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr0]
      have h1j : sj.regs 1 = mx := by rw [hpres 1 hF_ne.2.1.symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr1]
      have h2j : sj.regs 2 = E := by rw [hpres 2 hF_ne.2.2.1.symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr2]
      have h3j : sj.regs 3 = C := by rw [hpres 3 hF_ne.2.2.2.1.symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hr3]
      have hMyj : sj.regs rMy = my := by rw [hpres rMy hMy_ne.1 hMy_ne.2.1 hMy_ne.2.2.1 hMy_ne.2.2.2.1 hMy_ne.2.2.2.2.1 hMy_ne.2.2.2.2.2.1 hMy_ne.2.2.2.2.2.2, hrMy]
      have hprev_le : crossFindVLoop xs C (5 + 2 * N) E mx my j ≤ E := crossFindVLoop_le_of_le xs C (5 + 2 * N) E mx my j (by omega)
      have hc0_max : (RExpr.eq (.reg rFound) (.reg 2)).maxVal sj.regs sj.mem ≤ V := by
        simp only [RExpr.maxVal, RExpr.eval, hrF, h2j, max_le_iff]; omega
      by_cases hlt : crossFindVLoop xs C (5 + 2 * N) E mx my j < E
      · have hne : crossFindVLoop xs C (5 + 2 * N) E mx my j ≠ E := by omega
        refine ⟨sj, (BImp.Run.ifNz_false (by simp [RExpr.eval, hrF, h2j, hne]) hc0_max (BImp.Run.skip sj V M)).mono
            (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
          ⟨ho, hm, by simp [ImpState.setReg, hr11],
           by simp only [ImpState.setReg, Function.update_of_ne hF_ne.2.2.2.2.2.2.2.1, hrF, crossFindVLoop, if_pos hlt],
           fun r hrF' h8 h9 h10 h11 h12 h15 => by simp only [ImpState.setReg, Function.update_of_ne h11]; exact hpres r hrF' h8 h9 h10 h11 h12 h15⟩⟩
      · have heq : crossFindVLoop xs C (5 + 2 * N) E mx my j = E := by omega
        obtain ⟨huN, hvN⟩ := hokE j hj
        obtain ⟨sm, hpm, hsm_out, hsm_mem, hsm8, hsm9, hsm10, hsm15, hsm_o⟩ :=
          loadEdgeEndsBImp_run (rIdx := 11) (by decide) (by decide) (by decide) (by decide)
            (xs := xs) (s := sj) (N := N) (E := E) (C := C) (k := j) (B := B) (V := V) (M := M)
            hshape hj hxsB (by omega) huN hvN h0j h3j hr11 (fun q hq => by rw [hm]; exact hmem q hq)
        have hsm1 : sm.regs 1 = mx := by rw [hsm_o 1 (by decide) (by decide) (by decide) (by decide), h1j]
        have hsmMy : sm.regs rMy = my := by rw [hsm_o rMy hMy_ne.2.1 hMy_ne.2.2.1 hMy_ne.2.2.2.1 hMy_ne.2.2.2.2.2.2, hMyj]
        have hsm11 : sm.regs 11 = j := by rw [hsm_o 11 (by decide) (by decide) (by decide) (by decide), hr11]
        have hsmF : sm.regs rFound = E := by rw [hsm_o rFound hF_ne.2.2.2.2.1 hF_ne.2.2.2.2.2.1 hF_ne.2.2.2.2.2.2.1 hF_ne.2.2.2.2.2.2.2.2.2, hrF, heq]
        set xu := shiftDecZNat C (xs[5 + 2 * (xs[5 + 2 * N + 3 * j]?.getD 0)]?.getD 0)
        set yu := shiftDecZNat C (xs[5 + 2 * (xs[5 + 2 * N + 3 * j]?.getD 0) + 1]?.getD 0)
        set xv := shiftDecZNat C (xs[5 + 2 * (xs[5 + 2 * N + 3 * j + 1]?.getD 0)]?.getD 0)
        set yv := shiftDecZNat C (xs[5 + 2 * (xs[5 + 2 * N + 3 * j + 1]?.getD 0) + 1]?.getD 0)
        have hxu_le : xu ≤ C + B := shiftDecZNat_getD_le xs C B _ (by omega) hxsB
        have hyu_le : yu ≤ C + B := shiftDecZNat_getD_le xs C B _ (by omega) hxsB
        have hxv_le : xv ≤ C + B := shiftDecZNat_getD_le xs C B _ (by omega) hxsB
        have hyv_le : yv ≤ C + B := shiftDecZNat_getD_le xs C B _ (by omega) hxsB
        have hite1 : ∀ (P : Prop) [Decidable P], (if P then 1 else 0) ≤ 1 := fun P _ => by split_ifs <;> omega
        have hmc_max : matchCond.maxVal sm.regs sm.mem ≤ V := by
          simp only [matchCond, RExpr.maxVal, RExpr.eval, hsm8, hsm9, hsm10, hsm15, hsm1, hsmMy, max_le_iff]
          have h1 := hite1 (xu = mx); have h2 := hite1 (xv = mx)
          have h3 := hite1 (yu + 10 = yv); have h4 := hite1 (yu + 5 = my)
          have h5 := hite1 (yv + 10 = yu); have h6 := hite1 (yv + 5 = my)
          have hmul1 : ∀ a b : ℕ, a ≤ 1 → b ≤ 1 → a * b ≤ 1 := fun a b ha hb => by nlinarith only [ha, hb]
          have hmul2 : ∀ a b : ℕ, a ≤ 1 → b ≤ 2 → a * b ≤ 2 := fun a b ha hb => by nlinarith only [ha, hb]
          have ha := hmul1 _ _ h1 h2; have hb := hmul1 _ _ h3 h4; have hc := hmul1 _ _ h5 h6
          have hd := hmul2 _ _ ha (by omega : (if yu + 10 = yv then 1 else 0) * (if yu + 5 = my then 1 else 0) +
            (if yv + 10 = yu then 1 else 0) * (if yv + 5 = my then 1 else 0) ≤ 2)
          clear * - hxu_le hyu_le hxv_le hyv_le hV_b h1 h2 h3 h4 h5 h6 ha hb hc hd; omega
        have hmc_iff : (matchCond.eval sm.regs sm.mem ≠ 0) ↔ crossIsMatchV xs C (5 + 2 * N) mx my j = true := by
          simp only [matchCond, RExpr.eval, hsm8, hsm9, hsm10, hsm15, hsm1, hsmMy, crossIsMatchV, decide_eq_true_eq]
          change (((if xu = mx then 1 else 0) * (if xv = mx then 1 else 0)) *
            ((if yu + 10 = yv then 1 else 0) * (if yu + 5 = my then 1 else 0) +
             (if yv + 10 = yu then 1 else 0) * (if yv + 5 = my then 1 else 0)) ≠ 0) ↔ _
          by_cases h1 : xu = mx <;> by_cases h2 : xv = mx <;>
            by_cases h3 : yu + 10 = yv <;> by_cases h4 : yu + 5 = my <;>
            by_cases h5 : yv + 10 = yu <;> by_cases h6 : yv + 5 = my <;> simp [h1, h2, h3, h4, h5, h6] <;> omega
        by_cases hm_ok : crossIsMatchV xs C (5 + 2 * N) mx my j = true
        · obtain ⟨sn, hsn_eq, hsn_out, hsn_mem, hsn_rF, hsn_o⟩ := exists_setReg sm rFound j
          have hp_if2 : (BImp.ifNz matchCond (.assign rFound (.reg 11)) .skip).Run sm sn 45 V M :=
            (BImp.Run.ifNz_true (hmc_iff.mpr hm_ok) hmc_max
              (imp_assign_step hsn_eq (by simp [RExpr.eval, hsm11]) (by simp only [RExpr.maxVal, RExpr.eval, hsm11]; omega))).mono
              (by simp only [matchCond, RExpr.steps]; omega) le_rfl le_rfl
          have hp_body : body.Run sj sn 320 V M :=
            (BImp.Run.ifNz_true (by simp [RExpr.eval, hrF, h2j, heq]) hc0_max
              (hpm.seq (hp_if2.seq (BImp.Run.skip sn V M)))).mono
              (by simp only [RExpr.steps]; omega) le_rfl le_rfl
          refine ⟨sn, hp_body, ⟨hsn_out.trans (hsm_out.trans ho), hsn_mem.trans (hsm_mem.trans hm),
            by simp [ImpState.setReg, hsn_o 11 hF_ne.2.2.2.2.2.2.2.1.symm, hsm11],
            by simp only [ImpState.setReg, Function.update_of_ne hF_ne.2.2.2.2.2.2.2.1, hsn_rF, crossFindVLoop, if_neg hlt, if_pos hm_ok],
            fun r hrF' h8 h9 h10 h11 h12 h15 => by
              simp only [ImpState.setReg, Function.update_of_ne h11]
              rw [hsn_o r hrF', hsm_o r h8 h9 h10 h15]; exact hpres r hrF' h8 h9 h10 h11 h12 h15⟩⟩
        · have hm_f : crossIsMatchV xs C (5 + 2 * N) mx my j = false := Bool.eq_false_iff.mpr hm_ok
          have hmc0 : matchCond.eval sm.regs sm.mem = 0 := by
            by_contra hne; exact hm_ok (hmc_iff.mp hne)
          have hp_if2 : (BImp.ifNz matchCond (.assign rFound (.reg 11)) .skip).Run sm sm 45 V M :=
            (BImp.Run.ifNz_false hmc0 hmc_max (BImp.Run.skip sm V M)).mono
              (by simp only [matchCond, RExpr.steps]; omega) le_rfl le_rfl
          have hp_body : body.Run sj sm 320 V M :=
            (BImp.Run.ifNz_true (by simp [RExpr.eval, hrF, h2j, heq]) hc0_max
              (hpm.seq (hp_if2.seq (BImp.Run.skip sm V M)))).mono
              (by simp only [RExpr.steps]; omega) le_rfl le_rfl
          refine ⟨sm, hp_body, ⟨hsm_out.trans ho, hsm_mem.trans hm,
            by simp [ImpState.setReg, hsm11],
            by simp only [ImpState.setReg, Function.update_of_ne hF_ne.2.2.2.2.2.2.2.1, hsmF, crossFindVLoop, if_neg hlt, hm_f, Bool.false_eq_true, ↓reduceIte],
            fun r hrF' h8 h9 h10 h11 h12 h15 => by
              simp only [ImpState.setReg, Function.update_of_ne h11]
              rw [hsm_o r h8 h9 h10 h15]; exact hpres r hrF' h8 h9 h10 h11 h12 h15⟩⟩)
  obtain ⟨sf, ⟨hsf_out, hsf_mem, _, hsf_rF, hsf_pres⟩, hfl_run⟩ := hfl
  exact ⟨sf, (hp0.seq (hfl_run.seq (BImp.Run.skip sf V M))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
    hsf_out, hsf_mem, hsf_rF, hsf_pres⟩

/-- Full `BImp` program for Pass 9A-1 (`crossPairFlat`). -/
def crossPairBImp : BImp :=
  let isH : RExpr := .mul (.eq (.reg 9) (.reg 15))
    (.add (.eq (.add (.reg 8) (.const 10)) (.reg 10)) (.eq (.add (.reg 10) (.const 10)) (.reg 8)))
  let isV : RExpr := .mul (.eq (.reg 8) (.reg 10))
    (.add (.eq (.add (.reg 9) (.const 10)) (.reg 15)) (.eq (.add (.reg 15) (.const 10)) (.reg 9)))
  bSeq [
    .assign 13 (.reg 0),
    .assign 14 (.const 0),
    .ifNz (.eq (.lt (.reg 13) (.const 5)) (.const 0)) (bSeq [
      .assign 1 (.load (.const 0)),
      .assign 2 (.load (.const 1)),
      .assign 0 (.add (.const 5) (.mul (.const 2) (.reg 1))),
      .ifNz (.eq (.reg 13) (.add (.reg 0) (.mul (.const 3) (.reg 2)))) (bSeq [
        -- Phase 1: compute `r3 = C = crossCoordMax xs (2 * N)`
        .assign 3 (.const 20),
        .forLoop 6 7 (.mul (.const 2) (.reg 1)) (bSeq [
          .assign 8 (.add (.div (.load (.add (.const 5) (.reg 6))) (.const 2)) (.const 20)),
          .ifNz (.lt (.reg 3) (.reg 8)) (.assign 3 (.reg 8)) .skip
        ]),
        -- Phase 2.1: validate `u < v < N ∧ ew ≠ 0`
        .assign 4 (.const 1),
        .forLoop 6 7 (.reg 2) (bSeq [
          .assign 8 (.load (.add (.reg 0) (.mul (.const 3) (.reg 6)))),
          .assign 9 (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 1))),
          .assign 10 (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 2))),
          .ifNz (.eq (.mul (.mul (.lt (.reg 8) (.reg 9)) (.lt (.reg 9) (.reg 1))) (.lt (.const 0) (.reg 10))) (.const 0))
            (.assign 4 (.const 0)) .skip
        ]),
        .ifNz (.reg 4) (bSeq [
          -- Phase 2.2: verify every H-crossing has a matching V-crossing (uses `r1=mx, r5=my, r14=found`)
          .forLoop 6 7 (.reg 2) (bSeq [
            loadEdgeEndsBImp 6,
            .ifNz isH (bSeq [
              .ifNz (.lt (.reg 8) (.reg 10))
                (.assign 1 (.add (.reg 8) (.const 5)))
                (.assign 1 (.add (.reg 10) (.const 5))),
              .assign 5 (.reg 9),
              crossFindVBImp 5 14,
              .ifNz (.eq (.reg 14) (.reg 2)) (.assign 4 (.const 0)) .skip
            ]) .skip
          ]),
          .assign 14 (.const 0),
          .assign 1 (.load (.const 0)),
          -- Phase 2.3: count `r5 = nTri`, `r11 = M`, compute `r12 = W_tot`
          .assign 5 (.const 0),
          .assign 11 (.const 0),
          .assign 12 (.add (.const 1) (.div (.load (.const 2)) (.const 2))),
          .forLoop 6 7 (.reg 2) (bSeq [
            .assign 12 (.add (.reg 12) (.div (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 2))) (.const 2))),
            loadEdgeEndsBImp 6,
            .ifNz isH
              (.assign 11 (.add (.reg 11) (.const 1)))
              (.ifNz isV .skip (.assign 5 (.add (.reg 5) (.const 1))))
          ]),
          .ifNz (.eq (.add (.reg 5) (.mul (.const 2) (.reg 11))) (.reg 2)) .skip (.assign 4 (.const 0)),
          -- Phase 3: emit header + sites + triEdges + crossPairs
          .ifNz (.reg 4) (bSeq [
            dimerS0BImp 11 12 8 9,
            pushOut (.reg 1),
            pushOut (.reg 2),
            pushOut (.load (.const 2)),
            pushOut (.load (.const 3)),
            pushOut (.load (.const 4)),
            pushOut (.reg 3),
            pushOut (.reg 8),
            pushOut (.reg 5),
            pushOut (.reg 11),
            -- Emit `2*N` site words
            .forLoop 6 7 (.mul (.const 2) (.reg 1)) (pushOut (.load (.add (.const 5) (.reg 6)))),
            -- Emit `3*nTri` tri-edge words
            .forLoop 6 7 (.reg 2) (bSeq [
              loadEdgeEndsBImp 6,
              .ifNz (.add isH isV) .skip (bSeq [
                .assign 8 (.add (.reg 0) (.mul (.const 3) (.reg 6))),
                pushOut (.load (.reg 8)),
                pushOut (.load (.add (.reg 8) (.const 1))),
                pushOut (.load (.add (.reg 8) (.const 2)))
              ])
            ]),
            -- Emit `8*M` cross-pair records `[vW, vE, vS, vN, mx, my, ewH, ewV]`
            .forLoop 6 7 (.reg 2) (bSeq [
              loadEdgeEndsBImp 6,
              .ifNz isH (bSeq [
                .ifNz (.lt (.reg 8) (.reg 10))
                  (.assign 1 (.add (.reg 8) (.const 5)))
                  (.assign 1 (.add (.reg 10) (.const 5))),
                .assign 4 (.reg 9),
                -- Push `vW, vE` using `r8 = xu, r10 = xv`
                .ifNz (.lt (.reg 8) (.reg 10)) (bSeq [
                  pushOut (.load (.add (.reg 0) (.mul (.const 3) (.reg 6)))),
                  pushOut (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 1)))
                ]) (bSeq [
                  pushOut (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 1))),
                  pushOut (.load (.add (.reg 0) (.mul (.const 3) (.reg 6))))
                ]),
                -- Find matching V-edge index `j2` into `r5`
                crossFindVBImp 4 5,
                -- Load shifted endpoints of `j2` into `(r8, r9, r10, r15)`
                loadEdgeEndsBImp 5,
                -- Push `vS, vN` using `r9 = yu2, r15 = yv2`
                .ifNz (.lt (.reg 9) (.reg 15)) (bSeq [
                  pushOut (.load (.add (.reg 0) (.mul (.const 3) (.reg 5)))),
                  pushOut (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 5))) (.const 1)))
                ]) (bSeq [
                  pushOut (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 5))) (.const 1))),
                  pushOut (.load (.add (.reg 0) (.mul (.const 3) (.reg 5))))
                ]),
                -- Push `mx, my, ewH, ewV`
                pushOut (.reg 1),
                pushOut (.reg 4),
                pushOut (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 2))),
                pushOut (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 5))) (.const 2)))
              ]) .skip
            ])
          ]) .skip
        ]) .skip
      ]) .skip
    ]) .skip
  ]

lemma crossPairBImp_ok : crossPairBImp.ok = true := by
  have hp_r1 := pushOut_ok (.reg 1) (by simp [RExpr.depth])
  have hp_r2 := pushOut_ok (.reg 2) (by simp [RExpr.depth])
  have hp_r3 := pushOut_ok (.reg 3) (by simp [RExpr.depth])
  have hp_r4 := pushOut_ok (.reg 4) (by simp [RExpr.depth])
  have hp_r5 := pushOut_ok (.reg 5) (by simp [RExpr.depth])
  have hp_r8 := pushOut_ok (.reg 8) (by simp [RExpr.depth])
  have hp_r11 := pushOut_ok (.reg 11) (by simp [RExpr.depth])
  have hp_l2 := pushOut_ok (.load (.const 2)) (by simp [RExpr.depth])
  have hp_l3 := pushOut_ok (.load (.const 3)) (by simp [RExpr.depth])
  have hp_l4 := pushOut_ok (.load (.const 4)) (by simp [RExpr.depth])
  have hp_s := pushOut_ok (.load (.add (.const 5) (.reg 6))) (by simp [RExpr.depth])
  have hp_e0 := pushOut_ok (.load (.reg 8)) (by simp [RExpr.depth])
  have hp_e1 := pushOut_ok (.load (.add (.reg 8) (.const 1))) (by simp [RExpr.depth])
  have hp_e2 := pushOut_ok (.load (.add (.reg 8) (.const 2))) (by simp [RExpr.depth])
  have hp_60 := pushOut_ok (.load (.add (.reg 0) (.mul (.const 3) (.reg 6)))) (by simp [RExpr.depth])
  have hp_61 := pushOut_ok (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 1))) (by simp [RExpr.depth])
  have hp_62 := pushOut_ok (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 2))) (by simp [RExpr.depth])
  have hp_50 := pushOut_ok (.load (.add (.reg 0) (.mul (.const 3) (.reg 5)))) (by simp [RExpr.depth])
  have hp_51 := pushOut_ok (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 5))) (.const 1))) (by simp [RExpr.depth])
  have hp_52 := pushOut_ok (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 5))) (.const 2))) (by simp [RExpr.depth])
  simp [crossPairBImp, bSeq, BImp.ok, BImp.writesReg, RExpr.depth, pushOut_writesReg,
    loadEdgeEndsBImp_ok, loadEdgeEndsBImp_writesReg, crossFindVBImp_ok, crossFindVBImp_writesReg,
    dimerS0BImp_ok, hp_r1, hp_r2, hp_r3, hp_r4, hp_r5, hp_r8, hp_r11, hp_l2, hp_l3, hp_l4,
    hp_s, hp_e0, hp_e1, hp_e2, hp_60, hp_61, hp_62, hp_50, hp_51, hp_52]

/-- Helper: `isH` / `isV` evaluation and `maxVal` for shifted endpoints `(xu, yu, xv, yv)`. -/
lemma crossHV_eval_max {s : ImpState} {xu yu xv yv V : ℕ}
    (h8 : s.regs 8 = xu) (h9 : s.regs 9 = yu) (h10 : s.regs 10 = xv) (h15 : s.regs 15 = yv)
    (hV : xu + yu + xv + yv + 30 ≤ V) :
    let isH : RExpr := .mul (.eq (.reg 9) (.reg 15))
      (.add (.eq (.add (.reg 8) (.const 10)) (.reg 10)) (.eq (.add (.reg 10) (.const 10)) (.reg 8)))
    let isV : RExpr := .mul (.eq (.reg 8) (.reg 10))
      (.add (.eq (.add (.reg 9) (.const 10)) (.reg 15)) (.eq (.add (.reg 15) (.const 10)) (.reg 9)))
    isH.maxVal s.regs s.mem ≤ V ∧ isV.maxVal s.regs s.mem ≤ V ∧
    (RExpr.add isH isV).maxVal s.regs s.mem ≤ V ∧
    (isH.eval s.regs s.mem ≠ 0 ↔ (yu = yv ∧ (xu + 10 = xv ∨ xv + 10 = xu))) ∧
    (isV.eval s.regs s.mem ≠ 0 ↔ (xu = xv ∧ (yu + 10 = yv ∨ yv + 10 = yu))) := by
  intro isH isV
  have hite1 : ∀ (P : Prop) [Decidable P], (if P then 1 else 0) ≤ 1 := fun P _ => by split_ifs <;> omega
  have hmul2 : ∀ a b : ℕ, a ≤ 1 → b ≤ 2 → a * b ≤ 2 := fun a b ha hb => by nlinarith only [ha, hb]
  have h1 := hite1 (yu = yv); have h2 := hite1 (xu + 10 = xv); have h3 := hite1 (xv + 10 = xu)
  have h4 := hite1 (xu = xv); have h5 := hite1 (yu + 10 = yv); have h6 := hite1 (yv + 10 = yu)
  have hH_le : isH.eval s.regs s.mem ≤ 2 := by
    simp only [isH, RExpr.eval, h8, h9, h10, h15]; exact hmul2 _ _ h1 (by omega)
  have hV_le : isV.eval s.regs s.mem ≤ 2 := by
    simp only [isV, RExpr.eval, h8, h9, h10, h15]; exact hmul2 _ _ h4 (by omega)
  have hH_max : isH.maxVal s.regs s.mem ≤ V := by
    simp only [isH, RExpr.maxVal, RExpr.eval, h8, h9, h10, h15, max_le_iff]
    have ha := hmul2 _ _ h1 (by omega : (if xu + 10 = xv then 1 else 0) + (if xv + 10 = xu then 1 else 0) ≤ 2)
    clear * - hV h1 h2 h3 ha; omega
  have hV_max : isV.maxVal s.regs s.mem ≤ V := by
    simp only [isV, RExpr.maxVal, RExpr.eval, h8, h9, h10, h15, max_le_iff]
    have hb := hmul2 _ _ h4 (by omega : (if yu + 10 = yv then 1 else 0) + (if yv + 10 = yu then 1 else 0) ≤ 2)
    clear * - hV h4 h5 h6 hb; omega
  refine ⟨hH_max, hV_max, ?_, ?_, ?_⟩
  · simp only [RExpr.maxVal, max_le_iff]
    exact ⟨⟨hH_max, hV_max⟩, by omega⟩
  · simp only [isH, RExpr.eval, h8, h9, h10, h15]
    by_cases a : yu = yv <;> by_cases b : xu + 10 = xv <;> by_cases c : xv + 10 = xu <;> simp [a, b, c]
  · simp only [isV, RExpr.eval, h8, h9, h10, h15]
    by_cases a : xu = xv <;> by_cases b : yu + 10 = yv <;> by_cases c : yv + 10 = yu <;> simp [a, b, c]

/-- Helper: memory-preserving append of a flatMap over `List.range k`. -/
lemma crossPair_flatMap_getElem_of_mem {α : Type} (l : List α) (f : α → List ℕ)
    (outB baseLen : ℕ) (mem : ℕ → ℕ)
    (h : ∀ j (hj : j < (l.flatMap f).length), mem (outB + baseLen + j) = (l.flatMap f)[j]'hj) :
    ∀ j (hj : j < (l.flatMap f).length), mem (outB + baseLen + j) = (l.flatMap f)[j]'hj := h

set_option maxHeartbeats 1600000 in
/-- Phase 2.2 of Pass 9A-1: check every H-crossing edge has a matching V-crossing edge. -/
lemma crossPairMatchLoop_run {xs : List ℕ} {s : ImpState} {N E C B V M : ℕ}
    (hshape : xs.length = 5 + 2 * N + 3 * E)
    (hxsB : ∀ x ∈ xs, x ≤ B) (hV_b : 4 * C + 5 + 2 * N + 3 * E + 5 * B + 120 ≤ V)
    (hokE : ∀ k < E, xs[5 + 2 * N + 3 * k]?.getD 0 < N ∧ xs[5 + 2 * N + 3 * k + 1]?.getD 0 < N)
    (hr0 : s.regs 0 = 5 + 2 * N) (hr2 : s.regs 2 = E) (hr3 : s.regs 3 = C) (hr4 : s.regs 4 = 1)
    (hmem : ∀ j (hj : j < xs.length), memRead s.mem j = xs[j]) :
    let isH : RExpr := .mul (.eq (.reg 9) (.reg 15))
      (.add (.eq (.add (.reg 8) (.const 10)) (.reg 10)) (.eq (.add (.reg 10) (.const 10)) (.reg 8)))
    let loopB : BImp := .forLoop 6 7 (.reg 2) (bSeq [
      loadEdgeEndsBImp 6,
      .ifNz isH (bSeq [
        .ifNz (.lt (.reg 8) (.reg 10)) (.assign 1 (.add (.reg 8) (.const 5))) (.assign 1 (.add (.reg 10) (.const 5))),
        .assign 5 (.reg 9),
        crossFindVBImp 5 14,
        .ifNz (.eq (.reg 14) (.reg 2)) (.assign 4 (.const 0)) .skip
      ]) .skip])
    let okMatch := (List.range E).all fun k =>
      if crossEdgeKind xs C (5 + 2 * N) k = 1 then
        let u := xs[5 + 2 * N + 3 * k]?.getD 0
        let v := xs[5 + 2 * N + 3 * k + 1]?.getD 0
        let xu := shiftDecZNat C (xs[5 + 2 * u]?.getD 0)
        let yu := shiftDecZNat C (xs[5 + 2 * u + 1]?.getD 0)
        let xv := shiftDecZNat C (xs[5 + 2 * v]?.getD 0)
        let mx := (if xu < xv then xu else xv) + 5
        decide (crossFindVLoop xs C (5 + 2 * N) E mx yu E < E)
      else true
    ∃ sf : ImpState,
      loopB.Run s sf ((330 * E + 380 + 8) * E + 15) V M ∧
      sf.out = s.out ∧ sf.mem = s.mem ∧
      sf.regs 0 = 5 + 2 * N ∧ sf.regs 2 = E ∧ sf.regs 3 = C ∧ sf.regs 13 = s.regs 13 ∧
      sf.regs 4 = if okMatch then 1 else 0 := by
  intro isH loopB okMatch
  set K := 330 * E + 380
  set body : BImp := bSeq [
    loadEdgeEndsBImp 6,
    .ifNz isH (bSeq [
      .ifNz (.lt (.reg 8) (.reg 10)) (.assign 1 (.add (.reg 8) (.const 5))) (.assign 1 (.add (.reg 10) (.const 5))),
      .assign 5 (.reg 9),
      crossFindVBImp 5 14,
      .ifNz (.eq (.reg 14) (.reg 2)) (.assign 4 (.const 0)) .skip
    ]) .skip]
  let okPref (k : ℕ) : Bool := (List.range k).all fun m =>
    if crossEdgeKind xs C (5 + 2 * N) m = 1 then
      let u := xs[5 + 2 * N + 3 * m]?.getD 0
      let v := xs[5 + 2 * N + 3 * m + 1]?.getD 0
      let xu := shiftDecZNat C (xs[5 + 2 * u]?.getD 0)
      let yu := shiftDecZNat C (xs[5 + 2 * u + 1]?.getD 0)
      let xv := shiftDecZNat C (xs[5 + 2 * v]?.getD 0)
      let mx := (if xu < xv then xu else xv) + 5
      decide (crossFindVLoop xs C (5 + 2 * N) E mx yu E < E)
    else true
  have hfl := BImp.Run.forLoop (i := 6) (limReg := 7) (lim := .reg 2) (body := body)
    (s := s) (N := E) (K := K) (V := V) (M := M)
    (fun k sk => sk.out = s.out ∧ sk.mem = s.mem ∧ sk.regs 0 = 5 + 2 * N ∧ sk.regs 2 = E ∧
      sk.regs 3 = C ∧ sk.regs 13 = s.regs 13 ∧ sk.regs 6 = k ∧
      sk.regs 4 = if okPref k then 1 else 0)
    (by simp [RExpr.eval, hr2]) (by simp [RExpr.maxVal, hr2]; omega) (by omega)
    (by refine ⟨rfl, rfl, by simp [ImpState.setReg, hr0], by simp [ImpState.setReg, hr2],
          by simp [ImpState.setReg, hr3], by simp [ImpState.setReg], by simp [ImpState.setReg],
          by simp [ImpState.setReg, hr4, okPref]⟩)
    (fun k hk sk ⟨ho, hm, h0, h2, h3, h13, h6, h4⟩ => by
      obtain ⟨huN, hvN⟩ := hokE k hk
      obtain ⟨s1, hp1, hs1_out, hs1_mem, hs1_8, hs1_9, hs1_10, hs1_15, hs1_o⟩ :=
        loadEdgeEndsBImp_run (rIdx := 6) (by decide) (by decide) (by decide) (by decide)
          (xs := xs) (s := sk) (N := N) (E := E) (C := C) (k := k) (B := B) (V := V) (M := M)
          hshape hk hxsB (by omega) huN hvN h0 h3 h6 (fun j hj => by rw [hm]; exact hmem j hj)
      set u := xs[5 + 2 * N + 3 * k]?.getD 0
      set v := xs[5 + 2 * N + 3 * k + 1]?.getD 0
      have huN' : u < N := huN
      have hvN' : v < N := hvN
      set xu := shiftDecZNat C (xs[5 + 2 * u]?.getD 0)
      set yu := shiftDecZNat C (xs[5 + 2 * u + 1]?.getD 0)
      set xv := shiftDecZNat C (xs[5 + 2 * v]?.getD 0)
      set yv := shiftDecZNat C (xs[5 + 2 * v + 1]?.getD 0)
      have hcoord_le : xu ≤ C + B ∧ yu ≤ C + B ∧ xv ≤ C + B ∧ yv ≤ C + B :=
        ⟨shiftDecZNat_getD_le xs C B _ (by clear * - hshape huN'; omega) hxsB,
         shiftDecZNat_getD_le xs C B _ (by clear * - hshape huN'; omega) hxsB,
         shiftDecZNat_getD_le xs C B _ (by clear * - hshape hvN'; omega) hxsB,
         shiftDecZNat_getD_le xs C B _ (by clear * - hshape hvN'; omega) hxsB⟩
      obtain ⟨hxu_le, hyu_le, hxv_le, hyv_le⟩ := hcoord_le
      have hcl_hv : xu + yu + xv + yv + 30 ≤ V := by clear * - hxu_le hyu_le hxv_le hyv_le hV_b; omega
      obtain ⟨hH_max, _, _, hH_iff, _⟩ := crossHV_eval_max hs1_8 hs1_9 hs1_10 hs1_15 hcl_hv
      have hkind_iff : crossEdgeKind xs C (5 + 2 * N) k = 1 ↔ (yu = yv ∧ (xu + 10 = xv ∨ xv + 10 = xu)) := by
        unfold crossEdgeKind; dsimp only [u, v, xu, yu, xv, yv]
        by_cases h1 : shiftDecZNat C (xs[5 + 2 * (xs[5 + 2 * N + 3 * k]?.getD 0) + 1]?.getD 0) =
            shiftDecZNat C (xs[5 + 2 * (xs[5 + 2 * N + 3 * k + 1]?.getD 0) + 1]?.getD 0) ∧
            (shiftDecZNat C (xs[5 + 2 * (xs[5 + 2 * N + 3 * k]?.getD 0)]?.getD 0) + 10 =
              shiftDecZNat C (xs[5 + 2 * (xs[5 + 2 * N + 3 * k + 1]?.getD 0)]?.getD 0) ∨
             shiftDecZNat C (xs[5 + 2 * (xs[5 + 2 * N + 3 * k + 1]?.getD 0)]?.getD 0) + 10 =
              shiftDecZNat C (xs[5 + 2 * (xs[5 + 2 * N + 3 * k]?.getD 0)]?.getD 0))
        · rw [if_pos h1]; simp [h1]
        · rw [if_neg h1]; split_ifs <;> simp [h1]
      have hs1_0 : s1.regs 0 = 5 + 2 * N := by rw [hs1_o 0 (by decide) (by decide) (by decide) (by decide), h0]
      have hs1_2 : s1.regs 2 = E := by rw [hs1_o 2 (by decide) (by decide) (by decide) (by decide), h2]
      have hs1_3 : s1.regs 3 = C := by rw [hs1_o 3 (by decide) (by decide) (by decide) (by decide), h3]
      have hs1_4 : s1.regs 4 = if okPref k then 1 else 0 := by rw [hs1_o 4 (by decide) (by decide) (by decide) (by decide), h4]
      have hs1_6 : s1.regs 6 = k := by rw [hs1_o 6 (by decide) (by decide) (by decide) (by decide), h6]
      have hs1_13 : s1.regs 13 = s.regs 13 := by rw [hs1_o 13 (by decide) (by decide) (by decide) (by decide), h13]
      by_cases hH : yu = yv ∧ (xu + 10 = xv ∨ xv + 10 = xu)
      · have hk1 : crossEdgeKind xs C (5 + 2 * N) k = 1 := hkind_iff.mpr hH
        set mx := (if xu < xv then xu else xv) + 5
        obtain ⟨s2, hs2_eq, hs2_out, hs2_mem, hs2_r1, hs2_o⟩ := exists_setReg s1 1 mx
        have hp_mx : (BImp.ifNz (.lt (.reg 8) (.reg 10)) (.assign 1 (.add (.reg 8) (.const 5)))
            (.assign 1 (.add (.reg 10) (.const 5)))).Run s1 s2 20 V M := by
          have hc_max : (RExpr.lt (.reg 8) (.reg 10)).maxVal s1.regs s1.mem ≤ V := by
            simp only [RExpr.maxVal, RExpr.eval, hs1_8, hs1_10, max_le_iff]; omega
          by_cases hlt : xu < xv
          · exact (BImp.Run.ifNz_true (by simp [RExpr.eval, hs1_8, hs1_10, hlt]) hc_max
              (imp_assign_step hs2_eq (by simp [RExpr.eval, hs1_8, mx, hlt])
                (by simp only [RExpr.maxVal, RExpr.eval, hs1_8, max_le_iff]; omega))).mono
              (by simp only [RExpr.steps]; omega) le_rfl le_rfl
          · exact (BImp.Run.ifNz_false (by simp [RExpr.eval, hs1_8, hs1_10, hlt]) hc_max
              (imp_assign_step hs2_eq (by simp [RExpr.eval, hs1_10, mx, hlt])
                (by simp only [RExpr.maxVal, RExpr.eval, hs1_10, max_le_iff]; omega))).mono
              (by simp only [RExpr.steps]; omega) le_rfl le_rfl
        obtain ⟨s3, hs3_eq, hs3_out, hs3_mem, hs3_r5, hs3_o⟩ := exists_setReg s2 5 yu
        have hp_my : (BImp.assign 5 (.reg 9)).Run s2 s3 10 V M :=
          (imp_assign_step hs3_eq (by simp [RExpr.eval, hs2_o 9 (by decide), hs1_9])
            (by simp only [RExpr.maxVal, RExpr.eval, hs2_o 9 (by decide), hs1_9]; omega)).mono
            (by simp [RExpr.steps]) le_rfl le_rfl
        have hmx_le : mx ≤ C + B + 5 := by dsimp only [mx]; split_ifs <;> omega
        obtain ⟨s4, hp_find, hs4_out, hs4_mem, hs4_r14, hs4_o⟩ :=
          crossFindVBImp_run (rMy := 5) (rFound := 14)
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
            (xs := xs) (s := s3) (N := N) (E := E) (C := C) (mx := mx) (my := yu) (B := B) (V := V) (M := M)
            hshape hxsB (by omega) hokE
            (by rw [hs3_o 0 (by decide), hs2_o 0 (by decide), hs1_0])
            (by rw [hs3_o 1 (by decide), hs2_r1])
            (by rw [hs3_o 2 (by decide), hs2_o 2 (by decide), hs1_2])
            (by rw [hs3_o 3 (by decide), hs2_o 3 (by decide), hs1_3])
            hs3_r5 (fun j hj => by rw [hs3_mem, hs2_mem, hs1_mem, hm]; exact hmem j hj)
        set found := crossFindVLoop xs C (5 + 2 * N) E mx yu E
        have hfound_le : found ≤ E := crossFindVLoop_le_of_le xs C (5 + 2 * N) E mx yu E le_rfl
        have hs4_0 : s4.regs 0 = 5 + 2 * N := by rw [hs4_o 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3_o 0 (by decide), hs2_o 0 (by decide), hs1_0]
        have hs4_2 : s4.regs 2 = E := by rw [hs4_o 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3_o 2 (by decide), hs2_o 2 (by decide), hs1_2]
        have hs4_3 : s4.regs 3 = C := by rw [hs4_o 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3_o 3 (by decide), hs2_o 3 (by decide), hs1_3]
        have hs4_4 : s4.regs 4 = if okPref k then 1 else 0 := by rw [hs4_o 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3_o 4 (by decide), hs2_o 4 (by decide), hs1_4]
        have hs4_6 : s4.regs 6 = k := by rw [hs4_o 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3_o 6 (by decide), hs2_o 6 (by decide), hs1_6]
        have hs4_13 : s4.regs 13 = s.regs 13 := by rw [hs4_o 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs3_o 13 (by decide), hs2_o 13 (by decide), hs1_13]
        have hcf_max : (RExpr.eq (.reg 14) (.reg 2)).maxVal s4.regs s4.mem ≤ V := by
          simp only [RExpr.maxVal, RExpr.eval, hs4_r14, hs4_2, max_le_iff]; omega
        by_cases hltF : found < E
        · have hneF : found ≠ E := by omega
          have hp_if4 : (BImp.ifNz (.eq (.reg 14) (.reg 2)) (.assign 4 (.const 0)) .skip).Run s4 s4 15 V M :=
            (BImp.Run.ifNz_false (by simp [RExpr.eval, hs4_r14, hs4_2, hneF]) hcf_max (BImp.Run.skip s4 V M)).mono
              (by simp only [RExpr.steps]; omega) le_rfl le_rfl
          have hp_b : body.Run sk s4 K V M :=
            (hp1.seq ((BImp.Run.ifNz_true (hH_iff.mpr hH) hH_max
              (hp_mx.seq (hp_my.seq (hp_find.seq (hp_if4.seq (BImp.Run.skip s4 V M)))))).seq
              (BImp.Run.skip s4 V M))).mono (by simp only [isH, RExpr.steps, K]; omega) le_rfl le_rfl
          refine ⟨s4, hp_b, ⟨hs4_out.trans (hs3_out.trans (hs2_out.trans (hs1_out.trans ho))),
            hs4_mem.trans (hs3_mem.trans (hs2_mem.trans (hs1_mem.trans hm))),
            by simp [ImpState.setReg, hs4_0], by simp [ImpState.setReg, hs4_2], by simp [ImpState.setReg, hs4_3],
            by simp [ImpState.setReg, hs4_13], by simp [ImpState.setReg, hs4_6], ?_⟩⟩
          simp only [ImpState.setReg, Function.update_of_ne (by decide : (4 : Fin 16) ≠ 6), hs4_4, okPref,
            List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, hk1, ↓reduceIte]
          change (if (List.range k).all _ = true then 1 else 0) =
            if ((List.range k).all _ && decide (found < E)) = true then 1 else 0
          simp [hltF]
        · have heqF : found = E := by omega
          obtain ⟨s5, hs5_eq, hs5_out, hs5_mem, hs5_r4, hs5_o⟩ := exists_setReg s4 4 0
          have hp_if4 : (BImp.ifNz (.eq (.reg 14) (.reg 2)) (.assign 4 (.const 0)) .skip).Run s4 s5 15 V M :=
            (BImp.Run.ifNz_true (by simp [RExpr.eval, hs4_r14, hs4_2, heqF]) hcf_max
              (imp_assign_step hs5_eq (by simp [RExpr.eval]) (by simp only [RExpr.maxVal]; omega))).mono
              (by simp only [RExpr.steps]; omega) le_rfl le_rfl
          have hp_b : body.Run sk s5 K V M :=
            (hp1.seq ((BImp.Run.ifNz_true (hH_iff.mpr hH) hH_max
              (hp_mx.seq (hp_my.seq (hp_find.seq (hp_if4.seq (BImp.Run.skip s5 V M)))))).seq
              (BImp.Run.skip s5 V M))).mono (by simp only [isH, RExpr.steps, K]; omega) le_rfl le_rfl
          refine ⟨s5, hp_b, ⟨hs5_out.trans (hs4_out.trans (hs3_out.trans (hs2_out.trans (hs1_out.trans ho)))),
            hs5_mem.trans (hs4_mem.trans (hs3_mem.trans (hs2_mem.trans (hs1_mem.trans hm)))),
            by simp [ImpState.setReg, hs5_o 0 (by decide), hs4_0],
            by simp [ImpState.setReg, hs5_o 2 (by decide), hs4_2],
            by simp [ImpState.setReg, hs5_o 3 (by decide), hs4_3],
            by simp [ImpState.setReg, hs5_o 13 (by decide), hs4_13],
            by simp [ImpState.setReg, hs5_o 6 (by decide), hs4_6], ?_⟩⟩
          simp only [ImpState.setReg, Function.update_of_ne (by decide : (4 : Fin 16) ≠ 6), hs5_r4, okPref,
            List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, hk1, ↓reduceIte]
          change 0 = if ((List.range k).all _ && decide (found < E)) = true then 1 else 0
          simp [hltF]
      · have hk1 : crossEdgeKind xs C (5 + 2 * N) k ≠ 1 := fun h => hH (hkind_iff.mp h)
        have hH0 : isH.eval s1.regs s1.mem = 0 := by by_contra hne; exact hH (hH_iff.mp hne)
        have hp_b : body.Run sk s1 K V M :=
          (hp1.seq ((BImp.Run.ifNz_false hH0 hH_max (BImp.Run.skip s1 V M)).seq (BImp.Run.skip s1 V M))).mono
            (by simp only [isH, RExpr.steps, K]; omega) le_rfl le_rfl
        refine ⟨s1, hp_b, ⟨hs1_out.trans ho, hs1_mem.trans hm,
          by simp [ImpState.setReg, hs1_0], by simp [ImpState.setReg, hs1_2], by simp [ImpState.setReg, hs1_3],
          by simp [ImpState.setReg, hs1_13], by simp [ImpState.setReg, hs1_6], ?_⟩⟩
        simp only [ImpState.setReg, Function.update_of_ne (by decide : (4 : Fin 16) ≠ 6), hs1_4, okPref,
          List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, hk1, ↓reduceIte]
    )
  obtain ⟨sf, ⟨ho, hm, h0, h2, h3, h13, _, h4⟩, hrun⟩ := hfl
  exact ⟨sf, hrun.mono (by simp only [RExpr.steps, K]; nlinarith only []) le_rfl le_rfl, ho, hm, h0, h2, h3, h13, h4⟩

set_option maxHeartbeats 2400000 in
/-- Phase 3D of Pass 9A-1: emit `8 * M` crossing-pair records `[vW, vE, vS, vN, mx, my, ewH, ewV]`. -/
lemma crossPairEmitPairsLoop_run {xs : List ℕ} {s : ImpState} {N E C B outB baseLen V M : ℕ}
    (hshape : xs.length = 5 + 2 * N + 3 * E)
    (hxsB : ∀ x ∈ xs, x ≤ B) (hV_b : 4 * C + 5 + 2 * N + 3 * E + 5 * B + outB + baseLen + 8 * E + 120 ≤ V)
    (hM_b : outB + baseLen + 8 * E + 20 ≤ M)
    (hokE : ∀ k < E, xs[5 + 2 * N + 3 * k]?.getD 0 < N ∧ xs[5 + 2 * N + 3 * k + 1]?.getD 0 < N)
    (hokMatch : ∀ k < E, crossEdgeKind xs C (5 + 2 * N) k = 1 →
      let u := xs[5 + 2 * N + 3 * k]?.getD 0
      let v := xs[5 + 2 * N + 3 * k + 1]?.getD 0
      let xu := shiftDecZNat C (xs[5 + 2 * u]?.getD 0)
      let yu := shiftDecZNat C (xs[5 + 2 * u + 1]?.getD 0)
      let xv := shiftDecZNat C (xs[5 + 2 * v]?.getD 0)
      crossFindVLoop xs C (5 + 2 * N) E ((if xu < xv then xu else xv) + 5) yu E < E)
    (hr0 : s.regs 0 = 5 + 2 * N) (hr2 : s.regs 2 = E) (hr3 : s.regs 3 = C)
    (hr13 : s.regs 13 = outB) (hr14 : s.regs 14 = baseLen)
    (hloB : xs.length ≤ outB)
    (hmem : ∀ j (hj : j < xs.length), memRead s.mem j = xs[j]) :
    let isH : RExpr := .mul (.eq (.reg 9) (.reg 15))
      (.add (.eq (.add (.reg 8) (.const 10)) (.reg 10)) (.eq (.add (.reg 10) (.const 10)) (.reg 8)))
    let loopB : BImp := .forLoop 6 7 (.reg 2) (bSeq [
      loadEdgeEndsBImp 6,
      .ifNz isH (bSeq [
        .ifNz (.lt (.reg 8) (.reg 10)) (.assign 1 (.add (.reg 8) (.const 5))) (.assign 1 (.add (.reg 10) (.const 5))),
        .assign 4 (.reg 9),
        .ifNz (.lt (.reg 8) (.reg 10)) (bSeq [
          pushOut (.load (.add (.reg 0) (.mul (.const 3) (.reg 6)))),
          pushOut (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 1)))
        ]) (bSeq [
          pushOut (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 1))),
          pushOut (.load (.add (.reg 0) (.mul (.const 3) (.reg 6))))
        ]),
        crossFindVBImp 4 5,
        loadEdgeEndsBImp 5,
        .ifNz (.lt (.reg 9) (.reg 15)) (bSeq [
          pushOut (.load (.add (.reg 0) (.mul (.const 3) (.reg 5)))),
          pushOut (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 5))) (.const 1)))
        ]) (bSeq [
          pushOut (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 5))) (.const 1))),
          pushOut (.load (.add (.reg 0) (.mul (.const 3) (.reg 5))))
        ]),
        pushOut (.reg 1),
        pushOut (.reg 4),
        pushOut (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 2))),
        pushOut (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 5))) (.const 2)))
      ]) .skip])
    let outPairs := (List.range E).flatMap fun k =>
      if crossEdgeKind xs C (5 + 2 * N) k = 1 then crossPairRec xs C (5 + 2 * N) E k else []
    ∃ sf : ImpState,
      loopB.Run s sf ((330 * E + 950 + 8) * E + 15) V M ∧
      sf.out = s.out ∧ sf.regs 13 = outB ∧ sf.regs 14 = baseLen + outPairs.length ∧
      (∀ i < outB + baseLen, memRead sf.mem i = memRead s.mem i) ∧
      (∀ j (hj : j < outPairs.length), memRead sf.mem (outB + baseLen + j) = outPairs[j]'hj) := by
  intro isH loopB outPairs
  set K := 330 * E + 950
  let pref (k : ℕ) : List ℕ := (List.range k).flatMap fun m =>
    if crossEdgeKind xs C (5 + 2 * N) m = 1 then crossPairRec xs C (5 + 2 * N) E m else []
  have hpref_len : ∀ k ≤ E, (pref k).length ≤ 8 * k := fun k hk => by
    induction k with
    | zero => simp [pref]
    | succ n ih =>
      have ihn := ih (by omega)
      dsimp only [pref] at ihn
      simp only [pref, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
      split_ifs
      · have hclen : (crossPairRec xs C (5 + 2 * N) E n).length = 8 := by unfold crossPairRec; rfl
        rw [hclen]; omega
      · rw [List.length_nil]; omega
  set body : BImp := bSeq [
    loadEdgeEndsBImp 6,
    .ifNz isH (bSeq [
      .ifNz (.lt (.reg 8) (.reg 10)) (.assign 1 (.add (.reg 8) (.const 5))) (.assign 1 (.add (.reg 10) (.const 5))),
      .assign 4 (.reg 9),
      .ifNz (.lt (.reg 8) (.reg 10)) (bSeq [
        pushOut (.load (.add (.reg 0) (.mul (.const 3) (.reg 6)))),
        pushOut (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 1)))
      ]) (bSeq [
        pushOut (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 1))),
        pushOut (.load (.add (.reg 0) (.mul (.const 3) (.reg 6))))
      ]),
      crossFindVBImp 4 5,
      loadEdgeEndsBImp 5,
      .ifNz (.lt (.reg 9) (.reg 15)) (bSeq [
        pushOut (.load (.add (.reg 0) (.mul (.const 3) (.reg 5)))),
        pushOut (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 5))) (.const 1)))
      ]) (bSeq [
        pushOut (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 5))) (.const 1))),
        pushOut (.load (.add (.reg 0) (.mul (.const 3) (.reg 5))))
      ]),
      pushOut (.reg 1),
      pushOut (.reg 4),
      pushOut (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 2))),
      pushOut (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 5))) (.const 2)))
    ]) .skip]
  have hfl := BImp.Run.forLoop (i := 6) (limReg := 7) (lim := .reg 2) (body := body)
    (s := s) (N := E) (K := K) (V := V) (M := M)
    (fun k sk => sk.out = s.out ∧ sk.regs 0 = 5 + 2 * N ∧ sk.regs 2 = E ∧ sk.regs 3 = C ∧
      sk.regs 13 = outB ∧ sk.regs 14 = baseLen + (pref k).length ∧ sk.regs 6 = k ∧
      (∀ i < outB + baseLen, memRead sk.mem i = memRead s.mem i) ∧
      (∀ j (hj : j < (pref k).length), memRead sk.mem (outB + baseLen + j) = (pref k)[j]'hj))
    (by simp [RExpr.eval, hr2]) (by simp [RExpr.maxVal, hr2]; omega) (by omega)
    (by refine ⟨rfl, by simp [ImpState.setReg, hr0], by simp [ImpState.setReg, hr2], by simp [ImpState.setReg, hr3],
          by simp [ImpState.setReg, hr13], by simp [ImpState.setReg, hr14, pref], by simp [ImpState.setReg],
          fun i _ => rfl, fun j hj => by simp [pref] at hj⟩)
    (fun k hk sk ⟨ho, h0, h2, h3, h13, h14, h6, hpre, hhi⟩ => by
      have hplen := hpref_len k (by omega)
      have hmem_k : ∀ j (hj : j < xs.length), memRead sk.mem j = xs[j] := fun j hj => by
        rw [hpre j (by omega)]; exact hmem j hj
      obtain ⟨huN, hvN⟩ := hokE k hk
      obtain ⟨s1, hp1, hs1_out, hs1_mem, hs1_8, hs1_9, hs1_10, hs1_15, hs1_o⟩ :=
        loadEdgeEndsBImp_run (rIdx := 6) (by decide) (by decide) (by decide) (by decide)
          (xs := xs) (s := sk) (N := N) (E := E) (C := C) (k := k) (B := B) (V := V) (M := M)
          hshape hk hxsB (by omega) huN hvN h0 h3 h6 hmem_k
      set u := xs[5 + 2 * N + 3 * k]?.getD 0
      set v := xs[5 + 2 * N + 3 * k + 1]?.getD 0
      have huN' : u < N := huN
      have hvN' : v < N := hvN
      set ewH := xs[5 + 2 * N + 3 * k + 2]?.getD 0
      set xu := shiftDecZNat C (xs[5 + 2 * u]?.getD 0)
      set yu := shiftDecZNat C (xs[5 + 2 * u + 1]?.getD 0)
      set xv := shiftDecZNat C (xs[5 + 2 * v]?.getD 0)
      set yv := shiftDecZNat C (xs[5 + 2 * v + 1]?.getD 0)
      have hcoord_le : xu ≤ C + B ∧ yu ≤ C + B ∧ xv ≤ C + B ∧ yv ≤ C + B :=
        ⟨shiftDecZNat_getD_le xs C B _ (by clear * - hshape huN'; omega) hxsB,
         shiftDecZNat_getD_le xs C B _ (by clear * - hshape huN'; omega) hxsB,
         shiftDecZNat_getD_le xs C B _ (by clear * - hshape hvN'; omega) hxsB,
         shiftDecZNat_getD_le xs C B _ (by clear * - hshape hvN'; omega) hxsB⟩
      obtain ⟨hxu_le, hyu_le, hxv_le, hyv_le⟩ := hcoord_le
      have hcl_hv : xu + yu + xv + yv + 30 ≤ V := by clear * - hxu_le hyu_le hxv_le hyv_le hV_b; omega
      obtain ⟨hH_max, _, _, hH_iff, _⟩ := crossHV_eval_max hs1_8 hs1_9 hs1_10 hs1_15 hcl_hv
      have hkind_iff : crossEdgeKind xs C (5 + 2 * N) k = 1 ↔ (yu = yv ∧ (xu + 10 = xv ∨ xv + 10 = xu)) := by
        unfold crossEdgeKind; dsimp only [u, v, xu, yu, xv, yv]
        by_cases h1 : shiftDecZNat C (xs[5 + 2 * (xs[5 + 2 * N + 3 * k]?.getD 0) + 1]?.getD 0) =
            shiftDecZNat C (xs[5 + 2 * (xs[5 + 2 * N + 3 * k + 1]?.getD 0) + 1]?.getD 0) ∧
            (shiftDecZNat C (xs[5 + 2 * (xs[5 + 2 * N + 3 * k]?.getD 0)]?.getD 0) + 10 =
              shiftDecZNat C (xs[5 + 2 * (xs[5 + 2 * N + 3 * k + 1]?.getD 0)]?.getD 0) ∨
             shiftDecZNat C (xs[5 + 2 * (xs[5 + 2 * N + 3 * k + 1]?.getD 0)]?.getD 0) + 10 =
              shiftDecZNat C (xs[5 + 2 * (xs[5 + 2 * N + 3 * k]?.getD 0)]?.getD 0))
        · rw [if_pos h1]; simp [h1]
        · rw [if_neg h1]; split_ifs <;> simp [h1]
      have hs1_0 : s1.regs 0 = 5 + 2 * N := by rw [hs1_o 0 (by decide) (by decide) (by decide) (by decide), h0]
      have hs1_2 : s1.regs 2 = E := by rw [hs1_o 2 (by decide) (by decide) (by decide) (by decide), h2]
      have hs1_3 : s1.regs 3 = C := by rw [hs1_o 3 (by decide) (by decide) (by decide) (by decide), h3]
      have hs1_6 : s1.regs 6 = k := by rw [hs1_o 6 (by decide) (by decide) (by decide) (by decide), h6]
      have hs1_13 : s1.regs 13 = outB := by rw [hs1_o 13 (by decide) (by decide) (by decide) (by decide), h13]
      have hs1_14 : s1.regs 14 = baseLen + (pref k).length := by rw [hs1_o 14 (by decide) (by decide) (by decide) (by decide), h14]
      by_cases hH : yu = yv ∧ (xu + 10 = xv ∨ xv + 10 = xu)
      · have hk1 : crossEdgeKind xs C (5 + 2 * N) k = 1 := hkind_iff.mpr hH
        set mx := (if xu < xv then xu else xv) + 5
        set vW := if xu < xv then u else v
        set vE := if xu < xv then v else u
        set j2 := crossFindVLoop xs C (5 + 2 * N) E mx yu E
        have hj2_lt : j2 < E := hokMatch k hk hk1
        obtain ⟨hu2N, hv2N⟩ := hokE j2 hj2_lt
        set u2 := xs[5 + 2 * N + 3 * j2]?.getD 0
        set v2 := xs[5 + 2 * N + 3 * j2 + 1]?.getD 0
        set ewV := xs[5 + 2 * N + 3 * j2 + 2]?.getD 0
        set yu2 := shiftDecZNat C (xs[5 + 2 * u2 + 1]?.getD 0)
        set yv2 := shiftDecZNat C (xs[5 + 2 * v2 + 1]?.getD 0)
        set vS := if yu2 < yv2 then u2 else v2
        set vN := if yu2 < yv2 then v2 else u2
        have hmx_le : mx ≤ C + B + 5 := by dsimp only [mx]; split_ifs <;> omega
        have hewH_le : ewH ≤ B := by
          have hi : 5 + 2 * N + 3 * k + 2 < xs.length := by omega
          have := hxsB _ (List.getElem_mem hi); rw [show ewH = xs[5 + 2 * N + 3 * k + 2]'hi by simp [ewH, List.getElem?_eq_getElem hi]]; exact this
        have hewV_le : ewV ≤ B := by
          have hi : 5 + 2 * N + 3 * j2 + 2 < xs.length := by omega
          have := hxsB _ (List.getElem_mem hi); rw [show ewV = xs[5 + 2 * N + 3 * j2 + 2]'hi by simp [ewV, List.getElem?_eq_getElem hi]]; exact this
        have hy2_le : yu2 ≤ C + B ∧ yv2 ≤ C + B :=
          ⟨shiftDecZNat_getD_le xs C B _ (by clear * - hshape hu2N; omega) hxsB,
           shiftDecZNat_getD_le xs C B _ (by clear * - hshape hv2N; omega) hxsB⟩
        -- r1 := mx, r4 := yu
        obtain ⟨s2, hs2_eq, hs2_out, hs2_mem, hs2_r1, hs2_o⟩ := exists_setReg s1 1 mx
        have hp_mx : (BImp.ifNz (.lt (.reg 8) (.reg 10)) (.assign 1 (.add (.reg 8) (.const 5)))
            (.assign 1 (.add (.reg 10) (.const 5)))).Run s1 s2 20 V M := by
          have hcm : (RExpr.lt (.reg 8) (.reg 10)).maxVal s1.regs s1.mem ≤ V := by
            simp only [RExpr.maxVal, RExpr.eval, hs1_8, hs1_10, max_le_iff]; omega
          by_cases hlt : xu < xv
          · exact (BImp.Run.ifNz_true (by simp [RExpr.eval, hs1_8, hs1_10, hlt]) hcm
              (imp_assign_step hs2_eq (by simp [RExpr.eval, hs1_8, mx, hlt])
                (by simp only [RExpr.maxVal, RExpr.eval, hs1_8, max_le_iff]; omega))).mono
              (by simp only [RExpr.steps]; omega) le_rfl le_rfl
          · exact (BImp.Run.ifNz_false (by simp [RExpr.eval, hs1_8, hs1_10, hlt]) hcm
              (imp_assign_step hs2_eq (by simp [RExpr.eval, hs1_10, mx, hlt])
                (by simp only [RExpr.maxVal, RExpr.eval, hs1_10, max_le_iff]; omega))).mono
              (by simp only [RExpr.steps]; omega) le_rfl le_rfl
        obtain ⟨s3, hs3_eq, hs3_out, hs3_mem, hs3_r4, hs3_o⟩ := exists_setReg s2 4 yu
        have hp_my : (BImp.assign 4 (.reg 9)).Run s2 s3 10 V M :=
          (imp_assign_step hs3_eq (by simp [RExpr.eval, hs2_o 9 (by decide), hs1_9])
            (by simp only [RExpr.maxVal, RExpr.eval, hs2_o 9 (by decide), hs1_9]; omega)).mono
            (by simp [RExpr.steps]) le_rfl le_rfl
        have hmem3 : ∀ j (hj : j < xs.length), memRead s3.mem j = xs[j] := fun j hj => by
          rw [hs3_mem, hs2_mem, hs1_mem]; exact hmem_k j hj
        have hs3_0 : s3.regs 0 = 5 + 2 * N := by rw [hs3_o 0 (by decide), hs2_o 0 (by decide), hs1_0]
        have hs3_1 : s3.regs 1 = mx := by rw [hs3_o 1 (by decide), hs2_r1]
        have hs3_2 : s3.regs 2 = E := by rw [hs3_o 2 (by decide), hs2_o 2 (by decide), hs1_2]
        have hs3_3 : s3.regs 3 = C := by rw [hs3_o 3 (by decide), hs2_o 3 (by decide), hs1_3]
        have hs3_6 : s3.regs 6 = k := by rw [hs3_o 6 (by decide), hs2_o 6 (by decide), hs1_6]
        have hs3_8 : s3.regs 8 = xu := by rw [hs3_o 8 (by decide), hs2_o 8 (by decide), hs1_8]
        have hs3_10 : s3.regs 10 = xv := by rw [hs3_o 10 (by decide), hs2_o 10 (by decide), hs1_10]
        have hs3_13 : s3.regs 13 = outB := by rw [hs3_o 13 (by decide), hs2_o 13 (by decide), hs1_13]
        have hs3_14 : s3.regs 14 = baseLen + (pref k).length := by rw [hs3_o 14 (by decide), hs2_o 14 (by decide), hs1_14]
        -- Push `vW, vE`
        have hbk0 : 5 + 2 * N + 3 * k < xs.length := by omega
        have hbk1 : 5 + 2 * N + 3 * k + 1 < xs.length := by omega
        have hbk2 : 5 + 2 * N + 3 * k + 2 < xs.length := by omega
        have hget_u : memRead s3.mem (5 + 2 * N + 3 * k) = u := by rw [hmem3 _ hbk0]; simp [u, List.getElem?_eq_getElem hbk0]
        have hget_v : memRead s3.mem (5 + 2 * N + 3 * k + 1) = v := by rw [hmem3 _ hbk1]; simp [v, List.getElem?_eq_getElem hbk1]
        have hpushWE : ∃ s4 : ImpState,
            (BImp.ifNz (.lt (.reg 8) (.reg 10)) (bSeq [
              pushOut (.load (.add (.reg 0) (.mul (.const 3) (.reg 6)))),
              pushOut (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 1)))
            ]) (bSeq [
              pushOut (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 1))),
              pushOut (.load (.add (.reg 0) (.mul (.const 3) (.reg 6))))
            ])).Run s3 s4 120 V M ∧
            s4.out = s3.out ∧ s4.regs 14 = baseLen + (pref k).length + 2 ∧
            (∀ r ≠ (14 : Fin 16), s4.regs r = s3.regs r) ∧
            memRead s4.mem (outB + (baseLen + (pref k).length)) = vW ∧
            memRead s4.mem (outB + (baseLen + (pref k).length) + 1) = vE ∧
            (∀ i, i ≠ outB + (baseLen + (pref k).length) → i ≠ outB + (baseLen + (pref k).length) + 1 → memRead s4.mem i = memRead s3.mem i) := by
          have hcm : (RExpr.lt (.reg 8) (.reg 10)).maxVal s3.regs s3.mem ≤ V := by
            simp only [RExpr.maxVal, RExpr.eval, hs3_8, hs3_10, max_le_iff]; omega
          by_cases hlt : xu < xv
          · obtain ⟨ta, ha, hoa, h14a, hia, hma, hmoa⟩ := exists_pushOut (e := .load (.add (.reg 0) (.mul (.const 3) (.reg 6))))
              (s := s3) (base := outB) (len := baseLen + (pref k).length) (val := u) (V := V) (M := M)
              hs3_13 hs3_14 (by simp [RExpr.eval, hs3_0, hs3_6, hget_u])
              (by simp only [RExpr.maxVal, RExpr.eval, hs3_0, hs3_6, hget_u, max_le_iff]; omega) (by omega) (by omega)
            have hget_va : memRead ta.mem (5 + 2 * N + 3 * k + 1) = v := by rw [hmoa (5 + 2 * N + 3 * k + 1) (by omega)]; exact hget_v
            obtain ⟨tb, hb, hob, h14b, hib, hmb, hmob⟩ := exists_pushOut (e := .load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 1)))
              (s := ta) (base := outB) (len := baseLen + (pref k).length + 1) (val := v) (V := V) (M := M)
              (by rw [hia 13 (by decide), hs3_13]) h14a
              (by simp [RExpr.eval, hia 0 (by decide), hia 6 (by decide), hs3_0, hs3_6, hget_va])
              (by simp only [RExpr.maxVal, RExpr.eval, hia 0 (by decide), hia 6 (by decide), hs3_0, hs3_6, hget_va, max_le_iff]; omega)
              (by omega) (by omega)
            refine ⟨tb, (BImp.Run.ifNz_true (by simp [RExpr.eval, hs3_8, hs3_10, hlt]) hcm (ha.seq (hb.seq (BImp.Run.skip tb V M)))).mono
                (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
              hob.trans hoa, h14b, fun r hr => by rw [hib r hr, hia r hr],
              by rw [hmob _ (by omega), hma]; simp [vW, hlt],
              by rw [show outB + (baseLen + (pref k).length) + 1 = outB + (baseLen + (pref k).length + 1) by omega, hmb]; simp [vE, hlt],
              fun i h1 h2 => by rw [hmob i (by omega), hmoa i h1]⟩
          · obtain ⟨ta, ha, hoa, h14a, hia, hma, hmoa⟩ := exists_pushOut (e := .load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 1)))
              (s := s3) (base := outB) (len := baseLen + (pref k).length) (val := v) (V := V) (M := M)
              hs3_13 hs3_14 (by simp [RExpr.eval, hs3_0, hs3_6, hget_v])
              (by simp only [RExpr.maxVal, RExpr.eval, hs3_0, hs3_6, hget_v, max_le_iff]; omega) (by omega) (by omega)
            have hget_ua : memRead ta.mem (5 + 2 * N + 3 * k) = u := by rw [hmoa (5 + 2 * N + 3 * k) (by omega)]; exact hget_u
            obtain ⟨tb, hb, hob, h14b, hib, hmb, hmob⟩ := exists_pushOut (e := .load (.add (.reg 0) (.mul (.const 3) (.reg 6))))
              (s := ta) (base := outB) (len := baseLen + (pref k).length + 1) (val := u) (V := V) (M := M)
              (by rw [hia 13 (by decide), hs3_13]) h14a
              (by simp [RExpr.eval, hia 0 (by decide), hia 6 (by decide), hs3_0, hs3_6, hget_ua])
              (by simp only [RExpr.maxVal, RExpr.eval, hia 0 (by decide), hia 6 (by decide), hs3_0, hs3_6, hget_ua, max_le_iff]; omega)
              (by omega) (by omega)
            refine ⟨tb, (BImp.Run.ifNz_false (by simp [RExpr.eval, hs3_8, hs3_10, hlt]) hcm (ha.seq (hb.seq (BImp.Run.skip tb V M)))).mono
                (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
              hob.trans hoa, h14b, fun r hr => by rw [hib r hr, hia r hr],
              by rw [hmob _ (by omega), hma]; simp [vW, hlt],
              by rw [show outB + (baseLen + (pref k).length) + 1 = outB + (baseLen + (pref k).length + 1) by omega, hmb]; simp [vE, hlt],
              fun i h1 h2 => by rw [hmob i (by omega), hmoa i h1]⟩
        obtain ⟨s4, hp_we, hs4_out, hs4_14, hs4_o, hm4_0, hm4_1, hmo4⟩ := hpushWE
        have hmem4 : ∀ j (hj : j < xs.length), memRead s4.mem j = xs[j] := fun j hj => by
          rw [hmo4 j (by omega) (by omega)]; exact hmem3 j hj
        -- Find `j2` into `r5`, then load shifted endpoints of `j2`
        obtain ⟨s5, hp_find, hs5_out, hs5_mem, hs5_r5, hs5_o⟩ :=
          crossFindVBImp_run (rMy := 4) (rFound := 5)
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
            ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
            (xs := xs) (s := s4) (N := N) (E := E) (C := C) (mx := mx) (my := yu) (B := B) (V := V) (M := M)
            hshape hxsB (by omega) hokE
            (by rw [hs4_o 0 (by decide), hs3_0]) (by rw [hs4_o 1 (by decide), hs3_1])
            (by rw [hs4_o 2 (by decide), hs3_2]) (by rw [hs4_o 3 (by decide), hs3_3])
            (by rw [hs4_o 4 (by decide), hs3_r4]) hmem4
        have hs5_0 : s5.regs 0 = 5 + 2 * N := by rw [hs5_o 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_o 0 (by decide), hs3_0]
        have hs5_1 : s5.regs 1 = mx := by rw [hs5_o 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_o 1 (by decide), hs3_1]
        have hs5_2 : s5.regs 2 = E := by rw [hs5_o 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_o 2 (by decide), hs3_2]
        have hs5_3 : s5.regs 3 = C := by rw [hs5_o 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_o 3 (by decide), hs3_3]
        have hs5_4 : s5.regs 4 = yu := by rw [hs5_o 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_o 4 (by decide), hs3_r4]
        have hs5_6 : s5.regs 6 = k := by rw [hs5_o 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_o 6 (by decide), hs3_6]
        have hs5_13 : s5.regs 13 = outB := by rw [hs5_o 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_o 13 (by decide), hs3_13]
        have hs5_14 : s5.regs 14 = baseLen + (pref k).length + 2 := by rw [hs5_o 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs4_14]
        obtain ⟨s6, hp_l2, hs6_out, hs6_mem, _, hs6_9, _, hs6_15, hs6_o⟩ :=
          loadEdgeEndsBImp_run (rIdx := 5) (by decide) (by decide) (by decide) (by decide)
            (xs := xs) (s := s5) (N := N) (E := E) (C := C) (k := j2) (B := B) (V := V) (M := M)
            hshape hj2_lt hxsB (by omega) hu2N hv2N hs5_0 hs5_3 hs5_r5 (fun j hj => by rw [hs5_mem]; exact hmem4 j hj)
        have hmem6 : ∀ j (hj : j < xs.length), memRead s6.mem j = xs[j] := fun j hj => by rw [hs6_mem, hs5_mem]; exact hmem4 j hj
        have hs6_0 : s6.regs 0 = 5 + 2 * N := by rw [hs6_o 0 (by decide) (by decide) (by decide) (by decide), hs5_0]
        have hs6_1 : s6.regs 1 = mx := by rw [hs6_o 1 (by decide) (by decide) (by decide) (by decide), hs5_1]
        have hs6_2 : s6.regs 2 = E := by rw [hs6_o 2 (by decide) (by decide) (by decide) (by decide), hs5_2]
        have hs6_3 : s6.regs 3 = C := by rw [hs6_o 3 (by decide) (by decide) (by decide) (by decide), hs5_3]
        have hs6_4 : s6.regs 4 = yu := by rw [hs6_o 4 (by decide) (by decide) (by decide) (by decide), hs5_4]
        have hs6_5 : s6.regs 5 = j2 := by rw [hs6_o 5 (by decide) (by decide) (by decide) (by decide), hs5_r5]
        have hs6_6 : s6.regs 6 = k := by rw [hs6_o 6 (by decide) (by decide) (by decide) (by decide), hs5_6]
        have hs6_13 : s6.regs 13 = outB := by rw [hs6_o 13 (by decide) (by decide) (by decide) (by decide), hs5_13]
        have hs6_14 : s6.regs 14 = baseLen + (pref k).length + 2 := by rw [hs6_o 14 (by decide) (by decide) (by decide) (by decide), hs5_14]
        -- Push `vS, vN`
        have hbj0 : 5 + 2 * N + 3 * j2 < xs.length := by omega
        have hbj1 : 5 + 2 * N + 3 * j2 + 1 < xs.length := by omega
        have hbj2 : 5 + 2 * N + 3 * j2 + 2 < xs.length := by omega
        have hget_u2 : memRead s6.mem (5 + 2 * N + 3 * j2) = u2 := by rw [hmem6 _ hbj0]; simp [u2, List.getElem?_eq_getElem hbj0]
        have hget_v2 : memRead s6.mem (5 + 2 * N + 3 * j2 + 1) = v2 := by rw [hmem6 _ hbj1]; simp [v2, List.getElem?_eq_getElem hbj1]
        have hpushSN : ∃ s7 : ImpState,
            (BImp.ifNz (.lt (.reg 9) (.reg 15)) (bSeq [
              pushOut (.load (.add (.reg 0) (.mul (.const 3) (.reg 5)))),
              pushOut (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 5))) (.const 1)))
            ]) (bSeq [
              pushOut (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 5))) (.const 1))),
              pushOut (.load (.add (.reg 0) (.mul (.const 3) (.reg 5))))
            ])).Run s6 s7 120 V M ∧
            s7.out = s6.out ∧ s7.regs 14 = baseLen + (pref k).length + 4 ∧
            (∀ r ≠ (14 : Fin 16), s7.regs r = s6.regs r) ∧
            memRead s7.mem (outB + (baseLen + (pref k).length) + 2) = vS ∧
            memRead s7.mem (outB + (baseLen + (pref k).length) + 3) = vN ∧
            (∀ i, i ≠ outB + (baseLen + (pref k).length) + 2 → i ≠ outB + (baseLen + (pref k).length) + 3 → memRead s7.mem i = memRead s6.mem i) := by
          have hyu2_le : yu2 ≤ C + B := shiftDecZNat_getD_le xs C B _ (by clear * - hshape hu2N; omega) hxsB
          have hyv2_le : yv2 ≤ C + B := shiftDecZNat_getD_le xs C B _ (by clear * - hshape hv2N; omega) hxsB
          have hcm : (RExpr.lt (.reg 9) (.reg 15)).maxVal s6.regs s6.mem ≤ V := by
            have h9 : s6.regs 9 = yu2 := hs6_9
            have h15 : s6.regs 15 = yv2 := hs6_15
            simp only [RExpr.maxVal, RExpr.eval, h9, h15, max_le_iff]
            clear * - hyu2_le hyv2_le hV_b; omega
          by_cases hlt : yu2 < yv2
          · have hlt' : s6.regs 9 < s6.regs 15 := by rw [hs6_9, hs6_15]; exact hlt
            obtain ⟨ta, ha, hoa, h14a, hia, hma, hmoa⟩ := exists_pushOut (e := .load (.add (.reg 0) (.mul (.const 3) (.reg 5))))
              (s := s6) (base := outB) (len := baseLen + (pref k).length + 2) (val := u2) (V := V) (M := M)
              hs6_13 hs6_14 (by simp [RExpr.eval, hs6_0, hs6_5, hget_u2])
              (by simp only [RExpr.maxVal, RExpr.eval, hs6_0, hs6_5, hget_u2, max_le_iff]; omega) (by omega) (by omega)
            have hget_v2a : memRead ta.mem (5 + 2 * N + 3 * j2 + 1) = v2 := by rw [hmoa (5 + 2 * N + 3 * j2 + 1) (by omega)]; exact hget_v2
            obtain ⟨tb, hb, hob, h14b, hib, hmb, hmob⟩ := exists_pushOut (e := .load (.add (.add (.reg 0) (.mul (.const 3) (.reg 5))) (.const 1)))
              (s := ta) (base := outB) (len := baseLen + (pref k).length + 3) (val := v2) (V := V) (M := M)
              (by rw [hia 13 (by decide), hs6_13]) h14a
              (by simp [RExpr.eval, hia 0 (by decide), hia 5 (by decide), hs6_0, hs6_5, hget_v2a])
              (by simp only [RExpr.maxVal, RExpr.eval, hia 0 (by decide), hia 5 (by decide), hs6_0, hs6_5, hget_v2a, max_le_iff]; omega)
              (by omega) (by omega)
            refine ⟨tb, (BImp.Run.ifNz_true (by simp [RExpr.eval, hlt']) hcm (ha.seq (hb.seq (BImp.Run.skip tb V M)))).mono
                (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
              hob.trans hoa, h14b, fun r hr => by rw [hib r hr, hia r hr],
              by rw [show outB + (baseLen + (pref k).length) + 2 = outB + (baseLen + (pref k).length + 2) by omega,
                     hmob (outB + (baseLen + (pref k).length + 2)) (by omega), hma]; simp [vS, hlt],
              by rw [show outB + (baseLen + (pref k).length) + 3 = outB + (baseLen + (pref k).length + 3) by omega, hmb]; simp [vN, hlt],
              fun i h1 h2 => by rw [hmob i (by omega), hmoa i (by omega)]⟩
          · have hlt' : ¬ (s6.regs 9 < s6.regs 15) := by rw [hs6_9, hs6_15]; exact hlt
            obtain ⟨ta, ha, hoa, h14a, hia, hma, hmoa⟩ := exists_pushOut (e := .load (.add (.add (.reg 0) (.mul (.const 3) (.reg 5))) (.const 1)))
              (s := s6) (base := outB) (len := baseLen + (pref k).length + 2) (val := v2) (V := V) (M := M)
              hs6_13 hs6_14 (by simp [RExpr.eval, hs6_0, hs6_5, hget_v2])
              (by simp only [RExpr.maxVal, RExpr.eval, hs6_0, hs6_5, hget_v2, max_le_iff]; omega) (by omega) (by omega)
            have hget_u2a : memRead ta.mem (5 + 2 * N + 3 * j2) = u2 := by rw [hmoa (5 + 2 * N + 3 * j2) (by omega)]; exact hget_u2
            obtain ⟨tb, hb, hob, h14b, hib, hmb, hmob⟩ := exists_pushOut (e := .load (.add (.reg 0) (.mul (.const 3) (.reg 5))))
              (s := ta) (base := outB) (len := baseLen + (pref k).length + 3) (val := u2) (V := V) (M := M)
              (by rw [hia 13 (by decide), hs6_13]) h14a
              (by simp [RExpr.eval, hia 0 (by decide), hia 5 (by decide), hs6_0, hs6_5, hget_u2a])
              (by simp only [RExpr.maxVal, RExpr.eval, hia 0 (by decide), hia 5 (by decide), hs6_0, hs6_5, hget_u2a, max_le_iff]; omega)
              (by omega) (by omega)
            refine ⟨tb, (BImp.Run.ifNz_false (by simp [RExpr.eval, hlt']) hcm (ha.seq (hb.seq (BImp.Run.skip tb V M)))).mono
                (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
              hob.trans hoa, h14b, fun r hr => by rw [hib r hr, hia r hr],
              by rw [show outB + (baseLen + (pref k).length) + 2 = outB + (baseLen + (pref k).length + 2) by omega,
                     hmob (outB + (baseLen + (pref k).length + 2)) (by omega), hma]; simp [vS, hlt],
              by rw [show outB + (baseLen + (pref k).length) + 3 = outB + (baseLen + (pref k).length + 3) by omega, hmb]; simp [vN, hlt],
              fun i h1 h2 => by rw [hmob i (by omega), hmoa i (by omega)]⟩
        obtain ⟨s7, hp_sn, hs7_out, hs7_14, hs7_o, hm7_2, hm7_3, hmo7⟩ := hpushSN
        -- Push `mx, my, ewH, ewV`
        have hs7_0 : s7.regs 0 = 5 + 2 * N := by rw [hs7_o 0 (by decide), hs6_0]
        have hs7_1 : s7.regs 1 = mx := by rw [hs7_o 1 (by decide), hs6_1]
        have hs7_2 : s7.regs 2 = E := by rw [hs7_o 2 (by decide), hs6_2]
        have hs7_3 : s7.regs 3 = C := by rw [hs7_o 3 (by decide), hs6_3]
        have hs7_4 : s7.regs 4 = yu := by rw [hs7_o 4 (by decide), hs6_4]
        have hs7_5 : s7.regs 5 = j2 := by rw [hs7_o 5 (by decide), hs6_5]
        have hs7_6 : s7.regs 6 = k := by rw [hs7_o 6 (by decide), hs6_6]
        have hs7_13 : s7.regs 13 = outB := by rw [hs7_o 13 (by decide), hs6_13]
        obtain ⟨s8, hp8, hs8_out, hs8_14, hs8_o, hm8_4, hmo8⟩ := exists_pushOut (e := .reg 1)
          (s := s7) (base := outB) (len := baseLen + (pref k).length + 4) (val := mx) (V := V) (M := M)
          hs7_13 hs7_14 (by simp [RExpr.eval, hs7_1])
          (by simp only [RExpr.maxVal, RExpr.eval, hs7_1]; omega) (by omega) (by omega)
        have hs8_4 : s8.regs 4 = yu := by rw [hs8_o 4 (by decide), hs7_4]
        have hs8_13 : s8.regs 13 = outB := by rw [hs8_o 13 (by decide), hs7_13]
        obtain ⟨s9, hp9, hs9_out, hs9_14, hs9_o, hm9_5, hmo9⟩ := exists_pushOut (e := .reg 4)
          (s := s8) (base := outB) (len := baseLen + (pref k).length + 5) (val := yu) (V := V) (M := M)
          hs8_13 hs8_14 (by simp [RExpr.eval, hs8_4])
          (by simp only [RExpr.maxVal, RExpr.eval, hs8_4]; omega) (by omega) (by omega)
        have hs9_0 : s9.regs 0 = 5 + 2 * N := by rw [hs9_o 0 (by decide), hs8_o 0 (by decide), hs7_0]
        have hs9_5 : s9.regs 5 = j2 := by rw [hs9_o 5 (by decide), hs8_o 5 (by decide), hs7_5]
        have hs9_6 : s9.regs 6 = k := by rw [hs9_o 6 (by decide), hs8_o 6 (by decide), hs7_6]
        have hs9_13 : s9.regs 13 = outB := by rw [hs9_o 13 (by decide), hs8_13]
        have hmem9 : ∀ j (hj : j < xs.length), memRead s9.mem j = xs[j] := fun j hj => by
          rw [hmo9 j (by omega), hmo8 j (by omega), hmo7 j (by omega) (by omega)]; exact hmem6 j hj
        have hget_ewH : memRead s9.mem (5 + 2 * N + 3 * k + 2) = ewH := by rw [hmem9 _ hbk2]; simp [ewH, List.getElem?_eq_getElem hbk2]
        obtain ⟨s10, hp10, hs10_out, hs10_14, hs10_o, hm10_6, hmo10⟩ :=
          exists_pushOut (e := .load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 2)))
            (s := s9) (base := outB) (len := baseLen + (pref k).length + 6) (val := ewH) (V := V) (M := M)
            hs9_13 hs9_14
            (by simp [RExpr.eval, hs9_0, hs9_6, hget_ewH])
            (by simp only [RExpr.maxVal, RExpr.eval, hs9_0, hs9_6, hget_ewH, max_le_iff]; omega)
            (by omega) (by omega)
        have hs10_0 : s10.regs 0 = 5 + 2 * N := by rw [hs10_o 0 (by decide), hs9_0]
        have hs10_5 : s10.regs 5 = j2 := by rw [hs10_o 5 (by decide), hs9_5]
        have hs10_13 : s10.regs 13 = outB := by rw [hs10_o 13 (by decide), hs9_13]
        have hget_ewV : memRead s10.mem (5 + 2 * N + 3 * j2 + 2) = ewV := by
          have hne10 : 5 + 2 * N + 3 * j2 + 2 ≠ outB + (baseLen + (pref k).length + 6) := by
            clear * - hbj2 hloB; omega
          rw [hmo10 (5 + 2 * N + 3 * j2 + 2) hne10, hmem9 _ hbj2]; simp [ewV, List.getElem?_eq_getElem hbj2]
        obtain ⟨s11, hp11, hs11_out, hs11_14, hs11_o, hm11_7, hmo11⟩ :=
          exists_pushOut (e := .load (.add (.add (.reg 0) (.mul (.const 3) (.reg 5))) (.const 2)))
            (s := s10) (base := outB) (len := baseLen + (pref k).length + 7) (val := ewV) (V := V) (M := M)
            hs10_13 hs10_14
            (by simp [RExpr.eval, hs10_0, hs10_5, hget_ewV])
            (by simp only [RExpr.maxVal, RExpr.eval, hs10_0, hs10_5, hget_ewV, max_le_iff]; clear * - hshape hj2_lt hewV_le hV_b; omega)
            (by clear * - hplen hk hV_b; omega) (by clear * - hplen hk hM_b; omega)
        have hp_b : body.Run sk s11 K V M :=
          (hp1.seq ((BImp.Run.ifNz_true (hH_iff.mpr hH) hH_max
            (hp_mx.seq (hp_my.seq (hp_we.seq (hp_find.seq (hp_l2.seq (hp_sn.seq
              (hp8.seq (hp9.seq (hp10.seq (hp11.seq (BImp.Run.skip s11 V M)))))))))))).seq
            (BImp.Run.skip s11 V M))).mono (by simp only [isH, RExpr.steps, K]; clear * -; omega) le_rfl le_rfl
        have hpref_succ : pref (k + 1) = pref k ++ [vW, vE, vS, vN, mx, yu, ewH, ewV] := by
          simp only [pref, List.range_succ, List.flatMap_append, List.flatMap_singleton, hk1, ↓reduceIte]
          rfl
        have hlen_succ : (pref (k + 1)).length = (pref k).length + 8 := by rw [hpref_succ, List.length_append]; rfl
        have hpres_low : ∀ i < outB + baseLen + (pref k).length, memRead s11.mem i = memRead sk.mem i := fun i hi => by
          rw [hmo11 i (by clear * - hi; omega), hmo10 i (by clear * - hi; omega),
              hmo9 i (by clear * - hi; omega), hmo8 i (by clear * - hi; omega),
              hmo7 i (by clear * - hi; omega) (by clear * - hi; omega), hs6_mem, hs5_mem,
              hmo4 i (by clear * - hi; omega) (by clear * - hi; omega), hs3_mem, hs2_mem, hs1_mem]
        refine ⟨s11, hp_b, ⟨hs11_out.trans (hs10_out.trans (hs9_out.trans (hs8_out.trans (hs7_out.trans (hs6_out.trans (hs5_out.trans (hs4_out.trans (hs3_out.trans (hs2_out.trans (hs1_out.trans ho)))))))))),
          by simp [ImpState.setReg, hs11_o 0 (by decide), hs10_o 0 (by decide), hs9_o 0 (by decide), hs8_o 0 (by decide), hs7_o 0 (by decide), hs6_0],
          by simp [ImpState.setReg, hs11_o 2 (by decide), hs10_o 2 (by decide), hs9_o 2 (by decide), hs8_o 2 (by decide), hs7_o 2 (by decide), hs6_2],
          by simp [ImpState.setReg, hs11_o 3 (by decide), hs10_o 3 (by decide), hs9_o 3 (by decide), hs8_o 3 (by decide), hs7_o 3 (by decide), hs6_3],
          by simp [ImpState.setReg, hs11_o 13 (by decide), hs10_o 13 (by decide), hs9_o 13 (by decide), hs8_o 13 (by decide), hs7_o 13 (by decide), hs6_13],
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 6), hs11_14, hlen_succ]; omega,
          by simp [ImpState.setReg, hs11_o 6 (by decide), hs10_o 6 (by decide), hs9_o 6 (by decide), hs8_o 6 (by decide), hs7_o 6 (by decide), hs6_6],
          fun i hi => by simp only [ImpState.setReg]; rw [hpres_low i (by clear * - hi; omega)]; exact hpre i hi,
          fun j hj => ?_⟩⟩
        simp only [ImpState.setReg]
        by_cases hj_old : j < (pref k).length
        · rw [hpres_low _ (by clear * - hj_old; omega), hhi j hj_old]
          have hget : (pref (k + 1))[j]'hj = (pref k ++ [vW, vE, vS, vN, mx, yu, ewH, ewV])[j]'(by rw [← hpref_succ]; exact hj) := by congr 1
          rw [hget, List.getElem_append_left hj_old]
        · set o := j - (pref k).length
          have ho8 : o < 8 := by rw [hlen_succ] at hj; omega
          have hj_eq : outB + baseLen + j = outB + (baseLen + (pref k).length) + o := by omega
          have hget : (pref (k + 1))[j]'hj = ([vW, vE, vS, vN, mx, yu, ewH, ewV])[o]'(by omega) := by
            have h1 : (pref (k + 1))[j]'hj = (pref k ++ [vW, vE, vS, vN, mx, yu, ewH, ewV])[j]'(by rw [← hpref_succ]; exact hj) := by congr 1
            rw [h1, List.getElem_append_right (by omega)]
          rw [hj_eq, hget]
          interval_cases o
          · rw [show outB + (baseLen + (pref k).length) + 0 = outB + (baseLen + (pref k).length) by clear * -; omega,
                hmo11 _ (by clear * -; omega), hmo10 _ (by clear * -; omega), hmo9 _ (by clear * -; omega),
                hmo8 _ (by clear * -; omega), hmo7 _ (by clear * -; omega) (by clear * -; omega), hs6_mem, hs5_mem, hm4_0]; rfl
          · rw [hmo11 _ (by clear * -; omega), hmo10 _ (by clear * -; omega), hmo9 _ (by clear * -; omega),
                hmo8 _ (by clear * -; omega), hmo7 _ (by clear * -; omega) (by clear * -; omega), hs6_mem, hs5_mem, hm4_1]; rfl
          · rw [hmo11 _ (by clear * -; omega), hmo10 _ (by clear * -; omega), hmo9 _ (by clear * -; omega),
                hmo8 _ (by clear * -; omega), hm7_2]; rfl
          · rw [hmo11 _ (by clear * -; omega), hmo10 _ (by clear * -; omega), hmo9 _ (by clear * -; omega),
                hmo8 _ (by clear * -; omega), hm7_3]; rfl
          · rw [hmo11 _ (by clear * -; omega), hmo10 _ (by clear * -; omega), hmo9 _ (by clear * -; omega),
                show outB + (baseLen + (pref k).length) + 4 = outB + (baseLen + (pref k).length + 4) by clear * -; omega, hm8_4]; rfl
          · rw [hmo11 _ (by clear * -; omega), hmo10 _ (by clear * -; omega),
                show outB + (baseLen + (pref k).length) + 5 = outB + (baseLen + (pref k).length + 5) by clear * -; omega, hm9_5]; rfl
          · rw [hmo11 _ (by clear * -; omega),
                show outB + (baseLen + (pref k).length) + 6 = outB + (baseLen + (pref k).length + 6) by clear * -; omega, hm10_6]; rfl
          · rw [show outB + (baseLen + (pref k).length) + 7 = outB + (baseLen + (pref k).length + 7) by clear * -; omega, hm11_7]; rfl
      · have hk1 : crossEdgeKind xs C (5 + 2 * N) k ≠ 1 := fun h => hH (hkind_iff.mp h)
        have hH0 : isH.eval s1.regs s1.mem = 0 := by by_contra hne; exact hH (hH_iff.mp hne)
        have hp_b : body.Run sk s1 K V M :=
          (hp1.seq ((BImp.Run.ifNz_false hH0 hH_max (BImp.Run.skip s1 V M)).seq (BImp.Run.skip s1 V M))).mono
            (by simp only [isH, RExpr.steps, K]; omega) le_rfl le_rfl
        have hpref_succ : pref (k + 1) = pref k := by
          simp only [pref, List.range_succ, List.flatMap_append, List.flatMap_singleton, hk1, ↓reduceIte, List.append_nil]
        refine ⟨s1, hp_b, ⟨hs1_out.trans ho,
          by simp [ImpState.setReg, hs1_0], by simp [ImpState.setReg, hs1_2], by simp [ImpState.setReg, hs1_3],
          by simp [ImpState.setReg, hs1_13],
          by simp only [ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 6), hs1_14, hpref_succ],
          by simp [ImpState.setReg, hs1_6],
          fun i hi => by simp only [ImpState.setReg]; rw [hs1_mem]; exact hpre i hi,
          fun j hj => by simp only [ImpState.setReg]; rw [hs1_mem]; simp only [hpref_succ]; exact hhi j (by rwa [hpref_succ] at hj)⟩⟩
    )
  obtain ⟨sf, ⟨ho, _, _, _, h13, h14, _, hpre, hhi⟩, hrun⟩ := hfl
  exact ⟨sf, hrun.mono (by simp only [RExpr.steps, K]; nlinarith only []) le_rfl le_rfl, ho, h13, h14, hpre, hhi⟩

set_option maxHeartbeats 3200000 in
theorem crossPairFlat_polyTimeComputable :
    PolyTimeComputable (liftNatListFn crossPairFlat) := by
  let pSteps : Polynomial ℕ := Polynomial.C 1800 * Polynomial.X ^ 2 + Polynomial.C 4000 * Polynomial.X + Polynomial.C 2000
  let pBits  : Polynomial ℕ := Polynomial.C 18 * Polynomial.X + Polynomial.C 91
  let pMem   : Polynomial ℕ := Polynomial.C 14 * Polynomial.X + Polynomial.C 60
  let valBound : ℕ → ℕ := fun L => 2 ^ (18 * L + 90)
  refine bimpNatListStage_run_polyTimeComputable crossPairFlat crossPairBImp
    crossPairBImp_ok pSteps pBits pMem valBound ?_ ?_ ?_ ?_
  · intro L; dsimp only [valBound]
    have h1 : 2 ^ (L + 1) ≤ 2 ^ (18 * L + 89) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ≤ 2 ^ (18 * L + 89) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have h3 : 2 ^ (18 * L + 89) + 2 ^ (18 * L + 89) = 2 ^ (18 * L + 90) := by
      have he : 18 * L + 90 = (18 * L + 89) + 1 := by omega
      rw [he, Nat.pow_succ]; ring
    omega
  · intro L; simp only [pMem, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega
  · intro L v hv
    have hv_lt : v < 2 ^ (18 * L + 91) :=
      lt_of_le_of_lt hv (Nat.pow_lt_pow_right (by decide) (by omega))
    simp only [pBits, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact bitsOfNat_length_le_of_lt_two_pow hv_lt
  intro L xs st hlen hxsV hr0_len _ hout hmem _
  generalize hV_def : valBound L = V
  set M := pMem.eval L
  have hxs_le : ∀ x ∈ xs, x ≤ 2 ^ L := fun x hx => le_of_lt (hxsV x hx)
  have hM_eq : M = 14 * L + 60 := by
    simp only [M, pMem, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hpow_le_V : ∀ k, k ≤ 18 * L + 90 → 2 ^ k ≤ V := fun k hk => by
    rw [← hV_def]; exact Nat.pow_le_pow_right (by decide) hk
  have hL_le_2L : L ≤ 2 ^ L := le_of_lt Nat.lt_two_pow_self
  have h1_le_2L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hdimer_le_V : ∀ m w, m ≤ L → w ≤ 1 + (L + 1) * 2 ^ L →
      dimerS0 m w + m + w + 1000 * 2 ^ L + 1000 * L + 1000 ≤ V := fun m w hm hw => by
    have hw_pow : w ≤ 2 ^ (2 * L + 3) := by
      have h1 : (L + 1) ≤ 2 ^ (L + 1) := by have := Nat.lt_two_pow_self (n := L + 1); omega
      have h2 : (L + 1) * 2 ^ L ≤ 2 ^ (L + 1) * 2 ^ L := Nat.mul_le_mul_right _ h1
      rw [← Nat.pow_add, show L + 1 + L = 2 * L + 1 by omega] at h2
      have h3 : 2 ^ (2 * L + 1) + 1 ≤ 2 ^ (2 * L + 3) := by
        have h4 : 2 ^ (2 * L + 3) = 4 * 2 ^ (2 * L + 1) := by
          have he : 2 * L + 3 = (2 * L + 1) + 2 := by omega
          rw [he, Nat.pow_add]; ring
        have := Nat.one_le_two_pow (n := 2 * L + 1); omega
      omega
    have hΛ_pow : 100 * (m + 1) * w * w + 1 ≤ 2 ^ (5 * L + 16) := by
      have h1 : m + 1 ≤ 2 ^ (L + 1) := by have := Nat.lt_two_pow_self (n := L + 1); omega
      have h2 : 100 ≤ 2 ^ 7 := by decide
      have h3 : 100 * (m + 1) * w * w ≤ 2 ^ 7 * 2 ^ (L + 1) * 2 ^ (2 * L + 3) * 2 ^ (2 * L + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2 h1) hw_pow) hw_pow
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add] at h3
      have h4 : 7 + (L + 1) + (2 * L + 3) + (2 * L + 3) = 5 * L + 14 := by omega
      rw [h4] at h3
      have h5 : 2 ^ (5 * L + 14) + 1 ≤ 2 ^ (5 * L + 16) := by
        have h6 : 2 ^ (5 * L + 16) = 4 * 2 ^ (5 * L + 14) := by
          have he : 5 * L + 16 = (5 * L + 14) + 2 := by omega
          rw [he, Nat.pow_add]; ring
        have := Nat.one_le_two_pow (n := 5 * L + 14); omega
      omega
    have hs0_pow : dimerS0 m w ≤ 2 ^ (15 * L + 57) := by
      unfold dimerS0
      have h400 : 400 ≤ 2 ^ 9 := by decide
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h400 hΛ_pow) hΛ_pow) hΛ_pow
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add] at h1
      have h2 : 9 + (5 * L + 16) + (5 * L + 16) + (5 * L + 16) = 15 * L + 57 := by omega
      rw [h2] at h1; exact h1
    have hrest : m + w + 1000 * 2 ^ L + 1000 * L + 1000 ≤ 2 ^ (15 * L + 57) := by
      have h1 : 2 ^ (2 * L + 3) ≤ 2 ^ (15 * L + 55) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ L ≤ 2 ^ (15 * L + 55) := Nat.pow_le_pow_right (by decide) (by omega)
      have h4 : 2 ^ (15 * L + 57) = 4 * 2 ^ (15 * L + 55) := by
        have he : 15 * L + 57 = (15 * L + 55) + 2 := by omega
        rw [he, Nat.pow_add]; ring
      have h5 : 1000 * 2 ^ L + 1000 * L + 1000 ≤ 2 ^ (L + 12) := by
        have hp : 2 ^ (L + 12) = 4096 * 2 ^ L := by rw [Nat.pow_add]; ring
        omega
      have h6 : 2 ^ (L + 12) ≤ 2 ^ (15 * L + 55) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have htot : 2 ^ (15 * L + 57) + 2 ^ (15 * L + 57) = 2 ^ (15 * L + 58) := by
      have he : 15 * L + 58 = (15 * L + 57) + 1 := by omega
      rw [he, Nat.pow_succ]; ring
    have hv := hpow_le_V (15 * L + 58) (by omega)
    omega
  have hbase_V : 100 * 2 ^ L + 100 * L + 500 ≤ V := by
    have := hdimer_le_V 0 1 (by omega) (by omega); omega
  have hS_ge : 1800 * L ^ 2 + 4000 * L + 2000 ≤ pSteps.eval L := by
    simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; omega
  obtain ⟨st13, hst13_eq, hst13_out, hst13_mem, hst13_r13, hst13_o⟩ := exists_setReg st 13 xs.length
  have hp13_0 : (BImp.assign 13 (.reg 0)).Run st st13 10 V M :=
    (imp_assign_step hst13_eq (by simp [RExpr.eval, hr0_len])
      (by simp only [RExpr.maxVal, RExpr.eval, hr0_len]; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  obtain ⟨s0, hs0_eq, hs0_out, hs0_mem, hs0_r14, hs0_o⟩ := exists_setReg st13 14 0
  have hp0 : (BImp.assign 14 (.const 0)).Run st13 s0 10 V M :=
    (imp_assign_step hs0_eq (by simp [RExpr.eval]) (by simp only [RExpr.maxVal]; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  have hs0_r13 : s0.regs 13 = xs.length := by rw [hs0_o 13 (by decide), hst13_r13]
  have hs0_out' : s0.out = st.out := hs0_out.trans hst13_out
  have hs0_mem' : s0.mem = st.mem := hs0_mem.trans hst13_mem
  have hc0_max : (RExpr.eq (.lt (.reg 13) (.const 5)) (.const 0)).maxVal s0.regs s0.mem ≤ V := by
    simp only [RExpr.maxVal, RExpr.eval, hs0_r13, max_le_iff]; omega
  by_cases h5 : 5 ≤ xs.length
  · have hlt5 : ¬ (xs.length < 5) := by omega
    have hmem0 : ∀ j (hj : j < xs.length), memRead s0.mem j = xs[j] := fun j hj => by rw [hs0_mem']; exact hmem j hj
    set N := xs[0]?.getD 0; set E := xs[1]?.getD 0
    have h0lt : 0 < xs.length := by omega
    have h1lt : 1 < xs.length := by omega
    have hN_eq : xs[0]'h0lt = N := by simp [N, List.getElem?_eq_getElem h0lt]
    have hE_eq : xs[1]'h1lt = E := by simp [E, List.getElem?_eq_getElem h1lt]
    have hN_B : N ≤ 2 ^ L := by rw [← hN_eq]; exact hxs_le _ (List.getElem_mem h0lt)
    have hE_B : E ≤ 2 ^ L := by rw [← hE_eq]; exact hxs_le _ (List.getElem_mem h1lt)
    obtain ⟨s1, hs1_eq, hs1_out, hs1_mem, hs1_r1, hs1_o⟩ := exists_setReg s0 1 N
    have hp1 : (BImp.assign 1 (.load (.const 0))).Run s0 s1 10 V M :=
      (imp_assign_step hs1_eq (by simp [RExpr.eval, hmem0 0 h0lt, hN_eq])
        (by simp only [RExpr.maxVal, RExpr.eval, hmem0 0 h0lt, hN_eq, max_le_iff]; omega)).mono
        (by simp [RExpr.steps]) le_rfl le_rfl
    obtain ⟨s2, hs2_eq, hs2_out, hs2_mem, hs2_r2, hs2_o⟩ := exists_setReg s1 2 E
    have hp2 : (BImp.assign 2 (.load (.const 1))).Run s1 s2 10 V M :=
      (imp_assign_step hs2_eq (by simp [RExpr.eval, hs1_mem, hmem0 1 h1lt, hE_eq])
        (by simp only [RExpr.maxVal, RExpr.eval, hs1_mem, hmem0 1 h1lt, hE_eq, max_le_iff]; omega)).mono
        (by simp [RExpr.steps]) le_rfl le_rfl
    obtain ⟨s3, hs3_eq, hs3_out, hs3_mem, hs3_r0, hs3_o⟩ := exists_setReg s2 0 (5 + 2 * N)
    have hs2_r1 : s2.regs 1 = N := by rw [hs2_o 1 (by decide), hs1_r1]
    have hs2_r13 : s2.regs 13 = xs.length := by rw [hs2_o 13 (by decide), hs1_o 13 (by decide), hs0_r13]
    have hs2_r14 : s2.regs 14 = 0 := by rw [hs2_o 14 (by decide), hs1_o 14 (by decide), hs0_r14]
    have hp3 : (BImp.assign 0 (.add (.const 5) (.mul (.const 2) (.reg 1)))).Run s2 s3 15 V M :=
      (imp_assign_step hs3_eq (by simp [RExpr.eval, hs2_r1])
        (by simp only [RExpr.maxVal, RExpr.eval, hs2_r1, max_le_iff]; omega)).mono
        (by simp [RExpr.steps]) le_rfl le_rfl
    have hs3_r1 : s3.regs 1 = N := by rw [hs3_o 1 (by decide), hs2_r1]
    have hs3_r2 : s3.regs 2 = E := by rw [hs3_o 2 (by decide), hs2_r2]
    have hs3_r13 : s3.regs 13 = xs.length := by rw [hs3_o 13 (by decide), hs2_r13]
    have hs3_r14 : s3.regs 14 = 0 := by rw [hs3_o 14 (by decide), hs2_r14]
    have hc1_max : (RExpr.eq (.reg 13) (.add (.reg 0) (.mul (.const 3) (.reg 2)))).maxVal s3.regs s3.mem ≤ V := by
      simp only [RExpr.maxVal, RExpr.eval, hs3_r13, hs3_r0, hs3_r2, max_le_iff]; omega
    by_cases hshape : xs.length = 5 + 2 * N + 3 * E
    · have hN_L : 2 * N ≤ L := by omega
      have hE_L : 3 * E ≤ L := by omega
      have hmem3 : ∀ j (hj : j < xs.length), memRead s3.mem j = xs[j] := fun j hj => by
        rw [hs3_mem, hs2_mem, hs1_mem]; exact hmem0 j hj
      -- Phase 1: compute `r3 = C = crossCoordMax xs (2 * N)`
      obtain ⟨s4, hs4_eq, hs4_out, hs4_mem, hs4_r3, hs4_o⟩ := exists_setReg s3 3 20
      have hp4 : (BImp.assign 3 (.const 20)).Run s3 s4 10 V M :=
        (imp_assign_step hs4_eq (by simp [RExpr.eval]) (by simp only [RExpr.maxVal]; omega)).mono
          (by simp [RExpr.steps]) le_rfl le_rfl
      set maxBody : BImp := bSeq [
        .assign 8 (.add (.div (.load (.add (.const 5) (.reg 6))) (.const 2)) (.const 20)),
        .ifNz (.lt (.reg 3) (.reg 8)) (.assign 3 (.reg 8)) .skip]
      have hfl_C := BImp.Run.forLoop (i := 6) (limReg := 7) (lim := .mul (.const 2) (.reg 1)) (body := maxBody)
        (s := s4) (N := 2 * N) (K := 40) (V := V) (M := M)
        (fun t st_t => st_t.out = st.out ∧ st_t.mem = s3.mem ∧
          st_t.regs 0 = 5 + 2 * N ∧ st_t.regs 1 = N ∧ st_t.regs 2 = E ∧
          st_t.regs 13 = xs.length ∧ st_t.regs 14 = 0 ∧ st_t.regs 6 = t ∧
          st_t.regs 3 = crossCoordMax xs t)
        (by simp [RExpr.eval, hs4_o 1 (by decide), hs3_r1])
        (by simp only [RExpr.maxVal, RExpr.eval, hs4_o 1 (by decide), hs3_r1, max_le_iff]; omega) (by omega)
        (by refine ⟨hs4_out.trans (hs3_out.trans (hs2_out.trans (hs1_out.trans hs0_out'))), hs4_mem,
              by simp [ImpState.setReg, hs4_o 0 (by decide), hs3_r0],
              by simp [ImpState.setReg, hs4_o 1 (by decide), hs3_r1],
              by simp [ImpState.setReg, hs4_o 2 (by decide), hs3_r2],
              by simp [ImpState.setReg, hs4_o 13 (by decide), hs3_r13],
              by simp [ImpState.setReg, hs4_o 14 (by decide), hs3_r14],
              by simp [ImpState.setReg], by simp [ImpState.setReg, hs4_r3, crossCoordMax]⟩)
        (fun t ht st_t ⟨ho, hm, hr0t, hr1t, hr2t, hr13t, hr14t, hr6t, hr3t⟩ => by
          have h5t : 5 + t < xs.length := by omega
          have hxt_le : xs[5 + t]'h5t ≤ 2 ^ L := hxs_le _ (List.getElem_mem h5t)
          set cand := xs[5 + t]?.getD 0 / 2 + 20
          have hcand_eq : xs[5 + t]'h5t / 2 + 20 = cand := by simp [cand, List.getElem?_eq_getElem h5t]
          have hC_le : crossCoordMax xs t ≤ 2 ^ L + 20 := crossCoordMax_le xs t (2 ^ L) hxs_le
          obtain ⟨ta, hta_eq, hta_out, hta_mem, hta_r8, hta_o⟩ := exists_setReg st_t 8 cand
          have hpa : (BImp.assign 8 (.add (.div (.load (.add (.const 5) (.reg 6))) (.const 2)) (.const 20))).Run st_t ta 15 V M :=
            (imp_assign_step hta_eq (by simp [RExpr.eval, hr6t, hm, hmem3 _ h5t, hcand_eq])
              (by simp only [RExpr.maxVal, RExpr.eval, hr6t, hm, hmem3 _ h5t, max_le_iff]; omega)).mono
              (by simp [RExpr.steps]) le_rfl le_rfl
          have hta_r3 : ta.regs 3 = crossCoordMax xs t := by rw [hta_o 3 (by decide), hr3t]
          have hcm : (RExpr.lt (.reg 3) (.reg 8)).maxVal ta.regs ta.mem ≤ V := by
            simp only [RExpr.maxVal, RExpr.eval, hta_r3, hta_r8, max_le_iff]; omega
          by_cases hlt : crossCoordMax xs t < cand
          · obtain ⟨tb, htb_eq, htb_out, htb_mem, htb_r3, htb_o⟩ := exists_setReg ta 3 cand
            have hpb : (BImp.ifNz (.lt (.reg 3) (.reg 8)) (.assign 3 (.reg 8)) .skip).Run ta tb 15 V M :=
              (BImp.Run.ifNz_true (by simp [RExpr.eval, hta_r3, hta_r8, hlt]) hcm
                (imp_assign_step htb_eq (by simp [RExpr.eval, hta_r8]) (by simp only [RExpr.maxVal, RExpr.eval, hta_r8]; omega))).mono
                (by simp only [RExpr.steps]; omega) le_rfl le_rfl
            refine ⟨tb, (hpa.seq (hpb.seq (BImp.Run.skip tb V M))).mono (by omega) le_rfl le_rfl,
              ⟨htb_out.trans (hta_out.trans ho), htb_mem.trans (hta_mem.trans hm),
               by simp [ImpState.setReg, htb_o 0 (by decide), hta_o 0 (by decide), hr0t],
               by simp [ImpState.setReg, htb_o 1 (by decide), hta_o 1 (by decide), hr1t],
               by simp [ImpState.setReg, htb_o 2 (by decide), hta_o 2 (by decide), hr2t],
               by simp [ImpState.setReg, htb_o 13 (by decide), hta_o 13 (by decide), hr13t],
               by simp [ImpState.setReg, htb_o 14 (by decide), hta_o 14 (by decide), hr14t],
               by simp [ImpState.setReg, htb_o 6 (by decide), hta_o 6 (by decide), hr6t],
               by simp only [ImpState.setReg, Function.update_of_ne (by decide : (3 : Fin 16) ≠ 6), htb_r3, crossCoordMax]; omega⟩⟩
          · have hpb : (BImp.ifNz (.lt (.reg 3) (.reg 8)) (.assign 3 (.reg 8)) .skip).Run ta ta 15 V M :=
              (BImp.Run.ifNz_false (by simp [RExpr.eval, hta_r3, hta_r8, hlt]) hcm (BImp.Run.skip ta V M)).mono
                (by simp only [RExpr.steps]; omega) le_rfl le_rfl
            refine ⟨ta, (hpa.seq (hpb.seq (BImp.Run.skip ta V M))).mono (by omega) le_rfl le_rfl,
              ⟨hta_out.trans ho, hta_mem.trans hm,
               by simp [ImpState.setReg, hta_o 0 (by decide), hr0t],
               by simp [ImpState.setReg, hta_o 1 (by decide), hr1t],
               by simp [ImpState.setReg, hta_o 2 (by decide), hr2t],
               by simp [ImpState.setReg, hta_o 13 (by decide), hr13t],
               by simp [ImpState.setReg, hta_o 14 (by decide), hr14t],
               by simp [ImpState.setReg, hta_o 6 (by decide), hr6t],
               by simp only [ImpState.setReg, Function.update_of_ne (by decide : (3 : Fin 16) ≠ 6), hta_r3, crossCoordMax]; omega⟩⟩)
      obtain ⟨s5, ⟨hs5_out, hs5_mem, hs5_r0, hs5_r1, hs5_r2, hs5_r13, hs5_r14, _, hs5_r3⟩, hs5_run⟩ := hfl_C
      set C := crossCoordMax xs (2 * N)
      have hC_le : C ≤ 2 ^ L + 20 := crossCoordMax_le xs (2 * N) (2 ^ L) hxs_le
      -- Phase 2.1: validate `u < v < N ∧ ew ≠ 0`
      obtain ⟨s6, hs6_eq, hs6_out, hs6_mem, hs6_r4, hs6_o⟩ := exists_setReg s5 4 1
      have hp6 : (BImp.assign 4 (.const 1)).Run s5 s6 10 V M :=
        (imp_assign_step hs6_eq (by simp [RExpr.eval]) (by simp only [RExpr.maxVal]; omega)).mono
          (by simp [RExpr.steps]) le_rfl le_rfl
      set okEBody : BImp := bSeq [
        .assign 8 (.load (.add (.reg 0) (.mul (.const 3) (.reg 6)))),
        .assign 9 (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 1))),
        .assign 10 (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 2))),
        .ifNz (.eq (.mul (.mul (.lt (.reg 8) (.reg 9)) (.lt (.reg 9) (.reg 1))) (.lt (.const 0) (.reg 10))) (.const 0))
          (.assign 4 (.const 0)) .skip]
      let okEPref (k : ℕ) : Bool := (List.range k).all fun m =>
        let u := xs[5 + 2 * N + 3 * m]?.getD 0
        let v := xs[5 + 2 * N + 3 * m + 1]?.getD 0
        let ew := xs[5 + 2 * N + 3 * m + 2]?.getD 0
        decide (u < v ∧ v < N ∧ ew ≠ 0)
      have hfl_okE := BImp.Run.forLoop (i := 6) (limReg := 7) (lim := .reg 2) (body := okEBody)
        (s := s6) (N := E) (K := 90) (V := V) (M := M)
        (fun k sk => sk.out = st.out ∧ sk.mem = s3.mem ∧
          sk.regs 0 = 5 + 2 * N ∧ sk.regs 1 = N ∧ sk.regs 2 = E ∧ sk.regs 3 = C ∧
          sk.regs 13 = xs.length ∧ sk.regs 14 = 0 ∧ sk.regs 6 = k ∧
          sk.regs 4 = if okEPref k then 1 else 0)
        (by simp [RExpr.eval, hs6_o 2 (by decide), hs5_r2])
        (by simp [RExpr.maxVal, hs6_o 2 (by decide), hs5_r2]; omega) (by omega)
        (by refine ⟨hs6_out.trans hs5_out, hs6_mem.trans hs5_mem,
              by simp [ImpState.setReg, hs6_o 0 (by decide), hs5_r0],
              by simp [ImpState.setReg, hs6_o 1 (by decide), hs5_r1],
              by simp [ImpState.setReg, hs6_o 2 (by decide), hs5_r2],
              by simp [ImpState.setReg, hs6_o 3 (by decide), hs5_r3],
              by simp [ImpState.setReg, hs6_o 13 (by decide), hs5_r13],
              by simp [ImpState.setReg, hs6_o 14 (by decide), hs5_r14],
              by simp [ImpState.setReg], by simp [ImpState.setReg, hs6_r4, okEPref]⟩)
        (fun k hk sk ⟨ho, hm, h0, h1, h2, h3, h13, h14, h6, h4⟩ => by
          have hb0 : 5 + 2 * N + 3 * k < xs.length := by omega
          have hb1 : 5 + 2 * N + 3 * k + 1 < xs.length := by omega
          have hb2 : 5 + 2 * N + 3 * k + 2 < xs.length := by omega
          set u := xs[5 + 2 * N + 3 * k]?.getD 0
          set v := xs[5 + 2 * N + 3 * k + 1]?.getD 0
          set ew := xs[5 + 2 * N + 3 * k + 2]?.getD 0
          have hu_eq : xs[5 + 2 * N + 3 * k]'hb0 = u := by simp [u, List.getElem?_eq_getElem hb0]
          have hv_eq : xs[5 + 2 * N + 3 * k + 1]'hb1 = v := by simp [v, List.getElem?_eq_getElem hb1]
          have hew_eq : xs[5 + 2 * N + 3 * k + 2]'hb2 = ew := by simp [ew, List.getElem?_eq_getElem hb2]
          have hle_u : u ≤ 2 ^ L := by rw [← hu_eq]; exact hxs_le _ (List.getElem_mem hb0)
          have hle_v : v ≤ 2 ^ L := by rw [← hv_eq]; exact hxs_le _ (List.getElem_mem hb1)
          have hle_w : ew ≤ 2 ^ L := by rw [← hew_eq]; exact hxs_le _ (List.getElem_mem hb2)
          obtain ⟨ta, hta_eq, hta_out, hta_mem, hta_r8, hta_o⟩ := exists_setReg sk 8 u
          have hpa : (BImp.assign 8 (.load (.add (.reg 0) (.mul (.const 3) (.reg 6))))).Run sk ta 15 V M :=
            (imp_assign_step hta_eq (by simp [RExpr.eval, h0, h6, hm, hmem3 _ hb0, hu_eq])
              (by simp only [RExpr.maxVal, RExpr.eval, h0, h6, hm, hmem3 _ hb0, hu_eq, max_le_iff]; omega)).mono
              (by simp [RExpr.steps]) le_rfl le_rfl
          obtain ⟨tb, htb_eq, htb_out, htb_mem, htb_r9, htb_o⟩ := exists_setReg ta 9 v
          have hpb : (BImp.assign 9 (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 1)))).Run ta tb 15 V M :=
            (imp_assign_step htb_eq (by simp [RExpr.eval, hta_o 0 (by decide), hta_o 6 (by decide), h0, h6, hta_mem, hm, hmem3 _ hb1, hv_eq])
              (by simp only [RExpr.maxVal, RExpr.eval, hta_o 0 (by decide), hta_o 6 (by decide), h0, h6, hta_mem, hm, hmem3 _ hb1, hv_eq, max_le_iff]; omega)).mono
              (by simp [RExpr.steps]) le_rfl le_rfl
          obtain ⟨tc, htc_eq, htc_out, htc_mem, htc_r10, htc_o⟩ := exists_setReg tb 10 ew
          have hpc : (BImp.assign 10 (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 2)))).Run tb tc 15 V M :=
            (imp_assign_step htc_eq (by simp [RExpr.eval, htb_o 0 (by decide), hta_o 0 (by decide), htb_o 6 (by decide), hta_o 6 (by decide), h0, h6, htb_mem, hta_mem, hm, hmem3 _ hb2, hew_eq])
              (by simp only [RExpr.maxVal, RExpr.eval, htb_o 0 (by decide), hta_o 0 (by decide), htb_o 6 (by decide), hta_o 6 (by decide), h0, h6, htb_mem, hta_mem, hm, hmem3 _ hb2, hew_eq, max_le_iff]; omega)).mono
              (by simp [RExpr.steps]) le_rfl le_rfl
          have htc_1 : tc.regs 1 = N := by rw [htc_o 1 (by decide), htb_o 1 (by decide), hta_o 1 (by decide), h1]
          have htc_8 : tc.regs 8 = u := by rw [htc_o 8 (by decide), htb_o 8 (by decide), hta_r8]
          have htc_9 : tc.regs 9 = v := by rw [htc_o 9 (by decide), htb_r9]
          have hite1 : ∀ (P : Prop) [Decidable P], (if P then 1 else 0) ≤ 1 := fun P _ => by split_ifs <;> omega
          have hmul1 : ∀ a b : ℕ, a ≤ 1 → b ≤ 1 → a * b ≤ 1 := fun a b ha hb => by nlinarith only [ha, hb]
          let condE : RExpr := .eq (.mul (.mul (.lt (.reg 8) (.reg 9)) (.lt (.reg 9) (.reg 1))) (.lt (.const 0) (.reg 10))) (.const 0)
          have hcm : condE.maxVal tc.regs tc.mem ≤ V := by
            simp only [condE, RExpr.maxVal, RExpr.eval, htc_8, htc_9, htc_1, htc_r10, max_le_iff]
            have ha := hite1 (u < v); have hb := hite1 (v < N); have hc := hite1 (0 < ew)
            have hab := hmul1 _ _ ha hb; have habc := hmul1 _ _ hab hc
            clear * - hle_u hle_v hle_w hN_B hbase_V ha hb hc hab habc; omega
          by_cases hgood : u < v ∧ v < N ∧ ew ≠ 0
          · have hce0 : condE.eval tc.regs tc.mem = 0 := by
              simp only [condE, RExpr.eval, htc_8, htc_9, htc_1, htc_r10, hgood.1, hgood.2.1,
                show 0 < ew by omega, ↓reduceIte, mul_one, one_ne_zero]
            have hpd : (BImp.ifNz condE (.assign 4 (.const 0)) .skip).Run tc tc 30 V M :=
              (BImp.Run.ifNz_false hce0 hcm (BImp.Run.skip tc V M)).mono (by simp only [condE, RExpr.steps]; omega) le_rfl le_rfl
            refine ⟨tc, (hpa.seq (hpb.seq (hpc.seq (hpd.seq (BImp.Run.skip tc V M))))).mono (by omega) le_rfl le_rfl,
              ⟨htc_out.trans (htb_out.trans (hta_out.trans ho)), htc_mem.trans (htb_mem.trans (hta_mem.trans hm)),
               by simp [ImpState.setReg, htc_o 0 (by decide), htb_o 0 (by decide), hta_o 0 (by decide), h0],
               by simp [ImpState.setReg, htc_1],
               by simp [ImpState.setReg, htc_o 2 (by decide), htb_o 2 (by decide), hta_o 2 (by decide), h2],
               by simp [ImpState.setReg, htc_o 3 (by decide), htb_o 3 (by decide), hta_o 3 (by decide), h3],
               by simp [ImpState.setReg, htc_o 13 (by decide), htb_o 13 (by decide), hta_o 13 (by decide), h13],
               by simp [ImpState.setReg, htc_o 14 (by decide), htb_o 14 (by decide), hta_o 14 (by decide), h14],
               by simp [ImpState.setReg, htc_o 6 (by decide), htb_o 6 (by decide), hta_o 6 (by decide), h6],
               by simp only [ImpState.setReg, Function.update_of_ne (by decide : (4 : Fin 16) ≠ 6),
                    htc_o 4 (by decide), htb_o 4 (by decide), hta_o 4 (by decide), h4, okEPref,
                    List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
                  change (if (List.range k).all _ = true then 1 else 0) =
                    if ((List.range k).all _ && decide (u < v ∧ v < N ∧ ew ≠ 0)) = true then 1 else 0
                  simp [hgood]⟩⟩
          · have hce1 : condE.eval tc.regs tc.mem ≠ 0 := by
              simp only [condE, RExpr.eval, htc_8, htc_9, htc_1, htc_r10]
              by_cases a : u < v <;> by_cases b : v < N <;> by_cases c : 0 < ew <;> simp [a, b, c] at hgood ⊢ <;> omega
            obtain ⟨td, htd_eq, htd_out, htd_mem, htd_r4, htd_o⟩ := exists_setReg tc 4 0
            have hpd : (BImp.ifNz condE (.assign 4 (.const 0)) .skip).Run tc td 30 V M :=
              (BImp.Run.ifNz_true hce1 hcm (imp_assign_step htd_eq (by simp [RExpr.eval]) (by simp only [RExpr.maxVal]; omega))).mono
                (by simp only [condE, RExpr.steps]; omega) le_rfl le_rfl
            refine ⟨td, (hpa.seq (hpb.seq (hpc.seq (hpd.seq (BImp.Run.skip td V M))))).mono (by omega) le_rfl le_rfl,
              ⟨htd_out.trans (htc_out.trans (htb_out.trans (hta_out.trans ho))),
               htd_mem.trans (htc_mem.trans (htb_mem.trans (hta_mem.trans hm))),
               by simp [ImpState.setReg, htd_o 0 (by decide), htc_o 0 (by decide), htb_o 0 (by decide), hta_o 0 (by decide), h0],
               by simp [ImpState.setReg, htd_o 1 (by decide), htc_1],
               by simp [ImpState.setReg, htd_o 2 (by decide), htc_o 2 (by decide), htb_o 2 (by decide), hta_o 2 (by decide), h2],
               by simp [ImpState.setReg, htd_o 3 (by decide), htc_o 3 (by decide), htb_o 3 (by decide), hta_o 3 (by decide), h3],
               by simp [ImpState.setReg, htd_o 13 (by decide), htc_o 13 (by decide), htb_o 13 (by decide), hta_o 13 (by decide), h13],
               by simp [ImpState.setReg, htd_o 14 (by decide), htc_o 14 (by decide), htb_o 14 (by decide), hta_o 14 (by decide), h14],
               by simp [ImpState.setReg, htd_o 6 (by decide), htc_o 6 (by decide), htb_o 6 (by decide), hta_o 6 (by decide), h6],
               by simp only [ImpState.setReg, Function.update_of_ne (by decide : (4 : Fin 16) ≠ 6), htd_r4, okEPref,
                    List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
                  change 0 = if ((List.range k).all _ && decide (u < v ∧ v < N ∧ ew ≠ 0)) = true then 1 else 0
                  simp [hgood]⟩⟩)
      obtain ⟨s7, ⟨hs7_out, hs7_mem, hs7_r0, hs7_r1, hs7_r2, hs7_r3, hs7_r13, hs7_r14, _, hs7_r4⟩, hs7_run⟩ := hfl_okE
      have hc2_max : (RExpr.reg 4).maxVal s7.regs s7.mem ≤ V := by
        simp only [RExpr.maxVal, RExpr.eval, hs7_r4]; split_ifs <;> omega
      by_cases hokE : okEPref E = true
      · rw [if_pos hokE] at hs7_r4
        have hokE_all : ∀ k < E, xs[5 + 2 * N + 3 * k]?.getD 0 < N ∧ xs[5 + 2 * N + 3 * k + 1]?.getD 0 < N := fun k hk => by
          have := (List.all_eq_true.mp hokE) k (List.mem_range.mpr hk)
          simp only [decide_eq_true_eq] at this; exact ⟨by omega, this.2.1⟩
        -- Phase 2.2: match check loop
        obtain ⟨s8, hs8_run, hs8_out, hs8_mem, hs8_r0, hs8_r2, hs8_r3, hs8_r13, hs8_r4⟩ :=
          crossPairMatchLoop_run (xs := xs) (s := s7) (N := N) (E := E) (C := C) (B := 2 ^ L) (V := V) (M := M)
            hshape hxs_le (by omega) hokE_all hs7_r0 hs7_r2 hs7_r3 hs7_r4 (fun j hj => by rw [hs7_mem]; exact hmem3 j hj)
        rw [hs7_r13] at hs8_r13
        obtain ⟨s9, hs9_eq, hs9_out, hs9_mem, hs9_r14, hs9_o⟩ := exists_setReg s8 14 0
        have hp9 : (BImp.assign 14 (.const 0)).Run s8 s9 10 V M :=
          (imp_assign_step hs9_eq (by simp [RExpr.eval]) (by simp only [RExpr.maxVal]; omega)).mono
            (by simp [RExpr.steps]) le_rfl le_rfl
        obtain ⟨s10, hs10_eq, hs10_out, hs10_mem, hs10_r1, hs10_o⟩ := exists_setReg s9 1 N
        have hp10 : (BImp.assign 1 (.load (.const 0))).Run s9 s10 10 V M :=
          (imp_assign_step hs10_eq (by simp [RExpr.eval, hs9_mem, hs8_mem, hs7_mem, hmem3 0 h0lt, hN_eq])
            (by simp only [RExpr.maxVal, RExpr.eval, hs9_mem, hs8_mem, hs7_mem, hmem3 0 h0lt, hN_eq, max_le_iff]; omega)).mono
            (by simp [RExpr.steps]) le_rfl le_rfl
        -- Phase 2.3: count `nTri` (`r5`), `M` (`r11`), compute `W_tot` (`r12`)
        obtain ⟨s11, hs11_eq, hs11_out, hs11_mem, hs11_r5, hs11_o⟩ := exists_setReg s10 5 0
        have hp11 : (BImp.assign 5 (.const 0)).Run s10 s11 10 V M :=
          (imp_assign_step hs11_eq (by simp [RExpr.eval]) (by simp only [RExpr.maxVal]; omega)).mono
            (by simp [RExpr.steps]) le_rfl le_rfl
        obtain ⟨s12, hs12_eq, hs12_out, hs12_mem, hs12_r11, hs12_o⟩ := exists_setReg s11 11 0
        have hp12 : (BImp.assign 11 (.const 0)).Run s11 s12 10 V M :=
          (imp_assign_step hs12_eq (by simp [RExpr.eval]) (by simp only [RExpr.maxVal]; omega)).mono
            (by simp [RExpr.steps]) le_rfl le_rfl
        have h2lt : 2 < xs.length := by omega
        have hx2_le : xs[2]'h2lt ≤ 2 ^ L := hxs_le _ (List.getElem_mem h2lt)
        have hx2_eq : xs[2]'h2lt = xs[2]?.getD 0 := by simp [List.getElem?_eq_getElem h2lt]
        obtain ⟨s13, hs13_eq, hs13_out, hs13_mem, hs13_r12, hs13_o⟩ := exists_setReg s12 12 (1 + xs[2]?.getD 0 / 2)
        have hp13 : (BImp.assign 12 (.add (.const 1) (.div (.load (.const 2)) (.const 2)))).Run s12 s13 15 V M :=
          (imp_assign_step hs13_eq (by simp [RExpr.eval, hs12_mem, hs11_mem, hs10_mem, hs9_mem, hs8_mem, hs7_mem, hmem3 2 h2lt, hx2_eq])
            (by simp only [RExpr.maxVal, RExpr.eval, hs12_mem, hs11_mem, hs10_mem, hs9_mem, hs8_mem, hs7_mem, hmem3 2 h2lt, hx2_eq, max_le_iff]; omega)).mono
            (by simp [RExpr.steps]) le_rfl le_rfl
        let isH : RExpr := .mul (.eq (.reg 9) (.reg 15))
          (.add (.eq (.add (.reg 8) (.const 10)) (.reg 10)) (.eq (.add (.reg 10) (.const 10)) (.reg 8)))
        let isV : RExpr := .mul (.eq (.reg 8) (.reg 10))
          (.add (.eq (.add (.reg 9) (.const 10)) (.reg 15)) (.eq (.add (.reg 15) (.const 10)) (.reg 9)))
        set cntBody : BImp := bSeq [
          .assign 12 (.add (.reg 12) (.div (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 2))) (.const 2))),
          loadEdgeEndsBImp 6,
          .ifNz isH (.assign 11 (.add (.reg 11) (.const 1)))
            (.ifNz isV .skip (.assign 5 (.add (.reg 5) (.const 1))))]
        let cnt0 (k : ℕ) : ℕ := ((List.range k).filter fun m => crossEdgeKind xs C (5 + 2 * N) m == 0).length
        let cnt1 (k : ℕ) : ℕ := ((List.range k).filter fun m => crossEdgeKind xs C (5 + 2 * N) m == 1).length
        have hfl_cnt := BImp.Run.forLoop (i := 6) (limReg := 7) (lim := .reg 2) (body := cntBody)
          (s := s13) (N := E) (K := 340) (V := V) (M := M)
          (fun k sk => sk.out = st.out ∧ sk.mem = s3.mem ∧
            sk.regs 0 = 5 + 2 * N ∧ sk.regs 1 = N ∧ sk.regs 2 = E ∧ sk.regs 3 = C ∧
            sk.regs 4 = s8.regs 4 ∧ sk.regs 13 = xs.length ∧ sk.regs 14 = 0 ∧ sk.regs 6 = k ∧
            sk.regs 5 = cnt0 k ∧ sk.regs 11 = cnt1 k ∧ sk.regs 12 = crossW xs (5 + 2 * N) k)
          (by simp [RExpr.eval, hs13_o 2 (by decide), hs12_o 2 (by decide), hs11_o 2 (by decide), hs10_o 2 (by decide), hs9_o 2 (by decide), hs8_r2])
          (by simp [RExpr.maxVal, hs13_o 2 (by decide), hs12_o 2 (by decide), hs11_o 2 (by decide), hs10_o 2 (by decide), hs9_o 2 (by decide), hs8_r2]; omega)
          (by omega)
          (by refine ⟨hs13_out.trans (hs12_out.trans (hs11_out.trans (hs10_out.trans (hs9_out.trans (hs8_out.trans hs7_out))))),
                hs13_mem.trans (hs12_mem.trans (hs11_mem.trans (hs10_mem.trans (hs9_mem.trans (hs8_mem.trans hs7_mem))))),
                by simp [ImpState.setReg, hs13_o 0 (by decide), hs12_o 0 (by decide), hs11_o 0 (by decide), hs10_o 0 (by decide), hs9_o 0 (by decide), hs8_r0],
                by simp [ImpState.setReg, hs13_o 1 (by decide), hs12_o 1 (by decide), hs11_o 1 (by decide), hs10_r1],
                by simp [ImpState.setReg, hs13_o 2 (by decide), hs12_o 2 (by decide), hs11_o 2 (by decide), hs10_o 2 (by decide), hs9_o 2 (by decide), hs8_r2],
                by simp [ImpState.setReg, hs13_o 3 (by decide), hs12_o 3 (by decide), hs11_o 3 (by decide), hs10_o 3 (by decide), hs9_o 3 (by decide), hs8_r3],
                by simp [ImpState.setReg, hs13_o 4 (by decide), hs12_o 4 (by decide), hs11_o 4 (by decide), hs10_o 4 (by decide), hs9_o 4 (by decide)],
                by simp [ImpState.setReg, hs13_o 13 (by decide), hs12_o 13 (by decide), hs11_o 13 (by decide), hs10_o 13 (by decide), hs9_o 13 (by decide), hs8_r13],
                by simp [ImpState.setReg, hs13_o 14 (by decide), hs12_o 14 (by decide), hs11_o 14 (by decide), hs10_o 14 (by decide), hs9_r14],
                by simp [ImpState.setReg],
                by simp [ImpState.setReg, hs13_o 5 (by decide), hs12_o 5 (by decide), hs11_r5, cnt0],
                by simp [ImpState.setReg, hs13_o 11 (by decide), hs12_r11, cnt1],
                by simp [ImpState.setReg, hs13_r12, crossW]⟩)
          (fun k hk sk ⟨ho, hm, h0, h1, h2, h3, h4, h13, h14, h6, h5k, h11k, h12k⟩ => by
            have hb2 : 5 + 2 * N + 3 * k + 2 < xs.length := by omega
            have hwk_le : xs[5 + 2 * N + 3 * k + 2]'hb2 ≤ 2 ^ L := hxs_le _ (List.getElem_mem hb2)
            have hwk_eq : xs[5 + 2 * N + 3 * k + 2]'hb2 = xs[5 + 2 * N + 3 * k + 2]?.getD 0 := by simp [List.getElem?_eq_getElem hb2]
            have hW_le : crossW xs (5 + 2 * N) (k + 1) ≤ 1 + (L + 1) * 2 ^ L := by
              have h1 := crossW_le xs (5 + 2 * N) (k + 1) (2 ^ L) hxs_le
              have h2 : k + 1 + 1 ≤ L + 1 := by omega
              have h3 : (k + 1 + 1) * 2 ^ L ≤ (L + 1) * 2 ^ L := Nat.mul_le_mul_right _ h2
              omega
            have hW_V : crossW xs (5 + 2 * N) (k + 1) + 50 ≤ V := by
              have := hdimer_le_V 0 (crossW xs (5 + 2 * N) (k + 1)) (by omega) hW_le; omega
            obtain ⟨ta, hta_eq, hta_out, hta_mem, hta_r12, hta_o⟩ := exists_setReg sk 12 (crossW xs (5 + 2 * N) (k + 1))
            have hpa : (BImp.assign 12 (.add (.reg 12) (.div (.load (.add (.add (.reg 0) (.mul (.const 3) (.reg 6))) (.const 2))) (.const 2)))).Run sk ta 25 V M :=
              (imp_assign_step hta_eq (by simp [RExpr.eval, h12k, h0, h6, hm, hmem3 _ hb2, hwk_eq, crossW])
                (by simp only [RExpr.maxVal, RExpr.eval, h12k, h0, h6, hm, hmem3 _ hb2, hwk_eq, max_le_iff]
                    have hcw : crossW xs (5 + 2 * N) (k + 1) = crossW xs (5 + 2 * N) k + xs[5 + 2 * N + 3 * k + 2]?.getD 0 / 2 := rfl
                    clear * - hcw hW_V hwk_le hwk_eq hbase_V hshape hk hlen; omega)).mono (by simp [RExpr.steps]) le_rfl le_rfl
            obtain ⟨huN, hvN⟩ := hokE_all k hk
            obtain ⟨tb, hpb, htb_out, htb_mem, htb8, htb9, htb10, htb15, htb_o⟩ :=
              loadEdgeEndsBImp_run (rIdx := 6) (by decide) (by decide) (by decide) (by decide)
                (xs := xs) (s := ta) (N := N) (E := E) (C := C) (k := k) (B := 2 ^ L) (V := V) (M := M)
                hshape hk hxs_le (by omega) huN hvN
                (by rw [hta_o 0 (by decide), h0]) (by rw [hta_o 3 (by decide), h3]) (by rw [hta_o 6 (by decide), h6])
                (fun j hj => by rw [hta_mem, hm]; exact hmem3 j hj)
            set u := xs[5 + 2 * N + 3 * k]?.getD 0; set v := xs[5 + 2 * N + 3 * k + 1]?.getD 0
            set xu := shiftDecZNat C (xs[5 + 2 * u]?.getD 0); set yu := shiftDecZNat C (xs[5 + 2 * u + 1]?.getD 0)
            set xv := shiftDecZNat C (xs[5 + 2 * v]?.getD 0); set yv := shiftDecZNat C (xs[5 + 2 * v + 1]?.getD 0)
            have hcl : xu + yu + xv + yv + 30 ≤ V := by
              have huN' : u < N := huN; have hvN' : v < N := hvN
              have h1 : xu ≤ C + 2 ^ L := shiftDecZNat_getD_le xs C (2 ^ L) _ (by clear * - hshape huN'; omega) hxs_le
              have h2 : yu ≤ C + 2 ^ L := shiftDecZNat_getD_le xs C (2 ^ L) _ (by clear * - hshape huN'; omega) hxs_le
              have h3 : xv ≤ C + 2 ^ L := shiftDecZNat_getD_le xs C (2 ^ L) _ (by clear * - hshape hvN'; omega) hxs_le
              have h4 : yv ≤ C + 2 ^ L := shiftDecZNat_getD_le xs C (2 ^ L) _ (by clear * - hshape hvN'; omega) hxs_le
              omega
            obtain ⟨hHm, hVm, _, hH_iff, hV_iff⟩ := crossHV_eval_max htb8 htb9 htb10 htb15 hcl
            have hcnt0_le : cnt0 k ≤ k := by simpa [cnt0] using List.length_filter_le _ (List.range k)
            have hcnt1_le : cnt1 k ≤ k := by simpa [cnt1] using List.length_filter_le _ (List.range k)
            have htb_5 : tb.regs 5 = cnt0 k := by rw [htb_o 5 (by decide) (by decide) (by decide) (by decide), hta_o 5 (by decide), h5k]
            have htb_11 : tb.regs 11 = cnt1 k := by rw [htb_o 11 (by decide) (by decide) (by decide) (by decide), hta_o 11 (by decide), h11k]
            by_cases hH : yu = yv ∧ (xu + 10 = xv ∨ xv + 10 = xu)
            · have hk1 : crossEdgeKind xs C (5 + 2 * N) k = 1 := by unfold crossEdgeKind; dsimp only; rw [if_pos hH]
              obtain ⟨tc, htc_eq, htc_out, htc_mem, htc_r11, htc_o⟩ := exists_setReg tb 11 (cnt1 k + 1)
              have hpc : (BImp.ifNz isH (.assign 11 (.add (.reg 11) (.const 1)))
                  (.ifNz isV .skip (.assign 5 (.add (.reg 5) (.const 1))))).Run tb tc 45 V M :=
                (BImp.Run.ifNz_true (hH_iff.mpr hH) hHm
                  (imp_assign_step htc_eq (by simp [RExpr.eval, htb_11]) (by simp only [RExpr.maxVal, RExpr.eval, htb_11, max_le_iff]; omega))).mono
                  (by simp only [isH, RExpr.steps]; omega) le_rfl le_rfl
              refine ⟨tc, (hpa.seq (hpb.seq (hpc.seq (BImp.Run.skip tc V M)))).mono (by omega) le_rfl le_rfl,
                ⟨htc_out.trans (htb_out.trans (hta_out.trans ho)), htc_mem.trans (htb_mem.trans (hta_mem.trans hm)),
                 by simp [ImpState.setReg, htc_o 0 (by decide), htb_o 0 (by decide) (by decide) (by decide) (by decide), hta_o 0 (by decide), h0],
                 by simp [ImpState.setReg, htc_o 1 (by decide), htb_o 1 (by decide) (by decide) (by decide) (by decide), hta_o 1 (by decide), h1],
                 by simp [ImpState.setReg, htc_o 2 (by decide), htb_o 2 (by decide) (by decide) (by decide) (by decide), hta_o 2 (by decide), h2],
                 by simp [ImpState.setReg, htc_o 3 (by decide), htb_o 3 (by decide) (by decide) (by decide) (by decide), hta_o 3 (by decide), h3],
                 by simp [ImpState.setReg, htc_o 4 (by decide), htb_o 4 (by decide) (by decide) (by decide) (by decide), hta_o 4 (by decide), h4],
                 by simp [ImpState.setReg, htc_o 13 (by decide), htb_o 13 (by decide) (by decide) (by decide) (by decide), hta_o 13 (by decide), h13],
                 by simp [ImpState.setReg, htc_o 14 (by decide), htb_o 14 (by decide) (by decide) (by decide) (by decide), hta_o 14 (by decide), h14],
                 by simp [ImpState.setReg, htc_o 6 (by decide), htb_o 6 (by decide) (by decide) (by decide) (by decide), hta_o 6 (by decide), h6],
                 by simp [ImpState.setReg, htc_o 5 (by decide), htb_5, cnt0, List.range_succ, List.filter_append, hk1],
                 by simp [ImpState.setReg, htc_r11, cnt1, List.range_succ, List.filter_append, hk1],
                 by simp [ImpState.setReg, htc_o 12 (by decide), htb_o 12 (by decide) (by decide) (by decide) (by decide), hta_r12]⟩⟩
            · have hH0 : isH.eval tb.regs tb.mem = 0 := by by_contra hne; exact hH (hH_iff.mp hne)
              by_cases hV : xu = xv ∧ (yu + 10 = yv ∨ yv + 10 = yu)
              · have hk2 : crossEdgeKind xs C (5 + 2 * N) k = 2 := by unfold crossEdgeKind; dsimp only; rw [if_neg hH, if_pos hV]
                have hpc : (BImp.ifNz isH (.assign 11 (.add (.reg 11) (.const 1)))
                    (.ifNz isV .skip (.assign 5 (.add (.reg 5) (.const 1))))).Run tb tb 45 V M :=
                  (BImp.Run.ifNz_false hH0 hHm
                    (BImp.Run.ifNz_true (hV_iff.mpr hV) hVm (BImp.Run.skip tb V M))).mono
                    (by simp only [isH, isV, RExpr.steps]; omega) le_rfl le_rfl
                refine ⟨tb, (hpa.seq (hpb.seq (hpc.seq (BImp.Run.skip tb V M)))).mono (by omega) le_rfl le_rfl,
                  ⟨htb_out.trans (hta_out.trans ho), htb_mem.trans (hta_mem.trans hm),
                   by simp [ImpState.setReg, htb_o 0 (by decide) (by decide) (by decide) (by decide), hta_o 0 (by decide), h0],
                   by simp [ImpState.setReg, htb_o 1 (by decide) (by decide) (by decide) (by decide), hta_o 1 (by decide), h1],
                   by simp [ImpState.setReg, htb_o 2 (by decide) (by decide) (by decide) (by decide), hta_o 2 (by decide), h2],
                   by simp [ImpState.setReg, htb_o 3 (by decide) (by decide) (by decide) (by decide), hta_o 3 (by decide), h3],
                   by simp [ImpState.setReg, htb_o 4 (by decide) (by decide) (by decide) (by decide), hta_o 4 (by decide), h4],
                   by simp [ImpState.setReg, htb_o 13 (by decide) (by decide) (by decide) (by decide), hta_o 13 (by decide), h13],
                   by simp [ImpState.setReg, htb_o 14 (by decide) (by decide) (by decide) (by decide), hta_o 14 (by decide), h14],
                   by simp [ImpState.setReg, htb_o 6 (by decide) (by decide) (by decide) (by decide), hta_o 6 (by decide), h6],
                   by simp [ImpState.setReg, htb_5, cnt0, List.range_succ, List.filter_append, hk2],
                   by simp [ImpState.setReg, htb_11, cnt1, List.range_succ, List.filter_append, hk2],
                   by simp [ImpState.setReg, htb_o 12 (by decide) (by decide) (by decide) (by decide), hta_r12]⟩⟩
              · have hk0 : crossEdgeKind xs C (5 + 2 * N) k = 0 := by unfold crossEdgeKind; dsimp only; rw [if_neg hH, if_neg hV]
                have hV0 : isV.eval tb.regs tb.mem = 0 := by by_contra hne; exact hV (hV_iff.mp hne)
                obtain ⟨tc, htc_eq, htc_out, htc_mem, htc_r5, htc_o⟩ := exists_setReg tb 5 (cnt0 k + 1)
                have hpc : (BImp.ifNz isH (.assign 11 (.add (.reg 11) (.const 1)))
                    (.ifNz isV .skip (.assign 5 (.add (.reg 5) (.const 1))))).Run tb tc 45 V M :=
                  (BImp.Run.ifNz_false hH0 hHm
                    (BImp.Run.ifNz_false hV0 hVm
                      (imp_assign_step htc_eq (by simp [RExpr.eval, htb_5]) (by simp only [RExpr.maxVal, RExpr.eval, htb_5, max_le_iff]; omega)))).mono
                    (by simp only [isH, isV, RExpr.steps]; omega) le_rfl le_rfl
                refine ⟨tc, (hpa.seq (hpb.seq (hpc.seq (BImp.Run.skip tc V M)))).mono (by omega) le_rfl le_rfl,
                  ⟨htc_out.trans (htb_out.trans (hta_out.trans ho)), htc_mem.trans (htb_mem.trans (hta_mem.trans hm)),
                   by simp [ImpState.setReg, htc_o 0 (by decide), htb_o 0 (by decide) (by decide) (by decide) (by decide), hta_o 0 (by decide), h0],
                   by simp [ImpState.setReg, htc_o 1 (by decide), htb_o 1 (by decide) (by decide) (by decide) (by decide), hta_o 1 (by decide), h1],
                   by simp [ImpState.setReg, htc_o 2 (by decide), htb_o 2 (by decide) (by decide) (by decide) (by decide), hta_o 2 (by decide), h2],
                   by simp [ImpState.setReg, htc_o 3 (by decide), htb_o 3 (by decide) (by decide) (by decide) (by decide), hta_o 3 (by decide), h3],
                   by simp [ImpState.setReg, htc_o 4 (by decide), htb_o 4 (by decide) (by decide) (by decide) (by decide), hta_o 4 (by decide), h4],
                   by simp [ImpState.setReg, htc_o 13 (by decide), htb_o 13 (by decide) (by decide) (by decide) (by decide), hta_o 13 (by decide), h13],
                   by simp [ImpState.setReg, htc_o 14 (by decide), htb_o 14 (by decide) (by decide) (by decide) (by decide), hta_o 14 (by decide), h14],
                   by simp [ImpState.setReg, htc_o 6 (by decide), htb_o 6 (by decide) (by decide) (by decide) (by decide), hta_o 6 (by decide), h6],
                   by simp [ImpState.setReg, htc_r5, cnt0, List.range_succ, List.filter_append, hk0],
                   by simp [ImpState.setReg, htc_o 11 (by decide), htb_11, cnt1, List.range_succ, List.filter_append, hk0],
                   by simp [ImpState.setReg, htc_o 12 (by decide), htb_o 12 (by decide) (by decide) (by decide) (by decide), hta_r12]⟩⟩)
        obtain ⟨s14, ⟨hs14_out, hs14_mem, hs14_r0, hs14_r1, hs14_r2, hs14_r3, hs14_r4, hs14_r13, hs14_r14, _, hs14_r5, hs14_r11, hs14_r12⟩, hs14_run⟩ := hfl_cnt
        set nTri := cnt0 E; set M_c := cnt1 E; set W_tot := crossW xs (5 + 2 * N) E
        have hnTri_le : nTri ≤ E := by simpa [nTri, cnt0] using List.length_filter_le _ (List.range E)
        have hMc_le : M_c ≤ E := by simpa [M_c, cnt1] using List.length_filter_le _ (List.range E)
        have hW_le : W_tot ≤ 1 + (L + 1) * 2 ^ L := by
          have h1 := crossW_le xs (5 + 2 * N) E (2 ^ L) hxs_le
          have h2 : (E + 1) * 2 ^ L ≤ (L + 1) * 2 ^ L := Nat.mul_le_mul_right _ (by omega)
          omega
        have hW_pos : 1 ≤ W_tot := crossW_pos xs (5 + 2 * N) E
        have hc_cnt_max : (RExpr.eq (.add (.reg 5) (.mul (.const 2) (.reg 11))) (.reg 2)).maxVal s14.regs s14.mem ≤ V := by
          simp only [RExpr.maxVal, RExpr.eval, hs14_r5, hs14_r11, hs14_r2, max_le_iff]; omega
        -- Check `nTri + 2 * M_c = E`
        have hstep_cnt_chk : ∃ s15 : ImpState,
            (BImp.ifNz (.eq (.add (.reg 5) (.mul (.const 2) (.reg 11))) (.reg 2)) .skip (.assign 4 (.const 0))).Run s14 s15 15 V M ∧
            s15.out = st.out ∧ s15.mem = s3.mem ∧
            s15.regs 0 = 5 + 2 * N ∧ s15.regs 1 = N ∧ s15.regs 2 = E ∧ s15.regs 3 = C ∧
            s15.regs 5 = nTri ∧ s15.regs 11 = M_c ∧ s15.regs 12 = W_tot ∧
            s15.regs 13 = xs.length ∧ s15.regs 14 = 0 ∧
            s15.regs 4 = if (s8.regs 4 = 1 ∧ nTri + 2 * M_c = E) then 1 else 0 := by
          by_cases hsum : nTri + 2 * M_c = E
          · refine ⟨s14, (BImp.Run.ifNz_true (by simp [RExpr.eval, hs14_r5, hs14_r11, hs14_r2, hsum]) hc_cnt_max (BImp.Run.skip s14 V M)).mono
                (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
              hs14_out, hs14_mem, hs14_r0, hs14_r1, hs14_r2, hs14_r3, hs14_r5, hs14_r11, hs14_r12, hs14_r13, hs14_r14, ?_⟩
            rw [hs14_r4, hs8_r4]; split_ifs <;> simp_all
          · obtain ⟨s15, hs15_eq, hs15_out, hs15_mem, hs15_r4, hs15_o⟩ := exists_setReg s14 4 0
            refine ⟨s15, (BImp.Run.ifNz_false (by simp [RExpr.eval, hs14_r5, hs14_r11, hs14_r2, hsum]) hc_cnt_max
                (imp_assign_step hs15_eq (by simp [RExpr.eval]) (by simp only [RExpr.maxVal]; omega))).mono
                (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
              hs15_out.trans hs14_out, hs15_mem.trans hs14_mem,
              by rw [hs15_o 0 (by decide), hs14_r0], by rw [hs15_o 1 (by decide), hs14_r1],
              by rw [hs15_o 2 (by decide), hs14_r2], by rw [hs15_o 3 (by decide), hs14_r3],
              by rw [hs15_o 5 (by decide), hs14_r5], by rw [hs15_o 11 (by decide), hs14_r11],
              by rw [hs15_o 12 (by decide), hs14_r12], by rw [hs15_o 13 (by decide), hs14_r13],
              by rw [hs15_o 14 (by decide), hs14_r14], by simp [hs15_r4, hsum]⟩
        obtain ⟨s15, hs15_run, hs15_out, hs15_mem, hs15_r0, hs15_r1, hs15_r2, hs15_r3, hs15_r5, hs15_r11, hs15_r12, hs15_r13, hs15_r14, hs15_r4⟩ := hstep_cnt_chk
        have hc3_max : (RExpr.reg 4).maxVal s15.regs s15.mem ≤ V := by
          simp only [RExpr.maxVal, RExpr.eval, hs15_r4]; split_ifs <;> omega
        let okMatchB : Bool := (List.range E).all fun k =>
          if crossEdgeKind xs C (5 + 2 * N) k = 1 then
            let u := xs[5 + 2 * N + 3 * k]?.getD 0
            let v := xs[5 + 2 * N + 3 * k + 1]?.getD 0
            let xu := shiftDecZNat C (xs[5 + 2 * u]?.getD 0)
            let yu := shiftDecZNat C (xs[5 + 2 * u + 1]?.getD 0)
            let xv := shiftDecZNat C (xs[5 + 2 * v]?.getD 0)
            decide (crossFindVLoop xs C (5 + 2 * N) E ((if xu < xv then xu else xv) + 5) yu E < E)
          else true
        have hs8_r4' : s8.regs 4 = if okMatchB then 1 else 0 := hs8_r4
        by_cases hvalid : okMatchB = true ∧ nTri + 2 * M_c = E
        · have hs15_r4_1 : s15.regs 4 = 1 := by rw [hs15_r4, hs8_r4', if_pos hvalid.1, if_pos ⟨rfl, hvalid.2⟩]
          -- Phase 3: compute `s0`, emit header (9 words), sites (2*N), triEdges (3*nTri), crossPairs (8*M_c)
          set s0_val := dimerS0 M_c W_tot
          have hs0_V : s0_val + M_c + W_tot + 1000 * 2 ^ L + 1000 * L + 1000 ≤ V :=
            hdimer_le_V M_c W_tot (by omega) hW_le
          have hp_s0 := dimerS0BImp_run (rE := 11) (rW := 12) (rOut := 8) (rTmp := 9)
            (s := s15) (E := M_c) (W := W_tot) (V := V) (M := M) (by decide) (by decide)
            hs15_r11 hs15_r12 hW_pos (by omega)
          set s16 := (s15.setReg 9 (100 * (M_c + 1) * W_tot * W_tot + 1)).setReg 8 s0_val
          have hmem16 : ∀ j (hj : j < xs.length), memRead s16.mem j = xs[j] := fun j hj => by
            dsimp only [s16, ImpState.setReg]; rw [hs15_mem]; exact hmem3 j hj
          have hhdr_vals : [N, E, xs[2]?.getD 0, xs[3]?.getD 0, xs[4]?.getD 0, C, s0_val, nTri, M_c].length = 9 := rfl
          have h3lt : 3 < xs.length := by omega
          have h4lt : 4 < xs.length := by omega
          have hx3_eq : xs[3]'h3lt = xs[3]?.getD 0 := by simp [List.getElem?_eq_getElem h3lt]
          have hx4_eq : xs[4]'h4lt = xs[4]?.getD 0 := by simp [List.getElem?_eq_getElem h4lt]
          have hx3_le : xs[3]'h3lt ≤ 2 ^ L := hxs_le _ (List.getElem_mem h3lt)
          have hx4_le : xs[4]'h4lt ≤ 2 ^ L := hxs_le _ (List.getElem_mem h4lt)
          -- Push 9-word header
          have hs16_reg : ∀ r, r ≠ 8 → r ≠ 9 → s16.regs r = s15.regs r := fun r h8 h9 => by
            simp only [s16, ImpState.setReg, Function.update_of_ne h8, Function.update_of_ne h9]
          obtain ⟨h1s, hp_h1, ho_h1, h14_h1, hi_h1, hm_h1, hmo_h1⟩ := exists_pushOut (e := .reg 1)
            (s := s16) (base := xs.length) (len := 0) (val := N) (V := V) (M := M)
            (by rw [hs16_reg 13 (by decide) (by decide), hs15_r13]) (by rw [hs16_reg 14 (by decide) (by decide), hs15_r14])
            (by simp [RExpr.eval, hs16_reg 1 (by decide) (by decide), hs15_r1])
            (by simp [RExpr.maxVal, hs16_reg 1 (by decide) (by decide), hs15_r1]; clear * - hN_B hbase_V; omega)
            (by clear * - hlen hbase_V; omega) (by clear * - hlen hM_eq; omega)
          have hh1_r13 : h1s.regs 13 = xs.length := by rw [hi_h1 13 (by decide), hs16_reg 13 (by decide) (by decide), hs15_r13]
          have hh1_r2 : h1s.regs 2 = E := by rw [hi_h1 2 (by decide), hs16_reg 2 (by decide) (by decide), hs15_r2]
          obtain ⟨h2s, hp_h2, ho_h2, h14_h2, hi_h2, hm_h2, hmo_h2⟩ := exists_pushOut (e := .reg 2)
            (s := h1s) (base := xs.length) (len := 1) (val := E) (V := V) (M := M)
            hh1_r13 h14_h1 (by simp [RExpr.eval, hh1_r2]) (by simp [RExpr.maxVal, hh1_r2]; clear * - hE_B hbase_V; omega)
            (by clear * - hlen hbase_V; omega) (by clear * - hlen hM_eq; omega)
          have hh2_r13 : h2s.regs 13 = xs.length := by rw [hi_h2 13 (by decide), hh1_r13]
          have hh2_m2 : memRead h2s.mem 2 = xs[2]?.getD 0 := by
            rw [hmo_h2 2 (by clear * - h5; omega), hmo_h1 2 (by clear * - h5; omega), hmem16 2 h2lt, hx2_eq]
          obtain ⟨h3s, hp_h3, ho_h3, h14_h3, hi_h3, hm_h3, hmo_h3⟩ := exists_pushOut (e := .load (.const 2))
            (s := h2s) (base := xs.length) (len := 2) (val := xs[2]?.getD 0) (V := V) (M := M)
            hh2_r13 h14_h2 (by simp [RExpr.eval, hh2_m2])
            (by simp only [RExpr.maxVal, RExpr.eval, hh2_m2, max_le_iff]; clear * - hx2_eq hx2_le hbase_V; omega)
            (by clear * - hlen hbase_V; omega) (by clear * - hlen hM_eq; omega)
          have hh3_r13 : h3s.regs 13 = xs.length := by rw [hi_h3 13 (by decide), hh2_r13]
          have hh3_m3 : memRead h3s.mem 3 = xs[3]?.getD 0 := by
            rw [hmo_h3 3 (by clear * - h5; omega), hmo_h2 3 (by clear * - h5; omega), hmo_h1 3 (by clear * - h5; omega), hmem16 3 h3lt, hx3_eq]
          obtain ⟨h4s, hp_h4, ho_h4, h14_h4, hi_h4, hm_h4, hmo_h4⟩ := exists_pushOut (e := .load (.const 3))
            (s := h3s) (base := xs.length) (len := 3) (val := xs[3]?.getD 0) (V := V) (M := M)
            hh3_r13 h14_h3 (by simp [RExpr.eval, hh3_m3])
            (by simp only [RExpr.maxVal, RExpr.eval, hh3_m3, max_le_iff]; clear * - hx3_eq hx3_le hbase_V; omega)
            (by clear * - hlen hbase_V; omega) (by clear * - hlen hM_eq; omega)
          have hh4_r13 : h4s.regs 13 = xs.length := by rw [hi_h4 13 (by decide), hh3_r13]
          have hh4_m4 : memRead h4s.mem 4 = xs[4]?.getD 0 := by
            rw [hmo_h4 4 (by clear * - h5; omega), hmo_h3 4 (by clear * - h5; omega), hmo_h2 4 (by clear * - h5; omega), hmo_h1 4 (by clear * - h5; omega), hmem16 4 h4lt, hx4_eq]
          obtain ⟨h5s, hp_h5, ho_h5, h14_h5, hi_h5, hm_h5, hmo_h5⟩ := exists_pushOut (e := .load (.const 4))
            (s := h4s) (base := xs.length) (len := 4) (val := xs[4]?.getD 0) (V := V) (M := M)
            hh4_r13 h14_h4 (by simp [RExpr.eval, hh4_m4])
            (by simp only [RExpr.maxVal, RExpr.eval, hh4_m4, max_le_iff]; clear * - hx4_eq hx4_le hbase_V; omega)
            (by clear * - hlen hbase_V; omega) (by clear * - hlen hM_eq; omega)
          have hh5_r13 : h5s.regs 13 = xs.length := by rw [hi_h5 13 (by decide), hh4_r13]
          have hh5_r3 : h5s.regs 3 = C := by rw [hi_h5 3 (by decide), hi_h4 3 (by decide), hi_h3 3 (by decide), hi_h2 3 (by decide), hi_h1 3 (by decide), hs16_reg 3 (by decide) (by decide), hs15_r3]
          obtain ⟨h6s, hp_h6, ho_h6, h14_h6, hi_h6, hm_h6, hmo_h6⟩ := exists_pushOut (e := .reg 3)
            (s := h5s) (base := xs.length) (len := 5) (val := C) (V := V) (M := M)
            hh5_r13 h14_h5 (by simp [RExpr.eval, hh5_r3]) (by simp [RExpr.maxVal, hh5_r3]; clear * - hC_le hbase_V; omega)
            (by clear * - hlen hbase_V; omega) (by clear * - hlen hM_eq; omega)
          have hh6_r13 : h6s.regs 13 = xs.length := by rw [hi_h6 13 (by decide), hh5_r13]
          have hh6_r8 : h6s.regs 8 = s0_val := by rw [hi_h6 8 (by decide), hi_h5 8 (by decide), hi_h4 8 (by decide), hi_h3 8 (by decide), hi_h2 8 (by decide), hi_h1 8 (by decide)]; simp [s16, ImpState.setReg]
          obtain ⟨h7s, hp_h7, ho_h7, h14_h7, hi_h7, hm_h7, hmo_h7⟩ := exists_pushOut (e := .reg 8)
            (s := h6s) (base := xs.length) (len := 6) (val := s0_val) (V := V) (M := M)
            hh6_r13 h14_h6 (by simp [RExpr.eval, hh6_r8]) (by simp [RExpr.maxVal, hh6_r8]; clear * - hs0_V; omega)
            (by clear * - hlen hbase_V; omega) (by clear * - hlen hM_eq; omega)
          have hh7_r13 : h7s.regs 13 = xs.length := by rw [hi_h7 13 (by decide), hh6_r13]
          have hh7_r5 : h7s.regs 5 = nTri := by rw [hi_h7 5 (by decide), hi_h6 5 (by decide), hi_h5 5 (by decide), hi_h4 5 (by decide), hi_h3 5 (by decide), hi_h2 5 (by decide), hi_h1 5 (by decide), hs16_reg 5 (by decide) (by decide), hs15_r5]
          obtain ⟨h8s, hp_h8, ho_h8, h14_h8, hi_h8, hm_h8, hmo_h8⟩ := exists_pushOut (e := .reg 5)
            (s := h7s) (base := xs.length) (len := 7) (val := nTri) (V := V) (M := M)
            hh7_r13 h14_h7 (by simp [RExpr.eval, hh7_r5]) (by simp [RExpr.maxVal, hh7_r5]; clear * - hnTri_le hE_L hbase_V; omega)
            (by clear * - hlen hbase_V; omega) (by clear * - hlen hM_eq; omega)
          have hh8_r13 : h8s.regs 13 = xs.length := by rw [hi_h8 13 (by decide), hh7_r13]
          have hh8_r11 : h8s.regs 11 = M_c := by rw [hi_h8 11 (by decide), hi_h7 11 (by decide), hi_h6 11 (by decide), hi_h5 11 (by decide), hi_h4 11 (by decide), hi_h3 11 (by decide), hi_h2 11 (by decide), hi_h1 11 (by decide), hs16_reg 11 (by decide) (by decide), hs15_r11]
          obtain ⟨h9s, hp_h9, ho_h9, h14_h9, hi_h9, hm_h9, hmo_h9⟩ := exists_pushOut (e := .reg 11)
            (s := h8s) (base := xs.length) (len := 8) (val := M_c) (V := V) (M := M)
            hh8_r13 h14_h8 (by simp [RExpr.eval, hh8_r11]) (by simp [RExpr.maxVal, hh8_r11]; clear * - hMc_le hE_L hbase_V; omega)
            (by clear * - hlen hbase_V; omega) (by clear * - hlen hM_eq; omega)
          have hh9_reg : ∀ r ≠ (14 : Fin 16), h9s.regs r = s16.regs r := fun r hr => by
            rw [hi_h9 r hr, hi_h8 r hr, hi_h7 r hr, hi_h6 r hr, hi_h5 r hr, hi_h4 r hr, hi_h3 r hr, hi_h2 r hr, hi_h1 r hr]
          have hh9_lo : ∀ j (hj : j < xs.length), memRead h9s.mem j = xs[j] := fun j hj => by
            rw [hmo_h9 j (by clear * - hj; omega), hmo_h8 j (by clear * - hj; omega), hmo_h7 j (by clear * - hj; omega),
                hmo_h6 j (by clear * - hj; omega), hmo_h5 j (by clear * - hj; omega), hmo_h4 j (by clear * - hj; omega),
                hmo_h3 j (by clear * - hj; omega), hmo_h2 j (by clear * - hj; omega), hmo_h1 j (by clear * - hj; omega)]
            exact hmem16 j hj
          let hdrL : List ℕ := [N, E, xs[2]?.getD 0, xs[3]?.getD 0, xs[4]?.getD 0, C, s0_val, nTri, M_c]
          have hh9_hdr : ∀ j (hj : j < 9), memRead h9s.mem (xs.length + j) = hdrL[j]'hj := fun j hj => by
            interval_cases j
            · rw [hmo_h9 _ (by clear * -; omega), hmo_h8 _ (by clear * -; omega), hmo_h7 _ (by clear * -; omega),
                  hmo_h6 _ (by clear * -; omega), hmo_h5 _ (by clear * -; omega), hmo_h4 _ (by clear * -; omega),
                  hmo_h3 _ (by clear * -; omega), hmo_h2 _ (by clear * -; omega), hm_h1]; rfl
            · rw [hmo_h9 _ (by clear * -; omega), hmo_h8 _ (by clear * -; omega), hmo_h7 _ (by clear * -; omega),
                  hmo_h6 _ (by clear * -; omega), hmo_h5 _ (by clear * -; omega), hmo_h4 _ (by clear * -; omega),
                  hmo_h3 _ (by clear * -; omega), hm_h2]; rfl
            · rw [hmo_h9 _ (by clear * -; omega), hmo_h8 _ (by clear * -; omega), hmo_h7 _ (by clear * -; omega),
                  hmo_h6 _ (by clear * -; omega), hmo_h5 _ (by clear * -; omega), hmo_h4 _ (by clear * -; omega), hm_h3]; rfl
            · rw [hmo_h9 _ (by clear * -; omega), hmo_h8 _ (by clear * -; omega), hmo_h7 _ (by clear * -; omega),
                  hmo_h6 _ (by clear * -; omega), hmo_h5 _ (by clear * -; omega), hm_h4]; rfl
            · rw [hmo_h9 _ (by clear * -; omega), hmo_h8 _ (by clear * -; omega), hmo_h7 _ (by clear * -; omega),
                  hmo_h6 _ (by clear * -; omega), hm_h5]; rfl
            · rw [hmo_h9 _ (by clear * -; omega), hmo_h8 _ (by clear * -; omega), hmo_h7 _ (by clear * -; omega), hm_h6]; rfl
            · rw [hmo_h9 _ (by clear * -; omega), hmo_h8 _ (by clear * -; omega), hm_h7]; rfl
            · rw [hmo_h9 _ (by clear * -; omega), hm_h8]; rfl
            · rw [hm_h9]; rfl
          -- Emit `2*N` site words
          have hh9_r1 : h9s.regs 1 = N := by rw [hh9_reg 1 (by decide), hs16_reg 1 (by decide) (by decide), hs15_r1]
          have hfl_sites := BImp.Run.forLoop (i := 6) (limReg := 7) (lim := .mul (.const 2) (.reg 1))
            (body := pushOut (.load (.add (.const 5) (.reg 6)))) (s := h9s) (N := 2 * N) (K := 30) (V := V) (M := M)
            (fun t sk => sk.out = st.out ∧ sk.regs 0 = 5 + 2 * N ∧ sk.regs 2 = E ∧ sk.regs 3 = C ∧
              sk.regs 13 = xs.length ∧ sk.regs 14 = 9 + t ∧ sk.regs 6 = t ∧
              (∀ j (hj : j < xs.length), memRead sk.mem j = xs[j]) ∧
              (∀ j (hj : j < 9), memRead sk.mem (xs.length + j) = hdrL[j]'hj) ∧
              (∀ j (hj : j < t) (h5j : 5 + j < xs.length), memRead sk.mem (xs.length + 9 + j) = xs[5 + j]'h5j))
            (by simp [RExpr.eval, hh9_r1])
            (by simp only [RExpr.maxVal, RExpr.eval, hh9_r1, max_le_iff]; clear * - hN_B hbase_V; omega)
            (by clear * - hN_B hbase_V; omega)
            (by refine ⟨ho_h9.trans (ho_h8.trans (ho_h7.trans (ho_h6.trans (ho_h5.trans (ho_h4.trans (ho_h3.trans (ho_h2.trans (ho_h1.trans hs15_out)))))))),
                  by simp [ImpState.setReg, hh9_reg 0 (by decide), hs16_reg 0 (by decide) (by decide), hs15_r0],
                  by simp [ImpState.setReg, hh9_reg 2 (by decide), hs16_reg 2 (by decide) (by decide), hs15_r2],
                  by simp [ImpState.setReg, hh9_reg 3 (by decide), hs16_reg 3 (by decide) (by decide), hs15_r3],
                  by simp [ImpState.setReg, hh9_reg 13 (by decide), hs16_reg 13 (by decide) (by decide), hs15_r13],
                  by simp [ImpState.setReg, h14_h9], by simp [ImpState.setReg], hh9_lo, hh9_hdr, fun _ h _ => by clear * - h; omega⟩)
            (fun t ht sk ⟨ho, h0, h2, h3, h13, h14, h6, hlo, hhd, hsit⟩ => by
              have h5t : 5 + t < xs.length := by clear * - hshape ht; omega
              have hxt_le : xs[5 + t]'h5t ≤ 2 ^ L := hxs_le _ (List.getElem_mem h5t)
              obtain ⟨sn, hrun, hon, h14n, hin, hm1, hmo⟩ := exists_pushOut (e := .load (.add (.const 5) (.reg 6)))
                (s := sk) (base := xs.length) (len := 9 + t) (val := xs[5 + t]'h5t) (V := V) (M := M)
                h13 h14 (by simp [RExpr.eval, h6, hlo _ h5t])
                (by simp only [RExpr.maxVal, RExpr.eval, h6, hlo _ h5t, max_le_iff]; clear * - h5t hlen hxt_le hbase_V; omega)
                (by clear * - hlen ht hN_L hbase_V; omega) (by clear * - hlen ht hN_L hM_eq; omega)
              refine ⟨sn, hrun.mono (by simp only [RExpr.steps]; clear * -; omega) le_rfl le_rfl,
                ⟨hon.trans ho, by simp [ImpState.setReg, hin 0 (by decide), h0],
                 by simp [ImpState.setReg, hin 2 (by decide), h2], by simp [ImpState.setReg, hin 3 (by decide), h3],
                 by simp [ImpState.setReg, hin 13 (by decide), h13], by simp [ImpState.setReg, h14n]; clear * -; omega,
                 by simp [ImpState.setReg, hin 6 (by decide), h6],
                 fun j hj => by simp only [ImpState.setReg]; rw [hmo j (by clear * - hj; omega)]; exact hlo j hj,
                 fun j hj => by simp only [ImpState.setReg]; rw [hmo _ (by clear * - hj; omega)]; exact hhd j hj,
                 fun j hj h5j => by
                   simp only [ImpState.setReg]
                   by_cases hjt : j = t
                   · subst hjt; rw [show xs.length + 9 + j = xs.length + (9 + j) by clear * -; omega]; exact hm1
                   · rw [hmo _ (by clear * - hj hjt; omega)]; exact hsit j (by clear * - hj hjt; omega) h5j⟩⟩)
          obtain ⟨s17, ⟨hs17_out, hs17_r0, hs17_r2, hs17_r3, hs17_r13, hs17_r14, _, hs17_lo, hs17_hdr, hs17_sit⟩, hs17_run⟩ := hfl_sites
          -- Emit `3 * nTri` tri-edge words
          set triBody : BImp := bSeq [
            loadEdgeEndsBImp 6,
            .ifNz (.add isH isV) .skip (bSeq [
              .assign 8 (.add (.reg 0) (.mul (.const 3) (.reg 6))),
              pushOut (.load (.reg 8)),
              pushOut (.load (.add (.reg 8) (.const 1))),
              pushOut (.load (.add (.reg 8) (.const 2)))
            ])]
          let triPref (k : ℕ) : List ℕ := (List.range k).flatMap fun m =>
            if crossEdgeKind xs C (5 + 2 * N) m = 0 then
              [xs[5 + 2 * N + 3 * m]?.getD 0, xs[5 + 2 * N + 3 * m + 1]?.getD 0, xs[5 + 2 * N + 3 * m + 2]?.getD 0]
            else []
          have htri_len : ∀ k, (triPref k).length ≤ 3 * k := fun k => by
            induction k with
            | zero => simp [triPref]
            | succ n ih =>
              dsimp only [triPref] at ih
              simp only [triPref, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
              split_ifs
              · change ((List.range n).flatMap _).length + 3 ≤ 3 * (n + 1); clear * - ih; omega
              · rw [List.length_nil]; clear * - ih; omega
          have hfl_tri := BImp.Run.forLoop (i := 6) (limReg := 7) (lim := .reg 2) (body := triBody)
            (s := s17) (N := E) (K := 500) (V := V) (M := M)
            (fun k sk => sk.out = st.out ∧ sk.regs 0 = 5 + 2 * N ∧ sk.regs 2 = E ∧ sk.regs 3 = C ∧
              sk.regs 13 = xs.length ∧ sk.regs 14 = 9 + 2 * N + (triPref k).length ∧ sk.regs 6 = k ∧
              (∀ i < xs.length + 9 + 2 * N, memRead sk.mem i = memRead s17.mem i) ∧
              (∀ j (hj : j < (triPref k).length), memRead sk.mem (xs.length + (9 + 2 * N) + j) = (triPref k)[j]'hj))
            (by simp [RExpr.eval, hs17_r2])
            (by simp [RExpr.maxVal, hs17_r2]; clear * - hE_L hbase_V; omega)
            (by clear * - hE_L hbase_V; omega)
            (by refine ⟨hs17_out, by simp [ImpState.setReg, hs17_r0], by simp [ImpState.setReg, hs17_r2],
                  by simp [ImpState.setReg, hs17_r3], by simp [ImpState.setReg, hs17_r13],
                  by simp [ImpState.setReg, hs17_r14, triPref], by simp [ImpState.setReg],
                  fun _ _ => rfl, fun j hj => by simp [triPref] at hj⟩)
            (fun k hk sk ⟨ho, h0, h2, h3, h13, h14, h6, hpre, hhi⟩ => by
              have htl := htri_len k
              have hmem_k : ∀ j (hj : j < xs.length), memRead sk.mem j = xs[j] := fun j hj => by
                rw [hpre j (by clear * - hj; omega)]; exact hs17_lo j hj
              obtain ⟨huN, hvN⟩ := hokE_all k hk
              obtain ⟨ta, hpa, hta_out, hta_mem, hta8, hta9, hta10, hta15, hta_o⟩ :=
                loadEdgeEndsBImp_run (rIdx := 6) (by decide) (by decide) (by decide) (by decide)
                  (xs := xs) (s := sk) (N := N) (E := E) (C := C) (k := k) (B := 2 ^ L) (V := V) (M := M)
                  hshape hk hxs_le (by clear * - hC_le hshape hlen hbase_V; omega) huN hvN h0 h3 h6 hmem_k
              set u := xs[5 + 2 * N + 3 * k]?.getD 0; set v := xs[5 + 2 * N + 3 * k + 1]?.getD 0
              set xu := shiftDecZNat C (xs[5 + 2 * u]?.getD 0); set yu := shiftDecZNat C (xs[5 + 2 * u + 1]?.getD 0)
              set xv := shiftDecZNat C (xs[5 + 2 * v]?.getD 0); set yv := shiftDecZNat C (xs[5 + 2 * v + 1]?.getD 0)
              have hcl : xu + yu + xv + yv + 30 ≤ V := by
                have huN' : u < N := huN; have hvN' : v < N := hvN
                have h1 : xu ≤ C + 2 ^ L := shiftDecZNat_getD_le xs C (2 ^ L) _ (by clear * - hshape huN'; omega) hxs_le
                have h2 : yu ≤ C + 2 ^ L := shiftDecZNat_getD_le xs C (2 ^ L) _ (by clear * - hshape huN'; omega) hxs_le
                have h3 : xv ≤ C + 2 ^ L := shiftDecZNat_getD_le xs C (2 ^ L) _ (by clear * - hshape hvN'; omega) hxs_le
                have h4 : yv ≤ C + 2 ^ L := shiftDecZNat_getD_le xs C (2 ^ L) _ (by clear * - hshape hvN'; omega) hxs_le
                clear * - h1 h2 h3 h4 hC_le hbase_V; omega
              obtain ⟨_, _, hHVm, hH_iff, hV_iff⟩ := crossHV_eval_max hta8 hta9 hta10 hta15 hcl
              have hta_0 : ta.regs 0 = 5 + 2 * N := by rw [hta_o 0 (by decide) (by decide) (by decide) (by decide), h0]
              have hta_2 : ta.regs 2 = E := by rw [hta_o 2 (by decide) (by decide) (by decide) (by decide), h2]
              have hta_3 : ta.regs 3 = C := by rw [hta_o 3 (by decide) (by decide) (by decide) (by decide), h3]
              have hta_6 : ta.regs 6 = k := by rw [hta_o 6 (by decide) (by decide) (by decide) (by decide), h6]
              have hta_13 : ta.regs 13 = xs.length := by rw [hta_o 13 (by decide) (by decide) (by decide) (by decide), h13]
              have hta_14 : ta.regs 14 = 9 + 2 * N + (triPref k).length := by rw [hta_o 14 (by decide) (by decide) (by decide) (by decide), h14]
              by_cases hHV : (yu = yv ∧ (xu + 10 = xv ∨ xv + 10 = xu)) ∨ (xu = xv ∧ (yu + 10 = yv ∨ yv + 10 = yu))
              · have hk_ne0 : crossEdgeKind xs C (5 + 2 * N) k ≠ 0 := by
                  unfold crossEdgeKind; dsimp only; rcases hHV with h1 | h2
                  · rw [if_pos h1]; decide
                  · split_ifs <;> decide
                have hne_ev : (RExpr.add isH isV).eval ta.regs ta.mem ≠ 0 := by
                  change isH.eval ta.regs ta.mem + isV.eval ta.regs ta.mem ≠ 0
                  rcases hHV with h1 | h2
                  · exact fun h => (hH_iff.mpr h1) (Nat.eq_zero_of_add_eq_zero_right h)
                  · exact fun h => (hV_iff.mpr h2) (Nat.eq_zero_of_add_eq_zero_left h)
                have hpb : (BImp.ifNz (.add isH isV) .skip (bSeq [
                    .assign 8 (.add (.reg 0) (.mul (.const 3) (.reg 6))),
                    pushOut (.load (.reg 8)), pushOut (.load (.add (.reg 8) (.const 1))),
                    pushOut (.load (.add (.reg 8) (.const 2)))])).Run ta ta 200 V M :=
                  (BImp.Run.ifNz_true hne_ev hHVm (BImp.Run.skip ta V M)).mono
                    (by simp only [isH, isV, RExpr.steps]; clear * -; omega) le_rfl le_rfl
                have ht_eq : triPref (k + 1) = triPref k := by
                  simp only [triPref, List.range_succ, List.flatMap_append, List.flatMap_singleton, hk_ne0, ↓reduceIte, List.append_nil]
                refine ⟨ta, (hpa.seq (hpb.seq (BImp.Run.skip ta V M))).mono (by clear * -; omega) le_rfl le_rfl,
                  ⟨hta_out.trans ho, by simp [ImpState.setReg, hta_0], by simp [ImpState.setReg, hta_2],
                   by simp [ImpState.setReg, hta_3], by simp [ImpState.setReg, hta_13],
                   by simp [ImpState.setReg, hta_14, ht_eq], by simp [ImpState.setReg, hta_6],
                   fun i hi => by simp only [ImpState.setReg]; rw [hta_mem]; exact hpre i hi,
                   fun j hj => by simp only [ImpState.setReg]; rw [hta_mem]; simp only [ht_eq]; exact hhi j (by rwa [ht_eq] at hj)⟩⟩
              · have hnotH : ¬ (yu = yv ∧ (xu + 10 = xv ∨ xv + 10 = xu)) := fun h => hHV (Or.inl h)
                have hnotV : ¬ (xu = xv ∧ (yu + 10 = yv ∨ yv + 10 = yu)) := fun h => hHV (Or.inr h)
                have hk0 : crossEdgeKind xs C (5 + 2 * N) k = 0 := by
                  unfold crossEdgeKind; dsimp only; rw [if_neg hnotH, if_neg hnotV]
                have h0_ev : (RExpr.add isH isV).eval ta.regs ta.mem = 0 := by
                  simp only [RExpr.eval]
                  have h1 : isH.eval ta.regs ta.mem = 0 := by by_contra hn; exact hnotH (hH_iff.mp hn)
                  have h2 : isV.eval ta.regs ta.mem = 0 := by by_contra hn; exact hnotV (hV_iff.mp hn)
                  clear * - h1 h2; omega
                set b := 5 + 2 * N + 3 * k
                have hb0 : b < xs.length := by clear * - hshape hk; omega
                have hb1 : b + 1 < xs.length := by clear * - hshape hk; omega
                have hb2 : b + 2 < xs.length := by clear * - hshape hk; omega
                have hle0 : xs[b]'hb0 ≤ 2 ^ L := hxs_le _ (List.getElem_mem hb0)
                have hle1 : xs[b + 1]'hb1 ≤ 2 ^ L := hxs_le _ (List.getElem_mem hb1)
                have hle2 : xs[b + 2]'hb2 ≤ 2 ^ L := hxs_le _ (List.getElem_mem hb2)
                obtain ⟨t0, ht0_eq, ht0_out, ht0_mem, ht0_r8, ht0_o⟩ := exists_setReg ta 8 b
                have hp_b : (BImp.assign 8 (.add (.reg 0) (.mul (.const 3) (.reg 6)))).Run ta t0 15 V M :=
                  (imp_assign_step ht0_eq (by simp [RExpr.eval, hta_0, hta_6, b])
                    (by simp only [RExpr.maxVal, RExpr.eval, hta_0, hta_6, max_le_iff]; clear * - hshape hk hlen hbase_V; omega)).mono (by simp [RExpr.steps]) le_rfl le_rfl
                have hmem_t0 : ∀ j (hj : j < xs.length), memRead t0.mem j = xs[j] := fun j hj => by rw [ht0_mem, hta_mem]; exact hmem_k j hj
                obtain ⟨t1, hp1, ho1, h14_1, hi1, hm1, hmo1⟩ := exists_pushOut (e := .load (.reg 8))
                  (s := t0) (base := xs.length) (len := 9 + 2 * N + (triPref k).length) (val := xs[b]'hb0) (V := V) (M := M)
                  (by rw [ht0_o 13 (by decide), hta_13]) (by rw [ht0_o 14 (by decide), hta_14])
                  (by simp [RExpr.eval, ht0_r8, hmem_t0 b hb0])
                  (by simp only [RExpr.maxVal, RExpr.eval, ht0_r8, hmem_t0 b hb0, max_le_iff]; clear * - hb0 hlen hle0 hbase_V; omega)
                  (by clear * - hlen hN_L hE_L hk htl hbase_V; omega) (by clear * - hlen hN_L hE_L hk htl hM_eq; omega)
                have ht1_m1 : memRead t1.mem (b + 1) = xs[b + 1]'hb1 := by rw [hmo1 (b + 1) (by clear * - hb1; omega)]; exact hmem_t0 (b + 1) hb1
                have ht1_r8 : t1.regs 8 = b := by rw [hi1 8 (by decide), ht0_r8]
                obtain ⟨t2, hp2, ho2, h14_2, hi2, hm2, hmo2⟩ := exists_pushOut (e := .load (.add (.reg 8) (.const 1)))
                  (s := t1) (base := xs.length) (len := 9 + 2 * N + (triPref k).length + 1) (val := xs[b + 1]'hb1) (V := V) (M := M)
                  (by rw [hi1 13 (by decide), ht0_o 13 (by decide), hta_13]) h14_1
                  (by simp [RExpr.eval, ht1_r8, ht1_m1])
                  (by simp only [RExpr.maxVal, RExpr.eval, ht1_r8, ht1_m1, max_le_iff]; clear * - hb1 hlen hle1 hbase_V; omega)
                  (by clear * - hlen hN_L hE_L hk htl hbase_V; omega) (by clear * - hlen hN_L hE_L hk htl hM_eq; omega)
                have ht2_m2 : memRead t2.mem (b + 2) = xs[b + 2]'hb2 := by rw [hmo2 (b + 2) (by clear * - hb2; omega), hmo1 (b + 2) (by clear * - hb2; omega)]; exact hmem_t0 (b + 2) hb2
                have ht2_r8 : t2.regs 8 = b := by rw [hi2 8 (by decide), ht1_r8]
                obtain ⟨t3, hp3, ho3, h14_3, hi3, hm3, hmo3⟩ := exists_pushOut (e := .load (.add (.reg 8) (.const 2)))
                  (s := t2) (base := xs.length) (len := 9 + 2 * N + (triPref k).length + 2) (val := xs[b + 2]'hb2) (V := V) (M := M)
                  (by rw [hi2 13 (by decide), hi1 13 (by decide), ht0_o 13 (by decide), hta_13]) h14_2
                  (by simp [RExpr.eval, ht2_r8, ht2_m2])
                  (by simp only [RExpr.maxVal, RExpr.eval, ht2_r8, ht2_m2, max_le_iff]; clear * - hb2 hlen hle2 hbase_V; omega)
                  (by clear * - hlen hN_L hE_L hk htl hbase_V; omega) (by clear * - hlen hN_L hE_L hk htl hM_eq; omega)
                have hpb : (BImp.ifNz (.add isH isV) .skip (bSeq [
                    .assign 8 (.add (.reg 0) (.mul (.const 3) (.reg 6))),
                    pushOut (.load (.reg 8)), pushOut (.load (.add (.reg 8) (.const 1))),
                    pushOut (.load (.add (.reg 8) (.const 2)))])).Run ta t3 200 V M :=
                  (BImp.Run.ifNz_false h0_ev hHVm (hp_b.seq (hp1.seq (hp2.seq (hp3.seq (BImp.Run.skip t3 V M)))))).mono
                    (by simp only [isH, isV, RExpr.steps]; clear * -; omega) le_rfl le_rfl
                have ht_eq : triPref (k + 1) = triPref k ++ [xs[b]'hb0, xs[b + 1]'hb1, xs[b + 2]'hb2] := by
                  have h0g : xs[5 + 2 * N + 3 * k]?.getD 0 = xs[b]'hb0 := by rw [List.getElem?_eq_getElem hb0]; rfl
                  have h1g : xs[5 + 2 * N + 3 * k + 1]?.getD 0 = xs[b + 1]'hb1 := by rw [List.getElem?_eq_getElem hb1]; rfl
                  have h2g : xs[5 + 2 * N + 3 * k + 2]?.getD 0 = xs[b + 2]'hb2 := by rw [List.getElem?_eq_getElem hb2]; rfl
                  simp only [triPref, List.range_succ, List.flatMap_append, List.flatMap_singleton, hk0, ↓reduceIte, h0g, h1g, h2g]
                have hlen_s : (triPref (k + 1)).length = (triPref k).length + 3 := by rw [ht_eq, List.length_append]; rfl
                have hpres_low : ∀ i < xs.length + (9 + 2 * N) + (triPref k).length, memRead t3.mem i = memRead sk.mem i := fun i hi => by
                  rw [hmo3 i (by clear * - hi; omega), hmo2 i (by clear * - hi; omega), hmo1 i (by clear * - hi; omega), ht0_mem, hta_mem]
                refine ⟨t3, (hpa.seq (hpb.seq (BImp.Run.skip t3 V M))).mono (by clear * -; omega) le_rfl le_rfl,
                  ⟨ho3.trans (ho2.trans (ho1.trans (ht0_out.trans (hta_out.trans ho)))),
                   by simp [ImpState.setReg, hi3 0 (by decide), hi2 0 (by decide), hi1 0 (by decide), ht0_o 0 (by decide), hta_0],
                   by simp [ImpState.setReg, hi3 2 (by decide), hi2 2 (by decide), hi1 2 (by decide), ht0_o 2 (by decide), hta_2],
                   by simp [ImpState.setReg, hi3 3 (by decide), hi2 3 (by decide), hi1 3 (by decide), ht0_o 3 (by decide), hta_3],
                   by simp [ImpState.setReg, hi3 13 (by decide), hi2 13 (by decide), hi1 13 (by decide), ht0_o 13 (by decide), hta_13],
                   by simp only [ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 6), h14_3, hlen_s]; clear * -; omega,
                   by simp [ImpState.setReg, hi3 6 (by decide), hi2 6 (by decide), hi1 6 (by decide), ht0_o 6 (by decide), hta_6],
                   fun i hi => by simp only [ImpState.setReg]; rw [hpres_low i (by clear * - hi; omega)]; exact hpre i hi,
                   fun j hj => ?_⟩⟩
                simp only [ImpState.setReg]
                by_cases hj_old : j < (triPref k).length
                · rw [hpres_low _ (by clear * - hj_old; omega), hhi j hj_old]
                  have h1 : (triPref (k + 1))[j]'hj = (triPref k ++ [xs[b]'hb0, xs[b + 1]'hb1, xs[b + 2]'hb2])[j]'(by rw [← ht_eq]; exact hj) := by congr 1
                  rw [h1, List.getElem_append_left hj_old]
                · set o := j - (triPref k).length
                  have ho3c : o < 3 := by clear * - hj hlen_s hj_old; omega
                  have hj_eq : xs.length + (9 + 2 * N) + j = xs.length + (9 + 2 * N + (triPref k).length) + o := by clear * - hj_old; omega
                  have h1 : (triPref (k + 1))[j]'hj = ([xs[b]'hb0, xs[b + 1]'hb1, xs[b + 2]'hb2])[o]'(by clear * - ho3c; omega) := by
                    have h2 : (triPref (k + 1))[j]'hj = (triPref k ++ [xs[b]'hb0, xs[b + 1]'hb1, xs[b + 2]'hb2])[j]'(by rw [← ht_eq]; exact hj) := by congr 1
                    rw [h2, List.getElem_append_right (by clear * - hj_old; omega)]
                  rw [hj_eq, h1]; interval_cases o
                  · rw [show xs.length + (9 + 2 * N + (triPref k).length) + 0 = xs.length + (9 + 2 * N + (triPref k).length) by clear * -; omega,
                        hmo3 _ (by clear * -; omega), hmo2 _ (by clear * -; omega), hm1]; rfl
                  · rw [show xs.length + (9 + 2 * N + (triPref k).length) + 1 = xs.length + (9 + 2 * N + (triPref k).length + 1) by clear * -; omega,
                        hmo3 _ (by clear * -; omega), hm2]; rfl
                  · rw [show xs.length + (9 + 2 * N + (triPref k).length) + 2 = xs.length + (9 + 2 * N + (triPref k).length + 2) by clear * -; omega,
                        hm3]; rfl)
          obtain ⟨s18, ⟨hs18_out, hs18_r0, hs18_r2, hs18_r3, hs18_r13, hs18_r14, _, hs18_pre, hs18_tri⟩, hs18_run⟩ := hfl_tri
          have htriE_len : (triPref E).length ≤ 3 * E := htri_len E
          have hokM_all : ∀ k < E, crossEdgeKind xs C (5 + 2 * N) k = 1 →
              let u := xs[5 + 2 * N + 3 * k]?.getD 0; let v := xs[5 + 2 * N + 3 * k + 1]?.getD 0
              let xu := shiftDecZNat C (xs[5 + 2 * u]?.getD 0); let yu := shiftDecZNat C (xs[5 + 2 * u + 1]?.getD 0)
              let xv := shiftDecZNat C (xs[5 + 2 * v]?.getD 0)
              crossFindVLoop xs C (5 + 2 * N) E ((if xu < xv then xu else xv) + 5) yu E < E := fun k hk hk1 => by
            have := (List.all_eq_true.mp hvalid.1) k (List.mem_range.mpr hk)
            simp only [hk1, ↓reduceIte, decide_eq_true_eq] at this; exact this
          -- Emit `8 * M_c` cross-pair records
          obtain ⟨s19, hs19_run, hs19_out, hs19_r13, hs19_r14, hs19_pre, hs19_pairs⟩ :=
            crossPairEmitPairsLoop_run (xs := xs) (s := s18) (N := N) (E := E) (C := C) (B := 2 ^ L)
              (outB := xs.length) (baseLen := 9 + 2 * N + (triPref E).length) (V := V) (M := M)
              hshape hxs_le (by clear * - hC_le hshape hlen hN_L hE_L htriE_len hbase_V; omega)
              (by clear * - hlen hN_L hE_L htriE_len hM_eq; omega) hokE_all hokM_all hs18_r0 hs18_r2 hs18_r3 hs18_r13 hs18_r14 le_rfl
              (fun j hj => by rw [hs18_pre j (by clear * - hj; omega)]; exact hs17_lo j hj)
          -- Match `crossPairFlat xs`!
          let pairsL : List ℕ := (List.range E).flatMap fun k =>
            if crossEdgeKind xs C (5 + 2 * N) k = 1 then crossPairRec xs C (5 + 2 * N) E k else []
          let sitesL : List ℕ := (xs.drop 5).take (2 * N)
          have hflat_eq : crossPairFlat xs = hdrL ++ sitesL ++ triPref E ++ pairsL := by
            unfold crossPairFlat
            rw [if_pos h5, if_pos hshape, if_pos ⟨hokE, hvalid.1, hvalid.2⟩]
          have hlen_sites : sitesL.length = 2 * N := by
            simp only [sitesL, List.length_take, List.length_drop]; clear * - hshape; omega
          have hpairs_le : pairsL.length ≤ 8 * E := by
            have : ∀ k, ((List.range k).flatMap fun m => if crossEdgeKind xs C (5 + 2 * N) m = 1 then crossPairRec xs C (5 + 2 * N) E m else []).length ≤ 8 * k := fun k => by
              induction k with
              | zero => simp
              | succ n ih =>
                simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
                split_ifs
                · have hclen : (crossPairRec xs C (5 + 2 * N) E n).length = 8 := by unfold crossPairRec; rfl
                  rw [hclen]; clear * - ih; omega
                · rw [List.length_nil]; clear * - ih; omega
            exact this E
          have hlen_out : (crossPairFlat xs).length = 9 + 2 * N + (triPref E).length + pairsL.length := by
            rw [hflat_eq, List.length_append, List.length_append, List.length_append, hlen_sites]; rfl
          have hhdr_run := (hp_s0.seq (hp_h1.seq (hp_h2.seq (hp_h3.seq (hp_h4.seq (hp_h5.seq (hp_h6.seq (hp_h7.seq (hp_h8.seq (hp_h9.seq
            (hs17_run.seq (hs18_run.seq (hs19_run.seq (BImp.Run.skip s19 V M)))))))))))))).mono
            (by dsimp only [RExpr.steps]
                have h1 : (330 * E + 950 + 8) * E = 330 * E * E + 958 * E := by ring
                clear * - h1; omega : _ ≤ 330 * E * E + 1500 * E + 80 * N + 500) le_rfl le_rfl
          have hif3 := (BImp.Run.ifNz_true (c := .reg 4) (e := .skip) (by simp [RExpr.eval, hs15_r4_1]) hc3_max hhdr_run).mono
            (by dsimp only [RExpr.steps]; clear * -; omega : _ ≤ 330 * E * E + 1500 * E + 80 * N + 510) le_rfl le_rfl
          have hph2 := (hs8_run.seq (hp9.seq (hp10.seq (hp11.seq (hp12.seq (hp13.seq (hs14_run.seq (hs15_run.seq (hif3.seq (BImp.Run.skip s19 V M)))))))))).mono
            (by dsimp only [RExpr.steps]; nlinarith only [] : _ ≤ 660 * E * E + 2250 * E + 80 * N + 700) le_rfl le_rfl
          have hif2 := (BImp.Run.ifNz_true (c := .reg 4) (e := .skip) (by simp [RExpr.eval, hs7_r4]) hc2_max hph2).mono
            (by dsimp only [RExpr.steps]; clear * -; omega : _ ≤ 660 * E * E + 2250 * E + 80 * N + 710) le_rfl le_rfl
          have hph1 := (hp4.seq (hs5_run.seq (hp6.seq (hs7_run.seq (hif2.seq (BImp.Run.skip s19 V M)))))).mono
            (by dsimp only [RExpr.steps]; clear * -; omega : _ ≤ 660 * E * E + 2360 * E + 180 * N + 800) le_rfl le_rfl
          have hif1 := (BImp.Run.ifNz_true (c := .eq (.reg 13) (.add (.reg 0) (.mul (.const 3) (.reg 2)))) (e := .skip)
            (by simp [RExpr.eval, hs3_r13, hs3_r0, hs3_r2, hshape]) hc1_max hph1).mono
            (by dsimp only [RExpr.steps]; clear * -; omega : _ ≤ 660 * E * E + 2360 * E + 180 * N + 820) le_rfl le_rfl
          have hif0 := (BImp.Run.ifNz_true (c := .eq (.lt (.reg 13) (.const 5)) (.const 0)) (e := .skip)
            (by simp [RExpr.eval, hs0_r13, hlt5]) hc0_max (hp1.seq (hp2.seq (hp3.seq (hif1.seq (BImp.Run.skip s19 V M)))))).mono
            (by dsimp only [RExpr.steps]; clear * -; omega : _ ≤ 660 * E * E + 2360 * E + 180 * N + 880) le_rfl le_rfl
          have hE2_L2 : E * E ≤ L ^ 2 := by nlinarith only [hE_L]
          have hfull_step : 10 + (10 + (660 * E * E + 2360 * E + 180 * N + 880 + 1)) ≤ pSteps.eval L := by
            clear * - hE2_L2 hN_L hE_L hS_ge; nlinarith only [hE2_L2, hN_L, hE_L, hS_ge]
          have hfull : crossPairBImp.Run st s19 (pSteps.eval L) V M :=
            (hp13_0.seq (hp0.seq (hif0.seq (BImp.Run.skip s19 V M)))).mono hfull_step le_rfl le_rfl
          refine ⟨s19, hfull, hs19_out.trans (hs18_out.trans hout),
            by rw [hs19_r14, hlen_out],
            by rw [hs19_r13, hlen_out]; clear * - hlen hN_L hE_L htriE_len hpairs_le hbase_V; omega,
            by rw [hs19_r13, hlen_out]; clear * - hlen hN_L hE_L htriE_len hpairs_le hM_eq; omega,
            by rw [hlen_out]; clear * - hN_L hE_L htriE_len hpairs_le hS_ge; nlinarith only [hN_L, hE_L, htriE_len, hpairs_le, hS_ge],
            fun j hj => ?_⟩
          rw [hs19_r13]
          have hget_f : (crossPairFlat xs)[j]'hj = (hdrL ++ sitesL ++ triPref E ++ pairsL)[j]'(by rw [← hflat_eq]; exact hj) := by congr 1
          rw [hget_f]
          have hlen_hdr : hdrL.length = 9 := rfl
          by_cases hj1 : j < 9
          · rw [hs19_pre _ (by clear * - hj1; omega), hs18_pre _ (by clear * - hj1; omega), hs17_hdr j hj1,
                List.getElem_append_left (by rw [List.length_append, List.length_append, hlen_hdr, hlen_sites]; clear * - hj1; omega),
                List.getElem_append_left (by rw [List.length_append, hlen_hdr, hlen_sites]; clear * - hj1; omega),
                List.getElem_append_left (by rw [hlen_hdr]; exact hj1)]
          · by_cases hj2 : j < 9 + 2 * N
            · rw [hs19_pre _ (by clear * - hj2; omega), hs18_pre _ (by clear * - hj2; omega),
                  show xs.length + j = xs.length + 9 + (j - 9) by clear * - hj1; omega,
                  hs17_sit (j - 9) (by clear * - hj1 hj2; omega) (by clear * - hshape hj1 hj2; omega),
                  List.getElem_append_left (by rw [List.length_append, List.length_append, hlen_hdr, hlen_sites]; clear * - hj2; omega),
                  List.getElem_append_left (by rw [List.length_append, hlen_hdr, hlen_sites]; clear * - hj2; omega),
                  List.getElem_append_right (by rw [hlen_hdr]; clear * - hj1; omega)]
              simp only [sitesL, List.getElem_take, List.getElem_drop, hlen_hdr]
            · by_cases hj3 : j < 9 + 2 * N + (triPref E).length
              · rw [hs19_pre _ (by clear * - hj3; omega),
                    show xs.length + j = xs.length + (9 + 2 * N) + (j - (9 + 2 * N)) by clear * - hj2; omega,
                    hs18_tri (j - (9 + 2 * N)) (by clear * - hj2 hj3; omega),
                    List.getElem_append_left (by rw [List.length_append, List.length_append, hlen_hdr, hlen_sites]; clear * - hj3; omega),
                    List.getElem_append_right (by rw [List.length_append, hlen_hdr, hlen_sites]; clear * - hj2; omega)]
                have hsub : j - (9 + 2 * N) = j - (hdrL ++ sitesL).length := by rw [List.length_append, hlen_hdr, hlen_sites]
                simp only [hsub]
              · have hj_p : j - (9 + 2 * N + (triPref E).length) < pairsL.length := by
                  rw [hlen_out] at hj; clear * - hj hj3; omega
                rw [show xs.length + j = xs.length + (9 + 2 * N + (triPref E).length) + (j - (9 + 2 * N + (triPref E).length)) by clear * - hj3; omega,
                    hs19_pairs (j - (9 + 2 * N + (triPref E).length)) hj_p,
                    List.getElem_append_right (by rw [List.length_append, List.length_append, hlen_hdr, hlen_sites]; clear * - hj3; omega)]
                have hsub : j - (9 + 2 * N + (triPref E).length) = j - ((hdrL ++ sitesL) ++ triPref E).length := by
                  rw [List.length_append, List.length_append, hlen_hdr, hlen_sites]
                simp only [hsub, pairsL]
        · -- `¬ (okMatchB = true ∧ nTri + 2 * M_c = E)` → outputs `[]`
          have hs15_r4_0 : s15.regs 4 = 0 := by
            rw [hs15_r4, hs8_r4']; by_cases h1 : okMatchB = true
            · rw [if_pos h1, if_neg (fun ⟨_, h2⟩ => hvalid ⟨h1, h2⟩)]
            · rw [if_neg h1]; simp
          have hflat_eq : crossPairFlat xs = [] := by
            unfold crossPairFlat; rw [if_pos h5, if_pos hshape, if_neg (fun ⟨_, h2, h3⟩ => hvalid ⟨h2, h3⟩)]
          have hE2_L2 : E * E ≤ L ^ 2 := by nlinarith only [hE_L]
          have hfull : crossPairBImp.Run st s15 (pSteps.eval L) V M :=
            (hp13_0.seq (hp0.seq ((BImp.Run.ifNz_true (c := .eq (.lt (.reg 13) (.const 5)) (.const 0)) (e := .skip)
              (by simp [RExpr.eval, hs0_r13, hlt5]) hc0_max
              (hp1.seq (hp2.seq (hp3.seq ((BImp.Run.ifNz_true (c := .eq (.reg 13) (.add (.reg 0) (.mul (.const 3) (.reg 2)))) (e := .skip)
                (by simp [RExpr.eval, hs3_r13, hs3_r0, hs3_r2, hshape]) hc1_max
                (hp4.seq (hs5_run.seq (hp6.seq (hs7_run.seq ((BImp.Run.ifNz_true (c := .reg 4) (e := .skip)
                  (by simp [RExpr.eval, hs7_r4]) hc2_max
                  (hs8_run.seq (hp9.seq (hp10.seq (hp11.seq (hp12.seq (hp13.seq (hs14_run.seq (hs15_run.seq
                    ((BImp.Run.ifNz_false (c := .reg 4) (by simp [RExpr.eval, hs15_r4_0]) hc3_max (BImp.Run.skip s15 V M)).seq
                      (BImp.Run.skip s15 V M))))))))))).seq (BImp.Run.skip s15 V M))))))).seq (BImp.Run.skip s15 V M)))))).seq
              (BImp.Run.skip s15 V M)))).mono
              (by dsimp only [RExpr.steps]
                  have h1 : (330 * E + 380 + 8) * E ≤ 330 * L ^ 2 + 388 * L := by nlinarith only [hE_L, hE2_L2]
                  clear * - h1 hN_L hE_L hS_ge; nlinarith only [h1, hN_L, hE_L, hS_ge]) le_rfl le_rfl
          exact ⟨s15, hfull, hs15_out.trans hout, by rw [hs15_r14, hflat_eq]; rfl,
            by rw [hs15_r13, hflat_eq]; simp; clear * - hlen hbase_V; omega,
            by rw [hs15_r13, hflat_eq]; simp; clear * - hlen hM_eq; omega, by rw [hflat_eq]; simp, fun j hj => by rw [hflat_eq] at hj; simp at hj⟩
      · -- `okEPref E ≠ true` → outputs `[]`
        rw [if_neg hokE] at hs7_r4
        have hflat_eq : crossPairFlat xs = [] := by
          unfold crossPairFlat; rw [if_pos h5, if_pos hshape, if_neg (fun ⟨h1, _⟩ => hokE h1)]
        have hfull : crossPairBImp.Run st s7 (pSteps.eval L) V M :=
          (hp13_0.seq (hp0.seq ((BImp.Run.ifNz_true (c := .eq (.lt (.reg 13) (.const 5)) (.const 0)) (e := .skip)
            (by simp [RExpr.eval, hs0_r13, hlt5]) hc0_max
            (hp1.seq (hp2.seq (hp3.seq ((BImp.Run.ifNz_true (c := .eq (.reg 13) (.add (.reg 0) (.mul (.const 3) (.reg 2)))) (e := .skip)
              (by simp [RExpr.eval, hs3_r13, hs3_r0, hs3_r2, hshape]) hc1_max
              (hp4.seq (hs5_run.seq (hp6.seq (hs7_run.seq
                ((BImp.Run.ifNz_false (c := .reg 4) (by simp [RExpr.eval, hs7_r4]) hc2_max (BImp.Run.skip s7 V M)).seq
                  (BImp.Run.skip s7 V M))))))).seq (BImp.Run.skip s7 V M)))))).seq (BImp.Run.skip s7 V M)))).mono
            (by dsimp only [RExpr.steps]; clear * - hN_L hE_L hS_ge; nlinarith only [hN_L, hE_L, hS_ge]) le_rfl le_rfl
        exact ⟨s7, hfull, hs7_out.trans hout, by rw [hs7_r14, hflat_eq]; rfl,
          by rw [hs7_r13, hflat_eq]; simp; clear * - hlen hbase_V; omega,
          by rw [hs7_r13, hflat_eq]; simp; clear * - hlen hM_eq; omega, by rw [hflat_eq]; simp, fun j hj => by rw [hflat_eq] at hj; simp at hj⟩
    · -- `xs.length ≠ 5 + 2*N + 3*E`
      have hflat_eq : crossPairFlat xs = [] := by unfold crossPairFlat; rw [if_pos h5, if_neg hshape]
      have hfull : crossPairBImp.Run st s3 (pSteps.eval L) V M :=
        (hp13_0.seq (hp0.seq ((BImp.Run.ifNz_true (c := .eq (.lt (.reg 13) (.const 5)) (.const 0)) (e := .skip)
          (by simp [RExpr.eval, hs0_r13, hlt5]) hc0_max
          (hp1.seq (hp2.seq (hp3.seq
            ((BImp.Run.ifNz_false (c := .eq (.reg 13) (.add (.reg 0) (.mul (.const 3) (.reg 2))))
              (by simp [RExpr.eval, hs3_r13, hs3_r0, hs3_r2, hshape]) hc1_max (BImp.Run.skip s3 V M)).seq
              (BImp.Run.skip s3 V M)))))).seq (BImp.Run.skip s3 V M)))).mono
          (by dsimp only [RExpr.steps]; clear * - hS_ge; nlinarith only [hS_ge]) le_rfl le_rfl
      exact ⟨s3, hfull, hs3_out.trans (hs2_out.trans (hs1_out.trans (hs0_out'.trans hout))),
        by rw [hs3_r14, hflat_eq]; rfl,
        by rw [hs3_r13, hflat_eq]; simp; clear * - hlen hbase_V; omega,
        by rw [hs3_r13, hflat_eq]; simp; clear * - hlen hM_eq; omega,
        by rw [hflat_eq]; simp, fun j hj => by rw [hflat_eq] at hj; simp at hj⟩
  · -- `¬ (5 ≤ xs.length)`
    have hflat_eq : crossPairFlat xs = [] := by unfold crossPairFlat; rw [if_neg h5]
    have hlt5 : xs.length < 5 := by omega
    have hfull : crossPairBImp.Run st s0 (pSteps.eval L) V M :=
      (hp13_0.seq (hp0.seq ((BImp.Run.ifNz_false (c := .eq (.lt (.reg 13) (.const 5)) (.const 0))
        (by simp [RExpr.eval, hs0_r13, hlt5]) hc0_max (BImp.Run.skip s0 V M)).seq (BImp.Run.skip s0 V M)))).mono
        (by dsimp only [RExpr.steps]; clear * - hS_ge; nlinarith only [hS_ge]) le_rfl le_rfl
    exact ⟨s0, hfull, hs0_out'.trans hout, by rw [hs0_r14, hflat_eq]; rfl,
      by rw [hs0_r13, hflat_eq]; simp; clear * - hlen hbase_V; omega,
      by rw [hs0_r13, hflat_eq]; simp; clear * - hlen hM_eq; omega, by rw [hflat_eq]; simp, fun j hj => by rw [hflat_eq] at hj; simp at hj⟩

/-! #### Stage 9A-2: `crossEmitFlat` (Emit `DimerGadget.crossing` `GridPathInt` with `+5`-Shifted `CrossBoxTri` Paths) -/

/-- `+5`-shifted `[-5,5]^2` interior path offsets matching `CrossBoxTri.cb*`. -/
def cbWA_off : List (ℕ × ℕ) := [(1, 5), (2, 5), (3, 5), (3, 6)]
def cbNA_off : List (ℕ × ℕ) := [(5, 9), (5, 8), (5, 7), (4, 7)]
def cbSB_off : List (ℕ × ℕ) := [(5, 1), (5, 2), (5, 3), (5, 4)]
def cbEB_off : List (ℕ × ℕ) := [(9, 5), (8, 5), (7, 5), (6, 5)]
def cbWN_off : List (ℕ × ℕ) :=
  [(0, 6), (0, 7), (0, 8), (1, 8), (0, 9), (0, 10), (1, 10), (2, 10), (3, 10), (4, 10)]
def cbSE_off : List (ℕ × ℕ) :=
  [(6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (10, 1), (9, 2), (10, 2), (10, 3), (10, 4)]
def cbWS_off : List (ℕ × ℕ) := [(1, 4), (2, 3), (3, 2), (4, 1)]
def cbNE_off : List (ℕ × ℕ) := [(6, 9), (7, 8), (8, 7), (9, 6)]

/-- Emit `encZ`-encoded coordinates for a list of `+5`-shifted offsets `(dx, dy)` relative to `(mx, my)` and `c5 = C + 5`. -/
def emitOffPts (c5 mx my : ℕ) (offs : List (ℕ × ℕ)) : List ℕ :=
  offs.flatMap fun p => [encZSubNat (mx + p.1) c5, encZSubNat (my + p.2) c5]

lemma emitOffPts_length (c5 mx my : ℕ) (offs : List (ℕ × ℕ)) :
    (emitOffPts c5 mx my offs).length = 2 * offs.length := by
  induction offs with
  | nil => rfl
  | cons p tl ih => simp [emitOffPts] at ih ⊢; omega

/-- Emit a canonically oriented `GridPathInt` item (`u < v`) with `+5`-shifted offset path. -/
def orientOffItem (u v ew c5 mx my : ℕ) (offs : List (ℕ × ℕ)) : List ℕ :=
  if u < v then [u, v, ew, offs.length] ++ emitOffPts c5 mx my offs
  else [v, u, ew, offs.length] ++ emitOffPts c5 mx my offs.reverse

lemma orientOffItem_length (u v ew c5 mx my : ℕ) (offs : List (ℕ × ℕ)) :
    (orientOffItem u v ew c5 mx my offs).length = 4 + 2 * offs.length := by
  unfold orientOffItem; split_ifs <;> (simp [emitOffPts_length]; omega)

lemma getD_le_of_forall_le (xs : List ℕ) (i B : ℕ) (hB : ∀ x ∈ xs, x ≤ B) :
    xs[i]?.getD 0 ≤ B := by
  by_cases hi : i < xs.length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some]; exact hB _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (by omega)]; exact Nat.zero_le B

/-- Exact integer self-shift sum `∑_{k < m} 6 * (|wH_k|^2 + |wV_k|^2 + 2)`. -/
def crossShiftSum (ys : List ℕ) (cpBase : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      let a := ys[cpBase + 8 * k + 6]?.getD 0 / 2
      let b := ys[cpBase + 8 * k + 7]?.getD 0 / 2
      crossShiftSum ys cpBase k + 6 * (a * a + b * b + 2)

lemma crossShiftSum_le (ys : List ℕ) (cpBase B : ℕ) (hB : ∀ x ∈ ys, x ≤ B) :
    ∀ k, crossShiftSum ys cpBase k ≤ 12 * k * (B * B + 1) := by
  intro k; induction k with
  | zero => simp [crossShiftSum]
  | succ n ih =>
    have ha : ys[cpBase + 8 * n + 6]?.getD 0 / 2 ≤ B := by
      have := getD_le_of_forall_le ys (cpBase + 8 * n + 6) B hB; omega
    have hb : ys[cpBase + 8 * n + 7]?.getD 0 / 2 ≤ B := by
      have := getD_le_of_forall_le ys (cpBase + 8 * n + 7) B hB; omega
    have hsq : ys[cpBase + 8 * n + 6]?.getD 0 / 2 * (ys[cpBase + 8 * n + 6]?.getD 0 / 2) +
        ys[cpBase + 8 * n + 7]?.getD 0 / 2 * (ys[cpBase + 8 * n + 7]?.getD 0 / 2) ≤ 2 * (B * B) := by
      have h1 := Nat.mul_le_mul ha ha
      have h2 := Nat.mul_le_mul hb hb
      clear * - h1 h2; omega
    dsimp only [crossShiftSum]
    nlinarith only [ih, hsq]

/-- Emit the first 5 crossing items (1 dimer edge + 4 `V_m` paths = 52 words) for crossing `k`. -/
def crossEmitPart1 (N s0 c5 vW vE vS vN mx my ewH ewV k : ℕ) : List ℕ :=
  let aIdx := N + 2 * k
  let bIdx := N + 2 * k + 1
  [aIdx, bIdx, 4 * (s0 * s0), 0] ++
  ([vW, aIdx, encZScaleNat (4 * s0) ewH, 4] ++ emitOffPts c5 mx my cbWA_off) ++
  ([vN, aIdx, encZScaleNat (4 * s0) ewV, 4] ++ emitOffPts c5 mx my cbNA_off) ++
  ([vS, bIdx, 8 * s0, 4] ++ emitOffPts c5 mx my cbSB_off) ++
  ([vE, bIdx, 8 * s0, 4] ++ emitOffPts c5 mx my cbEB_off)

/-- Emit the last 4 crossing items (4 oriented `V_e` paths = 72 words) for crossing `k`. -/
def crossEmitPart2 (c5 vW vE vS vN mx my ewH ewV : ℕ) : List ℕ :=
  orientOffItem vW vN (encZScaleNat 4 (encZMulNat ewH ewV)) c5 mx my cbWN_off ++
  orientOffItem vS vE 8 c5 mx my cbSE_off ++
  orientOffItem vW vS (encZNegNat (encZScaleNat 4 ewH)) c5 mx my cbWS_off ++
  orientOffItem vN vE (encZNegNat (encZScaleNat 4 ewV)) c5 mx my cbNE_off

/-- Emit all 9 crossing items (124 words total) for crossing `k`. -/
def crossEmitOne (N s0 c5 vW vE vS vN mx my ewH ewV k : ℕ) : List ℕ :=
  crossEmitPart1 N s0 c5 vW vE vS vN mx my ewH ewV k ++
  crossEmitPart2 c5 vW vE vS vN mx my ewH ewV

lemma crossEmitPart1_length (N s0 c5 vW vE vS vN mx my ewH ewV k : ℕ) :
    (crossEmitPart1 N s0 c5 vW vE vS vN mx my ewH ewV k).length = 52 := by
  simp [crossEmitPart1, emitOffPts_length, cbWA_off, cbNA_off, cbSB_off, cbEB_off]

lemma crossEmitPart2_length (c5 vW vE vS vN mx my ewH ewV : ℕ) :
    (crossEmitPart2 c5 vW vE vS vN mx my ewH ewV).length = 72 := by
  simp [crossEmitPart2, orientOffItem_length, cbWN_off, cbSE_off, cbWS_off, cbNE_off]

lemma crossEmitOne_length (N s0 c5 vW vE vS vN mx my ewH ewV k : ℕ) :
    (crossEmitOne N s0 c5 vW vE vS vN mx my ewH ewV k).length = 124 := by
  simp [crossEmitOne, crossEmitPart1_length, crossEmitPart2_length]

/-- **Pass 9A-2 pure flat function**: converts the output of `crossPairFlat` into the exact
    `gridPathIntToNatList` encoding of the crossing-resolved `GridPathInt` (with `PathInv 10`). -/
def crossEmitFlat (ys : List ℕ) : List ℕ :=
  if 9 ≤ ys.length then
    let N := ys[0]?.getD 0
    let C := ys[5]?.getD 0
    let s0 := ys[6]?.getD 0
    let nTri := ys[7]?.getD 0
    let M := ys[8]?.getD 0
    let cpBase := 9 + 2 * N + 3 * nTri
    if ys.length = cpBase + 8 * M then
      let c5 := C + 5
      let addShift := 6 * ((s0 * s0) * M) + crossShiftSum ys cpBase M
      let ecs' := encZAddNat (encZScaleNat 4 (ys[2]?.getD 0)) (2 * addShift)
      let ealpha' := encZAddNat (encZScaleNat 4 (ys[3]?.getD 0)) 2
      let ebeta' := encZAddNat (encZScaleNat 4 (ys[4]?.getD 0)) 3
      [N + 2 * M, nTri + 9 * M, ecs', ealpha', ebeta'] ++
      (ys.drop 9).take (2 * N) ++
      ((List.range M).flatMap fun k =>
        let b := cpBase + 8 * k
        emitOffPts c5 (ys[b + 4]?.getD 0) (ys[b + 5]?.getD 0) [(4, 6), (5, 5)]) ++
      ((List.range nTri).flatMap fun k =>
        let b := 9 + 2 * N + 3 * k
        [ys[b]?.getD 0, ys[b + 1]?.getD 0, encZScaleNat 4 (ys[b + 2]?.getD 0), 0]) ++
      ((List.range M).flatMap fun k =>
        let b := cpBase + 8 * k
        crossEmitOne N s0 c5 (ys[b]?.getD 0) (ys[b + 1]?.getD 0) (ys[b + 2]?.getD 0) (ys[b + 3]?.getD 0)
          (ys[b + 4]?.getD 0) (ys[b + 5]?.getD 0) (ys[b + 6]?.getD 0) (ys[b + 7]?.getD 0) k)
    else []
  else []

/-- Reusable `BImp` subroutine pushing `emitOffPts (regs rC5) (regs rMx) (regs rMy) offs` to output buffer.
    Writes ONLY `rTmp` and `r14`! -/
def emitFixedPtsBImp (rMx rMy rC5 rTmp : Fin 16) : List (ℕ × ℕ) → BImp
  | [] => .skip
  | p :: tl =>
      bSeq [
        .assign rTmp (.add (.reg rMx) (.const p.1)),
        pushEncZSubBImp rTmp rC5,
        .assign rTmp (.add (.reg rMy) (.const p.2)),
        pushEncZSubBImp rTmp rC5,
        emitFixedPtsBImp rMx rMy rC5 rTmp tl
      ]

lemma emitFixedPtsBImp_ok (rMx rMy rC5 rTmp : Fin 16) (offs : List (ℕ × ℕ)) :
    (emitFixedPtsBImp rMx rMy rC5 rTmp offs).ok = true := by
  induction offs with
  | nil => rfl
  | cons p tl ih =>
    simp [emitFixedPtsBImp, bSeq, BImp.ok, RExpr.depth, pushEncZSubBImp_ok, ih]

lemma emitFixedPtsBImp_writesReg (rMx rMy rC5 rTmp : Fin 16) (offs : List (ℕ × ℕ)) (r : Fin 16) :
    (emitFixedPtsBImp rMx rMy rC5 rTmp offs).writesReg r = true → r = rTmp ∨ r = 14 := by
  induction offs with
  | nil => simp [emitFixedPtsBImp, BImp.writesReg]
  | cons p tl ih =>
    simp only [emitFixedPtsBImp, bSeq, BImp.writesReg, pushEncZSubBImp_writesReg, Bool.or_eq_true, beq_iff_eq,
      Bool.false_eq_true, or_false]
    rintro (rfl | rfl | rfl | rfl | htl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact ih htl

lemma emitFixedPtsBImp_run {rMx rMy rC5 rTmp : Fin 16}
    (hTMx : rTmp ≠ rMx) (hTMy : rTmp ≠ rMy) (hTC5 : rTmp ≠ rC5) (hT13 : rTmp ≠ 13) (hT14 : rTmp ≠ 14)
    (hMx14 : rMx ≠ 14) (hMy14 : rMy ≠ 14) (hC514 : rC5 ≠ 14)
    {s : ImpState} {mx my c5 outB outLen V M : ℕ} (offs : List (ℕ × ℕ))
    (hMx : s.regs rMx = mx) (hMy : s.regs rMy = my) (hC5 : s.regs rC5 = c5)
    (h13 : s.regs 13 = outB) (h14 : s.regs 14 = outLen)
    (hOff : ∀ p ∈ offs, p.1 ≤ 10 ∧ p.2 ≤ 10)
    (hV : 2 * (mx + my + c5 + 20) + 20 ≤ V)
    (houtV : outB + outLen + 2 * offs.length + 1 ≤ V)
    (houtM : outB + outLen + 2 * offs.length + 1 ≤ M) :
    ∃ sf : ImpState,
      (emitFixedPtsBImp rMx rMy rC5 rTmp offs).Run s sf (offs.length * 90 + 1) V M ∧
      sf.out = s.out ∧ sf.regs 14 = outLen + 2 * offs.length ∧
      (∀ r, r ≠ rTmp → r ≠ 14 → sf.regs r = s.regs r) ∧
      (∀ i < outB + outLen, memRead sf.mem i = memRead s.mem i) ∧
      (∀ j (hj : j < (emitOffPts c5 mx my offs).length),
        memRead sf.mem (outB + outLen + j) = (emitOffPts c5 mx my offs)[j]'hj) := by
  induction offs generalizing s outLen with
  | nil =>
    exact ⟨s, BImp.Run.skip s V M, rfl, by simpa using h14, fun _ _ _ => rfl, fun _ _ => rfl,
      fun j hj => by simp [emitOffPts] at hj⟩
  | cons p tl ih =>
    have hp10 := hOff p (List.mem_cons_self ..)
    obtain ⟨s1, hs1_eq, hs1_out, hs1_mem, hs1_rT, hs1_o⟩ := exists_setReg s rTmp (mx + p.1)
    have hp1 : (BImp.assign rTmp (.add (.reg rMx) (.const p.1))).Run s s1 10 V M :=
      (imp_assign_step hs1_eq (by simp [RExpr.eval, hMx])
        (by simp only [RExpr.maxVal, RExpr.eval, hMx, max_le_iff]; clear * - hp10 hV; omega)).mono
        (by simp [RExpr.steps]) le_rfl le_rfl
    obtain ⟨s2, hp2, hs2_out, hs2_r14, hs2_o, hm2, hmo2⟩ :=
      pushEncZSubBImp_run (rA := rTmp) (rB := rC5) (s := s1) (a := mx + p.1) (b := c5)
        (outB := outB) (outLen := outLen) (V := V) (M := M)
        hs1_rT (by rw [hs1_o rC5 hTC5.symm, hC5]) (by rw [hs1_o 13 hT13.symm, h13])
        (by rw [hs1_o 14 hT14.symm, h14]) (by clear * - hp10 hV; omega)
        (by clear * - houtV; omega) (by clear * - houtM; omega)
    have hs2_My : s2.regs rMy = my := by rw [hs2_o rMy hMy14, hs1_o rMy hTMy.symm, hMy]
    obtain ⟨s3, hs3_eq, hs3_out, hs3_mem, hs3_rT, hs3_o⟩ := exists_setReg s2 rTmp (my + p.2)
    have hp3 : (BImp.assign rTmp (.add (.reg rMy) (.const p.2))).Run s2 s3 10 V M :=
      (imp_assign_step hs3_eq (by simp [RExpr.eval, hs2_My])
        (by simp only [RExpr.maxVal, RExpr.eval, hs2_My, max_le_iff]; clear * - hp10 hV; omega)).mono
        (by simp [RExpr.steps]) le_rfl le_rfl
    obtain ⟨s4, hp4, hs4_out, hs4_r14, hs4_o, hm4, hmo4⟩ :=
      pushEncZSubBImp_run (rA := rTmp) (rB := rC5) (s := s3) (a := my + p.2) (b := c5)
        (outB := outB) (outLen := outLen + 1) (V := V) (M := M)
        hs3_rT (by rw [hs3_o rC5 hTC5.symm, hs2_o rC5 hC514, hs1_o rC5 hTC5.symm, hC5])
        (by rw [hs3_o 13 hT13.symm, hs2_o 13 (by decide), hs1_o 13 hT13.symm, h13])
        (by rw [hs3_o 14 hT14.symm, hs2_r14]) (by clear * - hp10 hV; omega)
        (by simp only [List.length_cons] at houtV; clear * - houtV; omega)
        (by simp only [List.length_cons] at houtM; clear * - houtM; omega)
    have hs4_o_s : ∀ r, r ≠ rTmp → r ≠ 14 → s4.regs r = s.regs r := fun r hrt hr14 => by
      rw [hs4_o r hr14, hs3_o r hrt, hs2_o r hr14, hs1_o r hrt]
    obtain ⟨sf, hp5, hsf_out, hsf_r14, hsf_o, hsf_pre, hsf_hi⟩ :=
      ih (s := s4) (outLen := outLen + 2)
        (by rw [hs4_o_s rMx hTMx.symm hMx14, hMx])
        (by rw [hs4_o_s rMy hTMy.symm hMy14, hMy])
        (by rw [hs4_o_s rC5 hTC5.symm hC514, hC5])
        (by rw [hs4_o_s 13 hT13.symm (by decide), h13])
        hs4_r14 (fun q hq => hOff q (List.mem_cons_of_mem _ hq))
        (by simp only [List.length_cons] at houtV; clear * - houtV; omega)
        (by simp only [List.length_cons] at houtM; clear * - houtM; omega)
    have hfull : (emitFixedPtsBImp rMx rMy rC5 rTmp (p :: tl)).Run s sf ((p :: tl).length * 90 + 1) V M :=
      (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (BImp.Run.skip sf V M)))))).mono
        (by simp only [List.length_cons]; omega) le_rfl le_rfl
    refine ⟨sf, hfull, hsf_out.trans (hs4_out.trans (hs3_out.trans (hs2_out.trans hs1_out))),
      by simp only [List.length_cons]; rw [hsf_r14]; omega,
      fun r hrt hr14 => (hsf_o r hrt hr14).trans (hs4_o_s r hrt hr14),
      fun i hi => by rw [hsf_pre i (by omega), hmo4 i (by omega), hs3_mem, hmo2 i (by omega), hs1_mem],
      fun j hj => ?_⟩
    have hcons : emitOffPts c5 mx my (p :: tl) = [encZSubNat (mx + p.1) c5, encZSubNat (my + p.2) c5] ++ emitOffPts c5 mx my tl := rfl
    have hget : (emitOffPts c5 mx my (p :: tl))[j]'hj =
        ([encZSubNat (mx + p.1) c5, encZSubNat (my + p.2) c5] ++ emitOffPts c5 mx my tl)[j]'(by rw [← hcons]; exact hj) := by congr 1
    rw [hget]
    by_cases hj2 : j < 2
    · rw [List.getElem_append_left hj2]
      interval_cases j
      · rw [show outB + outLen + 0 = outB + outLen by omega, hsf_pre _ (by omega),
            hmo4 _ (by omega), hs3_mem, hm2]; rfl
      · rw [show outB + outLen + 1 = outB + (outLen + 1) by omega, hsf_pre _ (by omega), hm4]; rfl
    · rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega),
          show outB + outLen + j = outB + (outLen + 2) + (j - 2) by omega]
      exact hsf_hi (j - 2) (by rw [hcons, List.length_append] at hj; change j < 2 + (emitOffPts c5 mx my tl).length at hj; omega)

/-- Reusable `BImp` subroutine emitting `orientOffItem (regs rU) (regs rV) (regs rW) (regs rC5) (regs rMx) (regs rMy) offs`.
    Uses `rU` as scratch for `emitFixedPtsBImp` (after pushing `rU, rV, rW`)! Writes ONLY `rU` and `r14`. -/
def emitOrientedOffItemBImp (rMx rMy rC5 rU rV rW : Fin 16) (offs : List (ℕ × ℕ)) : BImp :=
  .ifNz (.lt (.reg rU) (.reg rV))
    (bSeq [pushOut (.reg rU), pushOut (.reg rV), pushOut (.reg rW), pushOut (.const offs.length),
           emitFixedPtsBImp rMx rMy rC5 rU offs])
    (bSeq [pushOut (.reg rV), pushOut (.reg rU), pushOut (.reg rW), pushOut (.const offs.length),
           emitFixedPtsBImp rMx rMy rC5 rU offs.reverse])

lemma emitOrientedOffItemBImp_ok (rMx rMy rC5 rU rV rW : Fin 16) (offs : List (ℕ × ℕ)) :
    (emitOrientedOffItemBImp rMx rMy rC5 rU rV rW offs).ok = true := by
  have hp1 := pushOut_ok (.reg rU) (by simp [RExpr.depth])
  have hp2 := pushOut_ok (.reg rV) (by simp [RExpr.depth])
  have hp3 := pushOut_ok (.reg rW) (by simp [RExpr.depth])
  have hp4 := pushOut_ok (.const offs.length) (by simp [RExpr.depth])
  simp [emitOrientedOffItemBImp, bSeq, BImp.ok, RExpr.depth, hp1, hp2, hp3, hp4, emitFixedPtsBImp_ok]

lemma emitOrientedOffItemBImp_writesReg (rMx rMy rC5 rU rV rW : Fin 16) (offs : List (ℕ × ℕ)) (r : Fin 16) :
    (emitOrientedOffItemBImp rMx rMy rC5 rU rV rW offs).writesReg r = true → r = rU ∨ r = 14 := by
  simp only [emitOrientedOffItemBImp, bSeq, BImp.writesReg, pushOut_writesReg, Bool.or_eq_true, beq_iff_eq,
    Bool.false_eq_true, or_false]
  rintro ((rfl | rfl | rfl | rfl | h1) | (rfl | rfl | rfl | rfl | h2))
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact emitFixedPtsBImp_writesReg rMx rMy rC5 rU offs r h1
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact emitFixedPtsBImp_writesReg rMx rMy rC5 rU offs.reverse r h2

lemma emitOrientedOffItemBImp_run {rMx rMy rC5 rU rV rW : Fin 16}
    (hUMx : rU ≠ rMx) (hUMy : rU ≠ rMy) (hUC5 : rU ≠ rC5) (hU13 : rU ≠ 13) (hU14 : rU ≠ 14)
    (hMx14 : rMx ≠ 14) (hMy14 : rMy ≠ 14) (hC514 : rC5 ≠ 14) (hV14 : rV ≠ 14) (hW14 : rW ≠ 14)
    {s : ImpState} {mx my c5 u v w outB outLen V M : ℕ} (offs : List (ℕ × ℕ))
    (hMx : s.regs rMx = mx) (hMy : s.regs rMy = my) (hC5 : s.regs rC5 = c5)
    (hU : s.regs rU = u) (hV_r : s.regs rV = v) (hW : s.regs rW = w)
    (h13 : s.regs 13 = outB) (h14 : s.regs 14 = outLen)
    (hOff : ∀ p ∈ offs, p.1 ≤ 10 ∧ p.2 ≤ 10)
    (hV_b : max (2 * (mx + my + c5 + 20) + 20) (max u (max v (max w (offs.length + 10)))) ≤ V)
    (houtV : outB + outLen + 4 + 2 * offs.length + 1 ≤ V)
    (houtM : outB + outLen + 4 + 2 * offs.length + 1 ≤ M) :
    ∃ sf : ImpState,
      (emitOrientedOffItemBImp rMx rMy rC5 rU rV rW offs).Run s sf (offs.length * 90 + 140) V M ∧
      sf.out = s.out ∧ sf.regs 14 = outLen + 4 + 2 * offs.length ∧
      (∀ r, r ≠ rU → r ≠ 14 → sf.regs r = s.regs r) ∧
      (∀ i < outB + outLen, memRead sf.mem i = memRead s.mem i) ∧
      (∀ j (hj : j < (orientOffItem u v w c5 mx my offs).length),
        memRead sf.mem (outB + outLen + j) = (orientOffItem u v w c5 mx my offs)[j]'hj) := by
  have hcm : (RExpr.lt (.reg rU) (.reg rV)).maxVal s.regs s.mem ≤ V := by
    simp only [RExpr.maxVal, RExpr.eval, hU, hV_r, max_le_iff]; clear * - hV_b; omega
  have hbranch : ∀ (rA rB : Fin 16) (a b : ℕ) (pts : List (ℕ × ℕ)),
      s.regs rA = a → s.regs rB = b → rA ≠ 14 → rB ≠ 14 →
      a ≤ V → b ≤ V → pts.length = offs.length → (∀ p ∈ pts, p.1 ≤ 10 ∧ p.2 ≤ 10) →
      ∃ sf : ImpState,
        (bSeq [pushOut (.reg rA), pushOut (.reg rB), pushOut (.reg rW), pushOut (.const offs.length),
               emitFixedPtsBImp rMx rMy rC5 rU pts]).Run s sf (offs.length * 90 + 120) V M ∧
        sf.out = s.out ∧ sf.regs 14 = outLen + 4 + 2 * offs.length ∧
        (∀ r, r ≠ rU → r ≠ 14 → sf.regs r = s.regs r) ∧
        (∀ i < outB + outLen, memRead sf.mem i = memRead s.mem i) ∧
        (∀ j (hj : j < ([a, b, w, offs.length] ++ emitOffPts c5 mx my pts).length),
          memRead sf.mem (outB + outLen + j) = ([a, b, w, offs.length] ++ emitOffPts c5 mx my pts)[j]'hj) := by
    intro rA rB a b pts hrA hrB hA14 hB14 haV hbV hplen hptsOff
    obtain ⟨s1, hp1, ho1, h14_1, hi1, hm1, hmo1⟩ := exists_pushOut (e := .reg rA)
      (s := s) (base := outB) (len := outLen) (val := a) (V := V) (M := M) h13 h14
      (by simp [RExpr.eval, hrA]) (by simp [RExpr.maxVal, hrA, haV]) (by clear * - houtV; omega) (by clear * - houtM; omega)
    obtain ⟨s2, hp2, ho2, h14_2, hi2, hm2, hmo2⟩ := exists_pushOut (e := .reg rB)
      (s := s1) (base := outB) (len := outLen + 1) (val := b) (V := V) (M := M)
      (by rw [hi1 13 (by decide), h13]) h14_1
      (by simp [RExpr.eval, hi1 rB hB14, hrB]) (by simp [RExpr.maxVal, hi1 rB hB14, hrB, hbV])
      (by clear * - houtV; omega) (by clear * - houtM; omega)
    obtain ⟨s3, hp3, ho3, h14_3, hi3, hm3, hmo3⟩ := exists_pushOut (e := .reg rW)
      (s := s2) (base := outB) (len := outLen + 2) (val := w) (V := V) (M := M)
      (by rw [hi2 13 (by decide), hi1 13 (by decide), h13]) h14_2
      (by simp [RExpr.eval, hi2 rW hW14, hi1 rW hW14, hW])
      (by simp [RExpr.maxVal, hi2 rW hW14, hi1 rW hW14, hW]; clear * - hV_b; omega)
      (by clear * - houtV; omega) (by clear * - houtM; omega)
    obtain ⟨s4, hp4, ho4, h14_4, hi4, hm4, hmo4⟩ := exists_pushOut (e := .const offs.length)
      (s := s3) (base := outB) (len := outLen + 3) (val := offs.length) (V := V) (M := M)
      (by rw [hi3 13 (by decide), hi2 13 (by decide), hi1 13 (by decide), h13]) h14_3
      (by simp [RExpr.eval]) (by simp [RExpr.maxVal]; clear * - hV_b; omega)
      (by clear * - houtV; omega) (by clear * - houtM; omega)
    have hs4_o : ∀ r ≠ (14 : Fin 16), s4.regs r = s.regs r := fun r hr => by
      rw [hi4 r hr, hi3 r hr, hi2 r hr, hi1 r hr]
    obtain ⟨sf, hp5, ho5, h14_5, hi5, hpre5, hhi5⟩ :=
      emitFixedPtsBImp_run (rMx := rMx) (rMy := rMy) (rC5 := rC5) (rTmp := rU)
        hUMx hUMy hUC5 hU13 hU14 hMx14 hMy14 hC514 (s := s4) (mx := mx) (my := my) (c5 := c5)
        (outB := outB) (outLen := outLen + 4) (V := V) (M := M) pts
        (by rw [hs4_o rMx hMx14, hMx]) (by rw [hs4_o rMy hMy14, hMy]) (by rw [hs4_o rC5 hC514, hC5])
        (by rw [hs4_o 13 (by decide), h13]) h14_4 hptsOff (by clear * - hV_b; omega)
        (by rw [hplen]; clear * - houtV; omega) (by rw [hplen]; clear * - houtM; omega)
    refine ⟨sf, (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (BImp.Run.skip sf V M)))))).mono
        (by dsimp only [RExpr.steps]; rw [hplen]; clear * -; omega) le_rfl le_rfl,
      ho5.trans (ho4.trans (ho3.trans (ho2.trans ho1))),
      by rw [h14_5, hplen],
      fun r hru hr14 => (hi5 r hru hr14).trans (hs4_o r hr14),
      fun i hi => by rw [hpre5 i (by clear * - hi; omega), hmo4 i (by clear * - hi; omega),
        hmo3 i (by clear * - hi; omega), hmo2 i (by clear * - hi; omega), hmo1 i (by clear * - hi; omega)],
      fun j hj => ?_⟩
    by_cases hj4 : j < 4
    · rw [List.getElem_append_left hj4]
      interval_cases j
      · rw [show outB + outLen + 0 = outB + outLen by clear * -; omega, hpre5 _ (by clear * -; omega),
            hmo4 _ (by clear * -; omega), hmo3 _ (by clear * -; omega), hmo2 _ (by clear * -; omega), hm1]; rfl
      · rw [show outB + outLen + 1 = outB + (outLen + 1) by clear * -; omega, hpre5 _ (by clear * -; omega),
            hmo4 _ (by clear * -; omega), hmo3 _ (by clear * -; omega), hm2]; rfl
      · rw [show outB + outLen + 2 = outB + (outLen + 2) by clear * -; omega, hpre5 _ (by clear * -; omega),
            hmo4 _ (by clear * -; omega), hm3]; rfl
      · rw [show outB + outLen + 3 = outB + (outLen + 3) by clear * -; omega, hpre5 _ (by clear * -; omega), hm4]; rfl
    · rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; clear * - hj4; omega),
          show outB + outLen + j = outB + (outLen + 4) + (j - 4) by clear * - hj4; omega]
      exact hhi5 (j - 4) (by rw [List.length_append] at hj; change j < 4 + (emitOffPts c5 mx my pts).length at hj; clear * - hj hj4; omega)
  by_cases hlt : u < v
  · obtain ⟨sf, hrun, ho, h14', hi, hpre, hhi⟩ := hbranch rU rV u v offs hU hV_r hU14 hV14
      (by clear * - hV_b; omega) (by clear * - hV_b; omega) rfl hOff
    refine ⟨sf, (BImp.Run.ifNz_true (by simp [RExpr.eval, hU, hV_r, hlt]) hcm hrun).mono
        (by dsimp only [RExpr.steps]; clear * -; omega) le_rfl le_rfl, ho, h14', hi, hpre, ?_⟩
    intro j hj; simp only [orientOffItem, hlt, ↓reduceIte] at hj ⊢; exact hhi j hj
  · obtain ⟨sf, hrun, ho, h14', hi, hpre, hhi⟩ := hbranch rV rU v u offs.reverse hV_r hU hV14 hU14
      (by clear * - hV_b; omega) (by clear * - hV_b; omega) (List.length_reverse)
      (fun p hp => hOff p (List.mem_reverse.mp hp))
    refine ⟨sf, (BImp.Run.ifNz_false (by simp [RExpr.eval, hU, hV_r, hlt]) hcm hrun).mono
        (by dsimp only [RExpr.steps]; clear * -; omega) le_rfl le_rfl, ho, h14', hi, hpre, ?_⟩
    intro j hj; simp only [orientOffItem, hlt, ↓reduceIte] at hj ⊢; exact hhi j hj

/-- `BImp` subroutine emitting Part 1 (first 5 items, 52 words) for crossing `k` (`r8 = cpBase + 8*k`, `r9 = mx`, `r10 = my`). -/
def crossEmitPart1BImp : BImp :=
  bSeq [
    -- Item 1: `(A_k, B_k, 2*s0^2, 0)`
    pushOut (.add (.reg 1) (.mul (.const 2) (.reg 6))),
    pushOut (.add (.add (.reg 1) (.mul (.const 2) (.reg 6))) (.const 1)),
    pushOut (.mul (.const 4) (.mul (.reg 5) (.reg 5))),
    pushOut (.const 0),
    -- Item 2: `(vW, A_k, 4*s0*wH, cbWA)`
    pushOut (.load (.reg 8)),
    pushOut (.add (.reg 1) (.mul (.const 2) (.reg 6))),
    .assign 11 (.mul (.const 4) (.reg 5)),
    .assign 12 (.load (.add (.reg 8) (.const 6))),
    encZScaleBImp 11 12 12,
    pushOut (.reg 12),
    pushOut (.const 4),
    emitFixedPtsBImp 9 10 4 15 cbWA_off,
    -- Item 3: `(vN, A_k, 4*s0*wV, cbNA)`
    pushOut (.load (.add (.reg 8) (.const 3))),
    pushOut (.add (.reg 1) (.mul (.const 2) (.reg 6))),
    .assign 12 (.load (.add (.reg 8) (.const 7))),
    encZScaleBImp 11 12 12,
    pushOut (.reg 12),
    pushOut (.const 4),
    emitFixedPtsBImp 9 10 4 15 cbNA_off,
    -- Item 4: `(vS, B_k, 4*s0, cbSB)`
    pushOut (.load (.add (.reg 8) (.const 2))),
    pushOut (.add (.add (.reg 1) (.mul (.const 2) (.reg 6))) (.const 1)),
    pushOut (.mul (.const 8) (.reg 5)),
    pushOut (.const 4),
    emitFixedPtsBImp 9 10 4 15 cbSB_off,
    -- Item 5: `(vE, B_k, 4*s0, cbEB)`
    pushOut (.load (.add (.reg 8) (.const 1))),
    pushOut (.add (.add (.reg 1) (.mul (.const 2) (.reg 6))) (.const 1)),
    pushOut (.mul (.const 8) (.reg 5)),
    pushOut (.const 4),
    emitFixedPtsBImp 9 10 4 15 cbEB_off
  ]

/-- `BImp` subroutine emitting Part 2 (last 4 oriented `V_e` items, 72 words) for crossing `k`. -/
def crossEmitPart2BImp : BImp :=
  bSeq [
    -- Item 6: `orient(vW, vN, 4*wH*wV, cbWN)`
    .assign 11 (.load (.add (.reg 8) (.const 6))),
    .assign 12 (.load (.add (.reg 8) (.const 7))),
    encZMulBImp 11 12 15 10,
    encZScaleConstBImp 4 15 15,
    .assign 10 (.load (.add (.reg 8) (.const 5))),
    .assign 11 (.load (.reg 8)),
    .assign 12 (.load (.add (.reg 8) (.const 3))),
    emitOrientedOffItemBImp 9 10 4 11 12 15 cbWN_off,
    -- Item 7: `orient(vS, vE, 4, cbSE)`
    .assign 11 (.load (.add (.reg 8) (.const 2))),
    .assign 12 (.load (.add (.reg 8) (.const 1))),
    .assign 15 (.const 8),
    emitOrientedOffItemBImp 9 10 4 11 12 15 cbSE_off,
    -- Item 8: `orient(vW, vS, -4*wH, cbWS)`
    .assign 11 (.load (.reg 8)),
    .assign 12 (.load (.add (.reg 8) (.const 2))),
    .assign 15 (.load (.add (.reg 8) (.const 6))),
    encZScaleConstBImp 4 15 15,
    encZNegBImp 15 15,
    emitOrientedOffItemBImp 9 10 4 11 12 15 cbWS_off,
    -- Item 9: `orient(vN, vE, -4*wV, cbNE)`
    .assign 11 (.load (.add (.reg 8) (.const 3))),
    .assign 12 (.load (.add (.reg 8) (.const 1))),
    .assign 15 (.load (.add (.reg 8) (.const 7))),
    encZScaleConstBImp 4 15 15,
    encZNegBImp 15 15,
    emitOrientedOffItemBImp 9 10 4 11 12 15 cbNE_off
  ]

/-- Full crossing-item emitter body for loop index `r6 = k`. -/
def crossEmitOneBImp : BImp :=
  bSeq [
    .assign 8 (.add (.reg 0) (.mul (.const 8) (.reg 6))),
    .assign 9 (.load (.add (.reg 8) (.const 4))),
    .assign 10 (.load (.add (.reg 8) (.const 5))),
    crossEmitPart1BImp,
    crossEmitPart2BImp
  ]

lemma crossEmitPart1BImp_ok : crossEmitPart1BImp.ok = true := by
  simp [crossEmitPart1BImp, bSeq, BImp.ok, RExpr.depth, pushOut_ok, encZScaleBImp_ok, emitFixedPtsBImp_ok]

lemma crossEmitPart2BImp_ok : crossEmitPart2BImp.ok = true := by
  simp [crossEmitPart2BImp, bSeq, BImp.ok, RExpr.depth, encZMulBImp_ok, encZScaleConstBImp_ok,
    encZNegBImp_ok, emitOrientedOffItemBImp_ok]

lemma crossEmitOneBImp_ok : crossEmitOneBImp.ok = true := by
  simp [crossEmitOneBImp, bSeq, BImp.ok, RExpr.depth, crossEmitPart1BImp_ok, crossEmitPart2BImp_ok]

lemma crossEmitOneBImp_writesReg_ne (r : Fin 16) (hr : r = 6 ∨ r = 7) :
    crossEmitOneBImp.writesReg r = false := by
  have h1 : ∀ offs, (emitFixedPtsBImp 9 10 4 15 offs).writesReg r = false := fun offs => by
    cases h : (emitFixedPtsBImp 9 10 4 15 offs).writesReg r
    · rfl
    · rcases emitFixedPtsBImp_writesReg 9 10 4 15 offs r h with rfl | rfl <;> cases hr <;> contradiction
  have h2 : ∀ offs, (emitOrientedOffItemBImp 9 10 4 11 12 15 offs).writesReg r = false := fun offs => by
    cases h : (emitOrientedOffItemBImp 9 10 4 11 12 15 offs).writesReg r
    · rfl
    · rcases emitOrientedOffItemBImp_writesReg 9 10 4 11 12 15 offs r h with rfl | rfl <;> cases hr <;> contradiction
  have h67 : (8 == r) = false ∧ (9 == r) = false ∧ (10 == r) = false ∧ (11 == r) = false ∧
      (12 == r) = false ∧ (14 == r) = false ∧ (15 == r) = false := by
    rcases hr with rfl | rfl <;> decide
  simp [crossEmitOneBImp, crossEmitPart1BImp, crossEmitPart2BImp, bSeq, BImp.writesReg,
    pushOut_writesReg, encZScaleBImp_writesReg, encZScaleConstBImp_writesReg, encZNegBImp_writesReg,
    encZMulBImp, h1, h2, h67]

/-- **Pass 9A-2 `BImp` program**: computes `crossEmitFlat` in `O(L)` steps! -/
def crossEmitBImp : BImp :=
  bSeq [
    .assign 13 (.reg 0),
    .assign 14 (.const 0),
    .ifNz (.eq (.lt (.reg 13) (.const 9)) (.const 0)) (bSeq [
      .assign 1 (.load (.const 0)),
      .assign 2 (.load (.const 7)),
      .assign 3 (.load (.const 8)),
      .assign 4 (.add (.load (.const 5)) (.const 5)),
      .assign 5 (.load (.const 6)),
      .assign 0 (.add (.add (.const 9) (.mul (.const 2) (.reg 1))) (.mul (.const 3) (.reg 2))),
      .ifNz (.eq (.reg 13) (.add (.reg 0) (.mul (.const 8) (.reg 3)))) (bSeq [
        -- Loop 1: compute `r8 = addShift`
        .assign 8 (.mul (.reg 5) (.reg 5)),
        .assign 8 (.mul (.const 6) (.mul (.reg 8) (.reg 3))),
        .forLoop 6 7 (.reg 3) (bSeq [
          .assign 9 (.add (.reg 0) (.mul (.const 8) (.reg 6))),
          .assign 10 (.div (.load (.add (.reg 9) (.const 6))) (.const 2)),
          .assign 11 (.div (.load (.add (.reg 9) (.const 7))) (.const 2)),
          .assign 8 (.add (.reg 8) (.mul (.const 6) (.add (.add (.mul (.reg 10) (.reg 10)) (.mul (.reg 11) (.reg 11))) (.const 2))))
        ]),
        -- Emit 5-word header `[N + 2*M, nTri + 9*M, ecs', ealpha', ebeta']`
        pushOut (.add (.reg 1) (.mul (.const 2) (.reg 3))),
        pushOut (.add (.reg 2) (.mul (.const 9) (.reg 3))),
        .assign 9 (.load (.const 2)),
        encZScaleConstBImp 4 9 9,
        .assign 10 (.mul (.const 2) (.reg 8)),
        encZAddBImp 9 10 9,
        pushOut (.reg 9),
        .assign 9 (.load (.const 3)),
        encZScaleConstBImp 4 9 9,
        .assign 10 (.const 2),
        encZAddBImp 9 10 9,
        pushOut (.reg 9),
        .assign 9 (.load (.const 4)),
        encZScaleConstBImp 4 9 9,
        .assign 10 (.const 3),
        encZAddBImp 9 10 9,
        pushOut (.reg 9),
        -- Loop 2: emit `2*N` original site words
        .forLoop 6 7 (.mul (.const 2) (.reg 1)) (pushOut (.load (.add (.const 9) (.reg 6)))),
        -- Loop 3: emit `4*M` new dimer site words `A_k, B_k`
        .forLoop 6 7 (.reg 3) (bSeq [
          .assign 9 (.add (.reg 0) (.mul (.const 8) (.reg 6))),
          .assign 10 (.load (.add (.reg 9) (.const 4))),
          .assign 11 (.load (.add (.reg 9) (.const 5))),
          emitFixedPtsBImp 10 11 4 12 [(4, 6), (5, 5)]
        ]),
        -- Loop 4: emit `4*nTri` scaled tri-edge items
        .forLoop 6 7 (.reg 2) (bSeq [
          .assign 9 (.add (.add (.const 9) (.mul (.const 2) (.reg 1))) (.mul (.const 3) (.reg 6))),
          pushOut (.load (.reg 9)),
          pushOut (.load (.add (.reg 9) (.const 1))),
          .assign 10 (.load (.add (.reg 9) (.const 2))),
          encZScaleConstBImp 4 10 10,
          pushOut (.reg 10),
          pushOut (.const 0)
        ]),
        -- Loop 5: emit `124*M` crossing items
        .forLoop 6 7 (.reg 3) crossEmitOneBImp
      ]) .skip
    ]) .skip
  ]

lemma crossEmitBImp_ok : crossEmitBImp.ok = true := by
  have h1 : (emitFixedPtsBImp 10 11 4 12 [(4, 6), (5, 5)]).writesReg 6 = false := by
    cases h : (emitFixedPtsBImp 10 11 4 12 [(4, 6), (5, 5)]).writesReg 6
    · rfl
    · rcases emitFixedPtsBImp_writesReg 10 11 4 12 _ 6 h with h' | h' <;> cases h'
  have h2 : (emitFixedPtsBImp 10 11 4 12 [(4, 6), (5, 5)]).writesReg 7 = false := by
    cases h : (emitFixedPtsBImp 10 11 4 12 [(4, 6), (5, 5)]).writesReg 7
    · rfl
    · rcases emitFixedPtsBImp_writesReg 10 11 4 12 _ 7 h with h' | h' <;> cases h'
  simp [crossEmitBImp, bSeq, BImp.ok, BImp.writesReg, RExpr.depth, pushOut_ok, pushOut_writesReg,
    encZScaleConstBImp_ok, encZScaleConstBImp_writesReg, encZAddBImp_ok, encZAddBImp_writesReg,
    emitFixedPtsBImp_ok, crossEmitOneBImp_ok, crossEmitOneBImp_writesReg_ne, h1, h2]

/-- Helper: memory verification for appending two slices of known lengths at `outB + outLen`. -/
lemma mem_append_getElem {outB outLen : ℕ} {mem : ℕ → ℕ} {l1 l2 : List ℕ}
    (h1 : ∀ j (hj : j < l1.length), mem (outB + outLen + j) = l1[j]'hj)
    (h2 : ∀ j (hj : j < l2.length), mem (outB + (outLen + l1.length) + j) = l2[j]'hj) :
    ∀ j (hj : j < (l1 ++ l2).length), mem (outB + outLen + j) = (l1 ++ l2)[j]'hj := fun j hj => by
  by_cases hlt : j < l1.length
  · rw [List.getElem_append_left hlt]; exact h1 j hlt
  · rw [List.getElem_append_right (by clear * - hlt; omega),
        show outB + outLen + j = outB + (outLen + l1.length) + (j - l1.length) by clear * - hlt; omega]
    exact h2 (j - l1.length) (by rw [List.length_append] at hj; clear * - hj hlt; omega)

set_option maxHeartbeats 1600000 in
/-- Helper: verify `crossEmitPart1BImp` pushes the 52 words of `crossEmitPart1` and preserves `r0..r10, r13`. -/
lemma crossEmitPart1BImp_run {s : ImpState}
    {N c5 s0 k recB vW vE vS vN mx my ewH ewV B outB outLen V M : ℕ}
    (hr1 : s.regs 1 = N) (hr4 : s.regs 4 = c5) (hr5 : s.regs 5 = s0) (hr6 : s.regs 6 = k)
    (hr8 : s.regs 8 = recB) (hr9 : s.regs 9 = mx) (hr10 : s.regs 10 = my)
    (hr13 : s.regs 13 = outB) (hr14 : s.regs 14 = outLen)
    (hlo : recB + 8 ≤ outB)
    (hm0 : memRead s.mem recB = vW) (hm1 : memRead s.mem (recB + 1) = vE)
    (hm2 : memRead s.mem (recB + 2) = vS) (hm3 : memRead s.mem (recB + 3) = vN)
    (hm6 : memRead s.mem (recB + 6) = ewH) (hm7 : memRead s.mem (recB + 7) = ewV)
    (hB : vW ≤ B ∧ vE ≤ B ∧ vS ≤ B ∧ vN ≤ B ∧ mx ≤ B ∧ my ≤ B ∧ ewH ≤ B ∧ ewV ≤ B ∧ c5 ≤ B + 5 ∧ s0 ≤ B ∧ N + 2 * k + 2 ≤ B ∧ recB + 8 ≤ B)
    (hV : 16 * (B * B) + 20 * B + outB + outLen + 200 ≤ V)
    (hM : outB + outLen + 60 ≤ M) :
    let out1 := crossEmitPart1 N s0 c5 vW vE vS vN mx my ewH ewV k
    ∃ sf : ImpState,
      crossEmitPart1BImp.Run s sf 2200 V M ∧
      sf.out = s.out ∧ sf.regs 14 = outLen + 52 ∧
      (∀ r : Fin 16, r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → sf.regs r = s.regs r) ∧
      (∀ i < outB + outLen, memRead sf.mem i = memRead s.mem i) ∧
      (∀ j (hj : j < out1.length), memRead sf.mem (outB + outLen + j) = out1[j]'hj) := by
  intro out1
  obtain ⟨hvW, hvE, hvS, hvN, hmx, hmy, hewH, hewV, hc5, hs0, hNk, hrecB⟩ := hB
  have hB2 : B ≤ B * B + 1 := by nlinarith only []
  have hs0_sq : s0 * s0 ≤ B * B := Nat.mul_le_mul hs0 hs0
  have h4s0_ewH : 2 * (4 * s0 * (ewH / 2)) + 2 ≤ 8 * (B * B) + 2 := by
    have h1 : s0 * (ewH / 2) ≤ B * B := Nat.mul_le_mul hs0 (by omega)
    nlinarith only [h1]
  have h4s0_ewV : 2 * (4 * s0 * (ewV / 2)) + 2 ≤ 8 * (B * B) + 2 := by
    have h1 : s0 * (ewV / 2) ≤ B * B := Nat.mul_le_mul hs0 (by omega)
    nlinarith only [h1]
  have hscH_le : encZScaleNat (4 * s0) ewH ≤ 8 * (B * B) + 2 := by
    unfold encZScaleNat; split_ifs <;> omega
  have hscV_le : encZScaleNat (4 * s0) ewV ≤ 8 * (B * B) + 2 := by
    unfold encZScaleNat; split_ifs <;> omega
  set aIdx := N + 2 * k; set bIdx := N + 2 * k + 1
  -- Item 1: `[aIdx, bIdx, 4 * (s0 * s0), 0]` (4 words)
  obtain ⟨t1, hp1, ho1, h14_1, hi1, hm_t1, hmo1⟩ := exists_pushOut (e := .add (.reg 1) (.mul (.const 2) (.reg 6)))
    (s := s) (base := outB) (len := outLen) (val := aIdx) (V := V) (M := M) hr13 hr14
    (by simp [RExpr.eval, hr1, hr6, aIdx])
    (by simp only [RExpr.maxVal, RExpr.eval, hr1, hr6, max_le_iff]; clear * - hNk hB2 hV; omega)
    (by clear * - hV; omega) (by clear * - hM; omega)
  obtain ⟨t2, hp2, ho2, h14_2, hi2, hm_t2, hmo2⟩ := exists_pushOut (e := .add (.add (.reg 1) (.mul (.const 2) (.reg 6))) (.const 1))
    (s := t1) (base := outB) (len := outLen + 1) (val := bIdx) (V := V) (M := M)
    (by rw [hi1 13 (by decide), hr13]) h14_1
    (by simp [RExpr.eval, hi1 1 (by decide), hi1 6 (by decide), hr1, hr6, bIdx])
    (by simp only [RExpr.maxVal, RExpr.eval, hi1 1 (by decide), hi1 6 (by decide), hr1, hr6, max_le_iff]; clear * - hNk hB2 hV; omega)
    (by clear * - hV; omega) (by clear * - hM; omega)
  obtain ⟨t3, hp3, ho3, h14_3, hi3, hm_t3, hmo3⟩ := exists_pushOut (e := .mul (.const 4) (.mul (.reg 5) (.reg 5)))
    (s := t2) (base := outB) (len := outLen + 2) (val := 4 * (s0 * s0)) (V := V) (M := M)
    (by rw [hi2 13 (by decide), hi1 13 (by decide), hr13]) h14_2
    (by simp [RExpr.eval, hi2 5 (by decide), hi1 5 (by decide), hr5])
    (by simp only [RExpr.maxVal, RExpr.eval, hi2 5 (by decide), hi1 5 (by decide), hr5, max_le_iff]; clear * - hs0 hs0_sq hV; omega)
    (by clear * - hV; omega) (by clear * - hM; omega)
  obtain ⟨t4, hp4, ho4, h14_4, hi4, hm_t4, hmo4⟩ := exists_pushOut (e := .const 0)
    (s := t3) (base := outB) (len := outLen + 3) (val := 0) (V := V) (M := M)
    (by rw [hi3 13 (by decide), hi2 13 (by decide), hi1 13 (by decide), hr13]) h14_3
    (by simp [RExpr.eval]) (by simp [RExpr.maxVal]) (by clear * - hV; omega) (by clear * - hM; omega)
  have ht4_o : ∀ r ≠ (14 : Fin 16), t4.regs r = s.regs r := fun r hr => by
    rw [hi4 r hr, hi3 r hr, hi2 r hr, hi1 r hr]
  have ht4_pre : ∀ i < outB + outLen, memRead t4.mem i = memRead s.mem i := fun i hi => by
    rw [hmo4 i (by clear * - hi; omega), hmo3 i (by clear * - hi; omega),
        hmo2 i (by clear * - hi; omega), hmo1 i (by clear * - hi; omega)]
  have ht4_hi : ∀ j (hj : j < ([aIdx, bIdx, 4 * (s0 * s0), 0]).length),
      memRead t4.mem (outB + outLen + j) = ([aIdx, bIdx, 4 * (s0 * s0), 0])[j]'hj := fun j hj => by
    have hj4 : j < 4 := hj; interval_cases j
    · rw [show outB + outLen + 0 = outB + outLen by clear * -; omega,
          hmo4 _ (by clear * -; omega), hmo3 _ (by clear * -; omega), hmo2 _ (by clear * -; omega), hm_t1]; rfl
    · rw [show outB + outLen + 1 = outB + (outLen + 1) by clear * -; omega,
          hmo4 _ (by clear * -; omega), hmo3 _ (by clear * -; omega), hm_t2]; rfl
    · rw [show outB + outLen + 2 = outB + (outLen + 2) by clear * -; omega, hmo4 _ (by clear * -; omega), hm_t3]; rfl
    · rw [show outB + outLen + 3 = outB + (outLen + 3) by clear * -; omega, hm_t4]; rfl
  -- Item 2: `[vW, aIdx, encZScaleNat (4*s0) ewH, 4] ++ emitOffPts c5 mx my cbWA_off` (12 words, len -> +16)
  have ht4_m0 : memRead t4.mem recB = vW := by rw [ht4_pre _ (by clear * - hlo; omega), hm0]
  obtain ⟨u1, hu1, hou1, h14_u1, hiu1, hm_u1, hmou1⟩ := exists_pushOut (e := .load (.reg 8))
    (s := t4) (base := outB) (len := outLen + 4) (val := vW) (V := V) (M := M)
    (by rw [ht4_o 13 (by decide), hr13]) h14_4
    (by simp [RExpr.eval, ht4_o 8 (by decide), hr8, ht4_m0])
    (by simp only [RExpr.maxVal, RExpr.eval, ht4_o 8 (by decide), hr8, ht4_m0, max_le_iff]; clear * - hvW hrecB hV; omega)
    (by clear * - hV; omega) (by clear * - hM; omega)
  obtain ⟨u2, hu2, hou2, h14_u2, hiu2, hm_u2, hmou2⟩ := exists_pushOut (e := .add (.reg 1) (.mul (.const 2) (.reg 6)))
    (s := u1) (base := outB) (len := outLen + 5) (val := aIdx) (V := V) (M := M)
    (by rw [hiu1 13 (by decide), ht4_o 13 (by decide), hr13]) h14_u1
    (by simp [RExpr.eval, hiu1 1 (by decide), hiu1 6 (by decide), ht4_o 1 (by decide), ht4_o 6 (by decide), hr1, hr6, aIdx])
    (by simp only [RExpr.maxVal, RExpr.eval, hiu1 1 (by decide), hiu1 6 (by decide), ht4_o 1 (by decide), ht4_o 6 (by decide), hr1, hr6, max_le_iff]; clear * - hNk hV; omega)
    (by clear * - hV; omega) (by clear * - hM; omega)
  obtain ⟨u3, hu3_eq, hou3, hmu3, hu3_11, hu3_o⟩ := exists_setReg u2 11 (4 * s0)
  have hu3 : (BImp.assign 11 (.mul (.const 4) (.reg 5))).Run u2 u3 10 V M :=
    (imp_assign_step hu3_eq (by simp [RExpr.eval, hiu2 5 (by decide), hiu1 5 (by decide), ht4_o 5 (by decide), hr5])
      (by simp only [RExpr.maxVal, RExpr.eval, hiu2 5 (by decide), hiu1 5 (by decide), ht4_o 5 (by decide), hr5, max_le_iff]; clear * - hs0 hV; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  have hu3_m6 : memRead u3.mem (recB + 6) = ewH := by
    rw [hmu3, hmou2 _ (by clear * - hlo; omega), hmou1 _ (by clear * - hlo; omega), ht4_pre _ (by clear * - hlo; omega), hm6]
  have hu3_8 : u3.regs 8 = recB := by rw [hu3_o 8 (by decide), hiu2 8 (by decide), hiu1 8 (by decide), ht4_o 8 (by decide), hr8]
  obtain ⟨u4, hu4_eq, hou4, hmu4, hu4_12, hu4_o⟩ := exists_setReg u3 12 ewH
  have hu4 : (BImp.assign 12 (.load (.add (.reg 8) (.const 6)))).Run u3 u4 15 V M :=
    (imp_assign_step hu4_eq (by simp [RExpr.eval, hu3_8, hu3_m6])
      (by simp only [RExpr.maxVal, RExpr.eval, hu3_8, hu3_m6, max_le_iff]; clear * - hewH hrecB hV; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  have hu4_11 : u4.regs 11 = 4 * s0 := by rw [hu4_o 11 (by decide), hu3_11]
  have hu5 : (encZScaleBImp 11 12 12).Run u4 (u4.setReg 12 (encZScaleNat (4 * s0) ewH)) 30 V M :=
    encZScaleBImp_run hu4_11 hu4_12 (by clear * - h4s0_ewH hs0 hewH hV; omega)
  set u5 := u4.setReg 12 (encZScaleNat (4 * s0) ewH)
  have hu5_o : ∀ r : Fin 16, r ≠ 11 → r ≠ 12 → r ≠ 14 → u5.regs r = s.regs r := fun r h11 h12 h14 => by
    simp only [u5, ImpState.setReg, Function.update_of_ne h12]
    rw [hu4_o r h12, hu3_o r h11, hiu2 r h14, hiu1 r h14, ht4_o r h14]
  have hu5_14 : u5.regs 14 = outLen + 6 := by
    simp only [u5, ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 12)]
    rw [hu4_o 14 (by decide), hu3_o 14 (by decide), h14_u2]
  have hu5_12 : u5.regs 12 = encZScaleNat (4 * s0) ewH := by simp [u5, ImpState.setReg]
  obtain ⟨u6, hu6, hou6, h14_u6, hiu6, hm_u6, hmou6⟩ := exists_pushOut (e := .reg 12)
    (s := u5) (base := outB) (len := outLen + 6) (val := encZScaleNat (4 * s0) ewH) (V := V) (M := M)
    (by rw [hu5_o 13 (by decide) (by decide) (by decide), hr13]) hu5_14
    (by simp [RExpr.eval, hu5_12]) (by simp [RExpr.maxVal, hu5_12]; clear * - hscH_le hV; omega)
    (by clear * - hV; omega) (by clear * - hM; omega)
  obtain ⟨u7, hu7, hou7, h14_u7, hiu7, hm_u7, hmou7⟩ := exists_pushOut (e := .const 4)
    (s := u6) (base := outB) (len := outLen + 7) (val := 4) (V := V) (M := M)
    (by rw [hiu6 13 (by decide), hu5_o 13 (by decide) (by decide) (by decide), hr13]) h14_u6
    (by simp [RExpr.eval]) (by simp [RExpr.maxVal]; clear * - hV; omega)
    (by clear * - hV; omega) (by clear * - hM; omega)
  have hu7_o : ∀ r : Fin 16, r ≠ 11 → r ≠ 12 → r ≠ 14 → u7.regs r = s.regs r := fun r h11 h12 h14 => by
    rw [hiu7 r h14, hiu6 r h14, hu5_o r h11 h12 h14]
  have hu7_11 : u7.regs 11 = 4 * s0 := by
    rw [hiu7 11 (by decide), hiu6 11 (by decide)]; simp [u5, ImpState.setReg, hu4_11]
  obtain ⟨u8, hu8, hou8, h14_u8, hiu8, hpre_u8, hhi_u8⟩ :=
    emitFixedPtsBImp_run (rMx := 9) (rMy := 10) (rC5 := 4) (rTmp := 15)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (s := u7) (mx := mx) (my := my) (c5 := c5) (outB := outB) (outLen := outLen + 8) (V := V) (M := M) cbWA_off
      (by rw [hu7_o 9 (by decide) (by decide) (by decide), hr9])
      (by rw [hu7_o 10 (by decide) (by decide) (by decide), hr10])
      (by rw [hu7_o 4 (by decide) (by decide) (by decide), hr4])
      (by rw [hu7_o 13 (by decide) (by decide) (by decide), hr13]) h14_u7
      (by intro p hp; simp only [cbWA_off, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> decide)
      (by clear * - hmx hmy hc5 hV; omega) (by simp only [cbWA_off, List.length_cons, List.length_nil]; clear * - hV; omega)
      (by simp only [cbWA_off, List.length_cons, List.length_nil]; clear * - hM; omega)
  have hu8_o : ∀ r : Fin 16, r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → u8.regs r = s.regs r := fun r h11 h12 h14 h15 => by
    rw [hiu8 r h15 h14, hu7_o r h11 h12 h14]
  have hu8_11 : u8.regs 11 = 4 * s0 := by rw [hiu8 11 (by decide) (by decide), hu7_11]
  have hu8_pre : ∀ i < outB + (outLen + 4), memRead u8.mem i = memRead t4.mem i := fun i hi => by
    rw [hpre_u8 i (by clear * - hi; omega), hmou7 i (by clear * - hi; omega), hmou6 i (by clear * - hi; omega)]
    simp only [u5, ImpState.setReg]; rw [hmu4, hmu3, hmou2 i (by clear * - hi; omega), hmou1 i (by clear * - hi; omega)]
  have hu8_item : ∀ j (hj : j < ([vW, aIdx, encZScaleNat (4 * s0) ewH, 4] ++ emitOffPts c5 mx my cbWA_off).length),
      memRead u8.mem (outB + (outLen + 4) + j) = ([vW, aIdx, encZScaleNat (4 * s0) ewH, 4] ++ emitOffPts c5 mx my cbWA_off)[j]'hj := by
    refine mem_append_getElem (l1 := [vW, aIdx, encZScaleNat (4 * s0) ewH, 4]) (l2 := emitOffPts c5 mx my cbWA_off) ?_ (by simpa [Nat.add_assoc] using hhi_u8)
    intro j hj; have hj4 : j < 4 := hj; interval_cases j
    · rw [show outB + (outLen + 4) + 0 = outB + (outLen + 4) by clear * -; omega, hpre_u8 _ (by clear * -; omega),
          hmou7 _ (by clear * -; omega), hmou6 _ (by clear * -; omega)]; simp only [u5, ImpState.setReg]
      rw [hmu4, hmu3, hmou2 _ (by clear * -; omega), hm_u1]; rfl
    · rw [show outB + (outLen + 4) + 1 = outB + (outLen + 5) by clear * -; omega, hpre_u8 _ (by clear * -; omega),
          hmou7 _ (by clear * -; omega), hmou6 _ (by clear * -; omega)]; simp only [u5, ImpState.setReg]
      rw [hmu4, hmu3, hm_u2]; rfl
    · rw [show outB + (outLen + 4) + 2 = outB + (outLen + 6) by clear * -; omega, hpre_u8 _ (by clear * -; omega),
          hmou7 _ (by clear * -; omega), hm_u6]; rfl
    · rw [show outB + (outLen + 4) + 3 = outB + (outLen + 7) by clear * -; omega, hpre_u8 _ (by clear * -; omega), hm_u7]; rfl
  -- Item 3: `[vN, aIdx, encZScaleNat (4*s0) ewV, 4] ++ emitOffPts c5 mx my cbNA_off` (12 words, len -> +28)
  have hu8_m3 : memRead u8.mem (recB + 3) = vN := by
    rw [hu8_pre _ (by clear * - hlo; omega), ht4_pre _ (by clear * - hlo; omega), hm3]
  have hu8_14 : u8.regs 14 = outLen + 16 := by rw [h14_u8]; simp [cbWA_off]
  obtain ⟨w1, hw1, how1, h14_w1, hiw1, hm_w1, hmow1⟩ := exists_pushOut (e := .load (.add (.reg 8) (.const 3)))
    (s := u8) (base := outB) (len := outLen + 16) (val := vN) (V := V) (M := M)
    (by rw [hu8_o 13 (by decide) (by decide) (by decide) (by decide), hr13]) hu8_14
    (by simp [RExpr.eval, hu8_o 8 (by decide) (by decide) (by decide) (by decide), hr8, hu8_m3])
    (by simp only [RExpr.maxVal, RExpr.eval, hu8_o 8 (by decide) (by decide) (by decide) (by decide), hr8, hu8_m3, max_le_iff]; clear * - hvN hrecB hV; omega)
    (by clear * - hV; omega) (by clear * - hM; omega)
  obtain ⟨w2, hw2, how2, h14_w2, hiw2, hm_w2, hmow2⟩ := exists_pushOut (e := .add (.reg 1) (.mul (.const 2) (.reg 6)))
    (s := w1) (base := outB) (len := outLen + 17) (val := aIdx) (V := V) (M := M)
    (by rw [hiw1 13 (by decide), hu8_o 13 (by decide) (by decide) (by decide) (by decide), hr13]) h14_w1
    (by simp [RExpr.eval, hiw1 1 (by decide), hiw1 6 (by decide), hu8_o 1 (by decide) (by decide) (by decide) (by decide), hu8_o 6 (by decide) (by decide) (by decide) (by decide), hr1, hr6, aIdx])
    (by simp only [RExpr.maxVal, RExpr.eval, hiw1 1 (by decide), hiw1 6 (by decide), hu8_o 1 (by decide) (by decide) (by decide) (by decide), hu8_o 6 (by decide) (by decide) (by decide) (by decide), hr1, hr6, max_le_iff]; clear * - hNk hV; omega)
    (by clear * - hV; omega) (by clear * - hM; omega)
  have hw2_m7 : memRead w2.mem (recB + 7) = ewV := by
    rw [hmow2 _ (by clear * - hlo; omega), hmow1 _ (by clear * - hlo; omega), hu8_pre _ (by clear * - hlo; omega), ht4_pre _ (by clear * - hlo; omega), hm7]
  have hw2_8 : w2.regs 8 = recB := by rw [hiw2 8 (by decide), hiw1 8 (by decide), hu8_o 8 (by decide) (by decide) (by decide) (by decide), hr8]
  obtain ⟨w3, hw3_eq, how3, hmw3, hw3_12, hw3_o⟩ := exists_setReg w2 12 ewV
  have hw3 : (BImp.assign 12 (.load (.add (.reg 8) (.const 7)))).Run w2 w3 15 V M :=
    (imp_assign_step hw3_eq (by simp [RExpr.eval, hw2_8, hw2_m7])
      (by simp only [RExpr.maxVal, RExpr.eval, hw2_8, hw2_m7, max_le_iff]; clear * - hewV hrecB hV; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  have hw3_11 : w3.regs 11 = 4 * s0 := by rw [hw3_o 11 (by decide), hiw2 11 (by decide), hiw1 11 (by decide), hu8_11]
  have hw4 : (encZScaleBImp 11 12 12).Run w3 (w3.setReg 12 (encZScaleNat (4 * s0) ewV)) 30 V M :=
    encZScaleBImp_run hw3_11 hw3_12 (by clear * - h4s0_ewV hs0 hewV hV; omega)
  set w4 := w3.setReg 12 (encZScaleNat (4 * s0) ewV)
  have hw4_o : ∀ r : Fin 16, r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → w4.regs r = s.regs r := fun r h11 h12 h14 h15 => by
    simp only [w4, ImpState.setReg, Function.update_of_ne h12]
    rw [hw3_o r h12, hiw2 r h14, hiw1 r h14, hu8_o r h11 h12 h14 h15]
  have hw4_14 : w4.regs 14 = outLen + 18 := by
    simp only [w4, ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 12)]
    rw [hw3_o 14 (by decide), h14_w2]
  have hw4_12 : w4.regs 12 = encZScaleNat (4 * s0) ewV := by simp [w4, ImpState.setReg]
  obtain ⟨w5, hw5, how5, h14_w5, hiw5, hm_w5, hmow5⟩ := exists_pushOut (e := .reg 12)
    (s := w4) (base := outB) (len := outLen + 18) (val := encZScaleNat (4 * s0) ewV) (V := V) (M := M)
    (by rw [hw4_o 13 (by decide) (by decide) (by decide) (by decide), hr13]) hw4_14
    (by simp [RExpr.eval, hw4_12]) (by simp [RExpr.maxVal, hw4_12]; clear * - hscV_le hV; omega)
    (by clear * - hV; omega) (by clear * - hM; omega)
  obtain ⟨w6, hw6, how6, h14_w6, hiw6, hm_w6, hmow6⟩ := exists_pushOut (e := .const 4)
    (s := w5) (base := outB) (len := outLen + 19) (val := 4) (V := V) (M := M)
    (by rw [hiw5 13 (by decide), hw4_o 13 (by decide) (by decide) (by decide) (by decide), hr13]) h14_w5
    (by simp [RExpr.eval]) (by simp [RExpr.maxVal]; clear * - hV; omega)
    (by clear * - hV; omega) (by clear * - hM; omega)
  have hw6_o : ∀ r : Fin 16, r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → w6.regs r = s.regs r := fun r h11 h12 h14 h15 => by
    rw [hiw6 r h14, hiw5 r h14, hw4_o r h11 h12 h14 h15]
  obtain ⟨w7, hw7, how7, h14_w7, hiw7, hpre_w7, hhi_w7⟩ :=
    emitFixedPtsBImp_run (rMx := 9) (rMy := 10) (rC5 := 4) (rTmp := 15)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (s := w6) (mx := mx) (my := my) (c5 := c5) (outB := outB) (outLen := outLen + 20) (V := V) (M := M) cbNA_off
      (by rw [hw6_o 9 (by decide) (by decide) (by decide) (by decide), hr9])
      (by rw [hw6_o 10 (by decide) (by decide) (by decide) (by decide), hr10])
      (by rw [hw6_o 4 (by decide) (by decide) (by decide) (by decide), hr4])
      (by rw [hw6_o 13 (by decide) (by decide) (by decide) (by decide), hr13]) h14_w6
      (by intro p hp; simp only [cbNA_off, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> decide)
      (by clear * - hmx hmy hc5 hV; omega) (by simp only [cbNA_off, List.length_cons, List.length_nil]; clear * - hV; omega)
      (by simp only [cbNA_off, List.length_cons, List.length_nil]; clear * - hM; omega)
  have hw7_o : ∀ r : Fin 16, r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → w7.regs r = s.regs r := fun r h11 h12 h14 h15 => by
    rw [hiw7 r h15 h14, hw6_o r h11 h12 h14 h15]
  have hw7_pre : ∀ i < outB + (outLen + 16), memRead w7.mem i = memRead u8.mem i := fun i hi => by
    rw [hpre_w7 i (by clear * - hi; omega), hmow6 i (by clear * - hi; omega), hmow5 i (by clear * - hi; omega)]
    simp only [w4, ImpState.setReg]; rw [hmw3, hmow2 i (by clear * - hi; omega), hmow1 i (by clear * - hi; omega)]
  have hw7_item : ∀ j (hj : j < ([vN, aIdx, encZScaleNat (4 * s0) ewV, 4] ++ emitOffPts c5 mx my cbNA_off).length),
      memRead w7.mem (outB + (outLen + 16) + j) = ([vN, aIdx, encZScaleNat (4 * s0) ewV, 4] ++ emitOffPts c5 mx my cbNA_off)[j]'hj := by
    refine mem_append_getElem (l1 := [vN, aIdx, encZScaleNat (4 * s0) ewV, 4]) (l2 := emitOffPts c5 mx my cbNA_off) ?_ (by simpa [Nat.add_assoc] using hhi_w7)
    intro j hj; have hj4 : j < 4 := hj; interval_cases j
    · rw [show outB + (outLen + 16) + 0 = outB + (outLen + 16) by clear * -; omega, hpre_w7 _ (by clear * -; omega),
          hmow6 _ (by clear * -; omega), hmow5 _ (by clear * -; omega)]; simp only [w4, ImpState.setReg]
      rw [hmw3, hmow2 _ (by clear * -; omega), hm_w1]; rfl
    · rw [show outB + (outLen + 16) + 1 = outB + (outLen + 17) by clear * -; omega, hpre_w7 _ (by clear * -; omega),
          hmow6 _ (by clear * -; omega), hmow5 _ (by clear * -; omega)]; simp only [w4, ImpState.setReg]
      rw [hmw3, hm_w2]; rfl
    · rw [show outB + (outLen + 16) + 2 = outB + (outLen + 18) by clear * -; omega, hpre_w7 _ (by clear * -; omega),
          hmow6 _ (by clear * -; omega), hm_w5]; rfl
    · rw [show outB + (outLen + 16) + 3 = outB + (outLen + 19) by clear * -; omega, hpre_w7 _ (by clear * -; omega), hm_w6]; rfl
  -- Item 4: `[vS, bIdx, 8 * s0, 4] ++ emitOffPts c5 mx my cbSB_off` (12 words, len -> +40)
  have hw7_m2 : memRead w7.mem (recB + 2) = vS := by
    rw [hw7_pre _ (by clear * - hlo; omega), hu8_pre _ (by clear * - hlo; omega), ht4_pre _ (by clear * - hlo; omega), hm2]
  have hw7_14 : w7.regs 14 = outLen + 28 := by rw [h14_w7]; simp [cbNA_off]
  obtain ⟨y1, hy1, hoy1, h14_y1, hiy1, hm_y1, hmoy1⟩ := exists_pushOut (e := .load (.add (.reg 8) (.const 2)))
    (s := w7) (base := outB) (len := outLen + 28) (val := vS) (V := V) (M := M)
    (by rw [hw7_o 13 (by decide) (by decide) (by decide) (by decide), hr13]) hw7_14
    (by simp [RExpr.eval, hw7_o 8 (by decide) (by decide) (by decide) (by decide), hr8, hw7_m2])
    (by simp only [RExpr.maxVal, RExpr.eval, hw7_o 8 (by decide) (by decide) (by decide) (by decide), hr8, hw7_m2, max_le_iff]; clear * - hvS hrecB hV; omega)
    (by clear * - hV; omega) (by clear * - hM; omega)
  obtain ⟨y2, hy2, hoy2, h14_y2, hiy2, hm_y2, hmoy2⟩ := exists_pushOut (e := .add (.add (.reg 1) (.mul (.const 2) (.reg 6))) (.const 1))
    (s := y1) (base := outB) (len := outLen + 29) (val := bIdx) (V := V) (M := M)
    (by rw [hiy1 13 (by decide), hw7_o 13 (by decide) (by decide) (by decide) (by decide), hr13]) h14_y1
    (by simp [RExpr.eval, hiy1 1 (by decide), hiy1 6 (by decide), hw7_o 1 (by decide) (by decide) (by decide) (by decide), hw7_o 6 (by decide) (by decide) (by decide) (by decide), hr1, hr6, bIdx])
    (by simp only [RExpr.maxVal, RExpr.eval, hiy1 1 (by decide), hiy1 6 (by decide), hw7_o 1 (by decide) (by decide) (by decide) (by decide), hw7_o 6 (by decide) (by decide) (by decide) (by decide), hr1, hr6, max_le_iff]; clear * - hNk hV; omega)
    (by clear * - hV; omega) (by clear * - hM; omega)
  obtain ⟨y3, hy3, hoy3, h14_y3, hiy3, hm_y3, hmoy3⟩ := exists_pushOut (e := .mul (.const 8) (.reg 5))
    (s := y2) (base := outB) (len := outLen + 30) (val := 8 * s0) (V := V) (M := M)
    (by rw [hiy2 13 (by decide), hiy1 13 (by decide), hw7_o 13 (by decide) (by decide) (by decide) (by decide), hr13]) h14_y2
    (by simp [RExpr.eval, hiy2 5 (by decide), hiy1 5 (by decide), hw7_o 5 (by decide) (by decide) (by decide) (by decide), hr5])
    (by simp only [RExpr.maxVal, RExpr.eval, hiy2 5 (by decide), hiy1 5 (by decide), hw7_o 5 (by decide) (by decide) (by decide) (by decide), hr5, max_le_iff]; clear * - hs0 hV; omega)
    (by clear * - hV; omega) (by clear * - hM; omega)
  obtain ⟨y4, hy4, hoy4, h14_y4, hiy4, hm_y4, hmoy4⟩ := exists_pushOut (e := .const 4)
    (s := y3) (base := outB) (len := outLen + 31) (val := 4) (V := V) (M := M)
    (by rw [hiy3 13 (by decide), hiy2 13 (by decide), hiy1 13 (by decide), hw7_o 13 (by decide) (by decide) (by decide) (by decide), hr13]) h14_y3
    (by simp [RExpr.eval]) (by simp [RExpr.maxVal]; clear * - hV; omega)
    (by clear * - hV; omega) (by clear * - hM; omega)
  have hy4_o : ∀ r : Fin 16, r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → y4.regs r = s.regs r := fun r h11 h12 h14 h15 => by
    rw [hiy4 r h14, hiy3 r h14, hiy2 r h14, hiy1 r h14, hw7_o r h11 h12 h14 h15]
  obtain ⟨y5, hy5, hoy5, h14_y5, hiy5, hpre_y5, hhi_y5⟩ :=
    emitFixedPtsBImp_run (rMx := 9) (rMy := 10) (rC5 := 4) (rTmp := 15)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (s := y4) (mx := mx) (my := my) (c5 := c5) (outB := outB) (outLen := outLen + 32) (V := V) (M := M) cbSB_off
      (by rw [hy4_o 9 (by decide) (by decide) (by decide) (by decide), hr9])
      (by rw [hy4_o 10 (by decide) (by decide) (by decide) (by decide), hr10])
      (by rw [hy4_o 4 (by decide) (by decide) (by decide) (by decide), hr4])
      (by rw [hy4_o 13 (by decide) (by decide) (by decide) (by decide), hr13]) h14_y4
      (by intro p hp; simp only [cbSB_off, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> decide)
      (by clear * - hmx hmy hc5 hV; omega) (by simp only [cbSB_off, List.length_cons, List.length_nil]; clear * - hV; omega)
      (by simp only [cbSB_off, List.length_cons, List.length_nil]; clear * - hM; omega)
  have hy5_o : ∀ r : Fin 16, r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → y5.regs r = s.regs r := fun r h11 h12 h14 h15 => by
    rw [hiy5 r h15 h14, hy4_o r h11 h12 h14 h15]
  have hy5_pre : ∀ i < outB + (outLen + 28), memRead y5.mem i = memRead w7.mem i := fun i hi => by
    rw [hpre_y5 i (by clear * - hi; omega), hmoy4 i (by clear * - hi; omega), hmoy3 i (by clear * - hi; omega),
        hmoy2 i (by clear * - hi; omega), hmoy1 i (by clear * - hi; omega)]
  have hy5_item : ∀ j (hj : j < ([vS, bIdx, 8 * s0, 4] ++ emitOffPts c5 mx my cbSB_off).length),
      memRead y5.mem (outB + (outLen + 28) + j) = ([vS, bIdx, 8 * s0, 4] ++ emitOffPts c5 mx my cbSB_off)[j]'hj := by
    refine mem_append_getElem (l1 := [vS, bIdx, 8 * s0, 4]) (l2 := emitOffPts c5 mx my cbSB_off) ?_ (by simpa [Nat.add_assoc] using hhi_y5)
    intro j hj; have hj4 : j < 4 := hj; interval_cases j
    · rw [show outB + (outLen + 28) + 0 = outB + (outLen + 28) by clear * -; omega, hpre_y5 _ (by clear * -; omega),
          hmoy4 _ (by clear * -; omega), hmoy3 _ (by clear * -; omega), hmoy2 _ (by clear * -; omega), hm_y1]; rfl
    · rw [show outB + (outLen + 28) + 1 = outB + (outLen + 29) by clear * -; omega, hpre_y5 _ (by clear * -; omega),
          hmoy4 _ (by clear * -; omega), hmoy3 _ (by clear * -; omega), hm_y2]; rfl
    · rw [show outB + (outLen + 28) + 2 = outB + (outLen + 30) by clear * -; omega, hpre_y5 _ (by clear * -; omega),
          hmoy4 _ (by clear * -; omega), hm_y3]; rfl
    · rw [show outB + (outLen + 28) + 3 = outB + (outLen + 31) by clear * -; omega, hpre_y5 _ (by clear * -; omega), hm_y4]; rfl
  -- Item 5: `[vE, bIdx, 8 * s0, 4] ++ emitOffPts c5 mx my cbEB_off` (12 words, len -> +52)
  have hy5_m1 : memRead y5.mem (recB + 1) = vE := by
    rw [hy5_pre _ (by clear * - hlo; omega), hw7_pre _ (by clear * - hlo; omega), hu8_pre _ (by clear * - hlo; omega),
        ht4_pre _ (by clear * - hlo; omega), hm1]
  have hy5_14 : y5.regs 14 = outLen + 40 := by rw [h14_y5]; simp [cbSB_off]
  obtain ⟨z1, hz1, hoz1, h14_z1, hiz1, hm_z1, hmoz1⟩ := exists_pushOut (e := .load (.add (.reg 8) (.const 1)))
    (s := y5) (base := outB) (len := outLen + 40) (val := vE) (V := V) (M := M)
    (by rw [hy5_o 13 (by decide) (by decide) (by decide) (by decide), hr13]) hy5_14
    (by simp [RExpr.eval, hy5_o 8 (by decide) (by decide) (by decide) (by decide), hr8, hy5_m1])
    (by simp only [RExpr.maxVal, RExpr.eval, hy5_o 8 (by decide) (by decide) (by decide) (by decide), hr8, hy5_m1, max_le_iff]; clear * - hvE hrecB hV; omega)
    (by clear * - hV; omega) (by clear * - hM; omega)
  obtain ⟨z2, hz2, hoz2, h14_z2, hiz2, hm_z2, hmoz2⟩ := exists_pushOut (e := .add (.add (.reg 1) (.mul (.const 2) (.reg 6))) (.const 1))
    (s := z1) (base := outB) (len := outLen + 41) (val := bIdx) (V := V) (M := M)
    (by rw [hiz1 13 (by decide), hy5_o 13 (by decide) (by decide) (by decide) (by decide), hr13]) h14_z1
    (by simp [RExpr.eval, hiz1 1 (by decide), hiz1 6 (by decide), hy5_o 1 (by decide) (by decide) (by decide) (by decide), hy5_o 6 (by decide) (by decide) (by decide) (by decide), hr1, hr6, bIdx])
    (by simp only [RExpr.maxVal, RExpr.eval, hiz1 1 (by decide), hiz1 6 (by decide), hy5_o 1 (by decide) (by decide) (by decide) (by decide), hy5_o 6 (by decide) (by decide) (by decide) (by decide), hr1, hr6, max_le_iff]; clear * - hNk hV; omega)
    (by clear * - hV; omega) (by clear * - hM; omega)
  obtain ⟨z3, hz3, hoz3, h14_z3, hiz3, hm_z3, hmoz3⟩ := exists_pushOut (e := .mul (.const 8) (.reg 5))
    (s := z2) (base := outB) (len := outLen + 42) (val := 8 * s0) (V := V) (M := M)
    (by rw [hiz2 13 (by decide), hiz1 13 (by decide), hy5_o 13 (by decide) (by decide) (by decide) (by decide), hr13]) h14_z2
    (by simp [RExpr.eval, hiz2 5 (by decide), hiz1 5 (by decide), hy5_o 5 (by decide) (by decide) (by decide) (by decide), hr5])
    (by simp only [RExpr.maxVal, RExpr.eval, hiz2 5 (by decide), hiz1 5 (by decide), hy5_o 5 (by decide) (by decide) (by decide) (by decide), hr5, max_le_iff]; clear * - hs0 hV; omega)
    (by clear * - hV; omega) (by clear * - hM; omega)
  obtain ⟨z4, hz4, hoz4, h14_z4, hiz4, hm_z4, hmoz4⟩ := exists_pushOut (e := .const 4)
    (s := z3) (base := outB) (len := outLen + 43) (val := 4) (V := V) (M := M)
    (by rw [hiz3 13 (by decide), hiz2 13 (by decide), hiz1 13 (by decide), hy5_o 13 (by decide) (by decide) (by decide) (by decide), hr13]) h14_z3
    (by simp [RExpr.eval]) (by simp [RExpr.maxVal]; clear * - hV; omega)
    (by clear * - hV; omega) (by clear * - hM; omega)
  have hz4_o : ∀ r : Fin 16, r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → z4.regs r = s.regs r := fun r h11 h12 h14 h15 => by
    rw [hiz4 r h14, hiz3 r h14, hiz2 r h14, hiz1 r h14, hy5_o r h11 h12 h14 h15]
  obtain ⟨sf, hz5, hoz5, h14_z5, hiz5, hpre_z5, hhi_z5⟩ :=
    emitFixedPtsBImp_run (rMx := 9) (rMy := 10) (rC5 := 4) (rTmp := 15)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (s := z4) (mx := mx) (my := my) (c5 := c5) (outB := outB) (outLen := outLen + 44) (V := V) (M := M) cbEB_off
      (by rw [hz4_o 9 (by decide) (by decide) (by decide) (by decide), hr9])
      (by rw [hz4_o 10 (by decide) (by decide) (by decide) (by decide), hr10])
      (by rw [hz4_o 4 (by decide) (by decide) (by decide) (by decide), hr4])
      (by rw [hz4_o 13 (by decide) (by decide) (by decide) (by decide), hr13]) h14_z4
      (by intro p hp; simp only [cbEB_off, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> decide)
      (by clear * - hmx hmy hc5 hV; omega) (by simp only [cbEB_off, List.length_cons, List.length_nil]; clear * - hV; omega)
      (by simp only [cbEB_off, List.length_cons, List.length_nil]; clear * - hM; omega)
  have hsf_pre : ∀ i < outB + (outLen + 40), memRead sf.mem i = memRead y5.mem i := fun i hi => by
    rw [hpre_z5 i (by clear * - hi; omega), hmoz4 i (by clear * - hi; omega), hmoz3 i (by clear * - hi; omega),
        hmoz2 i (by clear * - hi; omega), hmoz1 i (by clear * - hi; omega)]
  have hsf_item5 : ∀ j (hj : j < ([vE, bIdx, 8 * s0, 4] ++ emitOffPts c5 mx my cbEB_off).length),
      memRead sf.mem (outB + (outLen + 40) + j) = ([vE, bIdx, 8 * s0, 4] ++ emitOffPts c5 mx my cbEB_off)[j]'hj := by
    refine mem_append_getElem (l1 := [vE, bIdx, 8 * s0, 4]) (l2 := emitOffPts c5 mx my cbEB_off) ?_ (by simpa [Nat.add_assoc] using hhi_z5)
    intro j hj; have hj4 : j < 4 := hj; interval_cases j
    · rw [show outB + (outLen + 40) + 0 = outB + (outLen + 40) by clear * -; omega, hpre_z5 _ (by clear * -; omega),
          hmoz4 _ (by clear * -; omega), hmoz3 _ (by clear * -; omega), hmoz2 _ (by clear * -; omega), hm_z1]; rfl
    · rw [show outB + (outLen + 40) + 1 = outB + (outLen + 41) by clear * -; omega, hpre_z5 _ (by clear * -; omega),
          hmoz4 _ (by clear * -; omega), hmoz3 _ (by clear * -; omega), hm_z2]; rfl
    · rw [show outB + (outLen + 40) + 2 = outB + (outLen + 42) by clear * -; omega, hpre_z5 _ (by clear * -; omega),
          hmoz4 _ (by clear * -; omega), hm_z3]; rfl
    · rw [show outB + (outLen + 40) + 3 = outB + (outLen + 43) by clear * -; omega, hpre_z5 _ (by clear * -; omega), hm_z4]; rfl
  -- Compose all 5 items!
  have hrun : crossEmitPart1BImp.Run s sf 2200 V M :=
    (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hu1.seq (hu2.seq (hu3.seq (hu4.seq (hu5.seq (hu6.seq (hu7.seq (hu8.seq
      (hw1.seq (hw2.seq (hw3.seq (hw4.seq (hw5.seq (hw6.seq (hw7.seq
      (hy1.seq (hy2.seq (hy3.seq (hy4.seq (hy5.seq
      (hz1.seq (hz2.seq (hz3.seq (hz4.seq (hz5.seq (BImp.Run.skip sf V M)))))))))))))))))))))))))))))).mono
      (by simp only [RExpr.steps, cbWA_off, cbNA_off, cbSB_off, cbEB_off, List.length_cons, List.length_nil]; clear * -; omega)
      le_rfl le_rfl
  refine ⟨sf, hrun,
    hoz5.trans (hoz4.trans (hoz3.trans (hoz2.trans (hoz1.trans
    (hoy5.trans (hoy4.trans (hoy3.trans (hoy2.trans (hoy1.trans
    (how7.trans (how6.trans (how5.trans (how3.trans (how2.trans (how1.trans
    (hou8.trans (hou7.trans (hou6.trans (hou4.trans (hou3.trans (hou2.trans (hou1.trans
    (ho4.trans (ho3.trans (ho2.trans ho1))))))))))))))))))))))))),
    by rw [h14_z5]; simp [cbEB_off],
    fun r h11 h12 h14 h15 => by rw [hiz5 r h15 h14, hz4_o r h11 h12 h14 h15],
    fun i hi => by rw [hsf_pre i (by clear * - hi; omega), hy5_pre i (by clear * - hi; omega),
      hw7_pre i (by clear * - hi; omega), hu8_pre i (by clear * - hi; omega), ht4_pre i hi], ?_⟩
  have h12 : ∀ j (hj : j < ([aIdx, bIdx, 4 * (s0 * s0), 0] ++ ([vW, aIdx, encZScaleNat (4 * s0) ewH, 4] ++ emitOffPts c5 mx my cbWA_off)).length),
      memRead sf.mem (outB + outLen + j) = ([aIdx, bIdx, 4 * (s0 * s0), 0] ++ ([vW, aIdx, encZScaleNat (4 * s0) ewH, 4] ++ emitOffPts c5 mx my cbWA_off))[j]'hj :=
    mem_append_getElem
      (fun j hj => by rw [hsf_pre _ (by simp at hj; clear * - hj; omega), hy5_pre _ (by simp at hj; clear * - hj; omega),
        hw7_pre _ (by simp at hj; clear * - hj; omega), hu8_pre _ (by simp at hj; clear * - hj; omega)]; exact ht4_hi j hj)
      (fun j hj => by
        have hl1 : ([aIdx, bIdx, 4 * (s0 * s0), 0]).length = 4 := rfl
        rw [hl1, hsf_pre _ (by simp [emitOffPts_length, cbWA_off] at hj; clear * - hj; omega),
            hy5_pre _ (by simp [emitOffPts_length, cbWA_off] at hj; clear * - hj; omega),
            hw7_pre _ (by simp [emitOffPts_length, cbWA_off] at hj; clear * - hj; omega)]; exact hu8_item j hj)
  have h123 : ∀ j (hj : j < (([aIdx, bIdx, 4 * (s0 * s0), 0] ++ ([vW, aIdx, encZScaleNat (4 * s0) ewH, 4] ++ emitOffPts c5 mx my cbWA_off)) ++ ([vN, aIdx, encZScaleNat (4 * s0) ewV, 4] ++ emitOffPts c5 mx my cbNA_off)).length),
      memRead sf.mem (outB + outLen + j) = (([aIdx, bIdx, 4 * (s0 * s0), 0] ++ ([vW, aIdx, encZScaleNat (4 * s0) ewH, 4] ++ emitOffPts c5 mx my cbWA_off)) ++ ([vN, aIdx, encZScaleNat (4 * s0) ewV, 4] ++ emitOffPts c5 mx my cbNA_off))[j]'hj :=
    mem_append_getElem h12 (fun j hj => by
      have hlen12 : ([aIdx, bIdx, 4 * (s0 * s0), 0] ++ ([vW, aIdx, encZScaleNat (4 * s0) ewH, 4] ++ emitOffPts c5 mx my cbWA_off)).length = 16 := by
        simp [emitOffPts_length, cbWA_off]
      rw [hlen12, hsf_pre _ (by simp [emitOffPts_length, cbNA_off] at hj; clear * - hj; omega),
          hy5_pre _ (by simp [emitOffPts_length, cbNA_off] at hj; clear * - hj; omega)]
      exact hw7_item j hj)
  have h1234 : ∀ j (hj : j < ((([aIdx, bIdx, 4 * (s0 * s0), 0] ++ ([vW, aIdx, encZScaleNat (4 * s0) ewH, 4] ++ emitOffPts c5 mx my cbWA_off)) ++ ([vN, aIdx, encZScaleNat (4 * s0) ewV, 4] ++ emitOffPts c5 mx my cbNA_off)) ++ ([vS, bIdx, 8 * s0, 4] ++ emitOffPts c5 mx my cbSB_off)).length),
      memRead sf.mem (outB + outLen + j) = ((([aIdx, bIdx, 4 * (s0 * s0), 0] ++ ([vW, aIdx, encZScaleNat (4 * s0) ewH, 4] ++ emitOffPts c5 mx my cbWA_off)) ++ ([vN, aIdx, encZScaleNat (4 * s0) ewV, 4] ++ emitOffPts c5 mx my cbNA_off)) ++ ([vS, bIdx, 8 * s0, 4] ++ emitOffPts c5 mx my cbSB_off))[j]'hj :=
    mem_append_getElem h123 (fun j hj => by
      have hlen123 : (([aIdx, bIdx, 4 * (s0 * s0), 0] ++ ([vW, aIdx, encZScaleNat (4 * s0) ewH, 4] ++ emitOffPts c5 mx my cbWA_off)) ++ ([vN, aIdx, encZScaleNat (4 * s0) ewV, 4] ++ emitOffPts c5 mx my cbNA_off)).length = 28 := by
        simp [emitOffPts_length, cbWA_off, cbNA_off]
      rw [hlen123, hsf_pre _ (by simp [emitOffPts_length, cbSB_off] at hj; clear * - hj; omega)]
      exact hy5_item j hj)
  exact mem_append_getElem h1234 (fun j hj => by
    have hlen1234 : ((([aIdx, bIdx, 4 * (s0 * s0), 0] ++ ([vW, aIdx, encZScaleNat (4 * s0) ewH, 4] ++ emitOffPts c5 mx my cbWA_off)) ++ ([vN, aIdx, encZScaleNat (4 * s0) ewV, 4] ++ emitOffPts c5 mx my cbNA_off)) ++ ([vS, bIdx, 8 * s0, 4] ++ emitOffPts c5 mx my cbSB_off)).length = 40 := by
      simp [emitOffPts_length, cbWA_off, cbNA_off, cbSB_off]
    rw [hlen1234]; exact hsf_item5 j hj)

set_option maxHeartbeats 1600000 in
/-- Helper: verify `crossEmitPart2BImp` pushes the 72 words of `crossEmitPart2` and preserves `r0..r9, r13`. -/
lemma crossEmitPart2BImp_run {s : ImpState}
    {c5 recB vW vE vS vN mx my ewH ewV B outB outLen V M : ℕ}
    (hr4 : s.regs 4 = c5) (hr8 : s.regs 8 = recB) (hr9 : s.regs 9 = mx)
    (hr13 : s.regs 13 = outB) (hr14 : s.regs 14 = outLen)
    (hlo : recB + 8 ≤ outB)
    (hm0 : memRead s.mem recB = vW) (hm1 : memRead s.mem (recB + 1) = vE)
    (hm2 : memRead s.mem (recB + 2) = vS) (hm3 : memRead s.mem (recB + 3) = vN)
    (hm5 : memRead s.mem (recB + 5) = my)
    (hm6 : memRead s.mem (recB + 6) = ewH) (hm7 : memRead s.mem (recB + 7) = ewV)
    (hB : vW ≤ B ∧ vE ≤ B ∧ vS ≤ B ∧ vN ≤ B ∧ mx ≤ B ∧ my ≤ B ∧ ewH ≤ B ∧ ewV ≤ B ∧ c5 ≤ B + 5 ∧ recB + 8 ≤ B)
    (hV : 16 * (B * B) + 20 * B + outB + outLen + 200 ≤ V)
    (hM : outB + outLen + 80 ≤ M) :
    let out2 := crossEmitPart2 c5 vW vE vS vN mx my ewH ewV
    ∃ sf : ImpState,
      crossEmitPart2BImp.Run s sf 3500 V M ∧
      sf.out = s.out ∧ sf.regs 14 = outLen + 72 ∧
      (∀ r : Fin 16, r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → sf.regs r = s.regs r) ∧
      (∀ i < outB + outLen, memRead sf.mem i = memRead s.mem i) ∧
      (∀ j (hj : j < out2.length), memRead sf.mem (outB + outLen + j) = out2[j]'hj) := by
  intro out2
  obtain ⟨hvW, hvE, hvS, hvN, hmx, hmy, hewH, hewV, hc5, hrecB⟩ := hB
  have hmul_le : 2 * ((ewH / 2) * (ewV / 2)) + 2 ≤ 2 * (B * B) + 2 := by
    have h1 : (ewH / 2) * (ewV / 2) ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [h1]
  have hem_le : encZMulNat ewH ewV ≤ 2 * (B * B) + 2 := by unfold encZMulNat; dsimp only; split_ifs <;> omega
  have h4em_le : 2 * (4 * (encZMulNat ewH ewV / 2)) + 2 ≤ 8 * (B * B) + 10 := by omega
  have hw6_le : encZScaleNat 4 (encZMulNat ewH ewV) ≤ 8 * (B * B) + 10 := by
    unfold encZScaleNat; split_ifs <;> omega
  have h4H_le : encZScaleNat 4 ewH ≤ 4 * B + 2 := by unfold encZScaleNat; split_ifs <;> omega
  have h4V_le : encZScaleNat 4 ewV ≤ 4 * B + 2 := by unfold encZScaleNat; split_ifs <;> omega
  have hnH_le : encZNegNat (encZScaleNat 4 ewH) ≤ 4 * B + 3 := by unfold encZNegNat; split_ifs <;> omega
  have hnV_le : encZNegNat (encZScaleNat 4 ewV) ≤ 4 * B + 3 := by unfold encZNegNat; split_ifs <;> omega
  -- Item 6: `orient(vW, vN, 4*wH*wV, cbWN)` (24 words)
  obtain ⟨a1, ha1_eq, hoa1, hma1, ha1_11, ha1_o⟩ := exists_setReg s 11 ewH
  have ha1 : (BImp.assign 11 (.load (.add (.reg 8) (.const 6)))).Run s a1 15 V M :=
    (imp_assign_step ha1_eq (by simp [RExpr.eval, hr8, hm6])
      (by simp only [RExpr.maxVal, RExpr.eval, hr8, hm6, max_le_iff]; clear * - hewH hrecB hV; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  obtain ⟨a2, ha2_eq, hoa2, hma2, ha2_12, ha2_o⟩ := exists_setReg a1 12 ewV
  have ha2 : (BImp.assign 12 (.load (.add (.reg 8) (.const 7)))).Run a1 a2 15 V M :=
    (imp_assign_step ha2_eq (by simp [RExpr.eval, ha1_o 8 (by decide), hr8, hma1, hm7])
      (by simp only [RExpr.maxVal, RExpr.eval, ha1_o 8 (by decide), hr8, hma1, hm7, max_le_iff]; clear * - hewV hrecB hV; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  have ha2_11 : a2.regs 11 = ewH := by rw [ha2_o 11 (by decide), ha1_11]
  have ha3 : (encZMulBImp 11 12 15 10).Run a2 ((a2.setReg 15 (encZMulNat ewH ewV)).setReg 10 ((ewH % 2 + ewV % 2) % 2)) 35 V M :=
    encZMulBImp_run (by decide) (by decide) (by decide) ha2_11 ha2_12
      ⟨by clear * - hewH hV; omega, by clear * - hewV hV; omega, by clear * - hmul_le hV; omega⟩
  set a3 := (a2.setReg 15 (encZMulNat ewH ewV)).setReg 10 ((ewH % 2 + ewV % 2) % 2)
  have ha3_15 : a3.regs 15 = encZMulNat ewH ewV := by simp [a3, ImpState.setReg]
  have ha4 : (encZScaleConstBImp 4 15 15).Run a3 (a3.setReg 15 (encZScaleNat 4 (encZMulNat ewH ewV))) 30 V M :=
    encZScaleConstBImp_run ha3_15 (by clear * - h4em_le hem_le hV; omega)
  set a4 := a3.setReg 15 (encZScaleNat 4 (encZMulNat ewH ewV))
  have ha4_o : ∀ r : Fin 16, r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 15 → a4.regs r = s.regs r := fun r h10 h11 h12 h15 => by
    simp only [a4, a3, ImpState.setReg, Function.update_of_ne h15, Function.update_of_ne h10]
    rw [ha2_o r h12, ha1_o r h11]
  have ha4_mem : a4.mem = s.mem := by simp only [a4, a3, ImpState.setReg]; rw [hma2, hma1]
  obtain ⟨a5, ha5_eq, hoa5, hma5, ha5_10, ha5_o⟩ := exists_setReg a4 10 my
  have ha5 : (BImp.assign 10 (.load (.add (.reg 8) (.const 5)))).Run a4 a5 15 V M :=
    (imp_assign_step ha5_eq (by simp [RExpr.eval, ha4_o 8 (by decide) (by decide) (by decide) (by decide), hr8, ha4_mem, hm5])
      (by simp only [RExpr.maxVal, RExpr.eval, ha4_o 8 (by decide) (by decide) (by decide) (by decide), hr8, ha4_mem, hm5, max_le_iff]; clear * - hmy hrecB hV; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  obtain ⟨a6, ha6_eq, hoa6, hma6, ha6_11, ha6_o⟩ := exists_setReg a5 11 vW
  have ha6 : (BImp.assign 11 (.load (.reg 8))).Run a5 a6 15 V M :=
    (imp_assign_step ha6_eq (by simp [RExpr.eval, ha5_o 8 (by decide), ha4_o 8 (by decide) (by decide) (by decide) (by decide), hr8, hma5, ha4_mem, hm0])
      (by simp only [RExpr.maxVal, RExpr.eval, ha5_o 8 (by decide), ha4_o 8 (by decide) (by decide) (by decide) (by decide), hr8, hma5, ha4_mem, hm0, max_le_iff]; clear * - hvW hrecB hV; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  obtain ⟨a7, ha7_eq, hoa7, hma7, ha7_12, ha7_o⟩ := exists_setReg a6 12 vN
  have ha7 : (BImp.assign 12 (.load (.add (.reg 8) (.const 3)))).Run a6 a7 15 V M :=
    (imp_assign_step ha7_eq (by simp [RExpr.eval, ha6_o 8 (by decide), ha5_o 8 (by decide), ha4_o 8 (by decide) (by decide) (by decide) (by decide), hr8, hma6, hma5, ha4_mem, hm3])
      (by simp only [RExpr.maxVal, RExpr.eval, ha6_o 8 (by decide), ha5_o 8 (by decide), ha4_o 8 (by decide) (by decide) (by decide) (by decide), hr8, hma6, hma5, ha4_mem, hm3, max_le_iff]; clear * - hvN hrecB hV; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  have ha7_o_s : ∀ r : Fin 16, r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 15 → a7.regs r = s.regs r := fun r h10 h11 h12 h15 => by
    rw [ha7_o r h12, ha6_o r h11, ha5_o r h10, ha4_o r h10 h11 h12 h15]
  have ha7_10 : a7.regs 10 = my := by rw [ha7_o 10 (by decide), ha6_o 10 (by decide), ha5_10]
  have ha7_11 : a7.regs 11 = vW := by rw [ha7_o 11 (by decide), ha6_11]
  have ha7_15 : a7.regs 15 = encZScaleNat 4 (encZMulNat ewH ewV) := by
    rw [ha7_o 15 (by decide), ha6_o 15 (by decide), ha5_o 15 (by decide)]; simp [a4, ImpState.setReg]
  obtain ⟨a8, ha8, hoa8, h14_a8, hia8, hpre_a8, hhi_a8⟩ :=
    emitOrientedOffItemBImp_run (rMx := 9) (rMy := 10) (rC5 := 4) (rU := 11) (rV := 12) (rW := 15)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (s := a7) (mx := mx) (my := my) (c5 := c5) (u := vW) (v := vN) (w := encZScaleNat 4 (encZMulNat ewH ewV))
      (outB := outB) (outLen := outLen) (V := V) (M := M) cbWN_off
      (by rw [ha7_o_s 9 (by decide) (by decide) (by decide) (by decide), hr9]) ha7_10
      (by rw [ha7_o_s 4 (by decide) (by decide) (by decide) (by decide), hr4]) ha7_11 ha7_12 ha7_15
      (by rw [ha7_o_s 13 (by decide) (by decide) (by decide) (by decide), hr13])
      (by rw [ha7_o_s 14 (by decide) (by decide) (by decide) (by decide), hr14])
      (by intro p hp; simp only [cbWN_off, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by simp only [cbWN_off, List.length_cons, List.length_nil]; clear * - hmx hmy hc5 hvW hvN hw6_le hV; omega)
      (by simp only [cbWN_off, List.length_cons, List.length_nil]; clear * - hV; omega)
      (by simp only [cbWN_off, List.length_cons, List.length_nil]; clear * - hM; omega)
  have ha8_o : ∀ r : Fin 16, r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → a8.regs r = s.regs r := fun r h10 h11 h12 h14 h15 => by
    rw [hia8 r h11 h14, ha7_o_s r h10 h11 h12 h15]
  have ha8_10 : a8.regs 10 = my := by rw [hia8 10 (by decide) (by decide), ha7_10]
  have ha8_14 : a8.regs 14 = outLen + 24 := by rw [h14_a8]; simp [cbWN_off]
  have ha8_pre : ∀ i < outB + outLen, memRead a8.mem i = memRead s.mem i := fun i hi => by
    rw [hpre_a8 i hi, hma7, hma6, hma5, ha4_mem]
  -- Item 7: `orient(vS, vE, 8, cbSE)` (24 words, len -> +48)
  have ha8_m2 : memRead a8.mem (recB + 2) = vS := by rw [ha8_pre _ (by clear * - hlo; omega), hm2]
  have ha8_m1 : memRead a8.mem (recB + 1) = vE := by rw [ha8_pre _ (by clear * - hlo; omega), hm1]
  obtain ⟨b1, hb1_eq, hob1, hmb1, hb1_11, hb1_o⟩ := exists_setReg a8 11 vS
  have hb1 : (BImp.assign 11 (.load (.add (.reg 8) (.const 2)))).Run a8 b1 15 V M :=
    (imp_assign_step hb1_eq (by simp [RExpr.eval, ha8_o 8 (by decide) (by decide) (by decide) (by decide) (by decide), hr8, ha8_m2])
      (by simp only [RExpr.maxVal, RExpr.eval, ha8_o 8 (by decide) (by decide) (by decide) (by decide) (by decide), hr8, ha8_m2, max_le_iff]; clear * - hvS hrecB hV; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  obtain ⟨b2, hb2_eq, hob2, hmb2, hb2_12, hb2_o⟩ := exists_setReg b1 12 vE
  have hb2 : (BImp.assign 12 (.load (.add (.reg 8) (.const 1)))).Run b1 b2 15 V M :=
    (imp_assign_step hb2_eq (by simp [RExpr.eval, hb1_o 8 (by decide), ha8_o 8 (by decide) (by decide) (by decide) (by decide) (by decide), hr8, hmb1, ha8_m1])
      (by simp only [RExpr.maxVal, RExpr.eval, hb1_o 8 (by decide), ha8_o 8 (by decide) (by decide) (by decide) (by decide) (by decide), hr8, hmb1, ha8_m1, max_le_iff]; clear * - hvE hrecB hV; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  obtain ⟨b3, hb3_eq, hob3, hmb3, hb3_15, hb3_o⟩ := exists_setReg b2 15 8
  have hb3 : (BImp.assign 15 (.const 8)).Run b2 b3 10 V M :=
    (imp_assign_step hb3_eq (by simp [RExpr.eval]) (by simp [RExpr.maxVal]; clear * - hV; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  have hb3_o_s : ∀ r : Fin 16, r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → b3.regs r = s.regs r := fun r h10 h11 h12 h14 h15 => by
    rw [hb3_o r h15, hb2_o r h12, hb1_o r h11, ha8_o r h10 h11 h12 h14 h15]
  obtain ⟨b4, hb4, hob4, h14_b4, hib4, hpre_b4, hhi_b4⟩ :=
    emitOrientedOffItemBImp_run (rMx := 9) (rMy := 10) (rC5 := 4) (rU := 11) (rV := 12) (rW := 15)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (s := b3) (mx := mx) (my := my) (c5 := c5) (u := vS) (v := vE) (w := 8)
      (outB := outB) (outLen := outLen + 24) (V := V) (M := M) cbSE_off
      (by rw [hb3_o_s 9 (by decide) (by decide) (by decide) (by decide) (by decide), hr9])
      (by rw [hb3_o 10 (by decide), hb2_o 10 (by decide), hb1_o 10 (by decide), ha8_10])
      (by rw [hb3_o_s 4 (by decide) (by decide) (by decide) (by decide) (by decide), hr4])
      (by rw [hb3_o 11 (by decide), hb2_o 11 (by decide), hb1_11])
      (by rw [hb3_o 12 (by decide), hb2_12]) hb3_15
      (by rw [hb3_o_s 13 (by decide) (by decide) (by decide) (by decide) (by decide), hr13])
      (by rw [hb3_o 14 (by decide), hb2_o 14 (by decide), hb1_o 14 (by decide), ha8_14])
      (by intro p hp; simp only [cbSE_off, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by simp only [cbSE_off, List.length_cons, List.length_nil]; clear * - hmx hmy hc5 hvS hvE hV; omega)
      (by simp only [cbSE_off, List.length_cons, List.length_nil]; clear * - hV; omega)
      (by simp only [cbSE_off, List.length_cons, List.length_nil]; clear * - hM; omega)
  have hb4_o : ∀ r : Fin 16, r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → b4.regs r = s.regs r := fun r h10 h11 h12 h14 h15 => by
    rw [hib4 r h11 h14, hb3_o_s r h10 h11 h12 h14 h15]
  have hb4_10 : b4.regs 10 = my := by rw [hib4 10 (by decide) (by decide), hb3_o 10 (by decide), hb2_o 10 (by decide), hb1_o 10 (by decide), ha8_10]
  have hb4_14 : b4.regs 14 = outLen + 48 := by rw [h14_b4]; simp [cbSE_off]
  have hb4_pre : ∀ i < outB + (outLen + 24), memRead b4.mem i = memRead a8.mem i := fun i hi => by
    rw [hpre_b4 i hi, hmb3, hmb2, hmb1]
  -- Item 8: `orient(vW, vS, -4*wH, cbWS)` (12 words, len -> +60)
  have hb4_m0 : memRead b4.mem recB = vW := by rw [hb4_pre _ (by clear * - hlo; omega), ha8_pre _ (by clear * - hlo; omega), hm0]
  have hb4_m2 : memRead b4.mem (recB + 2) = vS := by rw [hb4_pre _ (by clear * - hlo; omega), ha8_pre _ (by clear * - hlo; omega), hm2]
  have hb4_m6 : memRead b4.mem (recB + 6) = ewH := by rw [hb4_pre _ (by clear * - hlo; omega), ha8_pre _ (by clear * - hlo; omega), hm6]
  obtain ⟨c1, hc1_eq, hoc1, hmc1, hc1_11, hc1_o⟩ := exists_setReg b4 11 vW
  have hc1 : (BImp.assign 11 (.load (.reg 8))).Run b4 c1 15 V M :=
    (imp_assign_step hc1_eq (by simp [RExpr.eval, hb4_o 8 (by decide) (by decide) (by decide) (by decide) (by decide), hr8, hb4_m0])
      (by simp only [RExpr.maxVal, RExpr.eval, hb4_o 8 (by decide) (by decide) (by decide) (by decide) (by decide), hr8, hb4_m0, max_le_iff]; clear * - hvW hrecB hV; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  obtain ⟨c2, hc2_eq, hoc2, hmc2, hc2_12, hc2_o⟩ := exists_setReg c1 12 vS
  have hc2 : (BImp.assign 12 (.load (.add (.reg 8) (.const 2)))).Run c1 c2 15 V M :=
    (imp_assign_step hc2_eq (by simp [RExpr.eval, hc1_o 8 (by decide), hb4_o 8 (by decide) (by decide) (by decide) (by decide) (by decide), hr8, hmc1, hb4_m2])
      (by simp only [RExpr.maxVal, RExpr.eval, hc1_o 8 (by decide), hb4_o 8 (by decide) (by decide) (by decide) (by decide) (by decide), hr8, hmc1, hb4_m2, max_le_iff]; clear * - hvS hrecB hV; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  obtain ⟨c3, hc3_eq, hoc3, hmc3, hc3_15, hc3_o⟩ := exists_setReg c2 15 ewH
  have hc3 : (BImp.assign 15 (.load (.add (.reg 8) (.const 6)))).Run c2 c3 15 V M :=
    (imp_assign_step hc3_eq (by simp [RExpr.eval, hc2_o 8 (by decide), hc1_o 8 (by decide), hb4_o 8 (by decide) (by decide) (by decide) (by decide) (by decide), hr8, hmc2, hmc1, hb4_m6])
      (by simp only [RExpr.maxVal, RExpr.eval, hc2_o 8 (by decide), hc1_o 8 (by decide), hb4_o 8 (by decide) (by decide) (by decide) (by decide) (by decide), hr8, hmc2, hmc1, hb4_m6, max_le_iff]; clear * - hewH hrecB hV; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  have hc4 : (encZScaleConstBImp 4 15 15).Run c3 (c3.setReg 15 (encZScaleNat 4 ewH)) 30 V M :=
    encZScaleConstBImp_run hc3_15 (by clear * - hewH hV; omega)
  set c4 := c3.setReg 15 (encZScaleNat 4 ewH)
  have hc5' : (encZNegBImp 15 15).Run c4 (c4.setReg 15 (encZNegNat (encZScaleNat 4 ewH))) 20 V M :=
    encZNegBImp_run (by simp [c4, ImpState.setReg]) (by clear * - h4H_le hV; omega)
  set c5s := c4.setReg 15 (encZNegNat (encZScaleNat 4 ewH))
  have hc5s_o : ∀ r : Fin 16, r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → c5s.regs r = s.regs r := fun r h10 h11 h12 h14 h15 => by
    simp only [c5s, c4, ImpState.setReg, Function.update_of_ne h15]
    rw [hc3_o r h15, hc2_o r h12, hc1_o r h11, hb4_o r h10 h11 h12 h14 h15]
  obtain ⟨c6, hc6, hoc6, h14_c6, hic6, hpre_c6, hhi_c6⟩ :=
    emitOrientedOffItemBImp_run (rMx := 9) (rMy := 10) (rC5 := 4) (rU := 11) (rV := 12) (rW := 15)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (s := c5s) (mx := mx) (my := my) (c5 := c5) (u := vW) (v := vS) (w := encZNegNat (encZScaleNat 4 ewH))
      (outB := outB) (outLen := outLen + 48) (V := V) (M := M) cbWS_off
      (by rw [hc5s_o 9 (by decide) (by decide) (by decide) (by decide) (by decide), hr9])
      (by simp only [c5s, c4, ImpState.setReg, Function.update_of_ne (by decide : (10 : Fin 16) ≠ 15)]; rw [hc3_o 10 (by decide), hc2_o 10 (by decide), hc1_o 10 (by decide), hb4_10])
      (by rw [hc5s_o 4 (by decide) (by decide) (by decide) (by decide) (by decide), hr4])
      (by simp only [c5s, c4, ImpState.setReg, Function.update_of_ne (by decide : (11 : Fin 16) ≠ 15)]; rw [hc3_o 11 (by decide), hc2_o 11 (by decide), hc1_11])
      (by simp only [c5s, c4, ImpState.setReg, Function.update_of_ne (by decide : (12 : Fin 16) ≠ 15)]; rw [hc3_o 12 (by decide), hc2_12])
      (by simp [c5s, ImpState.setReg])
      (by rw [hc5s_o 13 (by decide) (by decide) (by decide) (by decide) (by decide), hr13])
      (by simp only [c5s, c4, ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 15)]; rw [hc3_o 14 (by decide), hc2_o 14 (by decide), hc1_o 14 (by decide), hb4_14])
      (by intro p hp; simp only [cbWS_off, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> decide)
      (by simp only [cbWS_off, List.length_cons, List.length_nil]; clear * - hmx hmy hc5 hvW hvS hnH_le hV; omega)
      (by simp only [cbWS_off, List.length_cons, List.length_nil]; clear * - hV; omega)
      (by simp only [cbWS_off, List.length_cons, List.length_nil]; clear * - hM; omega)
  have hc6_o : ∀ r : Fin 16, r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → c6.regs r = s.regs r := fun r h10 h11 h12 h14 h15 => by
    rw [hic6 r h11 h14, hc5s_o r h10 h11 h12 h14 h15]
  have hc6_10 : c6.regs 10 = my := by
    rw [hic6 10 (by decide) (by decide)]; simp only [c5s, c4, ImpState.setReg, Function.update_of_ne (by decide : (10 : Fin 16) ≠ 15)]
    rw [hc3_o 10 (by decide), hc2_o 10 (by decide), hc1_o 10 (by decide), hb4_10]
  have hc6_14 : c6.regs 14 = outLen + 60 := by rw [h14_c6]; simp [cbWS_off]
  have hc6_pre : ∀ i < outB + (outLen + 48), memRead c6.mem i = memRead b4.mem i := fun i hi => by
    rw [hpre_c6 i hi]; simp only [c5s, c4, ImpState.setReg]; rw [hmc3, hmc2, hmc1]
  -- Item 9: `orient(vN, vE, -4*wV, cbNE)` (12 words, len -> +72)
  have hc6_m3 : memRead c6.mem (recB + 3) = vN := by
    rw [hc6_pre _ (by clear * - hlo; omega), hb4_pre _ (by clear * - hlo; omega), ha8_pre _ (by clear * - hlo; omega), hm3]
  have hc6_m1 : memRead c6.mem (recB + 1) = vE := by
    rw [hc6_pre _ (by clear * - hlo; omega), hb4_pre _ (by clear * - hlo; omega), ha8_pre _ (by clear * - hlo; omega), hm1]
  have hc6_m7 : memRead c6.mem (recB + 7) = ewV := by
    rw [hc6_pre _ (by clear * - hlo; omega), hb4_pre _ (by clear * - hlo; omega), ha8_pre _ (by clear * - hlo; omega), hm7]
  obtain ⟨d1, hd1_eq, hod1, hmd1, hd1_11, hd1_o⟩ := exists_setReg c6 11 vN
  have hd1 : (BImp.assign 11 (.load (.add (.reg 8) (.const 3)))).Run c6 d1 15 V M :=
    (imp_assign_step hd1_eq (by simp [RExpr.eval, hc6_o 8 (by decide) (by decide) (by decide) (by decide) (by decide), hr8, hc6_m3])
      (by simp only [RExpr.maxVal, RExpr.eval, hc6_o 8 (by decide) (by decide) (by decide) (by decide) (by decide), hr8, hc6_m3, max_le_iff]; clear * - hvN hrecB hV; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  obtain ⟨d2, hd2_eq, hod2, hmd2, hd2_12, hd2_o⟩ := exists_setReg d1 12 vE
  have hd2 : (BImp.assign 12 (.load (.add (.reg 8) (.const 1)))).Run d1 d2 15 V M :=
    (imp_assign_step hd2_eq (by simp [RExpr.eval, hd1_o 8 (by decide), hc6_o 8 (by decide) (by decide) (by decide) (by decide) (by decide), hr8, hmd1, hc6_m1])
      (by simp only [RExpr.maxVal, RExpr.eval, hd1_o 8 (by decide), hc6_o 8 (by decide) (by decide) (by decide) (by decide) (by decide), hr8, hmd1, hc6_m1, max_le_iff]; clear * - hvE hrecB hV; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  obtain ⟨d3, hd3_eq, hod3, hmd3, hd3_15, hd3_o⟩ := exists_setReg d2 15 ewV
  have hd3 : (BImp.assign 15 (.load (.add (.reg 8) (.const 7)))).Run d2 d3 15 V M :=
    (imp_assign_step hd3_eq (by simp [RExpr.eval, hd2_o 8 (by decide), hd1_o 8 (by decide), hc6_o 8 (by decide) (by decide) (by decide) (by decide) (by decide), hr8, hmd2, hmd1, hc6_m7])
      (by simp only [RExpr.maxVal, RExpr.eval, hd2_o 8 (by decide), hd1_o 8 (by decide), hc6_o 8 (by decide) (by decide) (by decide) (by decide) (by decide), hr8, hmd2, hmd1, hc6_m7, max_le_iff]; clear * - hewV hrecB hV; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  have hd4 : (encZScaleConstBImp 4 15 15).Run d3 (d3.setReg 15 (encZScaleNat 4 ewV)) 30 V M :=
    encZScaleConstBImp_run hd3_15 (by clear * - hewV hV; omega)
  set d4 := d3.setReg 15 (encZScaleNat 4 ewV)
  have hd5 : (encZNegBImp 15 15).Run d4 (d4.setReg 15 (encZNegNat (encZScaleNat 4 ewV))) 20 V M :=
    encZNegBImp_run (by simp [d4, ImpState.setReg]) (by clear * - h4V_le hV; omega)
  set d5 := d4.setReg 15 (encZNegNat (encZScaleNat 4 ewV))
  have hd5_o : ∀ r : Fin 16, r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → d5.regs r = s.regs r := fun r h10 h11 h12 h14 h15 => by
    simp only [d5, d4, ImpState.setReg, Function.update_of_ne h15]
    rw [hd3_o r h15, hd2_o r h12, hd1_o r h11, hc6_o r h10 h11 h12 h14 h15]
  obtain ⟨sf, hd6, hod6, h14_d6, hid6, hpre_d6, hhi_d6⟩ :=
    emitOrientedOffItemBImp_run (rMx := 9) (rMy := 10) (rC5 := 4) (rU := 11) (rV := 12) (rW := 15)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (s := d5) (mx := mx) (my := my) (c5 := c5) (u := vN) (v := vE) (w := encZNegNat (encZScaleNat 4 ewV))
      (outB := outB) (outLen := outLen + 60) (V := V) (M := M) cbNE_off
      (by rw [hd5_o 9 (by decide) (by decide) (by decide) (by decide) (by decide), hr9])
      (by simp only [d5, d4, ImpState.setReg, Function.update_of_ne (by decide : (10 : Fin 16) ≠ 15)]; rw [hd3_o 10 (by decide), hd2_o 10 (by decide), hd1_o 10 (by decide), hc6_10])
      (by rw [hd5_o 4 (by decide) (by decide) (by decide) (by decide) (by decide), hr4])
      (by simp only [d5, d4, ImpState.setReg, Function.update_of_ne (by decide : (11 : Fin 16) ≠ 15)]; rw [hd3_o 11 (by decide), hd2_o 11 (by decide), hd1_11])
      (by simp only [d5, d4, ImpState.setReg, Function.update_of_ne (by decide : (12 : Fin 16) ≠ 15)]; rw [hd3_o 12 (by decide), hd2_12])
      (by simp [d5, ImpState.setReg])
      (by rw [hd5_o 13 (by decide) (by decide) (by decide) (by decide) (by decide), hr13])
      (by simp only [d5, d4, ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 15)]; rw [hd3_o 14 (by decide), hd2_o 14 (by decide), hd1_o 14 (by decide), hc6_14])
      (by intro p hp; simp only [cbNE_off, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> decide)
      (by simp only [cbNE_off, List.length_cons, List.length_nil]; clear * - hmx hmy hc5 hvN hvE hnV_le hV; omega)
      (by simp only [cbNE_off, List.length_cons, List.length_nil]; clear * - hV; omega)
      (by simp only [cbNE_off, List.length_cons, List.length_nil]; clear * - hM; omega)
  have hsf_pre : ∀ i < outB + (outLen + 60), memRead sf.mem i = memRead c6.mem i := fun i hi => by
    rw [hpre_d6 i hi]; simp only [d5, d4, ImpState.setReg]; rw [hmd3, hmd2, hmd1]
  have hrun : crossEmitPart2BImp.Run s sf 3500 V M :=
    (ha1.seq (ha2.seq (ha3.seq (ha4.seq (ha5.seq (ha6.seq (ha7.seq (ha8.seq
      (hb1.seq (hb2.seq (hb3.seq (hb4.seq
      (hc1.seq (hc2.seq (hc3.seq (hc4.seq (hc5'.seq (hc6.seq
      (hd1.seq (hd2.seq (hd3.seq (hd4.seq (hd5.seq (hd6.seq (BImp.Run.skip sf V M))))))))))))))))))))))))).mono
      (by simp only [cbWN_off, cbSE_off, cbWS_off, cbNE_off, List.length_cons, List.length_nil]; clear * -; omega)
      le_rfl le_rfl
  refine ⟨sf, hrun,
    hod6.trans (hod3.trans (hod2.trans (hod1.trans (hoc6.trans (hoc3.trans (hoc2.trans (hoc1.trans
    (hob4.trans (hob3.trans (hob2.trans (hob1.trans (hoa8.trans (hoa7.trans (hoa6.trans (hoa5.trans (hoa2.trans hoa1)))))))))))))))),
    by rw [h14_d6]; simp [cbNE_off],
    fun r h10 h11 h12 h14 h15 => by rw [hid6 r h11 h14, hd5_o r h10 h11 h12 h14 h15],
    fun i hi => by rw [hsf_pre i (by clear * - hi; omega), hc6_pre i (by clear * - hi; omega),
      hb4_pre i (by clear * - hi; omega), ha8_pre i hi], ?_⟩
  have h67 := mem_append_getElem (outB := outB) (outLen := outLen) (mem := fun i => memRead sf.mem i)
    (l1 := orientOffItem vW vN (encZScaleNat 4 (encZMulNat ewH ewV)) c5 mx my cbWN_off)
    (l2 := orientOffItem vS vE 8 c5 mx my cbSE_off)
    (fun j hj => by rw [hsf_pre _ (by rw [orientOffItem_length] at hj; simp [cbWN_off] at hj; clear * - hj; omega),
      hc6_pre _ (by rw [orientOffItem_length] at hj; simp [cbWN_off] at hj; clear * - hj; omega),
      hb4_pre _ (by rw [orientOffItem_length] at hj; simp [cbWN_off] at hj; clear * - hj; omega)]; exact hhi_a8 j hj)
    (fun j hj => by
      have hl6 : (orientOffItem vW vN (encZScaleNat 4 (encZMulNat ewH ewV)) c5 mx my cbWN_off).length = 24 := by
        simp [orientOffItem_length, cbWN_off]
      rw [hl6, hsf_pre _ (by rw [orientOffItem_length] at hj; simp [cbSE_off] at hj; clear * - hj; omega),
          hc6_pre _ (by rw [orientOffItem_length] at hj; simp [cbSE_off] at hj; clear * - hj; omega)]; exact hhi_b4 j hj)
  have h678 := mem_append_getElem (outB := outB) (outLen := outLen) (mem := fun i => memRead sf.mem i)
    (l1 := orientOffItem vW vN (encZScaleNat 4 (encZMulNat ewH ewV)) c5 mx my cbWN_off ++ orientOffItem vS vE 8 c5 mx my cbSE_off)
    (l2 := orientOffItem vW vS (encZNegNat (encZScaleNat 4 ewH)) c5 mx my cbWS_off)
    h67 (fun j hj => by
      have hl : (orientOffItem vW vN (encZScaleNat 4 (encZMulNat ewH ewV)) c5 mx my cbWN_off ++ orientOffItem vS vE 8 c5 mx my cbSE_off).length = 48 := by
        simp [orientOffItem_length, cbWN_off, cbSE_off]
      rw [hl, hsf_pre _ (by rw [orientOffItem_length] at hj; simp [cbWS_off] at hj; clear * - hj; omega)]; exact hhi_c6 j hj)
  exact mem_append_getElem (outB := outB) (outLen := outLen) (mem := fun i => memRead sf.mem i) h678 (fun j hj => by
    have hl : ((orientOffItem vW vN (encZScaleNat 4 (encZMulNat ewH ewV)) c5 mx my cbWN_off ++ orientOffItem vS vE 8 c5 mx my cbSE_off) ++ orientOffItem vW vS (encZNegNat (encZScaleNat 4 ewH)) c5 mx my cbWS_off).length = 60 := by
      simp [orientOffItem_length, cbWN_off, cbSE_off, cbWS_off]
    rw [hl]; exact hhi_d6 j hj)

/-- Combined body lemma for Loop 5 (`crossEmitOneBImp`): pushes all 124 words of `crossEmitOne`. -/
lemma crossEmitOneBImp_run {ys : List ℕ} {s : ImpState}
    {cpBase N c5 s0 M_c k B outB outLen V M : ℕ}
    (hshape : ys.length = cpBase + 8 * M_c) (hk : k < M_c) (hysB : ∀ x ∈ ys, x ≤ B)
    (hr0 : s.regs 0 = cpBase) (hr1 : s.regs 1 = N) (hr4 : s.regs 4 = c5) (hr5 : s.regs 5 = s0)
    (hr6 : s.regs 6 = k) (hr13 : s.regs 13 = outB) (hr14 : s.regs 14 = outLen)
    (hlo : ys.length ≤ outB)
    (hmem : ∀ j (hj : j < ys.length), memRead s.mem j = ys[j]'hj)
    (hB : c5 ≤ B + 5 ∧ s0 ≤ B ∧ N + 2 * M_c + 2 ≤ B ∧ ys.length ≤ B)
    (hV : 16 * (B * B) + 20 * B + outB + outLen + 300 ≤ V)
    (hM : outB + outLen + 140 ≤ M) :
    let b := cpBase + 8 * k
    let outK := crossEmitOne N s0 c5 (ys[b]?.getD 0) (ys[b + 1]?.getD 0) (ys[b + 2]?.getD 0) (ys[b + 3]?.getD 0)
      (ys[b + 4]?.getD 0) (ys[b + 5]?.getD 0) (ys[b + 6]?.getD 0) (ys[b + 7]?.getD 0) k
    ∃ sf : ImpState,
      crossEmitOneBImp.Run s sf 5800 V M ∧
      sf.out = s.out ∧ sf.regs 14 = outLen + 124 ∧
      (∀ r : Fin 16, r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → sf.regs r = s.regs r) ∧
      (∀ i < outB + outLen, memRead sf.mem i = memRead s.mem i) ∧
      (∀ j (hj : j < outK.length), memRead sf.mem (outB + outLen + j) = outK[j]'hj) := by
  intro b outK
  have hlt : ∀ o < 8, b + o < ys.length := fun o ho => by clear * - hshape hk ho; omega
  have hget : ∀ o (ho : o < 8), memRead s.mem (b + o) = ys[b + o]?.getD 0 := fun o ho => by
    rw [hmem _ (hlt o ho), List.getElem?_eq_getElem (hlt o ho), Option.getD_some]
  have hle : ∀ o < 8, ys[b + o]?.getD 0 ≤ B := fun o _ => getD_le_of_forall_le ys (b + o) B hysB
  obtain ⟨s1, hs1_eq, hos1, hms1, hs1_8, hs1_o⟩ := exists_setReg s 8 b
  have hp1 : (BImp.assign 8 (.add (.reg 0) (.mul (.const 8) (.reg 6)))).Run s s1 15 V M :=
    (imp_assign_step hs1_eq (by simp [RExpr.eval, hr0, hr6, b])
      (by simp only [RExpr.maxVal, RExpr.eval, hr0, hr6, max_le_iff]; clear * - hshape hk hB hV; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  obtain ⟨s2, hs2_eq, hos2, hms2, hs2_9, hs2_o⟩ := exists_setReg s1 9 (ys[b + 4]?.getD 0)
  have hp2 : (BImp.assign 9 (.load (.add (.reg 8) (.const 4)))).Run s1 s2 15 V M :=
    (imp_assign_step hs2_eq (by simp [RExpr.eval, hs1_8, hms1, hget 4 (by decide)])
      (by simp only [RExpr.maxVal, RExpr.eval, hs1_8, hms1, hget 4 (by decide), max_le_iff]; have := hle 4 (by decide); clear * - this hshape hk hB hV; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  obtain ⟨s3, hs3_eq, hos3, hms3, hs3_10, hs3_o⟩ := exists_setReg s2 10 (ys[b + 5]?.getD 0)
  have hp3 : (BImp.assign 10 (.load (.add (.reg 8) (.const 5)))).Run s2 s3 15 V M :=
    (imp_assign_step hs3_eq (by simp [RExpr.eval, hs2_o 8 (by decide), hs1_8, hms2, hms1, hget 5 (by decide)])
      (by simp only [RExpr.maxVal, RExpr.eval, hs2_o 8 (by decide), hs1_8, hms2, hms1, hget 5 (by decide), max_le_iff]; have := hle 5 (by decide); clear * - this hshape hk hB hV; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  have hs3_o_s : ∀ r : Fin 16, r ≠ 8 → r ≠ 9 → r ≠ 10 → s3.regs r = s.regs r := fun r h8 h9 h10 => by
    rw [hs3_o r h10, hs2_o r h9, hs1_o r h8]
  have hs3_mem : s3.mem = s.mem := by rw [hms3, hms2, hms1]
  have hs3_8 : s3.regs 8 = b := by rw [hs3_o 8 (by decide), hs2_o 8 (by decide), hs1_8]
  have hs3_9 : s3.regs 9 = ys[b + 4]?.getD 0 := by rw [hs3_o 9 (by decide), hs2_9]
  obtain ⟨s4, hp4, hos4, h14_s4, his4, hpre_s4, hhi_s4⟩ :=
    crossEmitPart1BImp_run (s := s3) (N := N) (c5 := c5) (s0 := s0) (k := k) (recB := b)
      (vW := ys[b]?.getD 0) (vE := ys[b + 1]?.getD 0) (vS := ys[b + 2]?.getD 0) (vN := ys[b + 3]?.getD 0)
      (mx := ys[b + 4]?.getD 0) (my := ys[b + 5]?.getD 0) (ewH := ys[b + 6]?.getD 0) (ewV := ys[b + 7]?.getD 0)
      (B := B) (outB := outB) (outLen := outLen) (V := V) (M := M)
      (by rw [hs3_o_s 1 (by decide) (by decide) (by decide), hr1])
      (by rw [hs3_o_s 4 (by decide) (by decide) (by decide), hr4])
      (by rw [hs3_o_s 5 (by decide) (by decide) (by decide), hr5])
      (by rw [hs3_o_s 6 (by decide) (by decide) (by decide), hr6])
      hs3_8 hs3_9 hs3_10
      (by rw [hs3_o_s 13 (by decide) (by decide) (by decide), hr13])
      (by rw [hs3_o_s 14 (by decide) (by decide) (by decide), hr14])
      (by clear * - hshape hk hlo; omega)
      (by rw [hs3_mem]; simpa using hget 0 (by decide)) (by rw [hs3_mem]; exact hget 1 (by decide))
      (by rw [hs3_mem]; exact hget 2 (by decide)) (by rw [hs3_mem]; exact hget 3 (by decide))
      (by rw [hs3_mem]; exact hget 6 (by decide)) (by rw [hs3_mem]; exact hget 7 (by decide))
      ⟨hle 0 (by decide), hle 1 (by decide), hle 2 (by decide), hle 3 (by decide),
       hle 4 (by decide), hle 5 (by decide), hle 6 (by decide), hle 7 (by decide),
       hB.1, hB.2.1, by clear * - hB hk; omega, by clear * - hshape hk hB; omega⟩
      (by clear * - hV; omega) (by clear * - hM; omega)
  have hs4_m : ∀ o (ho : o < 8), memRead s4.mem (b + o) = ys[b + o]?.getD 0 := fun o ho => by
    rw [hpre_s4 _ (by clear * - hshape hk ho hlo; omega), hs3_mem]; exact hget o ho
  obtain ⟨sf, hp5, hos5, h14_s5, his5, hpre_s5, hhi_s5⟩ :=
    crossEmitPart2BImp_run (s := s4) (c5 := c5) (recB := b)
      (vW := ys[b]?.getD 0) (vE := ys[b + 1]?.getD 0) (vS := ys[b + 2]?.getD 0) (vN := ys[b + 3]?.getD 0)
      (mx := ys[b + 4]?.getD 0) (my := ys[b + 5]?.getD 0) (ewH := ys[b + 6]?.getD 0) (ewV := ys[b + 7]?.getD 0)
      (B := B) (outB := outB) (outLen := outLen + 52) (V := V) (M := M)
      (by rw [his4 4 (by decide) (by decide) (by decide) (by decide), hs3_o_s 4 (by decide) (by decide) (by decide), hr4])
      (by rw [his4 8 (by decide) (by decide) (by decide) (by decide), hs3_8])
      (by rw [his4 9 (by decide) (by decide) (by decide) (by decide), hs3_9])
      (by rw [his4 13 (by decide) (by decide) (by decide) (by decide), hs3_o_s 13 (by decide) (by decide) (by decide), hr13])
      h14_s4 (by clear * - hshape hk hlo; omega)
      (by simpa using hs4_m 0 (by decide)) (hs4_m 1 (by decide)) (hs4_m 2 (by decide))
      (hs4_m 3 (by decide)) (hs4_m 5 (by decide)) (hs4_m 6 (by decide)) (hs4_m 7 (by decide))
      ⟨hle 0 (by decide), hle 1 (by decide), hle 2 (by decide), hle 3 (by decide),
       hle 4 (by decide), hle 5 (by decide), hle 6 (by decide), hle 7 (by decide),
       hB.1, by clear * - hshape hk hB; omega⟩
      (by clear * - hV; omega) (by clear * - hM; omega)
  refine ⟨sf, (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (BImp.Run.skip sf V M)))))).mono (by clear * -; omega) le_rfl le_rfl,
    hos5.trans (hos4.trans (hos3.trans (hos2.trans hos1))),
    h14_s5,
    fun r h8 h9 h10 h11 h12 h14 h15 => by rw [his5 r h10 h11 h12 h14 h15, his4 r h11 h12 h14 h15, hs3_o_s r h8 h9 h10],
    fun i hi => by rw [hpre_s5 i (by clear * - hi; omega), hpre_s4 i hi, hs3_mem], ?_⟩
  refine mem_append_getElem
    (fun j hj => by
      have hl : (crossEmitPart1 N s0 c5 (ys[b]?.getD 0) (ys[b + 1]?.getD 0) (ys[b + 2]?.getD 0) (ys[b + 3]?.getD 0)
        (ys[b + 4]?.getD 0) (ys[b + 5]?.getD 0) (ys[b + 6]?.getD 0) (ys[b + 7]?.getD 0) k).length = 52 := crossEmitPart1_length ..
      rw [hpre_s5 _ (by rw [hl] at hj; clear * - hj; omega)]; exact hhi_s4 j hj)
    (fun j hj => by
      have hl : (crossEmitPart1 N s0 c5 (ys[b]?.getD 0) (ys[b + 1]?.getD 0) (ys[b + 2]?.getD 0) (ys[b + 3]?.getD 0)
        (ys[b + 4]?.getD 0) (ys[b + 5]?.getD 0) (ys[b + 6]?.getD 0) (ys[b + 7]?.getD 0) k).length = 52 := crossEmitPart1_length ..
      rw [hl]; exact hhi_s5 j hj)

set_option maxHeartbeats 3200000 in
/-- **Pass 9A-2 `PolyTimeComputable`**: `crossEmitFlat` is genuine TM2 polynomial-time computable! -/
theorem crossEmitFlat_polyTimeComputable :
    PolyTimeComputable (liftNatListFn crossEmitFlat) := by
  let pSteps : Polynomial ℕ := Polynomial.C 1200 * Polynomial.X + Polynomial.C 2000
  let pBits : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 41
  let pMem : Polynomial ℕ := Polynomial.C 20 * Polynomial.X + Polynomial.C 60
  let valBound : ℕ → ℕ := fun L => 2 ^ (4 * L + 40)
  refine bimpNatListStage_run_polyTimeComputable crossEmitFlat crossEmitBImp crossEmitBImp_ok
    pSteps pBits pMem valBound
    (fun L => by
      dsimp only [valBound]
      have h1 : 2 ^ (L + 1) ≤ 2 ^ (4 * L + 39) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ (4 * L + 40) = 2 * 2 ^ (4 * L + 39) := by rw [show 4 * L + 40 = (4 * L + 39) + 1 by omega, Nat.pow_succ]; ring
      have h3 : 2 ≤ 2 ^ (4 * L + 39) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      omega)
    (fun L => by simp [pMem]; omega)
    (fun L v hv => by
      have hlt : v < 2 ^ (4 * L + 41) := by
        have h1 : 2 ^ (4 * L + 40) < 2 ^ (4 * L + 41) := Nat.pow_lt_pow_right (by decide) (by omega)
        exact lt_of_le_of_lt hv h1
      simpa [pBits] using bitsOfNat_length_le_of_lt_two_pow hlt)
    ?_
  intro L ys st hlen hysV hr0_len _ hout hmem _
  generalize hV_def : valBound L = V
  have hM_eq : pMem.eval L = 20 * L + 60 := by simp [pMem]
  set M_mem := pMem.eval L
  have hS_eq : pSteps.eval L = 1200 * L + 2000 := by simp [pSteps]
  have hys_le : ∀ x ∈ ys, x ≤ 2 ^ L := fun x hx => le_of_lt (hysV x hx)
  have hpow_le_V : ∀ e ≤ 4 * L + 40, 2 ^ e ≤ V := fun e he => by
    rw [← hV_def]; exact Nat.pow_le_pow_right (by decide) he
  have hL_pow : L + 1 ≤ 2 ^ L := by
    have := Nat.lt_two_pow_self (n := L); omega
  have hB2_V : 200 * ((L + 1) * (2 ^ L * 2 ^ L)) + 1000 * 2 ^ L + 1000 * L + 1000 ≤ V := by
    have h1 : (L + 1) * (2 ^ L * 2 ^ L) ≤ 2 ^ (3 * L) := by
      have ha : 2 ^ L * 2 ^ L = 2 ^ (2 * L) := by rw [← Nat.pow_add, two_mul]
      rw [ha]
      calc (L + 1) * 2 ^ (2 * L) ≤ 2 ^ L * 2 ^ (2 * L) := Nat.mul_le_mul_right _ hL_pow
        _ = 2 ^ (3 * L) := by rw [← Nat.pow_add, show L + 2 * L = 3 * L by omega]
    have h2 : 2 ^ L ≤ 2 ^ (3 * L) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : L ≤ 2 ^ (3 * L) := le_trans (by omega : L ≤ L + 1) (le_trans hL_pow h2)
    have h4 : 1 ≤ 2 ^ (3 * L) := Nat.one_le_two_pow
    have h5 : 3200 * 2 ^ (3 * L) ≤ 2 ^ (4 * L + 40) := by
      calc 3200 * 2 ^ (3 * L) ≤ 2 ^ 12 * 2 ^ (3 * L) := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ (3 * L + 12) := by rw [← Nat.pow_add, add_comm]
        _ ≤ 2 ^ (4 * L + 40) := Nat.pow_le_pow_right (by decide) (by omega)
    have hv := hpow_le_V (4 * L + 40) le_rfl
    have h6 : 200 * ((L + 1) * (2 ^ L * 2 ^ L)) ≤ 200 * 2 ^ (3 * L) := Nat.mul_le_mul_left 200 h1
    clear * - h6 h2 h3 h4 h5 hv; omega
  have hsq_le_L1 : 2 ^ L * 2 ^ L ≤ (L + 1) * (2 ^ L * 2 ^ L) := Nat.le_mul_of_pos_left _ (by omega)
  have hLsq_le_L1 : L * (2 ^ L * 2 ^ L) ≤ (L + 1) * (2 ^ L * 2 ^ L) := Nat.mul_le_mul_right _ (by omega)
  -- Initial `.assign 13 (.reg 0), .assign 14 (.const 0)`
  obtain ⟨st13, hst13_eq, hst13_out, hst13_mem, hst13_r13, hst13_o⟩ := exists_setReg st 13 ys.length
  have hp13 : (BImp.assign 13 (.reg 0)).Run st st13 10 V M_mem :=
    (imp_assign_step hst13_eq (by simp [RExpr.eval, hr0_len])
      (by simp only [RExpr.maxVal, hr0_len]; clear * - hlen hB2_V; omega)).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  obtain ⟨s0, hs0_eq, hs0_out, hs0_mem, hs0_r14, hs0_o⟩ := exists_setReg st13 14 0
  have hp0 : (BImp.assign 14 (.const 0)).Run st13 s0 10 V M_mem :=
    (imp_assign_step hs0_eq (by simp [RExpr.eval]) (by simp [RExpr.maxVal])).mono
      (by simp [RExpr.steps]) le_rfl le_rfl
  have hs0_r13 : s0.regs 13 = ys.length := by rw [hs0_o 13 (by decide), hst13_r13]
  have hs0_out' : s0.out = st.out := hs0_out.trans hst13_out
  have hs0_mem' : s0.mem = st.mem := hs0_mem.trans hst13_mem
  have hc0_max : (RExpr.eq (.lt (.reg 13) (.const 9)) (.const 0)).maxVal s0.regs s0.mem ≤ V := by
    simp only [RExpr.maxVal, RExpr.eval, hs0_r13, max_le_iff]; clear * - hlen hB2_V; omega
  by_cases h9 : 9 ≤ ys.length
  · have hlt9 : ¬ (ys.length < 9) := by clear * - h9; omega
    have hmem0 : ∀ j (hj : j < ys.length), memRead s0.mem j = ys[j]'hj := fun j hj => by rw [hs0_mem']; exact hmem j hj
    have hget0 : ∀ i (hi : i < 9), memRead s0.mem i = ys[i]?.getD 0 := fun i hi => by
      have hlt : i < ys.length := by clear * - h9 hi; omega
      rw [hmem0 i hlt, List.getElem?_eq_getElem hlt, Option.getD_some]
    set N := ys[0]?.getD 0; set C := ys[5]?.getD 0; set s0v := ys[6]?.getD 0
    set nTri := ys[7]?.getD 0; set M_c := ys[8]?.getD 0
    have hN_le : N ≤ 2 ^ L := getD_le_of_forall_le ys 0 (2 ^ L) hys_le
    have hC_le : C ≤ 2 ^ L := getD_le_of_forall_le ys 5 (2 ^ L) hys_le
    have hs0_le : s0v ≤ 2 ^ L := getD_le_of_forall_le ys 6 (2 ^ L) hys_le
    have hnTri_le : nTri ≤ 2 ^ L := getD_le_of_forall_le ys 7 (2 ^ L) hys_le
    have hMc_le : M_c ≤ 2 ^ L := getD_le_of_forall_le ys 8 (2 ^ L) hys_le
    -- Load header regs: r1=N, r2=nTri, r3=M_c, r4=C+5, r5=s0v, r0=cpBase
    obtain ⟨s1, hs1_eq, hs1_out, hs1_mem, hs1_r1, hs1_o⟩ := exists_setReg s0 1 N
    have hp1 : (BImp.assign 1 (.load (.const 0))).Run s0 s1 10 V M_mem :=
      (imp_assign_step hs1_eq (by simp [RExpr.eval, hget0 0 (by decide), N])
        (by simp only [RExpr.maxVal, RExpr.eval, hget0 0 (by decide), max_le_iff]; clear * - hN_le hB2_V; omega)).mono
        (by simp [RExpr.steps]) le_rfl le_rfl
    obtain ⟨s2, hs2_eq, hs2_out, hs2_mem, hs2_r2, hs2_o⟩ := exists_setReg s1 2 nTri
    have hp2 : (BImp.assign 2 (.load (.const 7))).Run s1 s2 10 V M_mem :=
      (imp_assign_step hs2_eq (by simp [RExpr.eval, hs1_mem, hget0 7 (by decide), nTri])
        (by simp only [RExpr.maxVal, RExpr.eval, hs1_mem, hget0 7 (by decide), max_le_iff]; clear * - hnTri_le hB2_V; omega)).mono
        (by simp [RExpr.steps]) le_rfl le_rfl
    obtain ⟨s3, hs3_eq, hs3_out, hs3_mem, hs3_r3, hs3_o⟩ := exists_setReg s2 3 M_c
    have hp3 : (BImp.assign 3 (.load (.const 8))).Run s2 s3 10 V M_mem :=
      (imp_assign_step hs3_eq (by simp [RExpr.eval, hs2_mem, hs1_mem, hget0 8 (by decide), M_c])
        (by simp only [RExpr.maxVal, RExpr.eval, hs2_mem, hs1_mem, hget0 8 (by decide), max_le_iff]; clear * - hMc_le hB2_V; omega)).mono
        (by simp [RExpr.steps]) le_rfl le_rfl
    obtain ⟨s4, hs4_eq, hs4_out, hs4_mem, hs4_r4, hs4_o⟩ := exists_setReg s3 4 (C + 5)
    have hp4 : (BImp.assign 4 (.add (.load (.const 5)) (.const 5))).Run s3 s4 15 V M_mem :=
      (imp_assign_step hs4_eq (by simp [RExpr.eval, hs3_mem, hs2_mem, hs1_mem, hget0 5 (by decide), C])
        (by simp only [RExpr.maxVal, RExpr.eval, hs3_mem, hs2_mem, hs1_mem, hget0 5 (by decide), max_le_iff]; clear * - hC_le hB2_V; omega)).mono
        (by simp [RExpr.steps]) le_rfl le_rfl
    obtain ⟨s5, hs5_eq, hs5_out, hs5_mem, hs5_r5, hs5_o⟩ := exists_setReg s4 5 s0v
    have hp5 : (BImp.assign 5 (.load (.const 6))).Run s4 s5 10 V M_mem :=
      (imp_assign_step hs5_eq (by simp [RExpr.eval, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hget0 6 (by decide), s0v])
        (by simp only [RExpr.maxVal, RExpr.eval, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hget0 6 (by decide), max_le_iff]; clear * - hs0_le hB2_V; omega)).mono
        (by simp [RExpr.steps]) le_rfl le_rfl
    set cpBase := 9 + 2 * N + 3 * nTri
    have hs5_r1 : s5.regs 1 = N := by rw [hs5_o 1 (by decide), hs4_o 1 (by decide), hs3_o 1 (by decide), hs2_o 1 (by decide), hs1_r1]
    have hs5_r2 : s5.regs 2 = nTri := by rw [hs5_o 2 (by decide), hs4_o 2 (by decide), hs3_o 2 (by decide), hs2_r2]
    have hs5_r3 : s5.regs 3 = M_c := by rw [hs5_o 3 (by decide), hs4_o 3 (by decide), hs3_r3]
    have hs5_r4 : s5.regs 4 = C + 5 := by rw [hs5_o 4 (by decide), hs4_r4]
    have hs5_r13 : s5.regs 13 = ys.length := by rw [hs5_o 13 (by decide), hs4_o 13 (by decide), hs3_o 13 (by decide), hs2_o 13 (by decide), hs1_o 13 (by decide), hs0_r13]
    have hs5_r14 : s5.regs 14 = 0 := by rw [hs5_o 14 (by decide), hs4_o 14 (by decide), hs3_o 14 (by decide), hs2_o 14 (by decide), hs1_o 14 (by decide), hs0_r14]
    obtain ⟨s6, hs6_eq, hs6_out, hs6_mem, hs6_r0, hs6_o⟩ := exists_setReg s5 0 cpBase
    have hp6 : (BImp.assign 0 (.add (.add (.const 9) (.mul (.const 2) (.reg 1))) (.mul (.const 3) (.reg 2)))).Run s5 s6 20 V M_mem :=
      (imp_assign_step hs6_eq (by simp [RExpr.eval, hs5_r1, hs5_r2, cpBase])
        (by simp only [RExpr.maxVal, RExpr.eval, hs5_r1, hs5_r2, max_le_iff]; clear * - hN_le hnTri_le hB2_V; omega)).mono
        (by simp [RExpr.steps]) le_rfl le_rfl
    have hs6_r1 : s6.regs 1 = N := by rw [hs6_o 1 (by decide), hs5_r1]
    have hs6_r2 : s6.regs 2 = nTri := by rw [hs6_o 2 (by decide), hs5_r2]
    have hs6_r3 : s6.regs 3 = M_c := by rw [hs6_o 3 (by decide), hs5_r3]
    have hs6_r4 : s6.regs 4 = C + 5 := by rw [hs6_o 4 (by decide), hs5_r4]
    have hs6_r5 : s6.regs 5 = s0v := by rw [hs6_o 5 (by decide), hs5_r5]
    have hs6_r13 : s6.regs 13 = ys.length := by rw [hs6_o 13 (by decide), hs5_r13]
    have hs6_r14 : s6.regs 14 = 0 := by rw [hs6_o 14 (by decide), hs5_r14]
    have hs6_out' : s6.out = st.out := hs6_out.trans (hs5_out.trans (hs4_out.trans (hs3_out.trans (hs2_out.trans (hs1_out.trans hs0_out')))))
    have hs6_mem' : s6.mem = st.mem := hs6_mem.trans (hs5_mem.trans (hs4_mem.trans (hs3_mem.trans (hs2_mem.trans (hs1_mem.trans hs0_mem')))))
    have hc1_max : (RExpr.eq (.reg 13) (.add (.reg 0) (.mul (.const 8) (.reg 3)))).maxVal s6.regs s6.mem ≤ V := by
      simp only [RExpr.maxVal, RExpr.eval, hs6_r13, hs6_r0, hs6_r3, max_le_iff]; clear * - hlen hN_le hnTri_le hMc_le hB2_V; omega
    by_cases hshape : ys.length = cpBase + 8 * M_c
    · have hN_L : 2 * N ≤ L := by clear * - hshape hlen; omega
      have hnTri_L : 3 * nTri ≤ L := by clear * - hshape hlen; omega
      have hMc_L : 8 * M_c ≤ L := by clear * - hshape hlen; omega
      have hmem6 : ∀ j (hj : j < ys.length), memRead s6.mem j = ys[j]'hj := fun j hj => by rw [hs6_mem']; exact hmem j hj
      -- Loop 1: `r8 = addShift`
      have hs0_sq_le : s0v * s0v ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hs0_le hs0_le
      have hbase_sh_le : 6 * ((s0v * s0v) * M_c) ≤ 6 * ((L + 1) * (2 ^ L * 2 ^ L)) := by
        have h1 : (s0v * s0v) * M_c ≤ (2 ^ L * 2 ^ L) * L := Nat.mul_le_mul hs0_sq_le (by clear * - hMc_L; omega)
        have h2 : (2 ^ L * 2 ^ L) * L = L * (2 ^ L * 2 ^ L) := mul_comm ..
        clear * - h1 h2 hLsq_le_L1; omega
      obtain ⟨s7, hs7_eq, hs7_out, hs7_mem, hs7_r8, hs7_o⟩ := exists_setReg s6 8 (s0v * s0v)
      have hp7 : (BImp.assign 8 (.mul (.reg 5) (.reg 5))).Run s6 s7 10 V M_mem :=
        (imp_assign_step hs7_eq (by simp [RExpr.eval, hs6_r5])
          (by simp only [RExpr.maxVal, RExpr.eval, hs6_r5, max_le_iff]; clear * - hs0_le hs0_sq_le hsq_le_L1 hB2_V; omega)).mono
          (by simp [RExpr.steps]) le_rfl le_rfl
      obtain ⟨s8, hs8_eq, hs8_out, hs8_mem, hs8_r8, hs8_o⟩ := exists_setReg s7 8 (6 * ((s0v * s0v) * M_c))
      have hp8 : (BImp.assign 8 (.mul (.const 6) (.mul (.reg 8) (.reg 3)))).Run s7 s8 15 V M_mem :=
        (imp_assign_step hs8_eq (by simp [RExpr.eval, hs7_r8, hs7_o 3 (by decide), hs6_r3])
          (by simp only [RExpr.maxVal, RExpr.eval, hs7_r8, hs7_o 3 (by decide), hs6_r3, max_le_iff]
              clear * - hs0_sq_le hsq_le_L1 hMc_L hbase_sh_le hB2_V; omega)).mono
          (by simp [RExpr.steps]) le_rfl le_rfl
      set shBody : BImp := bSeq [
        .assign 9 (.add (.reg 0) (.mul (.const 8) (.reg 6))),
        .assign 10 (.div (.load (.add (.reg 9) (.const 6))) (.const 2)),
        .assign 11 (.div (.load (.add (.reg 9) (.const 7))) (.const 2)),
        .assign 8 (.add (.reg 8) (.mul (.const 6) (.add (.add (.mul (.reg 10) (.reg 10)) (.mul (.reg 11) (.reg 11))) (.const 2))))]
      have hfl_sh := BImp.Run.forLoop (i := 6) (limReg := 7) (lim := .reg 3) (body := shBody)
        (s := s8) (N := M_c) (K := 90) (V := V) (M := M_mem)
        (fun k sk => sk.out = st.out ∧ sk.mem = st.mem ∧
          sk.regs 0 = cpBase ∧ sk.regs 1 = N ∧ sk.regs 2 = nTri ∧ sk.regs 3 = M_c ∧
          sk.regs 4 = C + 5 ∧ sk.regs 5 = s0v ∧ sk.regs 13 = ys.length ∧ sk.regs 14 = 0 ∧ sk.regs 6 = k ∧
          sk.regs 8 = 6 * ((s0v * s0v) * M_c) + crossShiftSum ys cpBase k)
        (by simp [RExpr.eval, hs8_o 3 (by decide), hs7_o 3 (by decide), hs6_r3])
        (by simp [RExpr.maxVal, hs8_o 3 (by decide), hs7_o 3 (by decide), hs6_r3]; clear * - hMc_L hB2_V; omega)
        (by clear * - hMc_L hB2_V; omega)
        (by refine ⟨hs8_out.trans (hs7_out.trans hs6_out'), hs8_mem.trans (hs7_mem.trans hs6_mem'),
              by simp [ImpState.setReg, hs8_o 0 (by decide), hs7_o 0 (by decide), hs6_r0],
              by simp [ImpState.setReg, hs8_o 1 (by decide), hs7_o 1 (by decide), hs6_r1],
              by simp [ImpState.setReg, hs8_o 2 (by decide), hs7_o 2 (by decide), hs6_r2],
              by simp [ImpState.setReg, hs8_o 3 (by decide), hs7_o 3 (by decide), hs6_r3],
              by simp [ImpState.setReg, hs8_o 4 (by decide), hs7_o 4 (by decide), hs6_r4],
              by simp [ImpState.setReg, hs8_o 5 (by decide), hs7_o 5 (by decide), hs6_r5],
              by simp [ImpState.setReg, hs8_o 13 (by decide), hs7_o 13 (by decide), hs6_r13],
              by simp [ImpState.setReg, hs8_o 14 (by decide), hs7_o 14 (by decide), hs6_r14],
              by simp [ImpState.setReg], by simp [ImpState.setReg, hs8_r8, crossShiftSum]⟩)
        (fun k hk sk ⟨ho, hm, h0, h1, h2, h3, h4, h5, h13, h14, h6, h8⟩ => by
          set b := cpBase + 8 * k
          have hb6 : b + 6 < ys.length := by clear * - hshape hk; omega
          have hb7 : b + 7 < ys.length := by clear * - hshape hk; omega
          have hg6 : memRead sk.mem (b + 6) = ys[b + 6]?.getD 0 := by
            rw [hm, hmem _ hb6, List.getElem?_eq_getElem hb6, Option.getD_some]
          have hg7 : memRead sk.mem (b + 7) = ys[b + 7]?.getD 0 := by
            rw [hm, hmem _ hb7, List.getElem?_eq_getElem hb7, Option.getD_some]
          set a := ys[b + 6]?.getD 0 / 2; set bv := ys[b + 7]?.getD 0 / 2
          have ha_le : a ≤ 2 ^ L := by have := getD_le_of_forall_le ys (b + 6) (2 ^ L) hys_le; omega
          have hbv_le : bv ≤ 2 ^ L := by have := getD_le_of_forall_le ys (b + 7) (2 ^ L) hys_le; omega
          have hsh_le : crossShiftSum ys cpBase (k + 1) ≤ 12 * ((L + 1) * (2 ^ L * 2 ^ L)) + 12 * L := by
            have h1' := crossShiftSum_le ys cpBase (2 ^ L) hys_le (k + 1)
            have h2' : k + 1 ≤ L := by clear * - hk hMc_L; omega
            have h3' : 12 * (k + 1) * (2 ^ L * 2 ^ L + 1) ≤ 12 * L * (2 ^ L * 2 ^ L + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12 h2')
            have h4' : 12 * L * (2 ^ L * 2 ^ L + 1) = 12 * (L * (2 ^ L * 2 ^ L)) + 12 * L := by ring
            clear * - h1' h3' h4' hLsq_le_L1; omega
          obtain ⟨ta, hta_eq, hta_out, hta_mem, hta_r9, hta_o⟩ := exists_setReg sk 9 b
          have hpa : (BImp.assign 9 (.add (.reg 0) (.mul (.const 8) (.reg 6)))).Run sk ta 15 V M_mem :=
            (imp_assign_step hta_eq (by simp [RExpr.eval, h0, h6, b])
              (by simp only [RExpr.maxVal, RExpr.eval, h0, h6, max_le_iff]; clear * - hshape hk hlen hB2_V; omega)).mono
              (by simp [RExpr.steps]) le_rfl le_rfl
          obtain ⟨tb, htb_eq, htb_out, htb_mem, htb_r10, htb_o⟩ := exists_setReg ta 10 a
          have hpb : (BImp.assign 10 (.div (.load (.add (.reg 9) (.const 6))) (.const 2))).Run ta tb 20 V M_mem :=
            (imp_assign_step htb_eq (by simp [RExpr.eval, hta_r9, hta_mem, hg6, a])
              (by simp only [RExpr.maxVal, RExpr.eval, hta_r9, hta_mem, hg6, max_le_iff]; have := getD_le_of_forall_le ys (b + 6) (2 ^ L) hys_le; clear * - this hb6 hlen hB2_V; omega)).mono
              (by simp [RExpr.steps]) le_rfl le_rfl
          obtain ⟨tc, htc_eq, htc_out, htc_mem, htc_r11, htc_o⟩ := exists_setReg tb 11 bv
          have hpc : (BImp.assign 11 (.div (.load (.add (.reg 9) (.const 7))) (.const 2))).Run tb tc 20 V M_mem :=
            (imp_assign_step htc_eq (by simp [RExpr.eval, htb_o 9 (by decide), hta_r9, htb_mem, hta_mem, hg7, bv])
              (by simp only [RExpr.maxVal, RExpr.eval, htb_o 9 (by decide), hta_r9, htb_mem, hta_mem, hg7, max_le_iff]; have := getD_le_of_forall_le ys (b + 7) (2 ^ L) hys_le; clear * - this hb7 hlen hB2_V; omega)).mono
              (by simp [RExpr.steps]) le_rfl le_rfl
          have htc_8 : tc.regs 8 = 6 * ((s0v * s0v) * M_c) + crossShiftSum ys cpBase k := by
            rw [htc_o 8 (by decide), htb_o 8 (by decide), hta_o 8 (by decide), h8]
          have htc_10 : tc.regs 10 = a := by rw [htc_o 10 (by decide), htb_r10]
          obtain ⟨td, htd_eq, htd_out, htd_mem, htd_r8, htd_o⟩ := exists_setReg tc 8 (6 * ((s0v * s0v) * M_c) + crossShiftSum ys cpBase (k + 1))
          have hpd : (BImp.assign 8 (.add (.reg 8) (.mul (.const 6) (.add (.add (.mul (.reg 10) (.reg 10)) (.mul (.reg 11) (.reg 11))) (.const 2))))).Run tc td 30 V M_mem :=
            (imp_assign_step htd_eq (by simp [RExpr.eval, htc_8, htc_10, htc_r11, crossShiftSum, a, bv, b, Nat.add_assoc])
              (by simp only [RExpr.maxVal, RExpr.eval, htc_8, htc_10, htc_r11, max_le_iff]
                  have hsq1 : a * a ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul ha_le ha_le
                  have hsq2 : bv * bv ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hbv_le hbv_le
                  have hrec : crossShiftSum ys cpBase (k + 1) = crossShiftSum ys cpBase k + 6 * (a * a + bv * bv + 2) := rfl
                  clear * - ha_le hbv_le hsq1 hsq2 hsq_le_L1 hrec hbase_sh_le hsh_le hB2_V; omega)).mono
              (by simp [RExpr.steps]) le_rfl le_rfl
          refine ⟨td, (hpa.seq (hpb.seq (hpc.seq (hpd.seq (BImp.Run.skip td V M_mem))))).mono (by clear * -; omega) le_rfl le_rfl,
            ⟨htd_out.trans (htc_out.trans (htb_out.trans (hta_out.trans ho))),
             htd_mem.trans (htc_mem.trans (htb_mem.trans (hta_mem.trans hm))),
             by simp [ImpState.setReg, htd_o 0 (by decide), htc_o 0 (by decide), htb_o 0 (by decide), hta_o 0 (by decide), h0],
             by simp [ImpState.setReg, htd_o 1 (by decide), htc_o 1 (by decide), htb_o 1 (by decide), hta_o 1 (by decide), h1],
             by simp [ImpState.setReg, htd_o 2 (by decide), htc_o 2 (by decide), htb_o 2 (by decide), hta_o 2 (by decide), h2],
             by simp [ImpState.setReg, htd_o 3 (by decide), htc_o 3 (by decide), htb_o 3 (by decide), hta_o 3 (by decide), h3],
             by simp [ImpState.setReg, htd_o 4 (by decide), htc_o 4 (by decide), htb_o 4 (by decide), hta_o 4 (by decide), h4],
             by simp [ImpState.setReg, htd_o 5 (by decide), htc_o 5 (by decide), htb_o 5 (by decide), hta_o 5 (by decide), h5],
             by simp [ImpState.setReg, htd_o 13 (by decide), htc_o 13 (by decide), htb_o 13 (by decide), hta_o 13 (by decide), h13],
             by simp [ImpState.setReg, htd_o 14 (by decide), htc_o 14 (by decide), htb_o 14 (by decide), hta_o 14 (by decide), h14],
             by simp [ImpState.setReg], by simp [ImpState.setReg, htd_r8]⟩⟩)
      obtain ⟨s9, ⟨hs9_out, hs9_mem, hs9_r0, hs9_r1, hs9_r2, hs9_r3, hs9_r4, hs9_r5, hs9_r13, hs9_r14, _, hs9_r8⟩, hs9_run⟩ := hfl_sh
      set addShift := 6 * ((s0v * s0v) * M_c) + crossShiftSum ys cpBase M_c
      have haddSh_le : addShift ≤ 18 * ((L + 1) * (2 ^ L * 2 ^ L)) + 12 * L := by
        have h1 := crossShiftSum_le ys cpBase (2 ^ L) hys_le M_c
        have h2 : 12 * M_c * (2 ^ L * 2 ^ L + 1) ≤ 12 * L * (2 ^ L * 2 ^ L + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12 (by clear * - hMc_L; omega))
        have h3 : 12 * L * (2 ^ L * 2 ^ L + 1) = 12 * (L * (2 ^ L * 2 ^ L)) + 12 * L := by ring
        clear * - h1 h2 h3 hbase_sh_le hLsq_le_L1; omega
      set ecs' := encZAddNat (encZScaleNat 4 (ys[2]?.getD 0)) (2 * addShift)
      set ealpha' := encZAddNat (encZScaleNat 4 (ys[3]?.getD 0)) 2
      set ebeta' := encZAddNat (encZScaleNat 4 (ys[4]?.getD 0)) 3
      have hy2_le : ys[2]?.getD 0 ≤ 2 ^ L := getD_le_of_forall_le ys 2 (2 ^ L) hys_le
      have hy3_le : ys[3]?.getD 0 ≤ 2 ^ L := getD_le_of_forall_le ys 3 (2 ^ L) hys_le
      have hy4_le : ys[4]?.getD 0 ≤ 2 ^ L := getD_le_of_forall_le ys 4 (2 ^ L) hys_le
      have hsc_le : ∀ x ≤ 2 ^ L, encZScaleNat 4 x ≤ 4 * 2 ^ L + 2 := fun x hx => by unfold encZScaleNat; split_ifs <;> omega
      have hadd_le : ∀ a b, encZAddNat a b ≤ a + b + 2 := fun a b => by unfold encZAddNat; dsimp only; split_ifs <;> omega
      have hmem9 : ∀ i (hi : i < ys.length), memRead s9.mem i = ys[i]'hi := fun i hi => by rw [hs9_mem]; exact hmem i hi
      have hget9 : ∀ i (hi : i < 9), memRead s9.mem i = ys[i]?.getD 0 := fun i hi => by
        rw [hs9_mem, ← hs0_mem']; exact hget0 i hi
      -- Emit 5-word header `[N + 2*M_c, nTri + 9*M_c, ecs', ealpha', ebeta']`
      obtain ⟨h1s, hp_h1, ho_h1, h14_h1, hi_h1, hm_h1, hmo_h1⟩ := exists_pushOut (e := .add (.reg 1) (.mul (.const 2) (.reg 3)))
        (s := s9) (base := ys.length) (len := 0) (val := N + 2 * M_c) (V := V) (M := M_mem) hs9_r13 hs9_r14
        (by simp [RExpr.eval, hs9_r1, hs9_r3])
        (by simp only [RExpr.maxVal, RExpr.eval, hs9_r1, hs9_r3, max_le_iff]; clear * - hN_L hMc_L hB2_V; omega)
        (by clear * - hlen hB2_V; omega) (by clear * - hlen hM_eq; omega)
      obtain ⟨h2s, hp_h2, ho_h2, h14_h2, hi_h2, hm_h2, hmo_h2⟩ := exists_pushOut (e := .add (.reg 2) (.mul (.const 9) (.reg 3)))
        (s := h1s) (base := ys.length) (len := 1) (val := nTri + 9 * M_c) (V := V) (M := M_mem)
        (by rw [hi_h1 13 (by decide), hs9_r13]) h14_h1
        (by simp [RExpr.eval, hi_h1 2 (by decide), hi_h1 3 (by decide), hs9_r2, hs9_r3])
        (by simp only [RExpr.maxVal, RExpr.eval, hi_h1 2 (by decide), hi_h1 3 (by decide), hs9_r2, hs9_r3, max_le_iff]; clear * - hnTri_L hMc_L hB2_V; omega)
        (by clear * - hlen hB2_V; omega) (by clear * - hlen hM_eq; omega)
      -- Word 2: `ecs'`
      have hh2_m2 : memRead h2s.mem 2 = ys[2]?.getD 0 := by
        rw [hmo_h2 2 (by clear * - h9; omega), hmo_h1 2 (by clear * - h9; omega), hget9 2 (by decide)]
      obtain ⟨c1a, hc1a_eq, hoc1a, hmc1a, hc1a_9, hc1a_o⟩ := exists_setReg h2s 9 (ys[2]?.getD 0)
      have hp_c1a : (BImp.assign 9 (.load (.const 2))).Run h2s c1a 10 V M_mem :=
        (imp_assign_step hc1a_eq (by simp [RExpr.eval, hh2_m2])
          (by simp only [RExpr.maxVal, RExpr.eval, hh2_m2, max_le_iff]; clear * - hy2_le hB2_V; omega)).mono
          (by simp [RExpr.steps]) le_rfl le_rfl
      have hp_c1b : (encZScaleConstBImp 4 9 9).Run c1a (c1a.setReg 9 (encZScaleNat 4 (ys[2]?.getD 0))) 30 V M_mem :=
        encZScaleConstBImp_run hc1a_9 (by clear * - hy2_le hB2_V; omega)
      set c1b := c1a.setReg 9 (encZScaleNat 4 (ys[2]?.getD 0))
      have hc1b_r8 : c1b.regs 8 = addShift := by
        simp only [c1b, ImpState.setReg, Function.update_of_ne (by decide : (8 : Fin 16) ≠ 9)]
        rw [hc1a_o 8 (by decide), hi_h2 8 (by decide), hi_h1 8 (by decide), hs9_r8]
      obtain ⟨c1c, hc1c_eq, hoc1c, hmc1c, hc1c_10, hc1c_o⟩ := exists_setReg c1b 10 (2 * addShift)
      have hp_c1c : (BImp.assign 10 (.mul (.const 2) (.reg 8))).Run c1b c1c 10 V M_mem :=
        (imp_assign_step hc1c_eq (by simp [RExpr.eval, hc1b_r8])
          (by simp only [RExpr.maxVal, RExpr.eval, hc1b_r8, max_le_iff]; clear * - haddSh_le hB2_V; omega)).mono
          (by simp [RExpr.steps]) le_rfl le_rfl
      have hc1c_r9 : c1c.regs 9 = encZScaleNat 4 (ys[2]?.getD 0) := by rw [hc1c_o 9 (by decide)]; simp [c1b, ImpState.setReg]
      have hp_c1d : (encZAddBImp 9 10 9).Run c1c (c1c.setReg 9 ecs') 50 V M_mem :=
        encZAddBImp_run hc1c_r9 hc1c_10 (by have := hsc_le _ hy2_le; clear * - this haddSh_le hB2_V; omega)
      set c1d := c1c.setReg 9 ecs'
      obtain ⟨h3s, hp_h3, ho_h3, h14_h3, hi_h3, hm_h3, hmo_h3⟩ := exists_pushOut (e := .reg 9)
        (s := c1d) (base := ys.length) (len := 2) (val := ecs') (V := V) (M := M_mem)
        (by simp only [c1d, ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 9)]; rw [hc1c_o 13 (by decide)]; simp only [c1b, ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 9)]; rw [hc1a_o 13 (by decide), hi_h2 13 (by decide), hi_h1 13 (by decide), hs9_r13])
        (by simp only [c1d, ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 9)]; rw [hc1c_o 14 (by decide)]; simp only [c1b, ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 9)]; rw [hc1a_o 14 (by decide), h14_h2])
        (by simp [RExpr.eval, c1d, ImpState.setReg])
        (by simp only [RExpr.maxVal, c1d, ImpState.setReg, Function.update_self]; have h1 := hsc_le _ hy2_le; have h2 := hadd_le (encZScaleNat 4 (ys[2]?.getD 0)) (2 * addShift); clear * - h1 h2 haddSh_le hB2_V; omega)
        (by clear * - hlen hB2_V; omega) (by clear * - hlen hM_eq; omega)
      -- Word 3: `ealpha'`
      have hh3_m3 : memRead h3s.mem 3 = ys[3]?.getD 0 := by
        rw [hmo_h3 3 (by clear * - h9; omega)]; simp only [c1d, ImpState.setReg]; rw [hmc1c]
        simp only [c1b, ImpState.setReg]; rw [hmc1a, hmo_h2 3 (by clear * - h9; omega), hmo_h1 3 (by clear * - h9; omega), hget9 3 (by decide)]
      obtain ⟨c2a, hc2a_eq, hoc2a, hmc2a, hc2a_9, hc2a_o⟩ := exists_setReg h3s 9 (ys[3]?.getD 0)
      have hp_c2a : (BImp.assign 9 (.load (.const 3))).Run h3s c2a 10 V M_mem :=
        (imp_assign_step hc2a_eq (by simp [RExpr.eval, hh3_m3])
          (by simp only [RExpr.maxVal, RExpr.eval, hh3_m3, max_le_iff]; clear * - hy3_le hB2_V; omega)).mono
          (by simp [RExpr.steps]) le_rfl le_rfl
      have hp_c2b : (encZScaleConstBImp 4 9 9).Run c2a (c2a.setReg 9 (encZScaleNat 4 (ys[3]?.getD 0))) 30 V M_mem :=
        encZScaleConstBImp_run hc2a_9 (by clear * - hy3_le hB2_V; omega)
      set c2b := c2a.setReg 9 (encZScaleNat 4 (ys[3]?.getD 0))
      obtain ⟨c2c, hc2c_eq, hoc2c, hmc2c, hc2c_10, hc2c_o⟩ := exists_setReg c2b 10 2
      have hp_c2c : (BImp.assign 10 (.const 2)).Run c2b c2c 10 V M_mem :=
        (imp_assign_step hc2c_eq (by simp [RExpr.eval]) (by simp [RExpr.maxVal]; clear * - hB2_V; omega)).mono
          (by simp [RExpr.steps]) le_rfl le_rfl
      have hp_c2d : (encZAddBImp 9 10 9).Run c2c (c2c.setReg 9 ealpha') 50 V M_mem :=
        encZAddBImp_run (by rw [hc2c_o 9 (by decide)]; simp [c2b, ImpState.setReg]) hc2c_10
          (by have := hsc_le _ hy3_le; clear * - this hB2_V; omega)
      set c2d := c2c.setReg 9 ealpha'
      obtain ⟨h4s, hp_h4, ho_h4, h14_h4, hi_h4, hm_h4, hmo_h4⟩ := exists_pushOut (e := .reg 9)
        (s := c2d) (base := ys.length) (len := 3) (val := ealpha') (V := V) (M := M_mem)
        (by simp only [c2d, ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 9)]; rw [hc2c_o 13 (by decide)]; simp only [c2b, ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 9)]; rw [hc2a_o 13 (by decide), hi_h3 13 (by decide)]; simp only [c1d, ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 9)]; rw [hc1c_o 13 (by decide)]; simp only [c1b, ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 9)]; rw [hc1a_o 13 (by decide), hi_h2 13 (by decide), hi_h1 13 (by decide), hs9_r13])
        (by simp only [c2d, ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 9)]; rw [hc2c_o 14 (by decide)]; simp only [c2b, ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 9)]; rw [hc2a_o 14 (by decide), h14_h3])
        (by simp [RExpr.eval, c2d, ImpState.setReg])
        (by simp only [RExpr.maxVal, c2d, ImpState.setReg, Function.update_self]; have h1 := hsc_le _ hy3_le; have h2 := hadd_le (encZScaleNat 4 (ys[3]?.getD 0)) 2; clear * - h1 h2 hB2_V; omega)
        (by clear * - hlen hB2_V; omega) (by clear * - hlen hM_eq; omega)
      -- Word 4: `ebeta'`
      have hh4_m4 : memRead h4s.mem 4 = ys[4]?.getD 0 := by
        rw [hmo_h4 4 (by clear * - h9; omega)]; simp only [c2d, ImpState.setReg]; rw [hmc2c]; simp only [c2b, ImpState.setReg]; rw [hmc2a, hmo_h3 4 (by clear * - h9; omega)]
        simp only [c1d, ImpState.setReg]; rw [hmc1c]; simp only [c1b, ImpState.setReg]; rw [hmc1a, hmo_h2 4 (by clear * - h9; omega), hmo_h1 4 (by clear * - h9; omega), hget9 4 (by decide)]
      obtain ⟨c3a, hc3a_eq, hoc3a, hmc3a, hc3a_9, hc3a_o⟩ := exists_setReg h4s 9 (ys[4]?.getD 0)
      have hp_c3a : (BImp.assign 9 (.load (.const 4))).Run h4s c3a 10 V M_mem :=
        (imp_assign_step hc3a_eq (by simp [RExpr.eval, hh4_m4])
          (by simp only [RExpr.maxVal, RExpr.eval, hh4_m4, max_le_iff]; clear * - hy4_le hB2_V; omega)).mono
          (by simp [RExpr.steps]) le_rfl le_rfl
      have hp_c3b : (encZScaleConstBImp 4 9 9).Run c3a (c3a.setReg 9 (encZScaleNat 4 (ys[4]?.getD 0))) 30 V M_mem :=
        encZScaleConstBImp_run hc3a_9 (by clear * - hy4_le hB2_V; omega)
      set c3b := c3a.setReg 9 (encZScaleNat 4 (ys[4]?.getD 0))
      obtain ⟨c3c, hc3c_eq, hoc3c, hmc3c, hc3c_10, hc3c_o⟩ := exists_setReg c3b 10 3
      have hp_c3c : (BImp.assign 10 (.const 3)).Run c3b c3c 10 V M_mem :=
        (imp_assign_step hc3c_eq (by simp [RExpr.eval]) (by simp [RExpr.maxVal]; clear * - hB2_V; omega)).mono
          (by simp [RExpr.steps]) le_rfl le_rfl
      have hp_c3d : (encZAddBImp 9 10 9).Run c3c (c3c.setReg 9 ebeta') 50 V M_mem :=
        encZAddBImp_run (by rw [hc3c_o 9 (by decide)]; simp [c3b, ImpState.setReg]) hc3c_10
          (by have := hsc_le _ hy4_le; clear * - this hB2_V; omega)
      set c3d := c3c.setReg 9 ebeta'
      obtain ⟨h5s, hp_h5, ho_h5, h14_h5, hi_h5, hm_h5, hmo_h5⟩ := exists_pushOut (e := .reg 9)
        (s := c3d) (base := ys.length) (len := 4) (val := ebeta') (V := V) (M := M_mem)
        (by simp only [c3d, ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 9)]; rw [hc3c_o 13 (by decide)]; simp only [c3b, ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 9)]; rw [hc3a_o 13 (by decide), hi_h4 13 (by decide)]; simp only [c2d, ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 9)]; rw [hc2c_o 13 (by decide)]; simp only [c2b, ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 9)]; rw [hc2a_o 13 (by decide), hi_h3 13 (by decide)]; simp only [c1d, ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 9)]; rw [hc1c_o 13 (by decide)]; simp only [c1b, ImpState.setReg, Function.update_of_ne (by decide : (13 : Fin 16) ≠ 9)]; rw [hc1a_o 13 (by decide), hi_h2 13 (by decide), hi_h1 13 (by decide), hs9_r13])
        (by simp only [c3d, ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 9)]; rw [hc3c_o 14 (by decide)]; simp only [c3b, ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 9)]; rw [hc3a_o 14 (by decide), h14_h4])
        (by simp [RExpr.eval, c3d, ImpState.setReg])
        (by simp only [RExpr.maxVal, c3d, ImpState.setReg, Function.update_self]; have h1 := hsc_le _ hy4_le; have h2 := hadd_le (encZScaleNat 4 (ys[4]?.getD 0)) 3; clear * - h1 h2 hB2_V; omega)
        (by clear * - hlen hB2_V; omega) (by clear * - hlen hM_eq; omega)
      have hh5_o : ∀ r : Fin 16, r ≠ 9 → r ≠ 10 → r ≠ 14 → h5s.regs r = s9.regs r := fun r h9' h10 h14 => by
        rw [hi_h5 r h14]; simp only [c3d, ImpState.setReg, Function.update_of_ne h9']; rw [hc3c_o r h10]
        simp only [c3b, ImpState.setReg, Function.update_of_ne h9']; rw [hc3a_o r h9', hi_h4 r h14]
        simp only [c2d, ImpState.setReg, Function.update_of_ne h9']; rw [hc2c_o r h10]
        simp only [c2b, ImpState.setReg, Function.update_of_ne h9']; rw [hc2a_o r h9', hi_h3 r h14]
        simp only [c1d, ImpState.setReg, Function.update_of_ne h9']; rw [hc1c_o r h10]
        simp only [c1b, ImpState.setReg, Function.update_of_ne h9']; rw [hc1a_o r h9', hi_h2 r h14, hi_h1 r h14]
      have hh5_out : h5s.out = st.out :=
        ho_h5.trans (hoc3c.trans (hoc3a.trans (ho_h4.trans (hoc2c.trans (hoc2a.trans
        (ho_h3.trans (hoc1c.trans (hoc1a.trans (ho_h2.trans (ho_h1.trans hs9_out))))))))))
      have hh5_lo : ∀ j (hj : j < ys.length), memRead h5s.mem j = ys[j]'hj := fun j hj => by
        rw [hmo_h5 j (by clear * - hj; omega)]; simp only [c3d, ImpState.setReg]; rw [hmc3c]; simp only [c3b, ImpState.setReg]
        rw [hmc3a, hmo_h4 j (by clear * - hj; omega)]; simp only [c2d, ImpState.setReg]; rw [hmc2c]; simp only [c2b, ImpState.setReg]
        rw [hmc2a, hmo_h3 j (by clear * - hj; omega)]; simp only [c1d, ImpState.setReg]; rw [hmc1c]; simp only [c1b, ImpState.setReg]
        rw [hmc1a, hmo_h2 j (by clear * - hj; omega), hmo_h1 j (by clear * - hj; omega)]; exact hmem9 j hj
      let hdrL : List ℕ := [N + 2 * M_c, nTri + 9 * M_c, ecs', ealpha', ebeta']
      have hh5_hdr : ∀ j (hj : j < 5), memRead h5s.mem (ys.length + j) = hdrL[j]'hj := fun j hj => by
        interval_cases j
        · rw [hmo_h5 _ (by clear * -; omega)]; simp only [c3d, ImpState.setReg]; rw [hmc3c]; simp only [c3b, ImpState.setReg]
          rw [hmc3a, hmo_h4 _ (by clear * -; omega)]; simp only [c2d, ImpState.setReg]; rw [hmc2c]; simp only [c2b, ImpState.setReg]
          rw [hmc2a, hmo_h3 _ (by clear * -; omega)]; simp only [c1d, ImpState.setReg]; rw [hmc1c]; simp only [c1b, ImpState.setReg]
          rw [hmc1a, hmo_h2 _ (by clear * -; omega), hm_h1]; rfl
        · rw [hmo_h5 _ (by clear * -; omega)]; simp only [c3d, ImpState.setReg]; rw [hmc3c]; simp only [c3b, ImpState.setReg]
          rw [hmc3a, hmo_h4 _ (by clear * -; omega)]; simp only [c2d, ImpState.setReg]; rw [hmc2c]; simp only [c2b, ImpState.setReg]
          rw [hmc2a, hmo_h3 _ (by clear * -; omega)]; simp only [c1d, ImpState.setReg]; rw [hmc1c]; simp only [c1b, ImpState.setReg]
          rw [hmc1a, hm_h2]; rfl
        · rw [hmo_h5 _ (by clear * -; omega)]; simp only [c3d, ImpState.setReg]; rw [hmc3c]; simp only [c3b, ImpState.setReg]
          rw [hmc3a, hmo_h4 _ (by clear * -; omega)]; simp only [c2d, ImpState.setReg]; rw [hmc2c]; simp only [c2b, ImpState.setReg]
          rw [hmc2a, hm_h3]; rfl
        · rw [hmo_h5 _ (by clear * -; omega)]; simp only [c3d, ImpState.setReg]; rw [hmc3c]; simp only [c3b, ImpState.setReg]
          rw [hmc3a, hm_h4]; rfl
        · rw [hm_h5]; rfl
      -- Loop 2: emit `2*N` original site words
      have hfl_sit := BImp.Run.forLoop (i := 6) (limReg := 7) (lim := .mul (.const 2) (.reg 1))
        (body := pushOut (.load (.add (.const 9) (.reg 6)))) (s := h5s) (N := 2 * N) (K := 30) (V := V) (M := M_mem)
        (fun t sk => sk.out = st.out ∧ sk.regs 0 = cpBase ∧ sk.regs 1 = N ∧ sk.regs 2 = nTri ∧ sk.regs 3 = M_c ∧
          sk.regs 4 = C + 5 ∧ sk.regs 5 = s0v ∧ sk.regs 13 = ys.length ∧ sk.regs 14 = 5 + t ∧ sk.regs 6 = t ∧
          (∀ i < ys.length + 5, memRead sk.mem i = memRead h5s.mem i) ∧
          (∀ j (hj : j < t) (h9j : 9 + j < ys.length), memRead sk.mem (ys.length + 5 + j) = ys[9 + j]'h9j))
        (by simp [RExpr.eval, hh5_o 1 (by decide) (by decide) (by decide), hs9_r1])
        (by simp only [RExpr.maxVal, RExpr.eval, hh5_o 1 (by decide) (by decide) (by decide), hs9_r1, max_le_iff]; clear * - hN_L hB2_V; omega)
        (by clear * - hN_L hB2_V; omega)
        (by refine ⟨hh5_out, by simp [ImpState.setReg, hh5_o 0 (by decide) (by decide) (by decide), hs9_r0],
              by simp [ImpState.setReg, hh5_o 1 (by decide) (by decide) (by decide), hs9_r1],
              by simp [ImpState.setReg, hh5_o 2 (by decide) (by decide) (by decide), hs9_r2],
              by simp [ImpState.setReg, hh5_o 3 (by decide) (by decide) (by decide), hs9_r3],
              by simp [ImpState.setReg, hh5_o 4 (by decide) (by decide) (by decide), hs9_r4],
              by simp [ImpState.setReg, hh5_o 5 (by decide) (by decide) (by decide), hs9_r5],
              by simp [ImpState.setReg, hh5_o 13 (by decide) (by decide) (by decide), hs9_r13],
              by simp [ImpState.setReg, h14_h5], by simp [ImpState.setReg], fun _ _ => rfl, fun _ h _ => by clear * - h; omega⟩)
        (fun t ht sk ⟨ho, h0, h1, h2, h3, h4, h5, h13, h14, h6, hpre, hsit⟩ => by
          have h9t : 9 + t < ys.length := by clear * - hshape ht; omega
          have hyt_le : ys[9 + t]'h9t ≤ 2 ^ L := hys_le _ (List.getElem_mem h9t)
          have hm9t : memRead sk.mem (9 + t) = ys[9 + t]'h9t := by rw [hpre _ (by clear * - h9t; omega)]; exact hh5_lo _ h9t
          obtain ⟨sn, hrun, hon, h14n, hin, hm1, hmo⟩ := exists_pushOut (e := .load (.add (.const 9) (.reg 6)))
            (s := sk) (base := ys.length) (len := 5 + t) (val := ys[9 + t]'h9t) (V := V) (M := M_mem)
            h13 h14 (by simp [RExpr.eval, h6, hm9t])
            (by simp only [RExpr.maxVal, RExpr.eval, h6, hm9t, max_le_iff]; clear * - h9t hlen hyt_le hB2_V; omega)
            (by clear * - hlen ht hN_L hB2_V; omega) (by clear * - hlen ht hN_L hM_eq; omega)
          refine ⟨sn, hrun.mono (by simp only [RExpr.steps]; clear * -; omega) le_rfl le_rfl,
            ⟨hon.trans ho, by simp [ImpState.setReg, hin 0 (by decide), h0], by simp [ImpState.setReg, hin 1 (by decide), h1],
             by simp [ImpState.setReg, hin 2 (by decide), h2], by simp [ImpState.setReg, hin 3 (by decide), h3],
             by simp [ImpState.setReg, hin 4 (by decide), h4], by simp [ImpState.setReg, hin 5 (by decide), h5],
             by simp [ImpState.setReg, hin 13 (by decide), h13], by simp [ImpState.setReg, h14n]; clear * -; omega,
             by simp [ImpState.setReg],
             fun i hi => by simp only [ImpState.setReg]; rw [hmo i (by clear * - hi; omega)]; exact hpre i hi,
             fun j hj h9j => by
               simp only [ImpState.setReg]
               by_cases hjt : j = t
               · subst hjt; rw [show ys.length + 5 + j = ys.length + (5 + j) by clear * -; omega]; exact hm1
               · rw [hmo _ (by clear * - hj hjt; omega)]; exact hsit j (by clear * - hj hjt; omega) h9j⟩⟩)
      obtain ⟨s10, ⟨hs10_out, hs10_r0, hs10_r1, hs10_r2, hs10_r3, hs10_r4, hs10_r5, hs10_r13, hs10_r14, _, hs10_pre, hs10_sit⟩, hs10_run⟩ := hfl_sit
      -- Loop 3: emit `4*M_c` new dimer sites `A_k, B_k`
      let newSiteF (k : ℕ) : List ℕ :=
        emitOffPts (C + 5) (ys[cpBase + 8 * k + 4]?.getD 0) (ys[cpBase + 8 * k + 5]?.getD 0) [(4, 6), (5, 5)]
      have hnewSiteF_len : ∀ k, (newSiteF k).length = 4 := fun k => by simp [newSiteF, emitOffPts_length]
      have hnewSite_pref_len : ∀ k, ((List.range k).flatMap newSiteF).length = 4 * k := fun k => by
        rw [List.length_flatMap]; simp [hnewSiteF_len, mul_comm]
      set dimSitBody : BImp := bSeq [
        .assign 9 (.add (.reg 0) (.mul (.const 8) (.reg 6))),
        .assign 10 (.load (.add (.reg 9) (.const 4))),
        .assign 11 (.load (.add (.reg 9) (.const 5))),
        emitFixedPtsBImp 10 11 4 12 [(4, 6), (5, 5)]]
      have hfl_dim := BImp.Run.forLoop (i := 6) (limReg := 7) (lim := .reg 3) (body := dimSitBody)
        (s := s10) (N := M_c) (K := 240) (V := V) (M := M_mem)
        (fun k sk => sk.out = st.out ∧ sk.regs 0 = cpBase ∧ sk.regs 1 = N ∧ sk.regs 2 = nTri ∧ sk.regs 3 = M_c ∧
          sk.regs 4 = C + 5 ∧ sk.regs 5 = s0v ∧ sk.regs 13 = ys.length ∧ sk.regs 14 = 5 + 2 * N + 4 * k ∧ sk.regs 6 = k ∧
          (∀ i < ys.length + (5 + 2 * N), memRead sk.mem i = memRead s10.mem i) ∧
          (∀ j (hj : j < ((List.range k).flatMap newSiteF).length),
            memRead sk.mem (ys.length + (5 + 2 * N) + j) = ((List.range k).flatMap newSiteF)[j]'hj))
        (by simp [RExpr.eval, hs10_r3]) (by simp [RExpr.maxVal, hs10_r3]; clear * - hMc_L hB2_V; omega)
        (by clear * - hMc_L hB2_V; omega)
        (by refine ⟨hs10_out, by simp [ImpState.setReg, hs10_r0], by simp [ImpState.setReg, hs10_r1],
              by simp [ImpState.setReg, hs10_r2], by simp [ImpState.setReg, hs10_r3],
              by simp [ImpState.setReg, hs10_r4], by simp [ImpState.setReg, hs10_r5],
              by simp [ImpState.setReg, hs10_r13], by simp [ImpState.setReg, hs10_r14],
              by simp [ImpState.setReg], fun _ _ => rfl, fun _ h => by simp at h⟩)
        (fun k hk sk ⟨ho, h0, h1, h2, h3, h4, h5, h13, h14, h6, hpre, hhi⟩ => by
          set b := cpBase + 8 * k
          have hb4 : b + 4 < ys.length := by clear * - hshape hk; omega
          have hb5 : b + 5 < ys.length := by clear * - hshape hk; omega
          have hm4 : memRead sk.mem (b + 4) = ys[b + 4]?.getD 0 := by
            rw [hpre _ (by clear * - hb4; omega), hs10_pre _ (by clear * - hb4; omega), hh5_lo _ hb4,
                List.getElem?_eq_getElem hb4, Option.getD_some]
          have hm5 : memRead sk.mem (b + 5) = ys[b + 5]?.getD 0 := by
            rw [hpre _ (by clear * - hb5; omega), hs10_pre _ (by clear * - hb5; omega), hh5_lo _ hb5,
                List.getElem?_eq_getElem hb5, Option.getD_some]
          have hmx_le : ys[b + 4]?.getD 0 ≤ 2 ^ L := getD_le_of_forall_le ys (b + 4) (2 ^ L) hys_le
          have hmy_le : ys[b + 5]?.getD 0 ≤ 2 ^ L := getD_le_of_forall_le ys (b + 5) (2 ^ L) hys_le
          obtain ⟨ta, hta_eq, hta_out, hta_mem, hta_r9, hta_o⟩ := exists_setReg sk 9 b
          have hpa : (BImp.assign 9 (.add (.reg 0) (.mul (.const 8) (.reg 6)))).Run sk ta 15 V M_mem :=
            (imp_assign_step hta_eq (by simp [RExpr.eval, h0, h6, b])
              (by simp only [RExpr.maxVal, RExpr.eval, h0, h6, max_le_iff]; clear * - hshape hk hlen hB2_V; omega)).mono
              (by simp [RExpr.steps]) le_rfl le_rfl
          obtain ⟨tb, htb_eq, htb_out, htb_mem, htb_r10, htb_o⟩ := exists_setReg ta 10 (ys[b + 4]?.getD 0)
          have hpb : (BImp.assign 10 (.load (.add (.reg 9) (.const 4)))).Run ta tb 15 V M_mem :=
            (imp_assign_step htb_eq (by simp [RExpr.eval, hta_r9, hta_mem, hm4])
              (by simp only [RExpr.maxVal, RExpr.eval, hta_r9, hta_mem, hm4, max_le_iff]; clear * - hb4 hlen hmx_le hB2_V; omega)).mono
              (by simp [RExpr.steps]) le_rfl le_rfl
          obtain ⟨tc, htc_eq, htc_out, htc_mem, htc_r11, htc_o⟩ := exists_setReg tb 11 (ys[b + 5]?.getD 0)
          have hpc : (BImp.assign 11 (.load (.add (.reg 9) (.const 5)))).Run tb tc 15 V M_mem :=
            (imp_assign_step htc_eq (by simp [RExpr.eval, htb_o 9 (by decide), hta_r9, htb_mem, hta_mem, hm5])
              (by simp only [RExpr.maxVal, RExpr.eval, htb_o 9 (by decide), hta_r9, htb_mem, hta_mem, hm5, max_le_iff]; clear * - hb5 hlen hmy_le hB2_V; omega)).mono
              (by simp [RExpr.steps]) le_rfl le_rfl
          have htc_o_s : ∀ r : Fin 16, r ≠ 9 → r ≠ 10 → r ≠ 11 → tc.regs r = sk.regs r := fun r h9' h10 h11 => by
            rw [htc_o r h11, htb_o r h10, hta_o r h9']
          obtain ⟨td, hpd, htd_out, htd_14, htd_o, htd_pre, htd_hi⟩ :=
            emitFixedPtsBImp_run (rMx := 10) (rMy := 11) (rC5 := 4) (rTmp := 12)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (s := tc) (mx := ys[b + 4]?.getD 0) (my := ys[b + 5]?.getD 0) (c5 := C + 5)
              (outB := ys.length) (outLen := 5 + 2 * N + 4 * k) (V := V) (M := M_mem) [(4, 6), (5, 5)]
              (by rw [htc_o 10 (by decide), htb_r10]) htc_r11
              (by rw [htc_o_s 4 (by decide) (by decide) (by decide), h4])
              (by rw [htc_o_s 13 (by decide) (by decide) (by decide), h13])
              (by rw [htc_o_s 14 (by decide) (by decide) (by decide), h14])
              (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> decide)
              (by clear * - hmx_le hmy_le hC_le hB2_V; omega)
              (by simp only [List.length_cons, List.length_nil]; clear * - hlen hN_L hk hMc_L hB2_V; omega)
              (by simp only [List.length_cons, List.length_nil]; clear * - hlen hN_L hk hMc_L hM_eq; omega)
          have htd_pre' : ∀ i < ys.length + (5 + 2 * N + 4 * k), memRead td.mem i = memRead sk.mem i := fun i hi => by
            rw [htd_pre i hi, htc_mem, htb_mem, hta_mem]
          refine ⟨td, (hpa.seq (hpb.seq (hpc.seq (hpd.seq (BImp.Run.skip td V M_mem))))).mono (by simp only [List.length_cons, List.length_nil]; clear * -; omega) le_rfl le_rfl,
            ⟨htd_out.trans (htc_out.trans (htb_out.trans (hta_out.trans ho))),
             by simp [ImpState.setReg, htd_o 0 (by decide) (by decide), htc_o_s 0 (by decide) (by decide) (by decide), h0],
             by simp [ImpState.setReg, htd_o 1 (by decide) (by decide), htc_o_s 1 (by decide) (by decide) (by decide), h1],
             by simp [ImpState.setReg, htd_o 2 (by decide) (by decide), htc_o_s 2 (by decide) (by decide) (by decide), h2],
             by simp [ImpState.setReg, htd_o 3 (by decide) (by decide), htc_o_s 3 (by decide) (by decide) (by decide), h3],
             by simp [ImpState.setReg, htd_o 4 (by decide) (by decide), htc_o_s 4 (by decide) (by decide) (by decide), h4],
             by simp [ImpState.setReg, htd_o 5 (by decide) (by decide), htc_o_s 5 (by decide) (by decide) (by decide), h5],
             by simp [ImpState.setReg, htd_o 13 (by decide) (by decide), htc_o_s 13 (by decide) (by decide) (by decide), h13],
             by simp [ImpState.setReg, htd_14]; clear * -; omega,
             by simp [ImpState.setReg],
             fun i hi => by simp only [ImpState.setReg]; rw [htd_pre' i (by clear * - hi; omega)]; exact hpre i hi,
             fun j hj => ?_⟩⟩
          simp only [ImpState.setReg]
          have hcat : (List.range (k + 1)).flatMap newSiteF = (List.range k).flatMap newSiteF ++ newSiteF k := by
            simp [List.range_succ, List.flatMap_append]
          have hget' : ((List.range (k + 1)).flatMap newSiteF)[j]'hj =
              ((List.range k).flatMap newSiteF ++ newSiteF k)[j]'(by rw [← hcat]; exact hj) := by congr 1
          rw [hget']
          exact mem_append_getElem
            (fun j' hj' => by rw [htd_pre' _ (by rw [hnewSite_pref_len] at hj'; clear * - hj'; omega)]; exact hhi j' hj')
            (fun j' hj' => by rw [hnewSite_pref_len]; simpa [Nat.add_assoc] using htd_hi j' hj') j (by rw [← hcat]; exact hj))
      obtain ⟨s11, ⟨hs11_out, hs11_r0, hs11_r1, hs11_r2, hs11_r3, hs11_r4, hs11_r5, hs11_r13, hs11_r14, _, hs11_pre, hs11_dim⟩, hs11_run⟩ := hfl_dim
      -- Loop 4: emit `4*nTri` scaled tri-edge items
      let triF (k : ℕ) : List ℕ :=
        let b := 9 + 2 * N + 3 * k
        [ys[b]?.getD 0, ys[b + 1]?.getD 0, encZScaleNat 4 (ys[b + 2]?.getD 0), 0]
      have htriF_len : ∀ k, (triF k).length = 4 := fun _ => rfl
      have htri_pref_len : ∀ k, ((List.range k).flatMap triF).length = 4 * k := fun k => by
        rw [List.length_flatMap]; simp [htriF_len, mul_comm]
      set triBody : BImp := bSeq [
        .assign 9 (.add (.add (.const 9) (.mul (.const 2) (.reg 1))) (.mul (.const 3) (.reg 6))),
        pushOut (.load (.reg 9)),
        pushOut (.load (.add (.reg 9) (.const 1))),
        .assign 10 (.load (.add (.reg 9) (.const 2))),
        encZScaleConstBImp 4 10 10,
        pushOut (.reg 10),
        pushOut (.const 0)]
      have hfl_tri := BImp.Run.forLoop (i := 6) (limReg := 7) (lim := .reg 2) (body := triBody)
        (s := s11) (N := nTri) (K := 160) (V := V) (M := M_mem)
        (fun k sk => sk.out = st.out ∧ sk.regs 0 = cpBase ∧ sk.regs 1 = N ∧ sk.regs 2 = nTri ∧ sk.regs 3 = M_c ∧
          sk.regs 4 = C + 5 ∧ sk.regs 5 = s0v ∧ sk.regs 13 = ys.length ∧ sk.regs 14 = 5 + 2 * N + 4 * M_c + 4 * k ∧ sk.regs 6 = k ∧
          (∀ i < ys.length + (5 + 2 * N + 4 * M_c), memRead sk.mem i = memRead s11.mem i) ∧
          (∀ j (hj : j < ((List.range k).flatMap triF).length),
            memRead sk.mem (ys.length + (5 + 2 * N + 4 * M_c) + j) = ((List.range k).flatMap triF)[j]'hj))
        (by simp [RExpr.eval, hs11_r2]) (by simp [RExpr.maxVal, hs11_r2]; clear * - hnTri_L hB2_V; omega)
        (by clear * - hnTri_L hB2_V; omega)
        (by refine ⟨hs11_out, by simp [ImpState.setReg, hs11_r0], by simp [ImpState.setReg, hs11_r1],
              by simp [ImpState.setReg, hs11_r2], by simp [ImpState.setReg, hs11_r3],
              by simp [ImpState.setReg, hs11_r4], by simp [ImpState.setReg, hs11_r5],
              by simp [ImpState.setReg, hs11_r13], by simp [ImpState.setReg, hs11_r14],
              by simp [ImpState.setReg], fun _ _ => rfl, fun _ h => by simp at h⟩)
        (fun k hk sk ⟨ho, h0, h1, h2, h3, h4, h5, h13, h14, h6, hpre, hhi⟩ => by
          set b := 9 + 2 * N + 3 * k
          have hb0 : b < ys.length := by clear * - hshape hk; omega
          have hb1 : b + 1 < ys.length := by clear * - hshape hk; omega
          have hb2 : b + 2 < ys.length := by clear * - hshape hk; omega
          have hm_get : ∀ o (ho : o < 3), memRead sk.mem (b + o) = ys[b + o]?.getD 0 := fun o ho => by
            have hlt : b + o < ys.length := by clear * - hshape hk ho; omega
            rw [hpre _ (by clear * - hlt; omega), hs11_pre _ (by clear * - hlt; omega),
                hs10_pre _ (by clear * - hlt; omega), hh5_lo _ hlt, List.getElem?_eq_getElem hlt, Option.getD_some]
          have hle0 : ys[b]?.getD 0 ≤ 2 ^ L := getD_le_of_forall_le ys b (2 ^ L) hys_le
          have hle1 : ys[b + 1]?.getD 0 ≤ 2 ^ L := getD_le_of_forall_le ys (b + 1) (2 ^ L) hys_le
          have hle2 : ys[b + 2]?.getD 0 ≤ 2 ^ L := getD_le_of_forall_le ys (b + 2) (2 ^ L) hys_le
          obtain ⟨ta, hta_eq, hta_out, hta_mem, hta_r9, hta_o⟩ := exists_setReg sk 9 b
          have hpa : (BImp.assign 9 (.add (.add (.const 9) (.mul (.const 2) (.reg 1))) (.mul (.const 3) (.reg 6)))).Run sk ta 20 V M_mem :=
            (imp_assign_step hta_eq (by simp [RExpr.eval, h1, h6, b])
              (by simp only [RExpr.maxVal, RExpr.eval, h1, h6, max_le_iff]; clear * - hshape hk hlen hB2_V; omega)).mono
              (by simp [RExpr.steps]) le_rfl le_rfl
          have hta_m0 : memRead ta.mem b = ys[b]?.getD 0 := by rw [hta_mem]; simpa using hm_get 0 (by decide)
          obtain ⟨t1, hp1, ho1, h14_1, hi1, hm1, hmo1⟩ := exists_pushOut (e := .load (.reg 9))
            (s := ta) (base := ys.length) (len := 5 + 2 * N + 4 * M_c + 4 * k) (val := ys[b]?.getD 0) (V := V) (M := M_mem)
            (by rw [hta_o 13 (by decide), h13]) (by rw [hta_o 14 (by decide), h14])
            (by simp [RExpr.eval, hta_r9, hta_m0])
            (by simp only [RExpr.maxVal, RExpr.eval, hta_r9, hta_m0, max_le_iff]; clear * - hb0 hlen hle0 hB2_V; omega)
            (by clear * - hlen hN_L hMc_L hk hnTri_L hB2_V; omega) (by clear * - hlen hN_L hMc_L hk hnTri_L hM_eq; omega)
          have ht1_m1 : memRead t1.mem (b + 1) = ys[b + 1]?.getD 0 := by rw [hmo1 _ (by clear * - hb1; omega), hta_mem]; exact hm_get 1 (by decide)
          have ht1_r9 : t1.regs 9 = b := by rw [hi1 9 (by decide), hta_r9]
          obtain ⟨t2, hp2, ho2, h14_2, hi2, hm2, hmo2⟩ := exists_pushOut (e := .load (.add (.reg 9) (.const 1)))
            (s := t1) (base := ys.length) (len := 5 + 2 * N + 4 * M_c + 4 * k + 1) (val := ys[b + 1]?.getD 0) (V := V) (M := M_mem)
            (by rw [hi1 13 (by decide), hta_o 13 (by decide), h13]) h14_1
            (by simp [RExpr.eval, ht1_r9, ht1_m1])
            (by simp only [RExpr.maxVal, RExpr.eval, ht1_r9, ht1_m1, max_le_iff]; clear * - hb1 hlen hle1 hB2_V; omega)
            (by clear * - hlen hN_L hMc_L hk hnTri_L hB2_V; omega) (by clear * - hlen hN_L hMc_L hk hnTri_L hM_eq; omega)
          have ht2_m2 : memRead t2.mem (b + 2) = ys[b + 2]?.getD 0 := by
            rw [hmo2 _ (by clear * - hb2; omega), hmo1 _ (by clear * - hb2; omega), hta_mem]; exact hm_get 2 (by decide)
          have ht2_r9 : t2.regs 9 = b := by rw [hi2 9 (by decide), ht1_r9]
          obtain ⟨t3, ht3_eq, ho3, hmt3, ht3_10, ht3_o⟩ := exists_setReg t2 10 (ys[b + 2]?.getD 0)
          have hp3 : (BImp.assign 10 (.load (.add (.reg 9) (.const 2)))).Run t2 t3 15 V M_mem :=
            (imp_assign_step ht3_eq (by simp [RExpr.eval, ht2_r9, ht2_m2])
              (by simp only [RExpr.maxVal, RExpr.eval, ht2_r9, ht2_m2, max_le_iff]; clear * - hb2 hlen hle2 hB2_V; omega)).mono
              (by simp [RExpr.steps]) le_rfl le_rfl
          have hp4 : (encZScaleConstBImp 4 10 10).Run t3 (t3.setReg 10 (encZScaleNat 4 (ys[b + 2]?.getD 0))) 30 V M_mem :=
            encZScaleConstBImp_run ht3_10 (by clear * - hle2 hB2_V; omega)
          set t4 := t3.setReg 10 (encZScaleNat 4 (ys[b + 2]?.getD 0))
          have ht4_o : ∀ r : Fin 16, r ≠ 9 → r ≠ 10 → r ≠ 14 → t4.regs r = sk.regs r := fun r h9' h10 h14 => by
            simp only [t4, ImpState.setReg, Function.update_of_ne h10]
            rw [ht3_o r h10, hi2 r h14, hi1 r h14, hta_o r h9']
          obtain ⟨t5, hp5, ho5, h14_5, hi5, hm5, hmo5⟩ := exists_pushOut (e := .reg 10)
            (s := t4) (base := ys.length) (len := 5 + 2 * N + 4 * M_c + 4 * k + 2) (val := encZScaleNat 4 (ys[b + 2]?.getD 0)) (V := V) (M := M_mem)
            (by rw [ht4_o 13 (by decide) (by decide) (by decide), h13])
            (by simp only [t4, ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 10)]; rw [ht3_o 14 (by decide), h14_2])
            (by simp [RExpr.eval, t4, ImpState.setReg])
            (by simp only [RExpr.maxVal, t4, ImpState.setReg, Function.update_self]; have := hsc_le _ hle2; clear * - this hB2_V; omega)
            (by clear * - hlen hN_L hMc_L hk hnTri_L hB2_V; omega) (by clear * - hlen hN_L hMc_L hk hnTri_L hM_eq; omega)
          obtain ⟨t6, hp6, ho6, h14_6, hi6, hm6, hmo6⟩ := exists_pushOut (e := .const 0)
            (s := t5) (base := ys.length) (len := 5 + 2 * N + 4 * M_c + 4 * k + 3) (val := 0) (V := V) (M := M_mem)
            (by rw [hi5 13 (by decide), ht4_o 13 (by decide) (by decide) (by decide), h13]) h14_5
            (by simp [RExpr.eval]) (by simp [RExpr.maxVal])
            (by clear * - hlen hN_L hMc_L hk hnTri_L hB2_V; omega) (by clear * - hlen hN_L hMc_L hk hnTri_L hM_eq; omega)
          have ht6_pre : ∀ i < ys.length + (5 + 2 * N + 4 * M_c + 4 * k), memRead t6.mem i = memRead sk.mem i := fun i hi => by
            rw [hmo6 i (by clear * - hi; omega), hmo5 i (by clear * - hi; omega)]; simp only [t4, ImpState.setReg]
            rw [hmt3, hmo2 i (by clear * - hi; omega), hmo1 i (by clear * - hi; omega), hta_mem]
          refine ⟨t6, (hpa.seq (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq (BImp.Run.skip t6 V M_mem)))))))).mono
              (by simp only [RExpr.steps]; clear * -; omega) le_rfl le_rfl,
            ⟨ho6.trans (ho5.trans (ho3.trans (ho2.trans (ho1.trans (hta_out.trans ho))))),
             by simp [ImpState.setReg, hi6 0 (by decide), hi5 0 (by decide), ht4_o 0 (by decide) (by decide) (by decide), h0],
             by simp [ImpState.setReg, hi6 1 (by decide), hi5 1 (by decide), ht4_o 1 (by decide) (by decide) (by decide), h1],
             by simp [ImpState.setReg, hi6 2 (by decide), hi5 2 (by decide), ht4_o 2 (by decide) (by decide) (by decide), h2],
             by simp [ImpState.setReg, hi6 3 (by decide), hi5 3 (by decide), ht4_o 3 (by decide) (by decide) (by decide), h3],
             by simp [ImpState.setReg, hi6 4 (by decide), hi5 4 (by decide), ht4_o 4 (by decide) (by decide) (by decide), h4],
             by simp [ImpState.setReg, hi6 5 (by decide), hi5 5 (by decide), ht4_o 5 (by decide) (by decide) (by decide), h5],
             by simp [ImpState.setReg, hi6 13 (by decide), hi5 13 (by decide), ht4_o 13 (by decide) (by decide) (by decide), h13],
             by simp [ImpState.setReg, h14_6]; clear * -; omega,
             by simp [ImpState.setReg],
             fun i hi => by simp only [ImpState.setReg]; rw [ht6_pre i (by clear * - hi; omega)]; exact hpre i hi,
             fun j hj => ?_⟩⟩
          simp only [ImpState.setReg]
          have hcat : (List.range (k + 1)).flatMap triF = (List.range k).flatMap triF ++ triF k := by
            simp [List.range_succ, List.flatMap_append]
          have hget' : ((List.range (k + 1)).flatMap triF)[j]'hj =
              ((List.range k).flatMap triF ++ triF k)[j]'(by rw [← hcat]; exact hj) := by congr 1
          rw [hget']
          refine mem_append_getElem
            (fun j' hj' => by rw [ht6_pre _ (by rw [htri_pref_len] at hj'; clear * - hj'; omega)]; exact hhi j' hj')
            (fun j' hj' => ?_) j (by rw [← hcat]; exact hj)
          rw [htri_pref_len]
          have hj4 : j' < 4 := hj'; interval_cases j'
          · rw [show ys.length + (5 + 2 * N + 4 * M_c + 4 * k) + 0 = ys.length + (5 + 2 * N + 4 * M_c + 4 * k) by clear * -; omega,
                hmo6 _ (by clear * -; omega), hmo5 _ (by clear * -; omega)]; simp only [t4, ImpState.setReg]
            rw [hmt3, hmo2 _ (by clear * -; omega), hm1]; rfl
          · rw [show ys.length + (5 + 2 * N + 4 * M_c + 4 * k) + 1 = ys.length + (5 + 2 * N + 4 * M_c + 4 * k + 1) by clear * -; omega,
                hmo6 _ (by clear * -; omega), hmo5 _ (by clear * -; omega)]; simp only [t4, ImpState.setReg]; rw [hmt3, hm2]; rfl
          · rw [show ys.length + (5 + 2 * N + 4 * M_c + 4 * k) + 2 = ys.length + (5 + 2 * N + 4 * M_c + 4 * k + 2) by clear * -; omega,
                hmo6 _ (by clear * -; omega), hm5]; rfl
          · rw [show ys.length + (5 + 2 * N + 4 * M_c + 4 * k) + 3 = ys.length + (5 + 2 * N + 4 * M_c + 4 * k + 3) by clear * -; omega, hm6]; rfl)
      obtain ⟨s12, ⟨hs12_out, hs12_r0, hs12_r1, hs12_r2, hs12_r3, hs12_r4, hs12_r5, hs12_r13, hs12_r14, _, hs12_pre, hs12_tri⟩, hs12_run⟩ := hfl_tri
      -- Loop 5: emit `124*M_c` crossing items via `crossEmitOneBImp`
      let crossF (k : ℕ) : List ℕ :=
        let b := cpBase + 8 * k
        crossEmitOne N s0v (C + 5) (ys[b]?.getD 0) (ys[b + 1]?.getD 0) (ys[b + 2]?.getD 0) (ys[b + 3]?.getD 0)
          (ys[b + 4]?.getD 0) (ys[b + 5]?.getD 0) (ys[b + 6]?.getD 0) (ys[b + 7]?.getD 0) k
      have hcrossF_len : ∀ k, (crossF k).length = 124 := fun k => crossEmitOne_length ..
      have hcross_pref_len : ∀ k, ((List.range k).flatMap crossF).length = 124 * k := fun k => by
        rw [List.length_flatMap]; simp [hcrossF_len, mul_comm]
      have hfl_cr := BImp.Run.forLoop (i := 6) (limReg := 7) (lim := .reg 3) (body := crossEmitOneBImp)
        (s := s12) (N := M_c) (K := 5800) (V := V) (M := M_mem)
        (fun k sk => sk.out = st.out ∧ sk.regs 0 = cpBase ∧ sk.regs 1 = N ∧ sk.regs 4 = C + 5 ∧ sk.regs 5 = s0v ∧
          sk.regs 13 = ys.length ∧ sk.regs 14 = 5 + 2 * N + 4 * M_c + 4 * nTri + 124 * k ∧ sk.regs 6 = k ∧
          (∀ i < ys.length + (5 + 2 * N + 4 * M_c + 4 * nTri), memRead sk.mem i = memRead s12.mem i) ∧
          (∀ j (hj : j < ((List.range k).flatMap crossF).length),
            memRead sk.mem (ys.length + (5 + 2 * N + 4 * M_c + 4 * nTri) + j) = ((List.range k).flatMap crossF)[j]'hj))
        (by simp [RExpr.eval, hs12_r3]) (by simp [RExpr.maxVal, hs12_r3]; clear * - hMc_L hB2_V; omega)
        (by clear * - hMc_L hB2_V; omega)
        (by refine ⟨hs12_out, by simp [ImpState.setReg, hs12_r0], by simp [ImpState.setReg, hs12_r1],
              by simp [ImpState.setReg, hs12_r4], by simp [ImpState.setReg, hs12_r5],
              by simp [ImpState.setReg, hs12_r13], by simp [ImpState.setReg, hs12_r14],
              by simp [ImpState.setReg], fun _ _ => rfl, fun _ h => by simp at h⟩)
        (fun k hk sk ⟨ho, h0, h1, h4, h5, h13, h14, h6, hpre, hhi⟩ => by
          have hmem_k : ∀ j (hj : j < ys.length), memRead sk.mem j = ys[j]'hj := fun j hj => by
            rw [hpre j (by clear * - hj; omega), hs12_pre j (by clear * - hj; omega),
                hs11_pre j (by clear * - hj; omega), hs10_pre j (by clear * - hj; omega)]; exact hh5_lo j hj
          have hB_in : C + 5 ≤ 2 ^ L + 5 ∧ s0v ≤ 2 ^ L ∧ N + 2 * M_c + 2 ≤ 2 ^ L + 2 ∧ ys.length ≤ 2 ^ L + 2 := by
            refine ⟨by clear * - hC_le; omega, hs0_le, by clear * - hN_L hMc_L hL_pow; omega, by clear * - hlen hL_pow; omega⟩
          obtain ⟨sf, hp, hsf_out, hsf_14, hsf_o, hsf_pre, hsf_hi⟩ :=
            crossEmitOneBImp_run (ys := ys) (s := sk) (cpBase := cpBase) (N := N) (c5 := C + 5) (s0 := s0v)
              (M_c := M_c) (k := k) (B := 2 ^ L + 2) (outB := ys.length)
              (outLen := 5 + 2 * N + 4 * M_c + 4 * nTri + 124 * k) (V := V) (M := M_mem)
              hshape hk (fun x hx => le_trans (hys_le x hx) (by omega)) h0 h1 h4 h5 h6 h13 h14 le_rfl hmem_k
              ⟨by clear * - hC_le; omega, by clear * - hs0_le; omega, by clear * - hN_L hMc_L hL_pow; omega, by clear * - hlen hL_pow; omega⟩
              (by have h1' : 16 * ((2 ^ L + 2) * (2 ^ L + 2)) = 16 * (2 ^ L * 2 ^ L) + 64 * 2 ^ L + 64 := by ring
                  have h2' : 124 * k ≤ 16 * L := by clear * - hk hMc_L; omega
                  clear * - h1' h2' hlen hN_L hnTri_L hMc_L hsq_le_L1 hB2_V; omega)
              (by have h2' : 124 * k + 140 ≤ 16 * L + 16 := by clear * - hk hMc_L; omega
                  clear * - h2' hlen hN_L hnTri_L hMc_L hM_eq; omega)
          refine ⟨sf, hp,
            ⟨hsf_out.trans ho,
             by simp [ImpState.setReg, hsf_o 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0],
             by simp [ImpState.setReg, hsf_o 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1],
             by simp [ImpState.setReg, hsf_o 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h4],
             by simp [ImpState.setReg, hsf_o 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h5],
             by simp [ImpState.setReg, hsf_o 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h13],
             by simp [ImpState.setReg, hsf_14]; clear * -; omega,
             by simp [ImpState.setReg],
             fun i hi => by simp only [ImpState.setReg]; rw [hsf_pre i (by clear * - hi; omega)]; exact hpre i hi,
             fun j hj => ?_⟩⟩
          simp only [ImpState.setReg]
          have hcat : (List.range (k + 1)).flatMap crossF = (List.range k).flatMap crossF ++ crossF k := by
            simp [List.range_succ, List.flatMap_append]
          have hget' : ((List.range (k + 1)).flatMap crossF)[j]'hj =
              ((List.range k).flatMap crossF ++ crossF k)[j]'(by rw [← hcat]; exact hj) := by congr 1
          rw [hget']
          exact mem_append_getElem
            (fun j' hj' => by rw [hsf_pre _ (by rw [hcross_pref_len] at hj'; clear * - hj'; omega)]; exact hhi j' hj')
            (fun j' hj' => by rw [hcross_pref_len]; exact hsf_hi j' hj') j (by rw [← hcat]; exact hj))
      obtain ⟨s13, ⟨hs13_out, _, _, _, _, hs13_r13, hs13_r14, _, hs13_pre, hs13_cr⟩, hs13_run⟩ := hfl_cr
      -- Assemble `crossEmitFlat ys`!
      let sitesL : List ℕ := (ys.drop 9).take (2 * N)
      let dimL : List ℕ := (List.range M_c).flatMap newSiteF
      let triL : List ℕ := (List.range nTri).flatMap triF
      let crL : List ℕ := (List.range M_c).flatMap crossF
      have hflat_eq : crossEmitFlat ys = hdrL ++ sitesL ++ dimL ++ triL ++ crL := by
        unfold crossEmitFlat; rw [if_pos h9, if_pos hshape]
      have hlen_hdr : hdrL.length = 5 := rfl
      have hlen_sit : sitesL.length = 2 * N := by simp only [sitesL, List.length_take, List.length_drop]; clear * - hshape; omega
      have hlen_dim : dimL.length = 4 * M_c := hnewSite_pref_len M_c
      have hlen_tri : triL.length = 4 * nTri := htri_pref_len nTri
      have hlen_cr : crL.length = 124 * M_c := hcross_pref_len M_c
      have hlen_out : (crossEmitFlat ys).length = 5 + 2 * N + 4 * M_c + 4 * nTri + 124 * M_c := by
        rw [hflat_eq, List.length_append, List.length_append, List.length_append, List.length_append,
            hlen_hdr, hlen_sit, hlen_dim, hlen_tri, hlen_cr]
      -- Phased `.mono` for fast step bound!
      have hloops_run := (hs10_run.seq (hs11_run.seq (hs12_run.seq (hs13_run.seq (BImp.Run.skip s13 V M_mem))))).mono
        (by dsimp only [RExpr.steps]; clear * -; omega : _ ≤ 76 * N + 6056 * M_c + 168 * nTri + 100) le_rfl le_rfl
      have hhdr_run := (hp_h1.seq (hp_h2.seq (hp_c1a.seq (hp_c1b.seq (hp_c1c.seq (hp_c1d.seq (hp_h3.seq
        (hp_c2a.seq (hp_c2b.seq (hp_c2c.seq (hp_c2d.seq (hp_h4.seq
        (hp_c3a.seq (hp_c3b.seq (hp_c3c.seq (hp_c3d.seq (hp_h5.seq hloops_run))))))))))))))))).mono
        (by dsimp only [RExpr.steps]; clear * -; omega : _ ≤ 76 * N + 6056 * M_c + 168 * nTri + 650) le_rfl le_rfl
      have hsh_run := (hp7.seq (hp8.seq (hs9_run.seq hhdr_run))).mono
        (by dsimp only [RExpr.steps]; clear * -; omega : _ ≤ 76 * N + 6154 * M_c + 168 * nTri + 720) le_rfl le_rfl
      have hif1 := (BImp.Run.ifNz_true (c := .eq (.reg 13) (.add (.reg 0) (.mul (.const 8) (.reg 3)))) (e := .skip)
        (by simp [RExpr.eval, hs6_r13, hs6_r0, hs6_r3, hshape]) hc1_max hsh_run).mono
        (by dsimp only [RExpr.steps]; clear * -; omega : _ ≤ 76 * N + 6154 * M_c + 168 * nTri + 750) le_rfl le_rfl
      have hif0 := (BImp.Run.ifNz_true (c := .eq (.lt (.reg 13) (.const 9)) (.const 0)) (e := .skip)
        (by simp [RExpr.eval, hs0_r13, hlt9]) hc0_max
        (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq (hif1.seq (BImp.Run.skip s13 V M_mem))))))))).mono
        (by dsimp only [RExpr.steps]; clear * -; omega : _ ≤ 76 * N + 6154 * M_c + 168 * nTri + 900) le_rfl le_rfl
      have hstep : 10 + (10 + (76 * N + 6154 * M_c + 168 * nTri + 900 + 1)) ≤ pSteps.eval L := by
        rw [hS_eq]; clear * - hN_L hnTri_L hMc_L; omega
      have hfull : crossEmitBImp.Run st s13 (pSteps.eval L) V M_mem :=
        (hp13.seq (hp0.seq (hif0.seq (BImp.Run.skip s13 V M_mem)))).mono hstep le_rfl le_rfl
      refine ⟨s13, hfull, hs13_out.trans hout,
        by rw [hs13_r14, hlen_out],
        by rw [hs13_r13, hlen_out]; clear * - hlen hN_L hnTri_L hMc_L hB2_V; omega,
        by rw [hs13_r13, hlen_out]; clear * - hlen hN_L hnTri_L hMc_L hM_eq; omega,
        by rw [hlen_out, hS_eq]; clear * - hN_L hnTri_L hMc_L; omega,
        fun j hj => ?_⟩
      rw [hs13_r13]
      have hget_f : (crossEmitFlat ys)[j]'hj = (hdrL ++ sitesL ++ dimL ++ triL ++ crL)[j]'(by rw [← hflat_eq]; exact hj) := by congr 1
      rw [hget_f]
      have h12 := mem_append_getElem (outB := ys.length) (outLen := 0) (mem := memRead s13.mem) (l1 := hdrL) (l2 := sitesL)
        (fun j' hj' => by
          rw [show ys.length + 0 + j' = ys.length + j' by clear * -; omega,
              hs13_pre _ (by rw [hlen_hdr] at hj'; clear * - hj'; omega),
              hs12_pre _ (by rw [hlen_hdr] at hj'; clear * - hj'; omega),
              hs11_pre _ (by rw [hlen_hdr] at hj'; clear * - hj'; omega),
              hs10_pre _ (by rw [hlen_hdr] at hj'; clear * - hj'; omega)]
          exact hh5_hdr j' (by rwa [hlen_hdr] at hj'))
        (fun j' hj' => by
          rw [hlen_hdr, show ys.length + (0 + 5) + j' = ys.length + 5 + j' by clear * -; omega,
              hs13_pre _ (by rw [hlen_sit] at hj'; clear * - hj'; omega),
              hs12_pre _ (by rw [hlen_sit] at hj'; clear * - hj'; omega),
              hs11_pre _ (by rw [hlen_sit] at hj'; clear * - hj'; omega),
              hs10_sit j' (by rwa [hlen_sit] at hj') (by rw [hlen_sit] at hj'; clear * - hshape hj'; omega)]
          simp only [sitesL, List.getElem_take, List.getElem_drop])
      have h123 := mem_append_getElem (outB := ys.length) (outLen := 0) (mem := memRead s13.mem) (l1 := hdrL ++ sitesL) (l2 := dimL)
        h12 (fun j' hj' => by
          have hl : (hdrL ++ sitesL).length = 5 + 2 * N := by rw [List.length_append, hlen_hdr, hlen_sit]
          rw [hl, show ys.length + (0 + (5 + 2 * N)) + j' = ys.length + (5 + 2 * N) + j' by clear * -; omega,
              hs13_pre _ (by rw [hlen_dim] at hj'; clear * - hj'; omega),
              hs12_pre _ (by rw [hlen_dim] at hj'; clear * - hj'; omega)]
          exact hs11_dim j' hj')
      have h1234 := mem_append_getElem (outB := ys.length) (outLen := 0) (mem := memRead s13.mem) (l1 := hdrL ++ sitesL ++ dimL) (l2 := triL)
        h123 (fun j' hj' => by
          have hl : (hdrL ++ sitesL ++ dimL).length = 5 + 2 * N + 4 * M_c := by
            rw [List.length_append, List.length_append, hlen_hdr, hlen_sit, hlen_dim]
          rw [hl, show ys.length + (0 + (5 + 2 * N + 4 * M_c)) + j' = ys.length + (5 + 2 * N + 4 * M_c) + j' by clear * -; omega,
              hs13_pre _ (by rw [hlen_tri] at hj'; clear * - hj'; omega)]
          exact hs12_tri j' hj')
      have h12345 := mem_append_getElem (outB := ys.length) (outLen := 0) (mem := memRead s13.mem) (l1 := hdrL ++ sitesL ++ dimL ++ triL) (l2 := crL)
        h1234 (fun j' hj' => by
          have hl : (hdrL ++ sitesL ++ dimL ++ triL).length = 5 + 2 * N + 4 * M_c + 4 * nTri := by
            rw [List.length_append, List.length_append, List.length_append, hlen_hdr, hlen_sit, hlen_dim, hlen_tri]
          rw [hl, show ys.length + (0 + (5 + 2 * N + 4 * M_c + 4 * nTri)) + j' = ys.length + (5 + 2 * N + 4 * M_c + 4 * nTri) + j' by clear * -; omega]
          exact hs13_cr j' hj')
      simpa using h12345 j (by rw [← hflat_eq]; exact hj)
    · have hflat_eq : crossEmitFlat ys = [] := by unfold crossEmitFlat; rw [if_pos h9, if_neg hshape]
      have hfull : crossEmitBImp.Run st s6 (pSteps.eval L) V M_mem :=
        (hp13.seq (hp0.seq ((BImp.Run.ifNz_true (c := .eq (.lt (.reg 13) (.const 9)) (.const 0)) (e := .skip)
          (by simp [RExpr.eval, hs0_r13, hlt9]) hc0_max
          (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq
            ((BImp.Run.ifNz_false (c := .eq (.reg 13) (.add (.reg 0) (.mul (.const 8) (.reg 3))))
              (by simp [RExpr.eval, hs6_r13, hs6_r0, hs6_r3, hshape]) hc1_max (BImp.Run.skip s6 V M_mem)).seq
              (BImp.Run.skip s6 V M_mem))))))))).seq (BImp.Run.skip s6 V M_mem)))).mono
          (by dsimp only [RExpr.steps]; rw [hS_eq]; clear * -; omega) le_rfl le_rfl
      exact ⟨s6, hfull, hs6_out'.trans hout, by rw [hs6_r14, hflat_eq]; rfl,
        by rw [hs6_r13, hflat_eq]; simp; clear * - hlen hB2_V; omega,
        by rw [hs6_r13, hflat_eq]; simp; clear * - hlen hM_eq; omega,
        by rw [hflat_eq]; simp, fun j hj => by rw [hflat_eq] at hj; simp at hj⟩
  · have hflat_eq : crossEmitFlat ys = [] := by unfold crossEmitFlat; rw [if_neg h9]
    have hlt9 : ys.length < 9 := by clear * - h9; omega
    have hfull : crossEmitBImp.Run st s0 (pSteps.eval L) V M_mem :=
      (hp13.seq (hp0.seq ((BImp.Run.ifNz_false (c := .eq (.lt (.reg 13) (.const 9)) (.const 0))
        (by simp [RExpr.eval, hs0_r13, hlt9]) hc0_max (BImp.Run.skip s0 V M_mem)).seq (BImp.Run.skip s0 V M_mem)))).mono
        (by dsimp only [RExpr.steps]; rw [hS_eq]; clear * -; omega) le_rfl le_rfl
    exact ⟨s0, hfull, hs0_out'.trans hout, by rw [hs0_r14, hflat_eq]; rfl,
      by rw [hs0_r13, hflat_eq]; simp; clear * - hlen hB2_V; omega,
      by rw [hs0_r13, hflat_eq]; simp; clear * - hlen hM_eq; omega,
      by rw [hflat_eq]; simp, fun j hj => by rw [hflat_eq] at hj; simp at hj⟩

/-- **Combined Crossing-Resolution Flat Step**: Pass 9A-1 (`crossPairFlat`) followed by Pass 9A-2 (`crossEmitFlat`). -/
def crossingStepFlat (xs : List ℕ) : List ℕ :=
  crossEmitFlat (crossPairFlat xs)

theorem crossingStepFlat_polyTimeComputable :
    PolyTimeComputable (liftNatListFn crossingStepFlat) :=
  show PolyTimeComputable (liftNatListFn (crossEmitFlat ∘ crossPairFlat)) from
    liftNatListFn_comp_polyTimeComputable crossPairFlat_polyTimeComputable crossEmitFlat_polyTimeComputable

/-- **Full Stage 9 Flat Compiler**: strip `plen = 0` → resolve all crossings (`CrossBoxTri`) →
    3 parallel `subdivPathStep` rounds (collapses length-10 paths to `[]`!) → strip `plen = 0`! -/
def stage9Flat (xs : List ℕ) : List ℕ :=
  stripEmptyPathsFlat (subdivPathStepFlat^[3] (crossingStepFlat (stripEmptyPathsFlat xs)))

theorem stage9Flat_polyTimeComputable :
    PolyTimeComputable (liftNatListFn stage9Flat) := by
  have h1 := liftNatListFn_comp_polyTimeComputable stripEmptyPathsFlat_polyTimeComputable crossingStepFlat_polyTimeComputable
  have h2 := liftNatListFn_iterate_polyTimeComputable subdivPathStepFlat_polyTimeComputable 3 (by decide)
  have h3 := liftNatListFn_comp_polyTimeComputable h1 h2
  exact show PolyTimeComputable (liftNatListFn (stripEmptyPathsFlat ∘ ((subdivPathStepFlat^[3]) ∘ (crossingStepFlat ∘ stripEmptyPathsFlat)))) from
    liftNatListFn_comp_polyTimeComputable h3 stripEmptyPathsFlat_polyTimeComputable

/-! #### Stage 9B: Structural Specification & Flat Equivalence (`crossingStepStruct`, `stage9Struct`) -/

lemma encZ_div2 (z : ℤ) : encZ z / 2 = z.natAbs := by
  unfold encZ; split_ifs <;> omega

lemma abs_intCast_eq_natAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp

/-- Totalized Heisenberg matrix on `Fin (2 ^ N)` (equals `0` if out of range), avoiding dependent `Fin` casts. -/
noncomputable def heisOr0 (N u v : ℕ) : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  if h : u < N ∧ v < N then heisenberg N ⟨u, h.1⟩ ⟨v, h.2⟩ else 0

lemma heisOr0_of_lt {N u v : ℕ} (hu : u < N) (hv : v < N) :
    heisOr0 N u v = heisenberg N ⟨u, hu⟩ ⟨v, hv⟩ := by
  simp [heisOr0, hu, hv]

lemma heisOr0_symm {N u v : ℕ} (huv : u ≠ v) :
    heisOr0 N u v = heisOr0 N v u := by
  unfold heisOr0
  by_cases h : u < N ∧ v < N
  · rw [dif_pos h, dif_pos ⟨h.2, h.1⟩]
    exact heisenberg_symm (fun heq => huv (congrArg Fin.val heq).symm)
  · rw [dif_neg h, dif_neg (fun h' => h ⟨h'.2, h'.1⟩)]

/-- Crossing-graph invariant for `GridHeisInt` at a nodup list of coarse `13`-grid centers `cs`:
    matches the exact postcondition of `stage8Struct_spec`! -/
def GridHeisInt.CrossingInv (G : GridHeisInt) (cs : List Point) : Prop :=
  G.WellFormed ∧
  cs.Nodup ∧
  (∀ e ∈ G.edges,
    let pu := G.sites[e.1]?.getD (0, 0)
    let pv := G.sites[e.2.1]?.getD (0, 0)
    triAdj pu pv ∨
    ∃ c ∈ cs,
      ((pu = ptAdd (ptScale 13 c) cW ∧ pv = ptAdd (ptScale 13 c) cE) ∨
       (pu = ptAdd (ptScale 13 c) cE ∧ pv = ptAdd (ptScale 13 c) cW)) ∨
      ((pu = ptAdd (ptScale 13 c) cS ∧ pv = ptAdd (ptScale 13 c) cN) ∨
       (pu = ptAdd (ptScale 13 c) cN ∧ pv = ptAdd (ptScale 13 c) cS))) ∧
  (∀ c ∈ cs,
    (∃ e ∈ G.edges,
      (G.sites[e.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cW ∧ G.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cE) ∨
      (G.sites[e.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cE ∧ G.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cW)) ∧
    (∃ e ∈ G.edges,
      (G.sites[e.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cS ∧ G.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cN) ∨
      (G.sites[e.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cN ∧ G.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cS))) ∧
  (∀ c ∈ cs, ∀ d : Point,
    -5 ≤ d.1 ∧ d.1 ≤ 5 ∧ -5 ≤ d.2 ∧ d.2 ≤ 5 →
    d ≠ cW → d ≠ cE → d ≠ cN → d ≠ cS →
    ptAdd (ptScale 13 c) d ∉ G.sites)

/-- Structural edge classifier matching `crossEdgeKind` (`1` = H-crossing, `2` = V-crossing, `0` = tri-edge). -/
def crossKindG (G : GridHeisInt) (e : ℕ × ℕ × ℤ) : ℕ :=
  let pu := G.sites[e.1]?.getD (0, 0)
  let pv := G.sites[e.2.1]?.getD (0, 0)
  if pu.2 = pv.2 ∧ (pu.1 + 10 = pv.1 ∨ pv.1 + 10 = pu.1) then 1
  else if pu.1 = pv.1 ∧ (pu.2 + 10 = pv.2 ∨ pv.2 + 10 = pu.2) then 2
  else 0

def crossIsMatchVG (G : GridHeisInt) (center : Point) (j : ℕ) : Bool :=
  let e := G.edges[j]?.getD (0, 0, 0)
  let pu := G.sites[e.1]?.getD (0, 0)
  let pv := G.sites[e.2.1]?.getD (0, 0)
  decide (pu.1 = center.1 ∧ pv.1 = center.1 ∧
    ((pu.2 + 10 = pv.2 ∧ pu.2 + 5 = center.2) ∨ (pv.2 + 10 = pu.2 ∧ pv.2 + 5 = center.2)))

def crossFindVG (G : GridHeisInt) (center : Point) : ℕ → ℕ
  | 0 => G.edges.length
  | j + 1 =>
    let prev := crossFindVG G center j
    if prev < G.edges.length then prev
    else if crossIsMatchVG G center j then j
    else G.edges.length

structure CrossPairS where
  vW : ℕ
  vE : ℕ
  vS : ℕ
  vN : ℕ
  center : Point
  wH : ℤ
  wV : ℤ
deriving DecidableEq

/-- Build the `CrossPairS` for H-crossing edge index `k`. -/
def crossPairOfEdge (G : GridHeisInt) (k : ℕ) : CrossPairS :=
  let e := G.edges[k]?.getD (0, 0, 0)
  let pu := G.sites[e.1]?.getD (0, 0)
  let pv := G.sites[e.2.1]?.getD (0, 0)
  let vW := if pu.1 < pv.1 then e.1 else e.2.1
  let vE := if pu.1 < pv.1 then e.2.1 else e.1
  let center : Point := ((if pu.1 < pv.1 then pu.1 else pv.1) + 5, pu.2)
  let j2 := crossFindVG G center G.edges.length
  let e2 := G.edges[j2]?.getD (0, 0, 0)
  let pu2 := G.sites[e2.1]?.getD (0, 0)
  let pv2 := G.sites[e2.2.1]?.getD (0, 0)
  let vS := if pu2.2 < pv2.2 then e2.1 else e2.2.1
  let vN := if pu2.2 < pv2.2 then e2.2.1 else e2.1
  ⟨vW, vE, vS, vN, center, e.2.2, e2.2.2⟩

/-- Extract the matched crossing-pair list in the exact scan order of `crossPairFlat`. -/
def extractCrossPairsG (G : GridHeisInt) : List CrossPairS :=
  (List.range G.edges.length).flatMap fun k =>
    if crossKindG G (G.edges[k]?.getD (0, 0, 0)) = 1 then [crossPairOfEdge G k] else []

def orientPathItem (u v : ℕ) (w : ℤ) (pts : List Point) : (ℕ × ℕ × ℤ) × List Point :=
  if u < v then ((u, v, w), pts) else ((v, u, w), pts.reverse)

def crossEmitOneStruct (N s0 : ℕ) (p : CrossPairS) (k : ℕ) : List ((ℕ × ℕ × ℤ) × List Point) :=
  let aIdx := N + 2 * k
  let bIdx := N + 2 * k + 1
  let tr := fun l : List Point => l.map (ptAdd p.center)
  [ ((aIdx, bIdx, (2 * (s0 * s0) : ℕ)), []),
    ((p.vW, aIdx, (4 * s0 : ℕ) * p.wH), tr cbWA),
    ((p.vN, aIdx, (4 * s0 : ℕ) * p.wV), tr cbNA),
    ((p.vS, bIdx, (4 * s0 : ℕ)), tr cbSB),
    ((p.vE, bIdx, (4 * s0 : ℕ)), tr cbEB),
    orientPathItem p.vW p.vN (4 * (p.wH * p.wV)) (tr cbWN),
    orientPathItem p.vS p.vE 4 (tr cbSE),
    orientPathItem p.vW p.vS (-(4 * p.wH)) (tr cbWS),
    orientPathItem p.vN p.vE (-(4 * p.wV)) (tr cbNE) ]

/-- Structural crossing-box resolution step (`GridHeisInt → GridPathInt`), exact mirror of `crossingStepFlat`. -/
def crossingStepStruct (G : GridHeisInt) : GridPathInt :=
  let triEdges := G.edges.filter fun e => crossKindG G e == 0
  let pairs := extractCrossPairsG G
  let M := pairs.length
  let W := dimerW G.constShift G.edges
  let s0 := dimerS0 M W
  let addShift : ℕ := 6 * ((s0 * s0) * M) +
    (pairs.map fun p => 6 * (p.wH.natAbs * p.wH.natAbs + p.wV.natAbs * p.wV.natAbs + 2)).sum
  { N := G.N + 2 * M
    constShift := 4 * G.constShift + (addShift : ℤ)
    alpha := 4 * G.alpha + 1
    beta := 4 * G.beta - 1
    sites := G.sites ++ pairs.flatMap fun p => [ptAdd p.center cA, ptAdd p.center cB]
    items :=
      (triEdges.map fun e => ((e.1, e.2.1, 4 * e.2.2), [])) ++
      (List.range M).flatMap fun k =>
        match pairs[k]? with
        | some p => crossEmitOneStruct G.N s0 p k
        | none => [] }

/-- Full Stage 9 structural transform (`GridPathInt → GridHeisInt`), exact mirror of `stage9Flat`. -/
def stage9Struct (P : GridPathInt) : GridHeisInt :=
  (subdivPathStepStruct^[3] (crossingStepStruct P.toGridHeisInt)).toGridHeisInt

/-! ##### Helper Lemmas for `crossingStepStruct` Geometry, Pairing, Flat Equivalence, and Spectral Soundness -/

lemma triAdj_crossKind_zero {p q : Point} (h : triAdj p q) :
    ¬(p.2 = q.2 ∧ (p.1 + 10 = q.1 ∨ q.1 + 10 = p.1)) ∧
    ¬(p.1 = q.1 ∧ (p.2 + 10 = q.2 ∨ q.2 + 10 = p.2)) := by
  unfold triAdj ptSub dirList at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h <;>
  · have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    dsimp only at h1 h2; constructor <;> omega

lemma crossKindG_of_tri {G : GridHeisInt} {e : ℕ × ℕ × ℤ}
    (h : triAdj (G.sites[e.1]?.getD (0, 0)) (G.sites[e.2.1]?.getD (0, 0))) :
    crossKindG G e = 0 := by
  have ⟨h1, h2⟩ := triAdj_crossKind_zero h
  unfold crossKindG; rw [if_neg h1, if_neg h2]

lemma crossKindG_of_H {G : GridHeisInt} {e : ℕ × ℕ × ℤ} {c : Point}
    (h : (G.sites[e.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cW ∧ G.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cE) ∨
         (G.sites[e.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cE ∧ G.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cW)) :
    crossKindG G e = 1 := by
  unfold crossKindG
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h1, h2, if_pos (by simp [ptAdd, ptScale, cW, cE]; try omega)]

lemma crossKindG_of_V {G : GridHeisInt} {e : ℕ × ℕ × ℤ} {c : Point}
    (h : (G.sites[e.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cS ∧ G.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cN) ∨
         (G.sites[e.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cN ∧ G.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cS)) :
    crossKindG G e = 2 := by
  unfold crossKindG
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h1, h2, if_neg (by simp [ptAdd, ptScale, cS, cN]; try omega),
        if_pos (by simp [ptAdd, ptScale, cS, cN]; try omega)]

lemma crossFindVG_spec (G : GridHeisInt) (center : Point) :
    ∀ k (hk : k ≤ G.edges.length),
      (crossFindVG G center k < G.edges.length →
        crossFindVG G center k < k ∧ crossIsMatchVG G center (crossFindVG G center k) = true) ∧
      (∀ j < k, crossIsMatchVG G center j = true → crossFindVG G center k < G.edges.length) := by
  intro k; induction k with
  | zero => intro _; exact ⟨fun h => absurd h (Nat.lt_irrefl _), fun j hj => by omega⟩
  | succ m ih =>
    intro hm
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    dsimp only [crossFindVG]
    split_ifs with h1 h2
    · obtain ⟨hlt, hm1⟩ := ih1 h1
      exact ⟨fun _ => ⟨by omega, hm1⟩, fun _ _ _ => h1⟩
    · exact ⟨fun _ => ⟨by omega, h2⟩, fun _ _ _ => by omega⟩
    · refine ⟨fun h => absurd h (Nat.lt_irrefl _), fun j hj hjm => ?_⟩
      by_cases hjm' : j < m
      · exact absurd (ih2 j hjm' hjm) h1
      · have hjeq : j = m := by omega
        subst hjeq; exact absurd hjm h2

/-- Under `G.CrossingInv cs`, every crossing center has a unique H-edge and V-edge,
    `extractCrossPairsG G` is in bijection with `cs`, and `G.edges` decomposes cleanly into
    `triEdges` and the paired `(H, V)` edges! -/
lemma crossingStepStruct_pairs_spec (G : GridHeisInt) (cs : List Point)
    (hinv : G.CrossingInv cs) :
    let triEdges := G.edges.filter fun e => crossKindG G e == 0
    let pairs := extractCrossPairsG G
    let hIdxs := (List.range G.edges.length).filter fun k => crossKindG G (G.edges[k]?.getD (0, 0, 0)) == 1
    pairs.length = hIdxs.length ∧
    triEdges.length + 2 * pairs.length = G.edges.length ∧
    (pairs.map CrossPairS.center).Nodup ∧
    (∀ p ∈ pairs,
      (∃ c ∈ cs, p.center = ptScale 13 c) ∧
      p.vW < G.N ∧ p.vE < G.N ∧ p.vS < G.N ∧ p.vN < G.N ∧
      p.wH ≠ 0 ∧ p.wV ≠ 0 ∧
      G.sites[p.vW]?.getD (0, 0) = ptAdd p.center cW ∧
      G.sites[p.vE]?.getD (0, 0) = ptAdd p.center cE ∧
      G.sites[p.vS]?.getD (0, 0) = ptAdd p.center cS ∧
      G.sites[p.vN]?.getD (0, 0) = ptAdd p.center cN) ∧
    (∀ k < G.edges.length, crossKindG G (G.edges[k]?.getD (0, 0, 0)) = 1 →
      crossFindVG G (crossPairOfEdge G k).center G.edges.length < G.edges.length) ∧
    ((G.edges.map fun e => (e.2.2 : ℂ) • heisOr0 G.N e.1 e.2.1).sum =
      (triEdges.map fun e => (e.2.2 : ℂ) • heisOr0 G.N e.1 e.2.1).sum +
      (pairs.map fun p =>
        (p.wH : ℂ) • heisOr0 G.N p.vW p.vE + (p.wV : ℂ) • heisOr0 G.N p.vN p.vS).sum) := by
  intro triEdges pairs hIdxs
  obtain ⟨hwf, hcs_nd, hedges_cls, hcs_ex, hbox_emp⟩ := hinv
  obtain ⟨hS_len, hS_nd, hE_ok, hE_nd⟩ := hwf
  have hsite_inj : ∀ {u v : ℕ}, u < G.N → v < G.N →
      G.sites[u]?.getD (0, 0) = G.sites[v]?.getD (0, 0) → u = v := by
    intro u v hu hv heq
    have hu' : u < G.sites.length := by omega
    have hv' : v < G.sites.length := by omega
    simp only [List.getElem?_eq_getElem hu', List.getElem?_eq_getElem hv', Option.getD_some] at heq
    exact congrArg Fin.val (List.nodup_iff_injective_getElem.mp hS_nd (a₁ := ⟨u, hu'⟩) (a₂ := ⟨v, hv'⟩) heq)
  have hedge_unique : ∀ {k1 k2 : ℕ} (hk1 : k1 < G.edges.length) (hk2 : k2 < G.edges.length),
      let e1 := G.edges[k1]'hk1
      let e2 := G.edges[k2]'hk2
      ((G.sites[e1.1]?.getD (0, 0) = G.sites[e2.1]?.getD (0, 0) ∧
        G.sites[e1.2.1]?.getD (0, 0) = G.sites[e2.2.1]?.getD (0, 0)) ∨
       (G.sites[e1.1]?.getD (0, 0) = G.sites[e2.2.1]?.getD (0, 0) ∧
        G.sites[e1.2.1]?.getD (0, 0) = G.sites[e2.1]?.getD (0, 0))) → k1 = k2 := by
    intro k1 k2 hk1 hk2 e1 e2 h
    have h1 := hE_ok e1 (List.getElem_mem hk1)
    have h2 := hE_ok e2 (List.getElem_mem hk2)
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hu := hsite_inj (by omega) (by omega) ha
      have hv := hsite_inj h1.2.1 h2.2.1 hb
      have hnd := List.nodup_iff_injective_getElem.mp hE_nd
      have heq := hnd (a₁ := ⟨k1, by simp [hk1]⟩) (a₂ := ⟨k2, by simp [hk2]⟩)
        (by simp [List.getElem_map, e1, e2, hu, hv])
      exact congrArg Fin.val heq
    · have hu := hsite_inj (by omega) h2.2.1 ha
      have hv := hsite_inj h1.2.1 (by omega) hb
      omega
  have hkind_cls : ∀ k (hk : k < G.edges.length),
      let e := G.edges[k]'hk
      (crossKindG G e = 0 ∧ triAdj (G.sites[e.1]?.getD (0, 0)) (G.sites[e.2.1]?.getD (0, 0))) ∨
      (crossKindG G e = 1 ∧ ∃ c ∈ cs,
        (G.sites[e.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cW ∧ G.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cE) ∨
        (G.sites[e.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cE ∧ G.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cW)) ∨
      (crossKindG G e = 2 ∧ ∃ c ∈ cs,
        (G.sites[e.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cS ∧ G.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cN) ∨
        (G.sites[e.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cN ∧ G.sites[e.2.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cS)) := by
    intro k hk e
    rcases hedges_cls e (List.getElem_mem hk) with htri | ⟨c, hc, hH | hV⟩
    · exact Or.inl ⟨crossKindG_of_tri htri, htri⟩
    · exact Or.inr (Or.inl ⟨crossKindG_of_H hH, c, hc, hH⟩)
    · exact Or.inr (Or.inr ⟨crossKindG_of_V hV, c, hc, hV⟩)
  have hmatchV_iff : ∀ c ∈ cs, ∀ j (hj : j < G.edges.length),
      crossIsMatchVG G (ptScale 13 c) j = true ↔
      ((G.sites[(G.edges[j]'hj).1]?.getD (0, 0) = ptAdd (ptScale 13 c) cS ∧
        G.sites[(G.edges[j]'hj).2.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cN) ∨
       (G.sites[(G.edges[j]'hj).1]?.getD (0, 0) = ptAdd (ptScale 13 c) cN ∧
        G.sites[(G.edges[j]'hj).2.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cS)) := by
    intro c hc j hj
    unfold crossIsMatchVG
    simp only [List.getElem?_eq_getElem hj, Option.getD_some, decide_eq_true_eq]
    constructor
    · intro hm
      rcases hkind_cls j hj with ⟨_, htri⟩ | ⟨_, c', _, hH⟩ | ⟨_, c', _, hV⟩
      · have hne := (triAdj_crossKind_zero htri).2
        exfalso; apply hne; exact ⟨hm.1.trans hm.2.1.symm, by rcases hm.2.2 with ⟨a, _⟩ | ⟨a, _⟩ <;> [exact Or.inl a; exact Or.inr a]⟩
      · rcases hH with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        · rw [h1, h2] at hm; simp only [ptAdd, ptScale, cW, cE] at hm; omega
      · rcases hV with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2] at hm
          have hcc' : c' = c := by
            simp only [ptAdd, ptScale, cS, cN] at hm; ext <;> omega
          subst hcc'; exact Or.inl ⟨h1, h2⟩
        · rw [h1, h2] at hm
          have hcc' : c' = c := by
            simp only [ptAdd, ptScale, cS, cN] at hm; ext <;> omega
          subst hcc'; exact Or.inr ⟨h1, h2⟩
    · intro hV
      rcases hV with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2]; simp [ptAdd, ptScale, cS, cN]; try omega)
  have hfindV_of_c : ∀ c ∈ cs,
      let j2 := crossFindVG G (ptScale 13 c) G.edges.length
      j2 < G.edges.length ∧
      ∀ (hj2 : j2 < G.edges.length),
        (G.sites[(G.edges[j2]'hj2).1]?.getD (0, 0) = ptAdd (ptScale 13 c) cS ∧
         G.sites[(G.edges[j2]'hj2).2.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cN) ∨
        (G.sites[(G.edges[j2]'hj2).1]?.getD (0, 0) = ptAdd (ptScale 13 c) cN ∧
         G.sites[(G.edges[j2]'hj2).2.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cS) := by
    intro c hc
    obtain ⟨_, eV, heV_mem, heV_ends⟩ := hcs_ex c hc
    obtain ⟨j0, hj0, hj0_eq⟩ := List.getElem_of_mem heV_mem
    have hm0 : crossIsMatchVG G (ptScale 13 c) j0 = true :=
      (hmatchV_iff c hc j0 hj0).mpr (by simpa [hj0_eq] using heV_ends)
    obtain ⟨hf1, hf2⟩ := crossFindVG_spec G (ptScale 13 c) G.edges.length le_rfl
    have hlt := hf2 j0 hj0 hm0
    exact ⟨hlt, fun hj2 => (hmatchV_iff c hc _ hj2).mp (hf1 hlt).2⟩
  -- `pairs = hIdxs.map (crossPairOfEdge G)`!
  have hpairs_eq_map : pairs = hIdxs.map (crossPairOfEdge G) := by
    dsimp only [pairs, extractCrossPairsG, hIdxs]
    have hgen : ∀ l : List ℕ,
        (l.flatMap fun k => if crossKindG G (G.edges[k]?.getD (0, 0, 0)) = 1 then [crossPairOfEdge G k] else []) =
        (l.filter fun k => crossKindG G (G.edges[k]?.getD (0, 0, 0)) == 1).map (crossPairOfEdge G) := by
      intro l; induction l with
      | nil => simp
      | cons k tl ih =>
        simp only [List.flatMap_cons, List.filter_cons, ih]
        by_cases hk1 : crossKindG G (G.edges[k]?.getD (0, 0, 0)) = 1
        · simp [hk1]
        · simp [hk1]
    exact hgen (List.range G.edges.length)
  have hpairs_len : pairs.length = hIdxs.length := by rw [hpairs_eq_map, List.length_map]
  -- Properties of `crossPairOfEdge G k` for every `k < E` with kind 1:
  have hpair_at_k : ∀ k (hk : k < G.edges.length),
      crossKindG G (G.edges[k]'hk) = 1 →
      let p := crossPairOfEdge G k
      let e := G.edges[k]'hk
      let j2 := crossFindVG G p.center G.edges.length
      (∃ c ∈ cs, p.center = ptScale 13 c) ∧
      j2 < G.edges.length ∧
      p.vW < G.N ∧ p.vE < G.N ∧ p.vS < G.N ∧ p.vN < G.N ∧
      p.wH ≠ 0 ∧ p.wV ≠ 0 ∧
      G.sites[p.vW]?.getD (0, 0) = ptAdd p.center cW ∧
      G.sites[p.vE]?.getD (0, 0) = ptAdd p.center cE ∧
      G.sites[p.vS]?.getD (0, 0) = ptAdd p.center cS ∧
      G.sites[p.vN]?.getD (0, 0) = ptAdd p.center cN ∧
      ((p.vW = e.1 ∧ p.vE = e.2.1) ∨ (p.vW = e.2.1 ∧ p.vE = e.1)) ∧
      ((p.vS = (G.edges[j2]?.getD (0, 0, 0)).1 ∧ p.vN = (G.edges[j2]?.getD (0, 0, 0)).2.1) ∨
       (p.vS = (G.edges[j2]?.getD (0, 0, 0)).2.1 ∧ p.vN = (G.edges[j2]?.getD (0, 0, 0)).1)) ∧
      p.wH = e.2.2 ∧ p.wV = (G.edges[j2]?.getD (0, 0, 0)).2.2 := by
    intro k hk hk1 p e j2
    rcases hkind_cls k hk with ⟨h0, _⟩ | ⟨_, c, hc, hH⟩ | ⟨h2, _⟩
    · omega
    · have he_ok := hE_ok e (List.getElem_mem hk)
      have hp_unfold : p.center = ((if (G.sites[e.1]?.getD (0, 0)).1 < (G.sites[e.2.1]?.getD (0, 0)).1
          then (G.sites[e.1]?.getD (0, 0)).1 else (G.sites[e.2.1]?.getD (0, 0)).1) + 5,
          (G.sites[e.1]?.getD (0, 0)).2) := by
        simp [p, crossPairOfEdge, e, List.getElem?_eq_getElem hk]
      have hcenter_eq : p.center = ptScale 13 c := by
        rw [hp_unfold]
        rcases hH with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hlt : (ptAdd (ptScale 13 c) cW).1 < (ptAdd (ptScale 13 c) cE).1 := by
            simp only [ptAdd, ptScale, cW, cE]; omega
          rw [h1, h2, if_pos hlt]; simp [ptAdd, ptScale, cW, cE]
        · have hlt : ¬(ptAdd (ptScale 13 c) cE).1 < (ptAdd (ptScale 13 c) cW).1 := by
            simp only [ptAdd, ptScale, cW, cE]; omega
          rw [h1, h2, if_neg hlt]; simp [ptAdd, ptScale, cW, cE]
      have hvWE : G.sites[p.vW]?.getD (0, 0) = ptAdd p.center cW ∧
                  G.sites[p.vE]?.getD (0, 0) = ptAdd p.center cE ∧
                  ((p.vW = e.1 ∧ p.vE = e.2.1) ∨ (p.vW = e.2.1 ∧ p.vE = e.1)) := by
        rw [hcenter_eq]
        have hvW_eq : p.vW = if (G.sites[e.1]?.getD (0, 0)).1 < (G.sites[e.2.1]?.getD (0, 0)).1 then e.1 else e.2.1 := by
          simp [p, crossPairOfEdge, e, List.getElem?_eq_getElem hk]
        have hvE_eq : p.vE = if (G.sites[e.1]?.getD (0, 0)).1 < (G.sites[e.2.1]?.getD (0, 0)).1 then e.2.1 else e.1 := by
          simp [p, crossPairOfEdge, e, List.getElem?_eq_getElem hk]
        rw [hvW_eq, hvE_eq]
        rcases hH with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hlt : (G.sites[e.1]?.getD (0, 0)).1 < (G.sites[e.2.1]?.getD (0, 0)).1 := by
            rw [h1, h2]; simp only [ptAdd, ptScale, cW, cE]; omega
          rw [if_pos hlt, if_pos hlt]; exact ⟨h1, h2, Or.inl ⟨rfl, rfl⟩⟩
        · have hlt : ¬(G.sites[e.1]?.getD (0, 0)).1 < (G.sites[e.2.1]?.getD (0, 0)).1 := by
            rw [h1, h2]; simp only [ptAdd, ptScale, cW, cE]; omega
          rw [if_neg hlt, if_neg hlt]; exact ⟨h2, h1, Or.inr ⟨rfl, rfl⟩⟩
      obtain ⟨hj2_lt, hj2_ends⟩ := hfindV_of_c c hc
      have hj2_lt' : j2 < G.edges.length := by dsimp only [j2]; rw [hcenter_eq]; exact hj2_lt
      set e2 := G.edges[j2]?.getD (0, 0, 0)
      have he2_eq : e2 = G.edges[j2]'hj2_lt' := by
        simp [e2, List.getElem?_eq_getElem hj2_lt']
      have he2_ok := hE_ok e2 (by rw [he2_eq]; exact List.getElem_mem hj2_lt')
      have hV_ends : (G.sites[e2.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cS ∧
                      G.sites[e2.2.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cN) ∨
                     (G.sites[e2.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cN ∧
                      G.sites[e2.2.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cS) := by
        rw [he2_eq]; simpa [j2, hcenter_eq] using hj2_ends hj2_lt
      have hvS_eq : p.vS = if (G.sites[e2.1]?.getD (0, 0)).2 < (G.sites[e2.2.1]?.getD (0, 0)).2 then e2.1 else e2.2.1 := rfl
      have hvN_eq : p.vN = if (G.sites[e2.1]?.getD (0, 0)).2 < (G.sites[e2.2.1]?.getD (0, 0)).2 then e2.2.1 else e2.1 := rfl
      have hvSN : G.sites[p.vS]?.getD (0, 0) = ptAdd p.center cS ∧
                  G.sites[p.vN]?.getD (0, 0) = ptAdd p.center cN ∧
                  ((p.vS = e2.1 ∧ p.vN = e2.2.1) ∨ (p.vS = e2.2.1 ∧ p.vN = e2.1)) := by
        rw [hcenter_eq, hvS_eq, hvN_eq]
        rcases hV_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hlt : (G.sites[e2.1]?.getD (0, 0)).2 < (G.sites[e2.2.1]?.getD (0, 0)).2 := by
            rw [h1, h2]; simp only [ptAdd, ptScale, cS, cN]; omega
          rw [if_pos hlt, if_pos hlt]; exact ⟨h1, h2, Or.inl ⟨rfl, rfl⟩⟩
        · have hlt : ¬(G.sites[e2.1]?.getD (0, 0)).2 < (G.sites[e2.2.1]?.getD (0, 0)).2 := by
            rw [h1, h2]; simp only [ptAdd, ptScale, cS, cN]; omega
          rw [if_neg hlt, if_neg hlt]; exact ⟨h2, h1, Or.inr ⟨rfl, rfl⟩⟩
      have hwH_eq : p.wH = e.2.2 := by simp [p, crossPairOfEdge, e, List.getElem?_eq_getElem hk]
      have hwV_eq : p.wV = e2.2.2 := rfl
      refine ⟨⟨c, hc, hcenter_eq⟩, hj2_lt',
        by rcases hvWE.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> omega,
        by rcases hvWE.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> omega,
        by rcases hvSN.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> omega,
        by rcases hvSN.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> omega,
        by rw [hwH_eq]; exact he_ok.2.2, by rw [hwV_eq]; exact he2_ok.2.2,
        hvWE.1, hvWE.2.1, hvSN.1, hvSN.2.1, hvWE.2.2, hvSN.2.2, hwH_eq, hwV_eq⟩
    · omega
  let vIdxs := (List.range G.edges.length).filter fun k => crossKindG G (G.edges[k]?.getD (0, 0, 0)) == 2
  let fV : ℕ → ℕ := fun k => crossFindVG G (crossPairOfEdge G k).center G.edges.length
  have hmatch_fn : ∀ k ∈ hIdxs, fV k ∈ vIdxs := by
    intro k hk
    simp only [hIdxs, List.mem_filter, List.mem_range, beq_iff_eq] at hk
    have hk' : k < G.edges.length := hk.1
    have hk1 : crossKindG G (G.edges[k]'hk') = 1 := by simpa [List.getElem?_eq_getElem hk'] using hk.2
    have hp := hpair_at_k k hk' hk1
    obtain ⟨c, hc, hce⟩ := hp.1
    have hj2 : fV k < G.edges.length := hp.2.1
    have hV2 := (hfindV_of_c c hc).2 (by simpa [fV, hce] using hj2)
    have hj2_k2 : crossKindG G (G.edges[fV k]'hj2) = 2 := by
      apply crossKindG_of_V (c := c); simpa [fV, hce] using hV2
    simp only [vIdxs, List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨hj2, by simpa [List.getElem?_eq_getElem hj2] using hj2_k2⟩
  have hcenter_inj : ∀ k1 ∈ hIdxs, ∀ k2 ∈ hIdxs,
      (crossPairOfEdge G k1).center = (crossPairOfEdge G k2).center → k1 = k2 := by
    intro k1 hk1 k2 hk2 hce
    simp only [hIdxs, List.mem_filter, List.mem_range, beq_iff_eq] at hk1 hk2
    obtain ⟨_, _, _, _, _, _, _, _, h1W, h1E, _, _, h1WE, _, _, _⟩ :=
      hpair_at_k k1 hk1.1 (by simpa [List.getElem?_eq_getElem hk1.1] using hk1.2)
    obtain ⟨_, _, _, _, _, _, _, _, h2W, h2E, _, _, h2WE, _, _, _⟩ :=
      hpair_at_k k2 hk2.1 (by simpa [List.getElem?_eq_getElem hk2.1] using hk2.2)
    rcases h1WE with ⟨hw1, he1⟩ | ⟨hw1, he1⟩ <;> rcases h2WE with ⟨hw2, he2⟩ | ⟨hw2, he2⟩
    · exact hedge_unique hk1.1 hk2.1 (Or.inl ⟨by rw [← hw1, ← hw2, h1W, h2W, hce], by rw [← he1, ← he2, h1E, h2E, hce]⟩)
    · exact hedge_unique hk1.1 hk2.1 (Or.inr ⟨by rw [← hw1, ← hw2, h1W, h2W, hce], by rw [← he1, ← he2, h1E, h2E, hce]⟩)
    · exact hedge_unique hk1.1 hk2.1 (Or.inr ⟨by rw [← he1, ← he2, h1E, h2E, hce], by rw [← hw1, ← hw2, h1W, h2W, hce]⟩)
    · exact hedge_unique hk1.1 hk2.1 (Or.inl ⟨by rw [← he1, ← he2, h1E, h2E, hce], by rw [← hw1, ← hw2, h1W, h2W, hce]⟩)
  have hcenters_nd : (pairs.map CrossPairS.center).Nodup := by
    rw [hpairs_eq_map, List.map_map]
    exact (List.nodup_range.filter _).map_on fun k1 hk1 k2 hk2 h => hcenter_inj k1 hk1 k2 hk2 h
  have hfV_inj : ∀ k1 ∈ hIdxs, ∀ k2 ∈ hIdxs, fV k1 = fV k2 → k1 = k2 := by
    intro k1 hk1 k2 hk2 heqv
    simp only [hIdxs, List.mem_filter, List.mem_range, beq_iff_eq] at hk1 hk2
    have h1 := hpair_at_k k1 hk1.1 (by simpa [List.getElem?_eq_getElem hk1.1] using hk1.2)
    have h2 := hpair_at_k k2 hk2.1 (by simpa [List.getElem?_eq_getElem hk2.1] using hk2.2)
    obtain ⟨c1, hc1, hce1⟩ := h1.1
    obtain ⟨c2, hc2, hce2⟩ := h2.1
    have hj1 : fV k1 < G.edges.length := h1.2.1
    have hj2 : fV k2 < G.edges.length := h2.2.1
    have hV1 := (hfindV_of_c c1 hc1).2 (by simpa [fV, hce1] using hj1)
    have hV2 := (hfindV_of_c c2 hc2).2 (by simpa [fV, hce2] using hj2)
    have hidx_eq : crossFindVG G (ptScale 13 c1) G.edges.length = crossFindVG G (ptScale 13 c2) G.edges.length := by
      simpa [fV, hce1, hce2] using heqv
    have hpt_eq : ptScale 13 c1 = ptScale 13 c2 := by
      have hV2' : (G.sites[(G.edges[crossFindVG G (ptScale 13 c1) G.edges.length]'(by simpa [fV, hce1] using hj1)).1]?.getD (0, 0) = ptAdd (ptScale 13 c2) cS ∧
          G.sites[(G.edges[crossFindVG G (ptScale 13 c1) G.edges.length]'(by simpa [fV, hce1] using hj1)).2.1]?.getD (0, 0) = ptAdd (ptScale 13 c2) cN) ∨
        (G.sites[(G.edges[crossFindVG G (ptScale 13 c1) G.edges.length]'(by simpa [fV, hce1] using hj1)).1]?.getD (0, 0) = ptAdd (ptScale 13 c2) cN ∧
          G.sites[(G.edges[crossFindVG G (ptScale 13 c1) G.edges.length]'(by simpa [fV, hce1] using hj1)).2.1]?.getD (0, 0) = ptAdd (ptScale 13 c2) cS) := by
        simpa [hidx_eq] using hV2
      rcases hV1 with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rcases hV2' with ⟨a2, _⟩ | ⟨a2, _⟩
      · exact congrArg (ptScale 13) (box13_disjoint c1 c2 cS cS (by decide) (by decide) (a1.symm.trans a2)).1
      · exact absurd (box13_disjoint c1 c2 cS cN (by decide) (by decide) (a1.symm.trans a2)).2 (by decide)
      · exact absurd (box13_disjoint c1 c2 cN cS (by decide) (by decide) (a1.symm.trans a2)).2 (by decide)
      · exact congrArg (ptScale 13) (box13_disjoint c1 c2 cN cN (by decide) (by decide) (a1.symm.trans a2)).1
    exact hcenter_inj k1 (by simp only [hIdxs, List.mem_filter, List.mem_range, beq_iff_eq]; exact ⟨hk1.1, hk1.2⟩)
      k2 (by simp only [hIdxs, List.mem_filter, List.mem_range, beq_iff_eq]; exact ⟨hk2.1, hk2.2⟩) (hce1.trans (hpt_eq.trans hce2.symm))
  have hfV_surj : ∀ j ∈ vIdxs, ∃ k ∈ hIdxs, fV k = j := by
    intro j hj
    simp only [vIdxs, List.mem_filter, List.mem_range, beq_iff_eq] at hj
    have hj2 : crossKindG G (G.edges[j]'hj.1) = 2 := by simpa [List.getElem?_eq_getElem hj.1] using hj.2
    rcases hkind_cls j hj.1 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, c, hc, hV⟩
    · omega
    · omega
    · obtain ⟨⟨eH, heH_mem, heH_ends⟩, _⟩ := hcs_ex c hc
      obtain ⟨k, hk, hk_eq⟩ := List.getElem_of_mem heH_mem
      have hk1 : crossKindG G (G.edges[k]'hk) = 1 := crossKindG_of_H (by simpa [hk_eq] using heH_ends)
      have hk_mem : k ∈ hIdxs := by simp [hIdxs, hk, List.getElem?_eq_getElem hk, hk1]
      refine ⟨k, hk_mem, ?_⟩
      have hce : (crossPairOfEdge G k).center = ptScale 13 c := by
        simp only [crossPairOfEdge, List.getElem?_eq_getElem hk, Option.getD_some, hk_eq]
        rcases heH_ends with ⟨a, b⟩ | ⟨a, b⟩
        · have hlt : (ptAdd (ptScale 13 c) cW).1 < (ptAdd (ptScale 13 c) cE).1 := by
            simp only [ptAdd, ptScale, cW, cE]; omega
          rw [a, b, if_pos hlt]; simp [ptAdd, ptScale, cW, cE]
        · have hlt : ¬(ptAdd (ptScale 13 c) cE).1 < (ptAdd (ptScale 13 c) cW).1 := by
            simp only [ptAdd, ptScale, cW, cE]; omega
          rw [a, b, if_neg hlt]; simp [ptAdd, ptScale, cW, cE]
      have hfj_lt : fV k < G.edges.length := by simpa [fV, hce] using (hfindV_of_c c hc).1
      have hfj_V := (hfindV_of_c c hc).2 (by simpa [fV, hce] using hfj_lt)
      have hfj_V' : (G.sites[(G.edges[fV k]'hfj_lt).1]?.getD (0, 0) = ptAdd (ptScale 13 c) cS ∧
          G.sites[(G.edges[fV k]'hfj_lt).2.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cN) ∨
        (G.sites[(G.edges[fV k]'hfj_lt).1]?.getD (0, 0) = ptAdd (ptScale 13 c) cN ∧
          G.sites[(G.edges[fV k]'hfj_lt).2.1]?.getD (0, 0) = ptAdd (ptScale 13 c) cS) := by
        simpa [fV, hce] using hfj_V
      rcases hfj_V' with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hV with ⟨a2, b2⟩ | ⟨a2, b2⟩
      · exact hedge_unique hfj_lt hj.1 (Or.inl ⟨a1.trans a2.symm, b1.trans b2.symm⟩)
      · exact hedge_unique hfj_lt hj.1 (Or.inr ⟨a1.trans b2.symm, b1.trans a2.symm⟩)
      · exact hedge_unique hfj_lt hj.1 (Or.inr ⟨a1.trans b2.symm, b1.trans a2.symm⟩)
      · exact hedge_unique hfj_lt hj.1 (Or.inl ⟨a1.trans a2.symm, b1.trans b2.symm⟩)
  have hperm_v : (hIdxs.map fV).Perm vIdxs := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_range.filter _).map_on hfV_inj) (List.nodup_range.filter _)).mpr ?_
    intro j
    constructor
    · intro hj; rcases List.mem_map.mp hj with ⟨k, hk, rfl⟩; exact hmatch_fn k hk
    · intro hj; rcases hfV_surj j hj with ⟨k, hk, rfl⟩; exact List.mem_map.mpr ⟨k, hk, rfl⟩
  let tIdxs := (List.range G.edges.length).filter fun k => crossKindG G (G.edges[k]?.getD (0, 0, 0)) == 0
  have hperm_all : (tIdxs ++ hIdxs ++ vIdxs).Perm (List.range G.edges.length) := by
    have hnd_thv : (tIdxs ++ hIdxs ++ vIdxs).Nodup := by
      rw [List.nodup_append]; refine ⟨?_, List.nodup_range.filter _, ?_⟩
      · rw [List.nodup_append]; refine ⟨List.nodup_range.filter _, List.nodup_range.filter _, ?_⟩
        intro a ha b hb hab; subst hab
        simp only [tIdxs, hIdxs, List.mem_filter, beq_iff_eq] at ha hb; omega
      · intro a ha b hb hab; subst hab
        simp only [List.mem_append, tIdxs, hIdxs, vIdxs, List.mem_filter, beq_iff_eq] at ha hb
        rcases ha with ha | ha <;> omega
    refine (List.perm_ext_iff_of_nodup hnd_thv List.nodup_range).mpr fun k => ?_
    simp only [List.mem_append, tIdxs, hIdxs, vIdxs, List.mem_filter, List.mem_range, beq_iff_eq]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hk
      rcases hkind_cls k hk with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Or.inl (Or.inl ⟨hk, by simpa [List.getElem?_eq_getElem hk] using h0⟩)
      · exact Or.inl (Or.inr ⟨hk, by simpa [List.getElem?_eq_getElem hk] using h1⟩)
      · exact Or.inr ⟨hk, by simpa [List.getElem?_eq_getElem hk] using h2⟩
  have htri_eq : tIdxs.map (fun k => G.edges[k]?.getD (0, 0, 0)) = triEdges := by
    dsimp only [tIdxs, triEdges]
    have hgen : ∀ n (hn : n ≤ G.edges.length),
        ((List.range n).filter fun k => crossKindG G (G.edges[k]?.getD (0, 0, 0)) == 0).map
          (fun k => G.edges[k]?.getD (0, 0, 0)) =
        (G.edges.take n).filter fun e => crossKindG G e == 0 := by
      intro n; induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.filter_append, List.map_append, ih (by omega),
          List.take_succ_eq_append_getElem (by omega), List.filter_append]
        congr 1
        simp only [List.filter_cons, List.filter_nil, List.getElem?_eq_getElem (by omega : k < G.edges.length),
          Option.getD_some]
        by_cases h0 : crossKindG G (G.edges[k]'(by omega)) = 0
        · simp [h0, List.getElem?_eq_getElem (by omega : k < G.edges.length)]
        · have hf : (crossKindG G (G.edges[k]'(by omega)) == 0) = false := beq_false_of_ne h0
          simp only [hf, Bool.false_eq_true, ↓reduceIte]; rfl
    simpa using hgen G.edges.length le_rfl
  have hcnt : triEdges.length + 2 * pairs.length = G.edges.length := by
    have h1 := hperm_all.length_eq
    have h2 := hperm_v.length_eq
    have h3 : tIdxs.length = triEdges.length := by rw [← htri_eq, List.length_map]
    simp only [List.length_append, List.length_range, List.length_map] at h1 h2
    omega
  let edgeMat : (ℕ × ℕ × ℤ) → Matrix (Fin (2 ^ G.N)) (Fin (2 ^ G.N)) ℂ := fun e =>
    (e.2.2 : ℂ) • heisOr0 G.N e.1 e.2.1
  have hmat_sum : (G.edges.map edgeMat).sum =
      (triEdges.map edgeMat).sum +
      (pairs.map fun p => (p.wH : ℂ) • heisOr0 G.N p.vW p.vE + (p.wV : ℂ) • heisOr0 G.N p.vN p.vS).sum := by
    have hG_map : G.edges = (List.range G.edges.length).map fun k => G.edges[k]?.getD (0, 0, 0) := by
      apply List.ext_getElem (by simp)
      intro i hi _; simp [List.getElem?_eq_getElem (by simpa using hi)]
    have h1 : (G.edges.map edgeMat).sum =
        ((tIdxs ++ hIdxs ++ vIdxs).map (fun k => edgeMat (G.edges[k]?.getD (0, 0, 0)))).sum := by
      conv_lhs => rw [hG_map, List.map_map]
      exact (hperm_all.symm.map _).sum_eq
    rw [h1, List.map_append, List.map_append, List.sum_append, List.sum_append, add_assoc]
    have ht_eq : (tIdxs.map fun k => edgeMat (G.edges[k]?.getD (0, 0, 0))).sum = (triEdges.map edgeMat).sum := by
      rw [← htri_eq, List.map_map]; rfl
    rw [ht_eq]; congr 1
    have hv_eq : (vIdxs.map fun k => edgeMat (G.edges[k]?.getD (0, 0, 0))).sum =
        (hIdxs.map fun k => edgeMat (G.edges[fV k]?.getD (0, 0, 0))).sum := by
      rw [← (hperm_v.map _).sum_eq, List.map_map]; rfl
    rw [hv_eq]
    have hsum_add : ∀ (l : List ℕ) (f g : ℕ → Matrix (Fin (2 ^ G.N)) (Fin (2 ^ G.N)) ℂ),
        (l.map f).sum + (l.map g).sum = (l.map fun x => f x + g x).sum := by
      intro l f g; induction l with
      | nil => simp
      | cons a tl ih => simp only [List.map_cons, List.sum_cons, ← ih]; abel
    rw [hsum_add hIdxs (fun k => edgeMat (G.edges[k]?.getD (0, 0, 0))) (fun k => edgeMat (G.edges[fV k]?.getD (0, 0, 0))),
        hpairs_eq_map, List.map_map]
    congr 1; apply List.map_congr_left
    intro k hk
    simp only [hIdxs, List.mem_filter, List.mem_range, beq_iff_eq] at hk
    have hk' : k < G.edges.length := hk.1
    have hk1 : crossKindG G (G.edges[k]'hk') = 1 := by simpa [List.getElem?_eq_getElem hk'] using hk.2
    have hp := hpair_at_k k hk' hk1
    have h1_ok := hE_ok (G.edges[k]'hk') (List.getElem_mem hk')
    have hj2_lt : fV k < G.edges.length := hp.2.1
    have h2_ok := hE_ok (G.edges[fV k]'hj2_lt) (List.getElem_mem hj2_lt)
    dsimp only [Function.comp_apply, edgeMat]
    rw [List.getElem?_eq_getElem hk', Option.getD_some, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    congr 1
    · rcases hp.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨hW, hE⟩ | ⟨hW, hE⟩
      · rw [hW, hE]
      · rw [hW, hE, heisOr0_symm (by omega)]
    · rcases hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨hS, hN⟩ | ⟨hS, hN⟩
      · rw [hS, hN, heisOr0_symm (by
          rw [List.getElem?_eq_getElem hj2_lt, Option.getD_some]; omega)]
      · rw [hS, hN]
  refine ⟨hpairs_len, hcnt, hcenters_nd, ?_, ?_, hmat_sum⟩
  · intro p hp
    rw [hpairs_eq_map] at hp
    rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
    simp only [hIdxs, List.mem_filter, List.mem_range, beq_iff_eq] at hk
    have h := hpair_at_k k hk.1 (by simpa [List.getElem?_eq_getElem hk.1] using hk.2)
    exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro k hk hk1
    exact (hpair_at_k k hk (by simpa [List.getElem?_eq_getElem hk] using hk1)).2.1

set_option maxHeartbeats 800000 in
/-- **Flat Equivalence of `crossingStepFlat` and `crossingStepStruct`**:
    for ANY `G : GridHeisInt` satisfying `G.CrossingInv cs`, `crossingStepFlat` outputs the exact
    `gridPathIntToNatList` encoding of `crossingStepStruct G`! -/
theorem crossingStepFlat_eq (G : GridHeisInt) (cs : List Point) (hinv : G.CrossingInv cs) :
    crossingStepFlat (gridHeisIntToNatList G) = gridPathIntToNatList (crossingStepStruct G) := by
  obtain ⟨hpairs_len, hcnt, _, hpairs_ok, hfind_ok, _⟩ := crossingStepStruct_pairs_spec G cs hinv
  obtain ⟨hwf, _, _, _, _⟩ := hinv
  obtain ⟨hS_len, _, hE_ok, _⟩ := hwf
  set xs := gridHeisIntToNatList G
  set E := G.edges.length
  set edgeBase := 5 + 2 * G.N
  have hflS_len : (G.sites.flatMap fun p => [encZ p.1, encZ p.2]).length = 2 * G.N := by
    rw [List.length_flatMap]; simp [hS_len, mul_comm]
  have hflE_len : (G.edges.flatMap fun e => [e.1, e.2.1, encZ e.2.2]).length = 3 * E := by
    rw [List.length_flatMap]; simp [E, mul_comm]
  have hxs_len : xs.length = edgeBase + 3 * E := by
    simp only [xs, gridHeisIntToNatList, List.length_append, List.length_cons, List.length_nil, hflS_len, hflE_len, edgeBase]
    try omega
  have hxs0 : xs[0]?.getD 0 = G.N := rfl
  have hxs1 : xs[1]?.getD 0 = E := rfl
  have hxs2 : xs[2]?.getD 0 = encZ G.constShift := rfl
  have hxs3 : xs[3]?.getD 0 = encZ G.alpha := rfl
  have hxs4 : xs[4]?.getD 0 = encZ G.beta := rfl
  have hsite_at : ∀ u (hu : u < G.N),
      xs[5 + 2 * u]?.getD 0 = encZ (G.sites[u]'(by omega)).1 ∧
      xs[5 + 2 * u + 1]?.getD 0 = encZ (G.sites[u]'(by omega)).2 := by
    intro u hu
    have hgen : ∀ (l : List Point) (i : ℕ) (hi : i < l.length),
        (l.flatMap fun p => [encZ p.1, encZ p.2])[2 * i]? = some (encZ (l[i]'hi).1) ∧
        (l.flatMap fun p => [encZ p.1, encZ p.2])[2 * i + 1]? = some (encZ (l[i]'hi).2) := by
      intro l; induction l with
      | nil => intro i hi; simp at hi
      | cons p tl ih =>
        intro i hi; cases i with
        | zero => simp [List.flatMap_cons]
        | succ i' =>
          simp only [List.flatMap_cons, List.getElem_cons_succ]
          rw [show 2 * (i' + 1) = 2 + 2 * i' by omega, show 2 + 2 * i' + 1 = 2 + (2 * i' + 1) by omega,
              List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
          simpa using ih i' (by simpa using hi)
    have ⟨ha, hb⟩ := hgen G.sites u (by omega)
    constructor
    · simp only [xs, gridHeisIntToNatList]
      rw [List.getElem?_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hflS_len]; omega),
          List.getElem?_append_right (by simp)]
      simpa [show 5 + 2 * u - 5 = 2 * u by omega] using congrArg (fun o => o.getD 0) ha
    · simp only [xs, gridHeisIntToNatList]
      rw [List.getElem?_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hflS_len]; omega),
          List.getElem?_append_right (by simp; omega)]
      simpa [show 5 + 2 * u + 1 - 5 = 2 * u + 1 by omega] using congrArg (fun o => o.getD 0) hb
  have hedge_at : ∀ k (hk : k < E),
      xs[edgeBase + 3 * k]?.getD 0 = (G.edges[k]'hk).1 ∧
      xs[edgeBase + 3 * k + 1]?.getD 0 = (G.edges[k]'hk).2.1 ∧
      xs[edgeBase + 3 * k + 2]?.getD 0 = encZ (G.edges[k]'hk).2.2 := by
    intro k hk
    have hgen : ∀ (l : List (ℕ × ℕ × ℤ)) (i : ℕ) (hi : i < l.length),
        (l.flatMap fun e => [e.1, e.2.1, encZ e.2.2])[3 * i]? = some (l[i]'hi).1 ∧
        (l.flatMap fun e => [e.1, e.2.1, encZ e.2.2])[3 * i + 1]? = some (l[i]'hi).2.1 ∧
        (l.flatMap fun e => [e.1, e.2.1, encZ e.2.2])[3 * i + 2]? = some (encZ (l[i]'hi).2.2) := by
      intro l; induction l with
      | nil => intro i hi; simp at hi
      | cons e tl ih =>
        intro i hi; cases i with
        | zero => simp [List.flatMap_cons]
        | succ i' =>
          simp only [List.flatMap_cons, List.getElem_cons_succ]
          rw [show 3 * (i' + 1) = 3 + 3 * i' by omega,
              show 3 + 3 * i' + 1 = 3 + (3 * i' + 1) by omega,
              show 3 + 3 * i' + 2 = 3 + (3 * i' + 2) by omega,
              List.getElem?_append_right (by simp),
              List.getElem?_append_right (by simp),
              List.getElem?_append_right (by simp)]
          simpa using ih i' (by simpa using hi)
    have ⟨ha, hb, hc⟩ := hgen G.edges k hk
    have hplen : ([G.N, E, encZ G.constShift, encZ G.alpha, encZ G.beta] ++
        (G.sites.flatMap fun p => [encZ p.1, encZ p.2])).length = edgeBase := by
      simp [hflS_len, edgeBase]; omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [xs, gridHeisIntToNatList]; rw [List.getElem?_append_right (by rw [hplen]; omega), hplen]
      simpa [show edgeBase + 3 * k - edgeBase = 3 * k by omega] using congrArg (fun o => o.getD 0) ha
    · simp only [xs, gridHeisIntToNatList]; rw [List.getElem?_append_right (by rw [hplen]; omega), hplen]
      simpa [show edgeBase + 3 * k + 1 - edgeBase = 3 * k + 1 by omega] using congrArg (fun o => o.getD 0) hb
    · simp only [xs, gridHeisIntToNatList]; rw [List.getElem?_append_right (by rw [hplen]; omega), hplen]
      simpa [show edgeBase + 3 * k + 2 - edgeBase = 3 * k + 2 by omega] using congrArg (fun o => o.getD 0) hc
  set C := crossCoordMax xs (2 * G.N)
  have hC_ge_site : ∀ u (hu : u < G.N),
      (G.sites[u]'(by omega)).1.natAbs + 20 ≤ C ∧ (G.sites[u]'(by omega)).2.natAbs + 20 ≤ C := by
    intro u hu
    have ⟨hx, hy⟩ := hsite_at u hu
    have h1 := crossCoordMax_ge xs (2 * G.N) (2 * u) (by omega)
    have h2 := crossCoordMax_ge xs (2 * G.N) (2 * u + 1) (by omega)
    rw [hx, encZ_div2] at h1
    rw [show 5 + (2 * u + 1) = 5 + 2 * u + 1 by omega, hy, encZ_div2] at h2
    exact ⟨h1, h2⟩
  have hshift_site : ∀ u (hu : u < G.N),
      (shiftDecZNat C (xs[5 + 2 * u]?.getD 0) : ℤ) = (G.sites[u]'(by omega)).1 + (C : ℤ) ∧
      (shiftDecZNat C (xs[5 + 2 * u + 1]?.getD 0) : ℤ) = (G.sites[u]'(by omega)).2 + (C : ℤ) := by
    intro u hu
    have ⟨hx, hy⟩ := hsite_at u hu
    have ⟨hc1, hc2⟩ := hC_ge_site u hu
    rw [hx, hy]
    exact ⟨shiftDecZNat_encZ C _ (by omega), shiftDecZNat_encZ C _ (by omega)⟩
  have hkind_eq : ∀ k (hk : k < E),
      crossEdgeKind xs C edgeBase k = crossKindG G (G.edges[k]'hk) := by
    intro k hk
    have ⟨hu, hv, _⟩ := hedge_at k hk
    have hok := hE_ok (G.edges[k]'hk) (List.getElem_mem hk)
    have ⟨hsux, hsuy⟩ := hshift_site (G.edges[k]'hk).1 (by omega)
    have ⟨hsvx, hsvy⟩ := hshift_site (G.edges[k]'hk).2.1 hok.2.1
    unfold crossEdgeKind crossKindG
    simp only [hu, hv, List.getElem?_eq_getElem (by omega : (G.edges[k]'hk).1 < G.sites.length),
      List.getElem?_eq_getElem (by omega : (G.edges[k]'hk).2.1 < G.sites.length), Option.getD_some]
    have h1 : (shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).1 + 1]?.getD 0) =
        shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).2.1 + 1]?.getD 0) ∧
        (shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).1]?.getD 0) + 10 =
         shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).2.1]?.getD 0) ∨
         shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).2.1]?.getD 0) + 10 =
         shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).1]?.getD 0))) ↔
      ((G.sites[(G.edges[k]'hk).1]'(by omega)).2 = (G.sites[(G.edges[k]'hk).2.1]'(by omega)).2 ∧
        ((G.sites[(G.edges[k]'hk).1]'(by omega)).1 + 10 = (G.sites[(G.edges[k]'hk).2.1]'(by omega)).1 ∨
         (G.sites[(G.edges[k]'hk).2.1]'(by omega)).1 + 10 = (G.sites[(G.edges[k]'hk).1]'(by omega)).1)) := by omega
    have h2 : (shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).1]?.getD 0) =
        shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).2.1]?.getD 0) ∧
        (shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).1 + 1]?.getD 0) + 10 =
         shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).2.1 + 1]?.getD 0) ∨
         shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).2.1 + 1]?.getD 0) + 10 =
         shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).1 + 1]?.getD 0))) ↔
      ((G.sites[(G.edges[k]'hk).1]'(by omega)).1 = (G.sites[(G.edges[k]'hk).2.1]'(by omega)).1 ∧
        ((G.sites[(G.edges[k]'hk).1]'(by omega)).2 + 10 = (G.sites[(G.edges[k]'hk).2.1]'(by omega)).2 ∨
         (G.sites[(G.edges[k]'hk).2.1]'(by omega)).2 + 10 = (G.sites[(G.edges[k]'hk).1]'(by omega)).2)) := by omega
    by_cases hc1 : (G.sites[(G.edges[k]'hk).1]'(by omega)).2 = (G.sites[(G.edges[k]'hk).2.1]'(by omega)).2 ∧
        ((G.sites[(G.edges[k]'hk).1]'(by omega)).1 + 10 = (G.sites[(G.edges[k]'hk).2.1]'(by omega)).1 ∨
         (G.sites[(G.edges[k]'hk).2.1]'(by omega)).1 + 10 = (G.sites[(G.edges[k]'hk).1]'(by omega)).1)
    · rw [if_pos (h1.mpr hc1), if_pos hc1]
    · rw [if_neg (fun h => hc1 (h1.mp h)), if_neg hc1]
      by_cases hc2 : (G.sites[(G.edges[k]'hk).1]'(by omega)).1 = (G.sites[(G.edges[k]'hk).2.1]'(by omega)).1 ∧
          ((G.sites[(G.edges[k]'hk).1]'(by omega)).2 + 10 = (G.sites[(G.edges[k]'hk).2.1]'(by omega)).2 ∨
           (G.sites[(G.edges[k]'hk).2.1]'(by omega)).2 + 10 = (G.sites[(G.edges[k]'hk).1]'(by omega)).2)
      · rw [if_pos (h2.mpr hc2), if_pos hc2]
      · rw [if_neg (fun h => hc2 (h2.mp h)), if_neg hc2]
  have hfind_eq : ∀ (center : Point) (mx my : ℕ),
      (mx : ℤ) = center.1 + (C : ℤ) → (my : ℤ) = center.2 + (C : ℤ) →
      ∀ m (hm : m ≤ E), crossFindVLoop xs C edgeBase E mx my m = crossFindVG G center m := by
    intro center mx my hmx hmy m; induction m with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      dsimp only [crossFindVLoop, crossFindVG]
      rw [ih (by omega)]
      have hmv : crossIsMatchV xs C edgeBase mx my j = crossIsMatchVG G center j := by
        have ⟨hu, hv, _⟩ := hedge_at j (by omega)
        have hok := hE_ok (G.edges[j]'(by omega)) (List.getElem_mem (by omega))
        have ⟨hsux, hsuy⟩ := hshift_site (G.edges[j]'(by omega)).1 (by omega)
        have ⟨hsvx, hsvy⟩ := hshift_site (G.edges[j]'(by omega)).2.1 hok.2.1
        unfold crossIsMatchV crossIsMatchVG
        simp only [hu, hv, List.getElem?_eq_getElem (by omega : j < E),
          List.getElem?_eq_getElem (by omega : (G.edges[j]'(by omega)).1 < G.sites.length),
          List.getElem?_eq_getElem (by omega : (G.edges[j]'(by omega)).2.1 < G.sites.length),
          Option.getD_some, decide_eq_decide]
        omega
      rw [hmv]
  have hW_eq : crossW xs edgeBase E = dimerW G.constShift G.edges := by
    have hgen : ∀ n (hn : n ≤ E),
        crossW xs edgeBase n = 1 + G.constShift.natAbs + ((G.edges.take n).map fun e => e.2.2.natAbs).sum := by
      intro n; induction n with
      | zero => intro _; simp [crossW, hxs2, encZ_div2]
      | succ k ih =>
        intro hk
        dsimp only [crossW]
        rw [ih (by omega), (hedge_at k (by omega)).2.2, encZ_div2,
          List.take_succ_eq_append_getElem (by omega), List.map_append, List.sum_append]
        simp; omega
    simpa [dimerW, E, List.take_length] using hgen E le_rfl
  set triEdges := G.edges.filter fun e => crossKindG G e == 0
  set pairs := extractCrossPairsG G
  set M := pairs.length
  set s0 := dimerS0 M (dimerW G.constShift G.edges)
  have hokEdges : ((List.range E).all fun k =>
      let u := xs[edgeBase + 3 * k]?.getD 0
      let v := xs[edgeBase + 3 * k + 1]?.getD 0
      let ew := xs[edgeBase + 3 * k + 2]?.getD 0
      decide (u < v ∧ v < G.N ∧ ew ≠ 0)) = true := by
    rw [List.all_eq_true]; intro k hk; rw [List.mem_range] at hk
    have ⟨hu, hv, hw⟩ := hedge_at k hk
    have hok := hE_ok (G.edges[k]'hk) (List.getElem_mem hk)
    simp only [hu, hv, hw, decide_eq_true_eq]
    refine ⟨hok.1, hok.2.1, ?_⟩
    intro hew; have h0 := encZ_div2 (G.edges[k]'hk).2.2; rw [hew] at h0; exact hok.2.2 (by omega)
  have hokMatch : ((List.range E).all fun k =>
      if crossEdgeKind xs C edgeBase k = 1 then
        let u := xs[edgeBase + 3 * k]?.getD 0
        let v := xs[edgeBase + 3 * k + 1]?.getD 0
        let xu := shiftDecZNat C (xs[5 + 2 * u]?.getD 0)
        let yu := shiftDecZNat C (xs[5 + 2 * u + 1]?.getD 0)
        let xv := shiftDecZNat C (xs[5 + 2 * v]?.getD 0)
        let mx := (if xu < xv then xu else xv) + 5
        decide (crossFindVLoop xs C edgeBase E mx yu E < E)
      else true) = true := by
    rw [List.all_eq_true]; intro k hk; rw [List.mem_range] at hk
    rw [hkind_eq k hk]
    split_ifs with hk1
    · have ⟨hu, hv, _⟩ := hedge_at k hk
      have hok := hE_ok (G.edges[k]'hk) (List.getElem_mem hk)
      have ⟨hsux, hsuy⟩ := hshift_site (G.edges[k]'hk).1 (by omega)
      have ⟨hsvx, _⟩ := hshift_site (G.edges[k]'hk).2.1 hok.2.1
      simp only [hu, hv, decide_eq_true_eq]
      have hmx : (((if shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).1]?.getD 0) <
            shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).2.1]?.getD 0)
          then shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).1]?.getD 0)
          else shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).2.1]?.getD 0)) + 5 : ℕ) : ℤ) =
          (crossPairOfEdge G k).center.1 + (C : ℤ) := by
        simp only [crossPairOfEdge, List.getElem?_eq_getElem hk,
          List.getElem?_eq_getElem (by omega : (G.edges[k]'hk).1 < G.sites.length),
          List.getElem?_eq_getElem (by omega : (G.edges[k]'hk).2.1 < G.sites.length), Option.getD_some]
        split_ifs <;> omega
      have hmy : (shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).1 + 1]?.getD 0) : ℤ) =
          (crossPairOfEdge G k).center.2 + (C : ℤ) := by
        simp only [crossPairOfEdge, List.getElem?_eq_getElem hk,
          List.getElem?_eq_getElem (by omega : (G.edges[k]'hk).1 < G.sites.length), Option.getD_some]
        exact hsuy
      rw [hfind_eq (crossPairOfEdge G k).center _ _ hmx hmy E le_rfl]
      exact hfind_ok k hk (by simpa [List.getElem?_eq_getElem hk] using hk1)
    · rfl
  have hnTri_eq : ((List.range E).filter fun k => crossEdgeKind xs C edgeBase k == 0).length = triEdges.length := by
    have hgen : ∀ n (hn : n ≤ E),
        ((List.range n).filter fun k => crossEdgeKind xs C edgeBase k == 0).length =
        ((G.edges.take n).filter fun e => crossKindG G e == 0).length := by
      intro n; induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.filter_append, List.length_append, ih (by omega),
          List.take_succ_eq_append_getElem (by omega), List.filter_append, List.length_append]
        congr 1
        by_cases h0 : crossKindG G (G.edges[k]'(by omega)) = 0 <;> simp [hkind_eq k (by omega), h0]
    simpa [triEdges, E, List.take_length] using hgen E le_rfl
  have hM_eq : ((List.range E).filter fun k => crossEdgeKind xs C edgeBase k == 1).length = M := by
    rw [show M = ((List.range E).filter fun k => crossKindG G (G.edges[k]?.getD (0, 0, 0)) == 1).length from hpairs_len]
    congr 1; apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
    simp [hkind_eq k hk, List.getElem?_eq_getElem hk]
  have htri_flat : ((List.range E).flatMap fun k =>
      if crossEdgeKind xs C edgeBase k = 0 then
        [xs[edgeBase + 3 * k]?.getD 0, xs[edgeBase + 3 * k + 1]?.getD 0, xs[edgeBase + 3 * k + 2]?.getD 0]
      else []) = triEdges.flatMap fun e => [e.1, e.2.1, encZ e.2.2] := by
    have hgen : ∀ n (hn : n ≤ E),
        ((List.range n).flatMap fun k =>
          if crossEdgeKind xs C edgeBase k = 0 then
            [xs[edgeBase + 3 * k]?.getD 0, xs[edgeBase + 3 * k + 1]?.getD 0, xs[edgeBase + 3 * k + 2]?.getD 0]
          else []) = ((G.edges.take n).filter fun e => crossKindG G e == 0).flatMap fun e => [e.1, e.2.1, encZ e.2.2] := by
      intro n; induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.flatMap_append, ih (by omega),
          List.take_succ_eq_append_getElem (by omega), List.filter_append, List.flatMap_append]
        congr 1
        have hk' : k < E := by omega
        have ⟨hu, hv, hw⟩ := hedge_at k hk'
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons, List.filter_nil,
          hkind_eq k hk', hu, hv, hw]
        by_cases h0 : crossKindG G (G.edges[k]'hk') = 0
        · simp [h0]
        · simp [h0]
    simpa [triEdges, E, List.take_length] using hgen E le_rfl
  have hcp_rec_eq : ∀ k (hk : k < E), crossKindG G (G.edges[k]'hk) = 1 →
      let p := crossPairOfEdge G k
      crossPairRec xs C edgeBase E k =
      [p.vW, p.vE, p.vS, p.vN, (p.center.1 + (C : ℤ)).toNat, (p.center.2 + (C : ℤ)).toNat, encZ p.wH, encZ p.wV] := by
    intro k hk hk1 p
    have ⟨hu, hv, hw⟩ := hedge_at k hk
    have hok := hE_ok (G.edges[k]'hk) (List.getElem_mem hk)
    have ⟨hsux, hsuy⟩ := hshift_site (G.edges[k]'hk).1 (by omega)
    have ⟨hsvx, _⟩ := hshift_site (G.edges[k]'hk).2.1 hok.2.1
    have hlt_x : (shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).1]?.getD 0) <
        shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).2.1]?.getD 0)) ↔
      (G.sites[(G.edges[k]'hk).1]'(by omega)).1 < (G.sites[(G.edges[k]'hk).2.1]'(by omega)).1 := by omega
    have hmx_int : (((if shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).1]?.getD 0) <
          shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).2.1]?.getD 0)
        then shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).1]?.getD 0)
        else shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).2.1]?.getD 0)) + 5 : ℕ) : ℤ) =
        p.center.1 + (C : ℤ) := by
      simp only [p, crossPairOfEdge, List.getElem?_eq_getElem hk,
        List.getElem?_eq_getElem (by omega : (G.edges[k]'hk).1 < G.sites.length),
        List.getElem?_eq_getElem (by omega : (G.edges[k]'hk).2.1 < G.sites.length), Option.getD_some]
      split_ifs <;> omega
    have hmy_int : (shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).1 + 1]?.getD 0) : ℤ) = p.center.2 + (C : ℤ) := by
      simp only [p, crossPairOfEdge, List.getElem?_eq_getElem hk,
        List.getElem?_eq_getElem (by omega : (G.edges[k]'hk).1 < G.sites.length), Option.getD_some]
      exact hsuy
    have hfj := hfind_eq p.center _ _ hmx_int hmy_int E le_rfl
    have hj2_lt : crossFindVG G p.center E < E := hfind_ok k hk (by simpa [List.getElem?_eq_getElem hk] using hk1)
    have ⟨hu2, hv2, hw2⟩ := hedge_at (crossFindVG G p.center E) hj2_lt
    have hok2 := hE_ok (G.edges[crossFindVG G p.center E]'hj2_lt) (List.getElem_mem hj2_lt)
    have ⟨_, hsuy2⟩ := hshift_site (G.edges[crossFindVG G p.center E]'hj2_lt).1 (by omega)
    have ⟨_, hsvy2⟩ := hshift_site (G.edges[crossFindVG G p.center E]'hj2_lt).2.1 hok2.2.1
    have hlt_y : (shiftDecZNat C (xs[5 + 2 * (G.edges[crossFindVG G p.center E]'hj2_lt).1 + 1]?.getD 0) <
        shiftDecZNat C (xs[5 + 2 * (G.edges[crossFindVG G p.center E]'hj2_lt).2.1 + 1]?.getD 0)) ↔
      (G.sites[(G.edges[crossFindVG G p.center E]'hj2_lt).1]'(by omega)).2 <
      (G.sites[(G.edges[crossFindVG G p.center E]'hj2_lt).2.1]'(by omega)).2 := by omega
    have hpW : p.vW = if (G.sites[(G.edges[k]'hk).1]'(by omega)).1 < (G.sites[(G.edges[k]'hk).2.1]'(by omega)).1
        then (G.edges[k]'hk).1 else (G.edges[k]'hk).2.1 := by
      simp [p, crossPairOfEdge, List.getElem?_eq_getElem hk,
        List.getElem?_eq_getElem (by omega : (G.edges[k]'hk).1 < G.sites.length),
        List.getElem?_eq_getElem (by omega : (G.edges[k]'hk).2.1 < G.sites.length)]
    have hpE : p.vE = if (G.sites[(G.edges[k]'hk).1]'(by omega)).1 < (G.sites[(G.edges[k]'hk).2.1]'(by omega)).1
        then (G.edges[k]'hk).2.1 else (G.edges[k]'hk).1 := by
      simp [p, crossPairOfEdge, List.getElem?_eq_getElem hk,
        List.getElem?_eq_getElem (by omega : (G.edges[k]'hk).1 < G.sites.length),
        List.getElem?_eq_getElem (by omega : (G.edges[k]'hk).2.1 < G.sites.length)]
    have hpS : p.vS = if (G.sites[(G.edges[crossFindVG G p.center E]'hj2_lt).1]'(by omega)).2 <
        (G.sites[(G.edges[crossFindVG G p.center E]'hj2_lt).2.1]'(by omega)).2
        then (G.edges[crossFindVG G p.center E]'hj2_lt).1 else (G.edges[crossFindVG G p.center E]'hj2_lt).2.1 := by
      change (if (G.sites[(G.edges[crossFindVG G p.center E]?.getD (0, 0, 0)).1]?.getD (0, 0)).2 <
          (G.sites[(G.edges[crossFindVG G p.center E]?.getD (0, 0, 0)).2.1]?.getD (0, 0)).2
          then (G.edges[crossFindVG G p.center E]?.getD (0, 0, 0)).1
          else (G.edges[crossFindVG G p.center E]?.getD (0, 0, 0)).2.1) = _
      simp [List.getElem?_eq_getElem hj2_lt,
        List.getElem?_eq_getElem (by omega : (G.edges[crossFindVG G p.center E]'hj2_lt).1 < G.sites.length),
        List.getElem?_eq_getElem (by omega : (G.edges[crossFindVG G p.center E]'hj2_lt).2.1 < G.sites.length)]
    have hpN : p.vN = if (G.sites[(G.edges[crossFindVG G p.center E]'hj2_lt).1]'(by omega)).2 <
        (G.sites[(G.edges[crossFindVG G p.center E]'hj2_lt).2.1]'(by omega)).2
        then (G.edges[crossFindVG G p.center E]'hj2_lt).2.1 else (G.edges[crossFindVG G p.center E]'hj2_lt).1 := by
      change (if (G.sites[(G.edges[crossFindVG G p.center E]?.getD (0, 0, 0)).1]?.getD (0, 0)).2 <
          (G.sites[(G.edges[crossFindVG G p.center E]?.getD (0, 0, 0)).2.1]?.getD (0, 0)).2
          then (G.edges[crossFindVG G p.center E]?.getD (0, 0, 0)).2.1
          else (G.edges[crossFindVG G p.center E]?.getD (0, 0, 0)).1) = _
      simp [List.getElem?_eq_getElem hj2_lt,
        List.getElem?_eq_getElem (by omega : (G.edges[crossFindVG G p.center E]'hj2_lt).1 < G.sites.length),
        List.getElem?_eq_getElem (by omega : (G.edges[crossFindVG G p.center E]'hj2_lt).2.1 < G.sites.length)]
    have hpwH : p.wH = (G.edges[k]'hk).2.2 := by simp [p, crossPairOfEdge, List.getElem?_eq_getElem hk]
    have hpwV : p.wV = (G.edges[crossFindVG G p.center E]'hj2_lt).2.2 := by
      change (G.edges[crossFindVG G p.center E]?.getD (0, 0, 0)).2.2 = _
      simp [List.getElem?_eq_getElem hj2_lt]
    have hmx_nat : ((if (G.sites[(G.edges[k]'hk).1]'(by omega)).1 < (G.sites[(G.edges[k]'hk).2.1]'(by omega)).1
        then shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).1]?.getD 0)
        else shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).2.1]?.getD 0)) + 5) = (p.center.1 + (C : ℤ)).toNat := by
      have h1 : (((if (G.sites[(G.edges[k]'hk).1]'(by omega)).1 < (G.sites[(G.edges[k]'hk).2.1]'(by omega)).1
          then shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).1]?.getD 0)
          else shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).2.1]?.getD 0)) + 5 : ℕ) : ℤ) = p.center.1 + (C : ℤ) := by
        simpa only [hlt_x] using hmx_int
      rw [← h1, Int.toNat_natCast]
    have hmy_nat : shiftDecZNat C (xs[5 + 2 * (G.edges[k]'hk).1 + 1]?.getD 0) = (p.center.2 + (C : ℤ)).toNat := by
      rw [← hmy_int, Int.toNat_natCast]
    unfold crossPairRec
    simp only [hu, hv, hw]
    rw [hfj, hu2, hv2, hw2]
    simp only [hlt_x, hlt_y, hpW, hpE, hpS, hpN, hpwH, hpwV, hmx_nat, hmy_nat]
  have hcp_flat : ((List.range E).flatMap fun k =>
      if crossEdgeKind xs C edgeBase k = 1 then crossPairRec xs C edgeBase E k else []) =
      pairs.flatMap fun p =>
        [p.vW, p.vE, p.vS, p.vN, (p.center.1 + (C : ℤ)).toNat, (p.center.2 + (C : ℤ)).toNat, encZ p.wH, encZ p.wV] := by
    dsimp only [pairs, extractCrossPairsG]
    rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro k hk; rw [List.mem_range] at hk
    rw [hkind_eq k hk, List.getElem?_eq_getElem hk, Option.getD_some]
    by_cases hk1 : crossKindG G (G.edges[k]'hk) = 1
    · simp only [hk1, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hcp_rec_eq k hk hk1
    · simp [hk1]
  have hsites_drop : (xs.drop 5).take (2 * G.N) = G.sites.flatMap fun p => [encZ p.1, encZ p.2] := by
    simp only [xs, gridHeisIntToNatList, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  set ys := crossPairFlat xs
  have hys_eq : ys =
      ([G.N, E, encZ G.constShift, encZ G.alpha, encZ G.beta, C, s0, triEdges.length, M] ++
       (G.sites.flatMap fun p => [encZ p.1, encZ p.2]) ++
       (triEdges.flatMap fun e => [e.1, e.2.1, encZ e.2.2])) ++
      (pairs.flatMap fun p =>
        [p.vW, p.vE, p.vS, p.vN, (p.center.1 + (C : ℤ)).toNat, (p.center.2 + (C : ℤ)).toNat, encZ p.wH, encZ p.wV]) := by
    unfold ys crossPairFlat
    rw [if_pos (by omega : 5 ≤ xs.length)]
    rw [hxs0, hxs1, if_pos hxs_len]
    dsimp only [edgeBase] at hokEdges hokMatch hnTri_eq hM_eq hW_eq htri_flat hcp_flat
    dsimp only
    rw [hokEdges, hokMatch, hnTri_eq, hM_eq, if_pos ⟨rfl, rfl, hcnt⟩]
    rw [hxs2, hxs3, hxs4, hW_eq, hsites_drop, htri_flat, hcp_flat]
  set cpBase := 9 + 2 * G.N + 3 * triEdges.length
  have hflT_len : (triEdges.flatMap fun e => [e.1, e.2.1, encZ e.2.2]).length = 3 * triEdges.length := by
    rw [List.length_flatMap]; simp [mul_comm]
  have hflP_len : (pairs.flatMap fun p =>
      [p.vW, p.vE, p.vS, p.vN, (p.center.1 + (C : ℤ)).toNat, (p.center.2 + (C : ℤ)).toNat, encZ p.wH, encZ p.wV]).length = 8 * M := by
    rw [List.length_flatMap]; simp [M, mul_comm]
  have hpref_y_len : ([G.N, E, encZ G.constShift, encZ G.alpha, encZ G.beta, C, s0, triEdges.length, M] ++
      (G.sites.flatMap fun p => [encZ p.1, encZ p.2]) ++
      (triEdges.flatMap fun e => [e.1, e.2.1, encZ e.2.2])).length = cpBase := by
    simp [hflS_len, hflT_len, cpBase]; omega
  have hys_len : ys.length = cpBase + 8 * M := by
    rw [hys_eq, List.length_append, hpref_y_len, hflP_len]
  have hy_hdr : ys[0]?.getD 0 = G.N ∧ ys[2]?.getD 0 = encZ G.constShift ∧ ys[3]?.getD 0 = encZ G.alpha ∧
      ys[4]?.getD 0 = encZ G.beta ∧ ys[5]?.getD 0 = C ∧ ys[6]?.getD 0 = s0 ∧
      ys[7]?.getD 0 = triEdges.length ∧ ys[8]?.getD 0 = M := by
    rw [hys_eq]; refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hytri_at : ∀ k (hk : k < triEdges.length),
      ys[9 + 2 * G.N + 3 * k]?.getD 0 = (triEdges[k]'hk).1 ∧
      ys[9 + 2 * G.N + 3 * k + 1]?.getD 0 = (triEdges[k]'hk).2.1 ∧
      ys[9 + 2 * G.N + 3 * k + 2]?.getD 0 = encZ (triEdges[k]'hk).2.2 := by
    intro k hk
    have hgen : ∀ (l : List (ℕ × ℕ × ℤ)) (i : ℕ) (hi : i < l.length) (o : ℕ) (ho : o < 3),
        (l.flatMap fun e => [e.1, e.2.1, encZ e.2.2])[3 * i + o]? =
        some ([l[i].1, l[i].2.1, encZ l[i].2.2][o]'(by simp; omega)) := by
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
          rw [show 3 * (i' + 1) + o - ([e.1, e.2.1, encZ e.2.2] : List ℕ).length = 3 * i' + o by simp; omega]
          simpa using ih i' (by simpa using hi) o ho
    have h92 : ([G.N, E, encZ G.constShift, encZ G.alpha, encZ G.beta, C, s0, triEdges.length, M] ++
        (G.sites.flatMap fun p => [encZ p.1, encZ p.2])).length = 9 + 2 * G.N := by
      simp [hflS_len]; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hys_eq, List.getElem?_append_left (by rw [hpref_y_len]; dsimp only [cpBase]; omega),
          List.getElem?_append_right (by rw [h92]; omega), h92]
      simpa [show 9 + 2 * G.N + 3 * k - (9 + 2 * G.N) = 3 * k + 0 by omega] using
        congrArg (fun o => o.getD 0) (hgen triEdges k hk 0 (by decide))
    · rw [hys_eq, List.getElem?_append_left (by rw [hpref_y_len]; dsimp only [cpBase]; omega),
          List.getElem?_append_right (by rw [h92]; omega), h92]
      simpa [show 9 + 2 * G.N + 3 * k + 1 - (9 + 2 * G.N) = 3 * k + 1 by omega] using
        congrArg (fun o => o.getD 0) (hgen triEdges k hk 1 (by decide))
    · rw [hys_eq, List.getElem?_append_left (by rw [hpref_y_len]; dsimp only [cpBase]; omega),
          List.getElem?_append_right (by rw [h92]; omega), h92]
      simpa [show 9 + 2 * G.N + 3 * k + 2 - (9 + 2 * G.N) = 3 * k + 2 by omega] using
        congrArg (fun o => o.getD 0) (hgen triEdges k hk 2 (by decide))
  have hycp_at : ∀ k (hk : k < M) (o : ℕ) (ho : o < 8),
      let p := pairs[k]'hk
      ys[cpBase + 8 * k + o]?.getD 0 =
      [p.vW, p.vE, p.vS, p.vN, (p.center.1 + (C : ℤ)).toNat, (p.center.2 + (C : ℤ)).toNat, encZ p.wH, encZ p.wV][o]'(by simp; omega) := by
    intro k hk o ho
    have hgen : ∀ (l : List CrossPairS) (i : ℕ) (hi : i < l.length) (o : ℕ) (ho : o < 8),
        (l.flatMap fun p => [p.vW, p.vE, p.vS, p.vN, (p.center.1 + (C : ℤ)).toNat, (p.center.2 + (C : ℤ)).toNat, encZ p.wH, encZ p.wV])[8 * i + o]? =
        some ([l[i].vW, l[i].vE, l[i].vS, l[i].vN, (l[i].center.1 + (C : ℤ)).toNat, (l[i].center.2 + (C : ℤ)).toNat, encZ l[i].wH, encZ l[i].wV][o]'(by simp; omega)) := by
      intro l; induction l with
      | nil => intro i hi; simp at hi
      | cons p tl ih =>
        intro i hi o ho; cases i with
        | zero =>
          simp only [List.flatMap_cons, mul_zero, zero_add]
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]; rfl
        | succ i' =>
          simp only [List.flatMap_cons]
          rw [List.getElem?_append_right (by simp; omega)]
          simp only [List.length_cons, List.length_nil]
          rw [show 8 * (i' + 1) + o - 8 = 8 * i' + o by omega]
          simpa using ih i' (by simpa using hi) o ho
    rw [hys_eq, List.getElem?_append_right (by rw [hpref_y_len]; omega), hpref_y_len,
        show cpBase + 8 * k + o - cpBase = 8 * k + o by omega]
    exact congrArg (fun x => x.getD 0) (hgen pairs k hk o ho)
  have hshift_sum_eq : crossShiftSum ys cpBase M =
      (pairs.map fun p => 6 * (p.wH.natAbs * p.wH.natAbs + p.wV.natAbs * p.wV.natAbs + 2)).sum := by
    have hgen : ∀ n (hn : n ≤ M),
        crossShiftSum ys cpBase n =
        ((pairs.take n).map fun p => 6 * (p.wH.natAbs * p.wH.natAbs + p.wV.natAbs * p.wV.natAbs + 2)).sum := by
      intro n; induction n with
      | zero => intro _; simp [crossShiftSum]
      | succ k ih =>
        intro hk
        dsimp only [crossShiftSum]
        rw [ih (by omega), hycp_at k (by omega) 6 (by decide), hycp_at k (by omega) 7 (by decide),
          List.take_succ_eq_append_getElem (by omega), List.map_append, List.sum_append]
        simp [encZ_div2]
    simpa [M] using hgen M le_rfl
  have hcenter_ge : ∀ p ∈ pairs, 0 ≤ p.center.1 + (C : ℤ) ∧ 0 ≤ p.center.2 + (C : ℤ) := by
    intro p hp
    have hokp := hpairs_ok p hp
    have hcw := hC_ge_site p.vW hokp.2.1
    have hpw := hokp.2.2.2.2.2.2.2.1
    simp only [List.getElem?_eq_getElem (by omega : p.vW < G.sites.length), Option.getD_some] at hpw
    have hx := congrArg Prod.fst hpw; have hy := congrArg Prod.snd hpw
    simp only [ptAdd, cW] at hx hy
    omega
  have hemit_off : ∀ (p : CrossPairS) (_ : p ∈ pairs) (offs : List (ℕ × ℕ)) (pts : List Point)
      (hlen : offs.length = pts.length),
      (∀ i (hi : i < pts.length), ((offs[i]'(by omega)).1 : ℤ) = (pts[i]'hi).1 + 5 ∧
                                   ((offs[i]'(by omega)).2 : ℤ) = (pts[i]'hi).2 + 5) →
      emitOffPts (C + 5) (p.center.1 + (C : ℤ)).toNat (p.center.2 + (C : ℤ)).toNat offs =
      (pts.map (ptAdd p.center)).flatMap fun q => [encZ q.1, encZ q.2] := by
    intro p hp offs pts hlen hcor
    have ⟨hcx, hcy⟩ := hcenter_ge p hp
    induction offs generalizing pts with
    | nil => cases pts with | nil => rfl | cons _ _ => simp at hlen
    | cons o otl ih =>
      cases pts with
      | nil => simp at hlen
      | cons q qtl =>
        have ⟨h0x, h0y⟩ := hcor 0 (by simp)
        simp only [List.getElem_cons_zero] at h0x h0y
        simp only [emitOffPts, List.flatMap_cons, List.map_cons]
        rw [encZSubNat_eq, encZSubNat_eq]
        have hx : (((p.center.1 + (C : ℤ)).toNat + o.1 : ℕ) : ℤ) - ((C + 5 : ℕ) : ℤ) = (ptAdd p.center q).1 := by
          rw [Nat.cast_add, Nat.cast_add, Int.toNat_of_nonneg hcx]; simp only [ptAdd]; omega
        have hy : (((p.center.2 + (C : ℤ)).toNat + o.2 : ℕ) : ℤ) - ((C + 5 : ℕ) : ℤ) = (ptAdd p.center q).2 := by
          rw [Nat.cast_add, Nat.cast_add, Int.toNat_of_nonneg hcy]; simp only [ptAdd]; omega
        rw [hx, hy]
        exact congrArg ([encZ (ptAdd p.center q).1, encZ (ptAdd p.center q).2] ++ ·)
          (ih qtl (by simpa using hlen) (fun i hi => by
            have h := hcor (i + 1) (by simpa using hi)
            exact ⟨h.1, h.2⟩))
  have horient_eq : ∀ (p : CrossPairS) (hp : p ∈ pairs) (u v : ℕ) (w : ℤ)
      (offs : List (ℕ × ℕ)) (pts : List Point) (hlen : offs.length = pts.length),
      (∀ i (hi : i < pts.length), ((offs[i]'(by omega)).1 : ℤ) = (pts[i]'hi).1 + 5 ∧
                                   ((offs[i]'(by omega)).2 : ℤ) = (pts[i]'hi).2 + 5) →
      orientOffItem u v (encZ w) (C + 5) (p.center.1 + (C : ℤ)).toNat (p.center.2 + (C : ℤ)).toNat offs =
      let it := orientPathItem u v w (pts.map (ptAdd p.center))
      [it.1.1, it.1.2.1, encZ it.1.2.2, it.2.length] ++ (it.2.flatMap fun q => [encZ q.1, encZ q.2]) := by
    intro p hp u v w offs pts hlen hcor
    unfold orientOffItem orientPathItem
    split_ifs with hlt
    · simp only [hlen, List.length_map, hemit_off p hp offs pts hlen hcor]
    · have hrev_len : offs.reverse.length = pts.reverse.length := by simp [hlen]
      have hrev_cor : ∀ i (hi : i < pts.reverse.length),
          ((offs.reverse[i]'(by omega)).1 : ℤ) = (pts.reverse[i]'hi).1 + 5 ∧
          ((offs.reverse[i]'(by omega)).2 : ℤ) = (pts.reverse[i]'hi).2 + 5 := by
        intro i hi
        have hi_pts : i < pts.length := by simpa using hi
        rw [List.getElem_reverse, List.getElem_reverse]
        have hidx : offs.length - 1 - i = pts.length - 1 - i := by omega
        have heq_o : offs[offs.length - 1 - i]'(by omega) = offs[pts.length - 1 - i]'(by omega) := by congr 1
        rw [heq_o]; exact hcor (pts.length - 1 - i) (by omega)
      dsimp only
      rw [← List.map_reverse, hemit_off p hp offs.reverse pts.reverse hrev_len hrev_cor]
      simp [hlen]
  change crossEmitFlat ys = gridPathIntToNatList (crossingStepStruct G)
  unfold crossEmitFlat
  rw [if_pos (by omega : 9 ≤ ys.length)]
  rw [hy_hdr.1, hy_hdr.2.2.2.2.1, hy_hdr.2.2.2.2.2.1, hy_hdr.2.2.2.2.2.2.1, hy_hdr.2.2.2.2.2.2.2,
      if_pos hys_len]
  rw [hy_hdr.2.1, hy_hdr.2.2.1, hy_hdr.2.2.2.1, hshift_sum_eq]
  have hecs : encZAddNat (encZScaleNat 4 (encZ G.constShift))
      (2 * (6 * (s0 * s0 * M) + (pairs.map fun p => 6 * (p.wH.natAbs * p.wH.natAbs + p.wV.natAbs * p.wV.natAbs + 2)).sum)) =
      encZ (crossingStepStruct G).constShift := by
    rw [encZScaleNat_encZ, ← encZ_ofNat, encZAddNat_encZ]; rfl
  have healpha : encZAddNat (encZScaleNat 4 (encZ G.alpha)) 2 = encZ (crossingStepStruct G).alpha := by
    rw [encZScaleNat_encZ, show (2 : ℕ) = encZ 1 by rfl, encZAddNat_encZ]; rfl
  have hebeta : encZAddNat (encZScaleNat 4 (encZ G.beta)) 3 = encZ (crossingStepStruct G).beta := by
    rw [encZScaleNat_encZ, show (3 : ℕ) = encZ (-1) by rfl, encZAddNat_encZ]
    exact congrArg encZ (by dsimp only [crossingStepStruct]; omega)
  have hys_drop : (ys.drop 9).take (2 * G.N) = G.sites.flatMap fun p => [encZ p.1, encZ p.2] := by
    rw [hys_eq]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hnew_sites : ((List.range M).flatMap fun k =>
      emitOffPts (C + 5) (ys[cpBase + 8 * k + 4]?.getD 0) (ys[cpBase + 8 * k + 5]?.getD 0) [(4, 6), (5, 5)]) =
      (pairs.flatMap fun p => [ptAdd p.center cA, ptAdd p.center cB]).flatMap fun q => [encZ q.1, encZ q.2] := by
    have hgen : ∀ n (hn : n ≤ M),
        ((List.range n).flatMap fun k =>
          emitOffPts (C + 5) (ys[cpBase + 8 * k + 4]?.getD 0) (ys[cpBase + 8 * k + 5]?.getD 0) [(4, 6), (5, 5)]) =
        ((pairs.take n).flatMap fun p => [ptAdd p.center cA, ptAdd p.center cB]).flatMap fun q => [encZ q.1, encZ q.2] := by
      intro n; induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.flatMap_append, ih (by omega),
          List.take_succ_eq_append_getElem (by omega), List.flatMap_append, List.flatMap_append]
        congr 1
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hycp_at k (by omega) 4 (by decide), hycp_at k (by omega) 5 (by decide)]
        exact hemit_off (pairs[k]'(by omega)) (List.getElem_mem _) [(4, 6), (5, 5)] [cA, cB] rfl
          (fun i hi => by simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp [cA, cB])
    simpa [M] using hgen M le_rfl
  have htri_items : ((List.range triEdges.length).flatMap fun k =>
      [ys[9 + 2 * G.N + 3 * k]?.getD 0, ys[9 + 2 * G.N + 3 * k + 1]?.getD 0,
       encZScaleNat 4 (ys[9 + 2 * G.N + 3 * k + 2]?.getD 0), 0]) =
      ((triEdges.map fun e => ((e.1, e.2.1, 4 * e.2.2), ([] : List Point))).flatMap fun it =>
        [it.1.1, it.1.2.1, encZ it.1.2.2, it.2.length] ++ (it.2.flatMap fun p => [encZ p.1, encZ p.2])) := by
    have hgen : ∀ n (hn : n ≤ triEdges.length),
        ((List.range n).flatMap fun k =>
          [ys[9 + 2 * G.N + 3 * k]?.getD 0, ys[9 + 2 * G.N + 3 * k + 1]?.getD 0,
           encZScaleNat 4 (ys[9 + 2 * G.N + 3 * k + 2]?.getD 0), 0]) =
        (((triEdges.take n).map fun e => ((e.1, e.2.1, 4 * e.2.2), ([] : List Point))).flatMap fun it =>
          [it.1.1, it.1.2.1, encZ it.1.2.2, it.2.length] ++ (it.2.flatMap fun p => [encZ p.1, encZ p.2])) := by
      intro n; induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.flatMap_append, ih (by omega),
          List.take_succ_eq_append_getElem (by omega), List.map_append, List.flatMap_append]
        congr 1
        have ⟨h0, h1, h2⟩ := hytri_at k (by omega)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
          h0, h1, h2, encZScaleNat_encZ, List.length_nil]
        rfl
    simpa using hgen triEdges.length le_rfl
  have hcp_items : ((List.range M).flatMap fun k =>
      let b := cpBase + 8 * k
      crossEmitOne G.N s0 (C + 5) (ys[b]?.getD 0) (ys[b + 1]?.getD 0) (ys[b + 2]?.getD 0) (ys[b + 3]?.getD 0)
        (ys[b + 4]?.getD 0) (ys[b + 5]?.getD 0) (ys[b + 6]?.getD 0) (ys[b + 7]?.getD 0) k) =
      (((List.range M).flatMap fun k => match pairs[k]? with | some p => crossEmitOneStruct G.N s0 p k | none => []).flatMap fun it =>
        [it.1.1, it.1.2.1, encZ it.1.2.2, it.2.length] ++ (it.2.flatMap fun p => [encZ p.1, encZ p.2])) := by
    rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro k hk; rw [List.mem_range] at hk
    have hp_mem : pairs[k]'hk ∈ pairs := List.getElem_mem hk
    simp only [List.getElem?_eq_getElem hk]
    have h0 := hycp_at k hk 0 (by decide); simp only [add_zero, List.getElem_cons_zero] at h0
    have h1 := hycp_at k hk 1 (by decide); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
    have h2 := hycp_at k hk 2 (by decide); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
    have h3 := hycp_at k hk 3 (by decide); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h3
    have h4 := hycp_at k hk 4 (by decide); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h4
    have h5 := hycp_at k hk 5 (by decide); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h5
    have h6 := hycp_at k hk 6 (by decide); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h6
    have h7 := hycp_at k hk 7 (by decide); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h7
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    dsimp only [crossEmitOne, crossEmitPart1, crossEmitPart2, crossEmitOneStruct]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_nil, List.length_map]
    rw [show (4 * (s0 * s0) : ℕ) = encZ ((2 * (s0 * s0) : ℕ) : ℤ) by rw [encZ_ofNat]; ring,
        show (8 * s0 : ℕ) = encZ ((4 * s0 : ℕ) : ℤ) by rw [encZ_ofNat]; ring,
        encZScaleNat_encZ, encZScaleNat_encZ, encZMulNat_eq_encZ, decZ_encZ, decZ_encZ,
        encZScaleNat_encZ, show (8 : ℕ) = encZ 4 by rfl,
        encZScaleNat_encZ, encZNegNat_encZ, encZScaleNat_encZ, encZNegNat_encZ]
    rw [hemit_off _ hp_mem cbWA_off cbWA rfl (fun i hi => by simp only [cbWA, List.length_cons, List.length_nil] at hi; interval_cases i <;> exact ⟨rfl, rfl⟩),
        hemit_off _ hp_mem cbNA_off cbNA rfl (fun i hi => by simp only [cbNA, List.length_cons, List.length_nil] at hi; interval_cases i <;> exact ⟨rfl, rfl⟩),
        hemit_off _ hp_mem cbSB_off cbSB rfl (fun i hi => by simp only [cbSB, List.length_cons, List.length_nil] at hi; interval_cases i <;> exact ⟨rfl, rfl⟩),
        hemit_off _ hp_mem cbEB_off cbEB rfl (fun i hi => by simp only [cbEB, List.length_cons, List.length_nil] at hi; interval_cases i <;> exact ⟨rfl, rfl⟩),
        horient_eq _ hp_mem _ _ _ cbWN_off cbWN rfl (fun i hi => by simp only [cbWN, List.length_cons, List.length_nil] at hi; interval_cases i <;> exact ⟨rfl, rfl⟩),
        horient_eq _ hp_mem _ _ _ cbSE_off cbSE rfl (fun i hi => by simp only [cbSE, List.length_cons, List.length_nil] at hi; interval_cases i <;> exact ⟨rfl, rfl⟩),
        horient_eq _ hp_mem _ _ _ cbWS_off cbWS rfl (fun i hi => by simp only [cbWS, List.length_cons, List.length_nil] at hi; interval_cases i <;> exact ⟨rfl, rfl⟩),
        horient_eq _ hp_mem _ _ _ cbNE_off cbNE rfl (fun i hi => by simp only [cbNE, List.length_cons, List.length_nil] at hi; interval_cases i <;> exact ⟨rfl, rfl⟩)]
    simp only [cbWA, cbNA, cbSB, cbEB, List.length_cons, List.length_nil, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  have hitems_len : (crossingStepStruct G).items.length = triEdges.length + 9 * M := by
    dsimp only [crossingStepStruct]
    rw [List.length_append, List.length_map, List.length_flatMap]
    have hsum9 : ((List.range M).map fun k =>
        (match pairs[k]? with | some p => crossEmitOneStruct G.N s0 p k | none => []).length).sum = 9 * M := by
      have hgen : ∀ n (hn : n ≤ M),
          ((List.range n).map fun k =>
            (match pairs[k]? with | some p => crossEmitOneStruct G.N s0 p k | none => []).length).sum = 9 * n := by
        intro n; induction n with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
          simp [List.getElem?_eq_getElem (by omega : k < M), crossEmitOneStruct]; omega
      exact hgen M le_rfl
    exact congrArg (triEdges.length + ·) hsum9
  dsimp only
  rw [hecs, healpha, hebeta, hys_drop, hnew_sites, htri_items, hcp_items]
  simp only [gridPathIntToNatList]
  rw [hitems_len]
  simp only [crossingStepStruct, List.flatMap_append, List.append_assoc]
  rfl

set_option maxHeartbeats 1600000 in
/-- **Geometry & `PathInv 10` Specification for `crossingStepStruct`**. -/
lemma crossingStepStruct_geom (G : GridHeisInt) (cs : List Point)
    (hinv : G.CrossingInv cs) :
    let P := crossingStepStruct G
    P.PathInv 10 ∧
    (∀ it ∈ P.items, ∀ p q : Point, isChainStep p q (P.itemChain it) → triAdj p q) ∧
    P.N ≤ G.N + G.edges.length ∧
    P.items.length ≤ 5 * G.edges.length := by
  intro P
  obtain ⟨hpairs_len, hcnt, hcenters_nd, hpairs_ok, _, _⟩ := crossingStepStruct_pairs_spec G cs hinv
  obtain ⟨hwf, _, hedges_cls, _, hbox_emp⟩ := hinv
  obtain ⟨hS_len, hS_nd, hE_ok, hE_nd⟩ := hwf
  set triEdges := G.edges.filter fun e => crossKindG G e == 0
  set pairs := extractCrossPairsG G
  set M := pairs.length
  set s0 := dimerS0 M (dimerW G.constShift G.edges)
  have hcert := crossBox_cert
  have hbox_all : ∀ d ∈ cbAllPts, -5 ≤ d.1 ∧ d.1 ≤ 5 ∧ -5 ≤ d.2 ∧ d.2 ≤ 5 := fun d hd => by
    have := List.all_eq_true.mp hcert.2.2.2.2.2.2.2.2.2.2 d hd; simpa [inBox5Bool] using this
  have hboxA : -5 ≤ cA.1 ∧ cA.1 ≤ 5 ∧ -5 ≤ cA.2 ∧ cA.2 ≤ 5 := by decide
  have hboxB : -5 ≤ cB.1 ∧ cB.1 ≤ 5 ∧ -5 ≤ cB.2 ∧ cB.2 ≤ 5 := by decide
  have hboxW : -5 ≤ cW.1 ∧ cW.1 ≤ 5 ∧ -5 ≤ cW.2 ∧ cW.2 ≤ 5 := by decide
  have hboxE : -5 ≤ cE.1 ∧ cE.1 ≤ 5 ∧ -5 ≤ cE.2 ∧ cE.2 ≤ 5 := by decide
  have hboxS : -5 ≤ cS.1 ∧ cS.1 ≤ 5 ∧ -5 ≤ cS.2 ∧ cS.2 ≤ 5 := by decide
  have hboxN : -5 ≤ cN.1 ∧ cN.1 ≤ 5 ∧ -5 ≤ cN.2 ∧ cN.2 ≤ 5 := by decide
  have hs0_pos : 0 < s0 := by have := (dimerS0_ge_bound M (dimerW G.constShift G.edges)).2.1; omega
  have hbox_sep : ∀ {p1 p2 : CrossPairS}, p1 ∈ pairs → p2 ∈ pairs →
      ∀ {d1 d2 : Point},
        (-5 ≤ d1.1 ∧ d1.1 ≤ 5 ∧ -5 ≤ d1.2 ∧ d1.2 ≤ 5) →
        (-5 ≤ d2.1 ∧ d2.1 ≤ 5 ∧ -5 ≤ d2.2 ∧ d2.2 ≤ 5) →
        ptAdd p1.center d1 = ptAdd p2.center d2 → p1.center = p2.center ∧ d1 = d2 := by
    intro p1 p2 hp1 hp2 d1 d2 hd1 hd2 heq
    obtain ⟨c1, _, hc1⟩ := (hpairs_ok p1 hp1).1
    obtain ⟨c2, _, hc2⟩ := (hpairs_ok p2 hp2).1
    rw [hc1, hc2] at heq ⊢
    have h := box13_disjoint c1 c2 d1 d2 hd1 hd2 heq
    exact ⟨congrArg (ptScale 13) h.1, h.2⟩
  have hP_slen : P.sites.length = P.N := by
    dsimp only [P, crossingStepStruct]
    rw [List.length_append, hS_len, List.length_flatMap]; simp [M, mul_comm]
  have hP_snd : P.sites.Nodup := by
    dsimp only [P, crossingStepStruct]
    rw [List.nodup_append]
    refine ⟨hS_nd, ?_, ?_⟩
    · have hgen : ∀ l : List CrossPairS, (∀ p ∈ l, p ∈ pairs) → (l.map CrossPairS.center).Nodup →
          (l.flatMap fun p => [ptAdd p.center cA, ptAdd p.center cB]).Nodup := by
        intro l hl hnd; induction l with
        | nil => simp
        | cons p tl ih =>
          rcases List.nodup_cons.mp hnd with ⟨hp_not, htl_nd⟩
          have hp_mem : p ∈ pairs := hl p (List.mem_cons_self ..)
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
          refine ⟨?_, ?_, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) htl_nd⟩
          · intro hmem
            rcases List.mem_cons.mp hmem with hAB | htl
            · exact absurd (hbox_sep hp_mem hp_mem hboxA hboxB hAB).2 (by decide)
            · rcases List.mem_flatMap.mp htl with ⟨q, hq, hqm⟩
              have hq_mem : q ∈ pairs := hl q (List.mem_cons_of_mem _ hq)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
              rcases hqm with hA | hB
              · exact hp_not (List.mem_map.mpr ⟨q, hq, (hbox_sep hp_mem hq_mem hboxA hboxA hA).1.symm⟩)
              · exact absurd (hbox_sep hp_mem hq_mem hboxA hboxB hB).2 (by decide)
          · intro htl
            rcases List.mem_flatMap.mp htl with ⟨q, hq, hqm⟩
            have hq_mem : q ∈ pairs := hl q (List.mem_cons_of_mem _ hq)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
            rcases hqm with hA | hB
            · exact absurd (hbox_sep hp_mem hq_mem hboxB hboxA hA).2 (by decide)
            · exact hp_not (List.mem_map.mpr ⟨q, hq, (hbox_sep hp_mem hq_mem hboxB hboxB hB).1.symm⟩)
      exact hgen pairs (fun _ h => h) hcenters_nd
    · intro q hq1 r hr2 hqr; subst hqr
      rcases List.mem_flatMap.mp hr2 with ⟨p, hp, hpm⟩
      obtain ⟨c, hc, hce⟩ := (hpairs_ok p hp).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with rfl | rfl <;> rw [hce] at hq1
      · exact hbox_emp c hc cA hboxA (by decide) (by decide) (by decide) (by decide) hq1
      · exact hbox_emp c hc cB hboxB (by decide) (by decide) (by decide) (by decide) hq1
  have hPs_orig : ∀ u < G.N, P.sites[u]?.getD (0, 0) = G.sites[u]?.getD (0, 0) := by
    intro u hu; dsimp only [P, crossingStepStruct]
    rw [List.getElem?_append_left (by omega)]
  have hPs_dimer : ∀ k (hk : k < M),
      P.sites[G.N + 2 * k]?.getD (0, 0) = ptAdd (pairs[k]'hk).center cA ∧
      P.sites[G.N + 2 * k + 1]?.getD (0, 0) = ptAdd (pairs[k]'hk).center cB := by
    intro k hk
    have hgen : ∀ (l : List CrossPairS) (i : ℕ) (hi : i < l.length),
        (l.flatMap fun p => [ptAdd p.center cA, ptAdd p.center cB])[2 * i]? = some (ptAdd (l[i]'hi).center cA) ∧
        (l.flatMap fun p => [ptAdd p.center cA, ptAdd p.center cB])[2 * i + 1]? = some (ptAdd (l[i]'hi).center cB) := by
      intro l; induction l with
      | nil => intro i hi; simp at hi
      | cons p tl ih =>
        intro i hi; cases i with
        | zero => simp [List.flatMap_cons]
        | succ i' =>
          simp only [List.flatMap_cons, List.getElem_cons_succ]
          rw [show 2 * (i' + 1) = 2 + 2 * i' by omega, show 2 + 2 * i' + 1 = 2 + (2 * i' + 1) by omega,
              List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
          simpa using ih i' (by simpa using hi)
    have ⟨ha, hb⟩ := hgen pairs k hk
    constructor
    · dsimp only [P, crossingStepStruct]; rw [List.getElem?_append_right (by omega), hS_len, show G.N + 2 * k - G.N = 2 * k by omega, ha]; rfl
    · dsimp only [P, crossingStepStruct]; rw [List.getElem?_append_right (by omega), hS_len, show G.N + 2 * k + 1 - G.N = 2 * k + 1 by omega, hb]; rfl
  have hpair_ne : ∀ p ∈ pairs, p.vW ≠ p.vN ∧ p.vW ≠ p.vS ∧ p.vW ≠ p.vE ∧ p.vN ≠ p.vS ∧ p.vN ≠ p.vE ∧ p.vS ≠ p.vE := by
    intro p hp
    have hok := hpairs_ok p hp
    have hne : ∀ (u v : ℕ) (d1 d2 : Point), G.sites[u]?.getD (0, 0) = ptAdd p.center d1 →
        G.sites[v]?.getD (0, 0) = ptAdd p.center d2 → d1 ≠ d2 → u ≠ v := fun u v d1 d2 h1 h2 hd huv => by
      subst huv
      have heq := h1.symm.trans h2
      have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
      simp only [ptAdd] at hx hy; exact hd (Prod.ext (by omega) (by omega))
    exact ⟨hne _ _ cW cN hok.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2 (by decide),
           hne _ _ cW cS hok.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.1 (by decide),
           hne _ _ cW cE hok.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.1 (by decide),
           hne _ _ cN cS hok.2.2.2.2.2.2.2.2.2.2 hok.2.2.2.2.2.2.2.2.2.1 (by decide),
           hne _ _ cN cE hok.2.2.2.2.2.2.2.2.2.2 hok.2.2.2.2.2.2.2.2.1 (by decide),
           hne _ _ cS cE hok.2.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.1 (by decide)⟩
  have horient_ok : ∀ {u v : ℕ} {w : ℤ} {pts : List Point},
      u ≠ v → u < P.N → v < P.N → w ≠ 0 → Even pts.length → pts.length ≤ 10 →
      let it := orientPathItem u v w pts
      it.1.1 < it.1.2.1 ∧ it.1.2.1 < P.N ∧ it.1.2.2 ≠ 0 ∧ Even it.2.length ∧ it.2.length ≤ 10 := by
    intro u v w pts hne hu hv hw hev hlen
    dsimp only; unfold orientPathItem; split_ifs with hlt <;> dsimp only
    · exact ⟨hlt, hv, hw, hev, hlen⟩
    · exact ⟨by clear * - hne hlt; omega, hu, hw, by simpa using hev, by simpa using hlen⟩
  have hPN : P.N = G.N + 2 * M := rfl
  have h4s0_ne : ((4 * s0 : ℕ) : ℤ) ≠ 0 := by omega
  have hitems_ok : ∀ it ∈ P.items,
      it.1.1 < it.1.2.1 ∧ it.1.2.1 < P.N ∧ it.1.2.2 ≠ 0 ∧ Even it.2.length ∧ it.2.length ≤ 10 := by
    intro it hit
    dsimp only [P, crossingStepStruct] at hit
    rcases List.mem_append.mp hit with htri | hcp
    · rcases List.mem_map.mp htri with ⟨e, he, rfl⟩
      have heG : e ∈ G.edges := (List.mem_filter.mp he).1
      obtain ⟨he1, he2, hew⟩ := hE_ok e heG
      dsimp only
      exact ⟨he1, by rw [hPN]; clear * - he2; omega, by clear * - hew; omega, ⟨0, rfl⟩, by simp⟩
    · rcases List.mem_flatMap.mp hcp with ⟨k, hk, hitk⟩
      rw [List.mem_range] at hk
      have hkM : k < M := hk
      simp only [List.getElem?_eq_getElem hk] at hitk
      set p := pairs[k]'hk
      have hp_mem : p ∈ pairs := List.getElem_mem (l := pairs) hk
      obtain ⟨_, hpW, hpE, hpS, hpN, hpwH, hpwV, _⟩ := hpairs_ok p hp_mem
      have hne := hpair_ne p hp_mem
      dsimp only [crossEmitOneStruct] at hitk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hitk
      rcases hitk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try dsimp only
      · exact ⟨by omega, by rw [hPN]; clear * - hkM; omega,
          by have hpos : 0 < s0 * s0 := Nat.mul_pos hs0_pos hs0_pos
             exact_mod_cast (show 2 * (s0 * s0) ≠ 0 by clear * - hpos; omega), ⟨0, rfl⟩, by simp⟩
      · exact ⟨by clear * - hpW; omega, by rw [hPN]; clear * - hkM; omega,
          mul_ne_zero h4s0_ne hpwH, ⟨2, by simp [cbWA]⟩, by simp [cbWA]⟩
      · exact ⟨by clear * - hpN; omega, by rw [hPN]; clear * - hkM; omega,
          mul_ne_zero h4s0_ne hpwV, ⟨2, by simp [cbNA]⟩, by simp [cbNA]⟩
      · exact ⟨by clear * - hpS; omega, by rw [hPN]; clear * - hkM; omega,
          h4s0_ne, ⟨2, by simp [cbSB]⟩, by simp [cbSB]⟩
      · exact ⟨by clear * - hpE; omega, by rw [hPN]; clear * - hkM; omega,
          h4s0_ne, ⟨2, by simp [cbEB]⟩, by simp [cbEB]⟩
      · exact horient_ok hne.1 (by rw [hPN]; clear * - hpW; omega) (by rw [hPN]; clear * - hpN; omega)
          (by have := mul_ne_zero hpwH hpwV; omega) ⟨5, by simp [cbWN]⟩ (by simp [cbWN])
      · exact horient_ok hne.2.2.2.2.2 (by rw [hPN]; clear * - hpS; omega) (by rw [hPN]; clear * - hpE; omega)
          (by decide) ⟨5, by simp [cbSE]⟩ (by simp [cbSE])
      · exact horient_ok hne.2.1 (by rw [hPN]; clear * - hpW; omega) (by rw [hPN]; clear * - hpS; omega)
          (by clear * - hpwH; omega) ⟨2, by simp [cbWS]⟩ (by simp [cbWS])
      · exact horient_ok hne.2.2.2.2.1 (by rw [hPN]; clear * - hpN; omega) (by rw [hPN]; clear * - hpE; omega)
          (by clear * - hpwV; omega) ⟨2, by simp [cbNE]⟩ (by simp [cbNE])
  have hedges_nd : (P.items.map fun it => (it.1.1, it.1.2.1)).Nodup := by
    let pairOf : ((ℕ × ℕ × ℤ) × List Point) → ℕ × ℕ := fun it => (it.1.1, it.1.2.1)
    let triUV := triEdges.map fun e => (e.1, e.2.1)
    let cpUV := (List.range M).flatMap fun k =>
      match pairs[k]? with
      | some p => (crossEmitOneStruct G.N s0 p k).map pairOf
      | none => []
    have hmap_eq : (P.items.map pairOf) = triUV ++ cpUV := by
      dsimp only [P, crossingStepStruct, triUV, cpUV, pairOf]
      rw [List.map_append, List.map_map, List.map_flatMap]
      congr 1; apply List.flatMap_congr; intro k hk
      rw [List.mem_range] at hk
      change (match pairs[k]? with | some p => crossEmitOneStruct G.N s0 p k | none => []).map
          (fun it : (ℕ × ℕ × ℤ) × List Point => (it.1.1, it.1.2.1)) = _
      rw [List.getElem?_eq_getElem hk]
    rw [hmap_eq, List.nodup_append]
    have horient_ends : ∀ {u v : ℕ} {w : ℤ} {pts : List Point},
        ((orientPathItem u v w pts).1.1 = u ∧ (orientPathItem u v w pts).1.2.1 = v) ∨
        ((orientPathItem u v w pts).1.1 = v ∧ (orientPathItem u v w pts).1.2.1 = u) := by
      intro u v w pts; unfold orientPathItem; split_ifs
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have hve_not_tri : ∀ {p : CrossPairS} (_ : p ∈ pairs) {u v : ℕ} {d1 d2 : Point},
        G.sites[u]?.getD (0, 0) = ptAdd p.center d1 → G.sites[v]?.getD (0, 0) = ptAdd p.center d2 →
        ((d1 = cW ∧ d2 = cN) ∨ (d1 = cN ∧ d2 = cW) ∨ (d1 = cS ∧ d2 = cE) ∨ (d1 = cE ∧ d2 = cS) ∨
         (d1 = cW ∧ d2 = cS) ∨ (d1 = cS ∧ d2 = cW) ∨ (d1 = cN ∧ d2 = cE) ∨ (d1 = cE ∧ d2 = cN)) →
        ¬triAdj (G.sites[u]?.getD (0, 0)) (G.sites[v]?.getD (0, 0)) := by
      intro p _ u v d1 d2 h1 h2 hd htri
      rw [h1, h2] at htri
      unfold triAdj ptSub ptAdd dirList at htri
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                     ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp only [cW, cE, cS, cN, List.mem_cons, List.not_mem_nil, or_false] at htri
        rcases htri with h | h | h | h | h | h <;>
        · have hx := congrArg Prod.fst h; dsimp only at hx; omega
    have hports_disj : ∀ (k1 k2 : ℕ) (hk1 : k1 < M) (hk2 : k2 < M), k1 ≠ k2 →
        ∀ {u : ℕ}, u ∈ [(pairs[k1]'hk1).vW, (pairs[k1]'hk1).vE, (pairs[k1]'hk1).vS, (pairs[k1]'hk1).vN] →
        u ∉ [(pairs[k2]'hk2).vW, (pairs[k2]'hk2).vE, (pairs[k2]'hk2).vS, (pairs[k2]'hk2).vN] := by
      intro k1 k2 hk1 hk2 hne u hu1 hu2
      have hpos_of : ∀ {p : CrossPairS} (_ : p ∈ pairs) {x : ℕ},
          x ∈ [p.vW, p.vE, p.vS, p.vN] →
          ∃ d : Point, (-5 ≤ d.1 ∧ d.1 ≤ 5 ∧ -5 ≤ d.2 ∧ d.2 ≤ 5) ∧
            G.sites[x]?.getD (0, 0) = ptAdd p.center d := fun {p} hp {x} hx => by
        have h := hpairs_ok p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨cW, hboxW, h.2.2.2.2.2.2.2.1⟩
        · exact ⟨cE, hboxE, h.2.2.2.2.2.2.2.2.1⟩
        · exact ⟨cS, hboxS, h.2.2.2.2.2.2.2.2.2.1⟩
        · exact ⟨cN, hboxN, h.2.2.2.2.2.2.2.2.2.2⟩
      have hp1_mem : pairs[k1]'hk1 ∈ pairs := List.getElem_mem hk1
      have hp2_mem : pairs[k2]'hk2 ∈ pairs := List.getElem_mem hk2
      obtain ⟨d1, hd1, hx1⟩ := hpos_of hp1_mem hu1
      obtain ⟨d2, hd2, hx2⟩ := hpos_of hp2_mem hu2
      have hce := (hbox_sep hp1_mem hp2_mem hd1 hd2 (hx1.symm.trans hx2)).1
      have hnd := List.nodup_iff_injective_getElem.mp hcenters_nd
      have heq := hnd (a₁ := ⟨k1, by simp [M, hk1]⟩) (a₂ := ⟨k2, by simp [M, hk2]⟩)
        (by simpa [List.getElem_map] using hce)
      exact hne (congrArg Fin.val heq)
    have h9_nd : ∀ k (hk : k < M), ((crossEmitOneStruct G.N s0 (pairs[k]'hk) k).map pairOf).Nodup := by
      intro k hk
      set p := pairs[k]'hk
      have hok := hpairs_ok p (List.getElem_mem hk)
      have hne := hpair_ne p (List.getElem_mem hk)
      dsimp only [crossEmitOneStruct, pairOf]
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or, and_true]
      have hlt_orig : ∀ {u v : ℕ} {w : ℤ} {pts : List Point}, u < G.N → v < G.N →
          (orientPathItem u v w pts).1.1 < G.N ∧ (orientPathItem u v w pts).1.2.1 < G.N := fun hu hv => by
        unfold orientPathItem; split_ifs <;> exact ⟨by omega, by omega⟩
      have ho1 := hlt_orig (w := 4 * (p.wH * p.wV)) (pts := cbWN.map (ptAdd p.center)) hok.2.1 hok.2.2.2.2.1
      have ho2 := hlt_orig (w := 4) (pts := cbSE.map (ptAdd p.center)) hok.2.2.2.1 hok.2.2.1
      have ho3 := hlt_orig (w := -(4 * p.wH)) (pts := cbWS.map (ptAdd p.center)) hok.2.1 hok.2.2.2.1
      have ho4 := hlt_orig (w := -(4 * p.wV)) (pts := cbNE.map (ptAdd p.center)) hok.2.2.2.2.1 hok.2.2.1
      have hve_ne : ∀ {u1 v1 u2 v2 : ℕ} {w1 w2 : ℤ} {p1 p2 : List Point},
          ¬((u1 = u2 ∧ v1 = v2) ∨ (u1 = v2 ∧ v1 = u2)) →
          ((orientPathItem u1 v1 w1 p1).1.1, (orientPathItem u1 v1 w1 p1).1.2.1) ≠
          ((orientPathItem u2 v2 w2 p2).1.1, (orientPathItem u2 v2 w2 p2).1.2.1) := by
        intro u1 v1 u2 v2 w1 w2 p1 p2 hneq heq
        have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        dsimp only at h1 h2
        rcases horient_ends (u := u1) (v := v1) (w := w1) (pts := p1) with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
        rcases horient_ends (u := u2) (v := v2) (w := w2) (pts := p2) with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
          exact hneq (by omega)
      refine ⟨⟨by intro h; injection h; omega, by intro h; injection h; omega,
               by intro h; injection h; omega, by intro h; injection h; omega,
               by intro h; injection h; omega, by intro h; injection h; omega,
               by intro h; injection h; omega, by intro h; injection h; omega⟩,
              ⟨by intro h; injection h with h1 _; exact hne.1 h1,
               by intro h; injection h; omega, by intro h; injection h; omega,
               by intro h; injection h; omega, by intro h; injection h; omega,
               by intro h; injection h; omega, by intro h; injection h; omega⟩,
              ⟨by intro h; injection h; omega, by intro h; injection h; omega,
               by intro h; injection h; omega, by intro h; injection h; omega,
               by intro h; injection h; omega, by intro h; injection h; omega⟩,
              ⟨by intro h; injection h with h1 _; exact hne.2.2.2.2.2 h1,
               by intro h; injection h; omega, by intro h; injection h; omega,
               by intro h; injection h; omega, by intro h; injection h; omega⟩,
              ⟨by intro h; injection h; omega, by intro h; injection h; omega,
               by intro h; injection h; omega, by intro h; injection h; omega⟩,
              ⟨hve_ne (by rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hne.2.1 h1; exact hne.2.2.1 h1),
               hve_ne (by rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact hne.2.2.2.1 h2; exact hne.2.1 h1),
               hve_ne (by rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hne.1 h1; exact hne.2.2.1 h1)⟩,
              ⟨hve_ne (by rintro (⟨h1, _⟩ | ⟨_, h2⟩); exact hne.2.1 h1.symm; exact hne.2.2.1 h2.symm),
               hve_ne (by rintro (⟨h1, _⟩ | ⟨_, h2⟩); exact hne.2.2.2.1 h1.symm; exact hne.2.2.2.2.1 h2.symm)⟩,
              ⟨hve_ne (by rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hne.1 h1; exact hne.2.2.1 h1), not_false⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · exact hE_nd.sublist ((List.filter_sublist).map _)
    · have hgen : ∀ l : List ℕ, l.Nodup → (∀ k ∈ l, k < M) →
          (l.flatMap fun k => match pairs[k]? with | some p => (crossEmitOneStruct G.N s0 p k).map pairOf | none => []).Nodup := by
        intro l hnd hl; induction l with
        | nil => simp
        | cons k tl ih =>
          rcases List.nodup_cons.mp hnd with ⟨hk_not, htl_nd⟩
          have hk : k < M := hl k (List.mem_cons_self ..)
          simp only [List.flatMap_cons, List.getElem?_eq_getElem hk, List.nodup_append]
          refine ⟨h9_nd k hk, ih htl_nd (fun x hx => hl x (List.mem_cons_of_mem _ hx)), ?_⟩
          intro uv huv1 uv2 huv2 heq; subst heq
          rcases List.mem_flatMap.mp huv2 with ⟨k2, hk2_tl, huv2'⟩
          have hk2 : k2 < M := hl k2 (List.mem_cons_of_mem _ hk2_tl)
          have hne_k : k ≠ k2 := fun h => hk_not (h ▸ hk2_tl)
          simp only [List.getElem?_eq_getElem hk2] at huv2'
          have hmem_cls : ∀ {j : ℕ} (hj : j < M) {x : ℕ × ℕ},
              x ∈ (crossEmitOneStruct G.N s0 (pairs[j]'hj) j).map pairOf →
              (x.2 = G.N + 2 * j ∨ x.2 = G.N + 2 * j + 1) ∨
              (x.2 < G.N ∧ x.1 ∈ [(pairs[j]'hj).vW, (pairs[j]'hj).vE, (pairs[j]'hj).vS, (pairs[j]'hj).vN]) := by
            intro j hj x hx
            have hokj := hpairs_ok (pairs[j]'hj) (List.getElem_mem hj)
            dsimp only [crossEmitOneStruct, pairOf] at hx
            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl (Or.inr rfl)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inl (Or.inr rfl)
            · rcases horient_ends (u := (pairs[j]'hj).vW) (v := (pairs[j]'hj).vN) (w := 4 * ((pairs[j]'hj).wH * (pairs[j]'hj).wV)) (pts := cbWN.map (ptAdd (pairs[j]'hj).center)) with ⟨a, b⟩ | ⟨a, b⟩
              · exact Or.inr ⟨by rw [b]; exact hokj.2.2.2.2.1, by rw [a]; simp⟩
              · exact Or.inr ⟨by rw [b]; exact hokj.2.1, by rw [a]; simp⟩
            · rcases horient_ends (u := (pairs[j]'hj).vS) (v := (pairs[j]'hj).vE) (w := 4) (pts := cbSE.map (ptAdd (pairs[j]'hj).center)) with ⟨a, b⟩ | ⟨a, b⟩
              · exact Or.inr ⟨by rw [b]; exact hokj.2.2.1, by rw [a]; simp⟩
              · exact Or.inr ⟨by rw [b]; exact hokj.2.2.2.1, by rw [a]; simp⟩
            · rcases horient_ends (u := (pairs[j]'hj).vW) (v := (pairs[j]'hj).vS) (w := -(4 * (pairs[j]'hj).wH)) (pts := cbWS.map (ptAdd (pairs[j]'hj).center)) with ⟨a, b⟩ | ⟨a, b⟩
              · exact Or.inr ⟨by rw [b]; exact hokj.2.2.2.1, by rw [a]; simp⟩
              · exact Or.inr ⟨by rw [b]; exact hokj.2.1, by rw [a]; simp⟩
            · rcases horient_ends (u := (pairs[j]'hj).vN) (v := (pairs[j]'hj).vE) (w := -(4 * (pairs[j]'hj).wV)) (pts := cbNE.map (ptAdd (pairs[j]'hj).center)) with ⟨a, b⟩ | ⟨a, b⟩
              · exact Or.inr ⟨by rw [b]; exact hokj.2.2.1, by rw [a]; simp⟩
              · exact Or.inr ⟨by rw [b]; exact hokj.2.2.2.2.1, by rw [a]; simp⟩
          rcases hmem_cls hk huv1 with h1 | ⟨h1lt, h1p⟩ <;> rcases hmem_cls hk2 huv2' with h2 | ⟨h2lt, h2p⟩
          · omega
          · omega
          · omega
          · exact hports_disj k k2 hk hk2 hne_k h1p h2p
      exact hgen (List.range M) List.nodup_range (fun k hk => List.mem_range.mp hk)
    · intro uv huv1 uv2 huv2 heq; subst heq
      rcases List.mem_map.mp huv1 with ⟨e, he, rfl⟩
      have he_filt := List.mem_filter.mp he
      have he_ok := hE_ok e he_filt.1
      have he_tri : triAdj (G.sites[e.1]?.getD (0, 0)) (G.sites[e.2.1]?.getD (0, 0)) := by
        rcases hedges_cls e he_filt.1 with h1 | ⟨c, _, hH | hV⟩
        · exact h1
        · have := crossKindG_of_H hH; simp [this] at he_filt
        · have := crossKindG_of_V hV; simp [this] at he_filt
      rcases List.mem_flatMap.mp huv2 with ⟨k, hk, hmemk⟩
      rw [List.mem_range] at hk; simp only [List.getElem?_eq_getElem hk] at hmemk
      set p := pairs[k]'hk
      have hokp := hpairs_ok p (List.getElem_mem hk)
      dsimp only [crossEmitOneStruct, pairOf] at hmemk
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmemk
      rcases hmemk with h | h | h | h | h | h | h | h | h
      · have := congrArg Prod.snd h; dsimp only at this; omega
      · have := congrArg Prod.snd h; dsimp only at this; omega
      · have := congrArg Prod.snd h; dsimp only at this; omega
      · have := congrArg Prod.snd h; dsimp only at this; omega
      · have := congrArg Prod.snd h; dsimp only at this; omega
      · rcases horient_ends (u := p.vW) (v := p.vN) (w := 4 * (p.wH * p.wV)) (pts := cbWN.map (ptAdd p.center)) with ⟨a, b⟩ | ⟨a, b⟩
        · have h1 := (congrArg Prod.fst h).trans a; have h2 := (congrArg Prod.snd h).trans b; dsimp only at h1 h2
          exact hve_not_tri (List.getElem_mem hk) (by rw [h1]; exact hokp.2.2.2.2.2.2.2.1) (by rw [h2]; exact hokp.2.2.2.2.2.2.2.2.2.2) (Or.inl ⟨rfl, rfl⟩) he_tri
        · have h1 := (congrArg Prod.fst h).trans a; have h2 := (congrArg Prod.snd h).trans b; dsimp only at h1 h2
          exact hve_not_tri (List.getElem_mem hk) (by rw [h1]; exact hokp.2.2.2.2.2.2.2.2.2.2) (by rw [h2]; exact hokp.2.2.2.2.2.2.2.1) (Or.inr (Or.inl ⟨rfl, rfl⟩)) he_tri
      · rcases horient_ends (u := p.vS) (v := p.vE) (w := 4) (pts := cbSE.map (ptAdd p.center)) with ⟨a, b⟩ | ⟨a, b⟩
        · have h1 := (congrArg Prod.fst h).trans a; have h2 := (congrArg Prod.snd h).trans b; dsimp only at h1 h2
          exact hve_not_tri (List.getElem_mem hk) (by rw [h1]; exact hokp.2.2.2.2.2.2.2.2.2.1) (by rw [h2]; exact hokp.2.2.2.2.2.2.2.2.1) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) he_tri
        · have h1 := (congrArg Prod.fst h).trans a; have h2 := (congrArg Prod.snd h).trans b; dsimp only at h1 h2
          exact hve_not_tri (List.getElem_mem hk) (by rw [h1]; exact hokp.2.2.2.2.2.2.2.2.1) (by rw [h2]; exact hokp.2.2.2.2.2.2.2.2.2.1) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) he_tri
      · rcases horient_ends (u := p.vW) (v := p.vS) (w := -(4 * p.wH)) (pts := cbWS.map (ptAdd p.center)) with ⟨a, b⟩ | ⟨a, b⟩
        · have h1 := (congrArg Prod.fst h).trans a; have h2 := (congrArg Prod.snd h).trans b; dsimp only at h1 h2
          exact hve_not_tri (List.getElem_mem hk) (by rw [h1]; exact hokp.2.2.2.2.2.2.2.1) (by rw [h2]; exact hokp.2.2.2.2.2.2.2.2.2.1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) he_tri
        · have h1 := (congrArg Prod.fst h).trans a; have h2 := (congrArg Prod.snd h).trans b; dsimp only at h1 h2
          exact hve_not_tri (List.getElem_mem hk) (by rw [h1]; exact hokp.2.2.2.2.2.2.2.2.2.1) (by rw [h2]; exact hokp.2.2.2.2.2.2.2.1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))) he_tri
      · rcases horient_ends (u := p.vN) (v := p.vE) (w := -(4 * p.wV)) (pts := cbNE.map (ptAdd p.center)) with ⟨a, b⟩ | ⟨a, b⟩
        · have h1 := (congrArg Prod.fst h).trans a; have h2 := (congrArg Prod.snd h).trans b; dsimp only at h1 h2
          exact hve_not_tri (List.getElem_mem hk) (by rw [h1]; exact hokp.2.2.2.2.2.2.2.2.2.2) (by rw [h2]; exact hokp.2.2.2.2.2.2.2.2.1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))) he_tri
        · have h1 := (congrArg Prod.fst h).trans a; have h2 := (congrArg Prod.snd h).trans b; dsimp only at h1 h2
          exact hve_not_tri (List.getElem_mem hk) (by rw [h1]; exact hokp.2.2.2.2.2.2.2.2.1) (by rw [h2]; exact hokp.2.2.2.2.2.2.2.2.2.2) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))) he_tri
  have hint_perm : (P.items.flatMap Prod.snd).Perm (pairs.flatMap fun p => cbAllInterior.map (ptAdd p.center)) := by
    dsimp only [P, crossingStepStruct]
    rw [List.flatMap_append]
    have htri_nil : ((triEdges.map fun e => ((e.1, e.2.1, 4 * e.2.2), ([] : List Point))).flatMap Prod.snd) = [] := by
      rw [List.flatMap_map]; exact List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
    rw [htri_nil, List.nil_append, List.flatMap_assoc]
    have horient_perm : ∀ (u v : ℕ) (w : ℤ) (pts : List Point), (orientPathItem u v w pts).2.Perm pts := by
      intro u v w pts; unfold orientPathItem; split_ifs
      · exact List.Perm.refl _
      · exact List.reverse_perm _
    have hgen : ∀ n (hn : n ≤ M),
        ((List.range n).flatMap fun k =>
          (match pairs[k]? with | some p => crossEmitOneStruct G.N s0 p k | none => []).flatMap Prod.snd).Perm
        ((pairs.take n).flatMap fun p => cbAllInterior.map (ptAdd p.center)) := by
      intro n; induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.flatMap_append, List.take_succ_eq_append_getElem (by omega), List.flatMap_append]
        refine (ih (by omega)).append ?_
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getElem?_eq_getElem (by omega : k < M)]
        dsimp only [crossEmitOneStruct, cbAllInterior]
        simp only [List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, List.map_append, List.append_assoc]
        refine List.Perm.append (List.Perm.refl _) (List.Perm.append (List.Perm.refl _)
          (List.Perm.append (List.Perm.refl _) (List.Perm.append (List.Perm.refl _) ?_)))
        exact (horient_perm _ _ _ _).append ((horient_perm _ _ _ _).append ((horient_perm _ _ _ _).append (horient_perm _ _ _ _)))
    simpa [M] using hgen M le_rfl
  have hint_nd_cb : cbAllInterior.Nodup := by
    have h := hcert.2.2.2.2.2.2.2.2.2.1
    unfold cbAllPts at h; exact (List.nodup_append.mp h).2.1
  have hint_not_port : ∀ d ∈ cbAllInterior, d ≠ cW ∧ d ≠ cE ∧ d ≠ cN ∧ d ≠ cS ∧ d ≠ cA ∧ d ≠ cB := by
    intro d hd
    have h := hcert.2.2.2.2.2.2.2.2.2.1
    unfold cbAllPts at h; have hdisj := (List.nodup_append.mp h).2.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro heq; exact hdisj d (by rw [heq]; simp) d hd rfl)
  have hint_box : ∀ d ∈ cbAllInterior, -5 ≤ d.1 ∧ d.1 ≤ 5 ∧ -5 ≤ d.2 ∧ d.2 ≤ 5 :=
    fun d hd => hbox_all d (by unfold cbAllPts; exact List.mem_append_right _ hd)
  have hint_nd : (P.items.flatMap Prod.snd).Nodup := by
    rw [hint_perm.nodup_iff]
    have hgen : ∀ l : List CrossPairS, (∀ p ∈ l, p ∈ pairs) → (l.map CrossPairS.center).Nodup →
        (l.flatMap fun p => cbAllInterior.map (ptAdd p.center)).Nodup := by
      intro l hl hnd; induction l with
      | nil => simp
      | cons p tl ih =>
        rcases List.nodup_cons.mp hnd with ⟨hp_not, htl_nd⟩
        have hp_mem := hl p (List.mem_cons_self ..)
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hint_nd_cb.map (fun a b h => by
            have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
            simp only [ptAdd] at h1 h2; exact Prod.ext (by omega) (by omega)),
          ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) htl_nd, ?_⟩
        intro q1 hq1 q2 hq2 heq; subst heq
        rcases List.mem_map.mp hq1 with ⟨d1, hd1, rfl⟩
        rcases List.mem_flatMap.mp hq2 with ⟨q, hq, hq_m⟩
        rcases List.mem_map.mp hq_m with ⟨d2, hd2, heq⟩
        have hce := (hbox_sep hp_mem (hl q (List.mem_cons_of_mem _ hq)) (hint_box d1 hd1) (hint_box d2 hd2) heq.symm).1
        exact hp_not (List.mem_map.mpr ⟨q, hq, hce.symm⟩)
    exact hgen pairs (fun _ h => h) hcenters_nd
  have hint_disj : ∀ q ∈ P.sites, q ∉ P.items.flatMap Prod.snd := by
    intro q hq hmem
    rw [hint_perm.mem_iff] at hmem
    rcases List.mem_flatMap.mp hmem with ⟨p, hp, hqm⟩
    rcases List.mem_map.mp hqm with ⟨d, hd, rfl⟩
    obtain ⟨c, hc, hce⟩ := (hpairs_ok p hp).1
    have hnp := hint_not_port d hd
    dsimp only [P, crossingStepStruct] at hq
    rcases List.mem_append.mp hq with hqG | hqAB
    · rw [hce] at hqG
      exact hbox_emp c hc d (hint_box d hd) hnp.1 hnp.2.1 hnp.2.2.1 hnp.2.2.2.1 hqG
    · rcases List.mem_flatMap.mp hqAB with ⟨p2, hp2, hpm⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with hA | hB
      · exact hnp.2.2.2.2.1 (hbox_sep hp hp2 (hint_box d hd) hboxA hA).2
      · exact hnp.2.2.2.2.2 (hbox_sep hp hp2 (hint_box d hd) hboxB hB).2
  have hchains : ∀ it ∈ P.items, ∀ p q : Point, isChainStep p q (P.itemChain it) → triAdj p q := by
    intro it hit p q hst
    dsimp only [P, crossingStepStruct] at hit
    rcases List.mem_append.mp hit with htri | hcp
    · rcases List.mem_map.mp htri with ⟨e, he, rfl⟩
      have he_filt := List.mem_filter.mp he
      have he_ok := hE_ok e he_filt.1
      have he_tri : triAdj (G.sites[e.1]?.getD (0, 0)) (G.sites[e.2.1]?.getD (0, 0)) := by
        rcases hedges_cls e he_filt.1 with h1 | ⟨c, _, hH | hV⟩
        · exact h1
        · have := crossKindG_of_H hH; simp [this] at he_filt
        · have := crossKindG_of_V hV; simp [this] at he_filt
      dsimp only [GridPathInt.itemChain] at hst
      rw [hPs_orig e.1 (by omega), hPs_orig e.2.1 he_ok.2.1] at hst
      simp only [List.cons_append, List.nil_append] at hst
      rcases hst with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h2
      · exact he_tri
      · exact triAdj_symm _ _ he_tri
      · cases h2
    · rcases List.mem_flatMap.mp hcp with ⟨k, hk, hitk⟩
      rw [List.mem_range] at hk; simp only [List.getElem?_eq_getElem hk] at hitk
      set cp := pairs[k]'hk
      have hokp := hpairs_ok cp (List.getElem_mem hk)
      have ⟨hA, hB⟩ := hPs_dimer k hk
      have horient_ch : ∀ {u v : ℕ} {w : ℤ} {pts : List Point},
          isChainStep p q (P.itemChain (orientPathItem u v w pts)) →
          isChainStep p q ((P.sites[u]?.getD (0, 0) :: pts) ++ [P.sites[v]?.getD (0, 0)]) := by
        intro u v w pts h
        unfold orientPathItem at h; split_ifs at h
        · exact h
        · dsimp only [GridPathInt.itemChain] at h
          rw [← isChainStep_reverse] at h; simpa [List.reverse_append] using h
      dsimp only [crossEmitOneStruct] at hitk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hitk
      rcases hitk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only [GridPathInt.itemChain] at hst
        rw [hA, hB] at hst; simp only [List.cons_append, List.nil_append] at hst
        rcases hst with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h2
        · exact triAdj_translate cp.center cA cB (of_decide_eq_true hcert.1)
        · exact triAdj_symm _ _ (triAdj_translate cp.center cA cB (of_decide_eq_true hcert.1))
        · cases h2
      · dsimp only [GridPathInt.itemChain] at hst
        rw [hPs_orig cp.vW hokp.2.1, hokp.2.2.2.2.2.2.2.1, hA] at hst
        exact chainTriAdj_translate cp.center ((cW :: cbWA) ++ [cA]) hcert.2.1 p q (by simpa [List.map_append] using hst)
      · dsimp only [GridPathInt.itemChain] at hst
        rw [hPs_orig cp.vN hokp.2.2.2.2.1, hokp.2.2.2.2.2.2.2.2.2.2, hA] at hst
        exact chainTriAdj_translate cp.center ((cN :: cbNA) ++ [cA]) hcert.2.2.1 p q (by simpa [List.map_append] using hst)
      · dsimp only [GridPathInt.itemChain] at hst
        rw [hPs_orig cp.vS hokp.2.2.2.1, hokp.2.2.2.2.2.2.2.2.2.1, hB] at hst
        exact chainTriAdj_translate cp.center ((cS :: cbSB) ++ [cB]) hcert.2.2.2.1 p q (by simpa [List.map_append] using hst)
      · dsimp only [GridPathInt.itemChain] at hst
        rw [hPs_orig cp.vE hokp.2.2.1, hokp.2.2.2.2.2.2.2.2.1, hB] at hst
        exact chainTriAdj_translate cp.center ((cE :: cbEB) ++ [cB]) hcert.2.2.2.2.1 p q (by simpa [List.map_append] using hst)
      · have h := horient_ch hst
        rw [hPs_orig cp.vW hokp.2.1, hokp.2.2.2.2.2.2.2.1, hPs_orig cp.vN hokp.2.2.2.2.1, hokp.2.2.2.2.2.2.2.2.2.2] at h
        exact chainTriAdj_translate cp.center ((cW :: cbWN) ++ [cN]) hcert.2.2.2.2.2.1 p q (by simpa [List.map_append] using h)
      · have h := horient_ch hst
        rw [hPs_orig cp.vS hokp.2.2.2.1, hokp.2.2.2.2.2.2.2.2.2.1, hPs_orig cp.vE hokp.2.2.1, hokp.2.2.2.2.2.2.2.2.1] at h
        exact chainTriAdj_translate cp.center ((cS :: cbSE) ++ [cE]) hcert.2.2.2.2.2.2.1 p q (by simpa [List.map_append] using h)
      · have h := horient_ch hst
        rw [hPs_orig cp.vW hokp.2.1, hokp.2.2.2.2.2.2.2.1, hPs_orig cp.vS hokp.2.2.2.1, hokp.2.2.2.2.2.2.2.2.2.1] at h
        exact chainTriAdj_translate cp.center ((cW :: cbWS) ++ [cS]) hcert.2.2.2.2.2.2.2.1 p q (by simpa [List.map_append] using h)
      · have h := horient_ch hst
        rw [hPs_orig cp.vN hokp.2.2.2.2.1, hokp.2.2.2.2.2.2.2.2.2.2, hPs_orig cp.vE hokp.2.2.1, hokp.2.2.2.2.2.2.2.2.1] at h
        exact chainTriAdj_translate cp.center ((cN :: cbNE) ++ [cE]) hcert.2.2.2.2.2.2.2.2.1 p q (by simpa [List.map_append] using h)
  have hitems_len : P.items.length = triEdges.length + 9 * M := by
    dsimp only [P, crossingStepStruct]
    rw [List.length_append, List.length_map, List.length_flatMap]
    have hgen : ∀ n (hn : n ≤ M),
        ((List.range n).map fun k =>
          (match pairs[k]? with | some p => crossEmitOneStruct G.N s0 p k | none => []).length).sum = 9 * n := by
      intro n; induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
        simp [List.getElem?_eq_getElem (by omega : k < M), crossEmitOneStruct]; omega
    exact congrArg (triEdges.length + ·) (hgen M le_rfl)
  refine ⟨⟨⟨hP_slen, hP_snd, ?_, ?_⟩, fun it hit => (hitems_ok it hit).2.2.2, hint_nd, hint_disj⟩,
    hchains, by rw [hPN]; clear * - hcnt; omega, by rw [hitems_len]; clear * - hcnt; omega⟩
  · intro e he
    rcases List.mem_map.mp he with ⟨it, hit, rfl⟩
    have h := hitems_ok it hit; exact ⟨h.1, h.2.1, h.2.2.1⟩
  · change ((P.items.map Prod.fst).map fun e => (e.1, e.2.1)).Nodup
    rw [List.map_map]; exact hedges_nd

lemma crossEmitOneStruct_sum_eq (N0 N s0 k : ℕ) (p : CrossPairS)
    (h1 : p.vW ≠ p.vN) (h2 : p.vS ≠ p.vE) (h3 : p.vW ≠ p.vS) (h4 : p.vN ≠ p.vE) :
    (((crossEmitOneStruct N s0 p k).map Prod.fst).map fun (e : ℕ × ℕ × ℤ) =>
      (e.2.2 : ℂ) • heisOr0 N0 e.1 e.2.1).sum =
    (((((2 * s0 : ℕ) : ℝ) ^ 2 * (1 / 2) : ℝ) : ℂ) • heisOr0 N0 (N + 2 * k) (N + 2 * k + 1)) +
    (((((2 * s0 : ℕ) : ℝ) * (2 * (p.wH : ℝ)) : ℝ) : ℂ) • heisOr0 N0 p.vW (N + 2 * k) +
     (((((2 * s0 : ℕ) : ℝ) * (2 * (p.wV : ℝ)) : ℝ) : ℂ) • heisOr0 N0 p.vN (N + 2 * k) +
     (((((2 * s0 : ℕ) : ℝ) * 2 : ℝ) : ℂ) • heisOr0 N0 p.vS (N + 2 * k + 1) +
      ((((2 * s0 : ℕ) : ℝ) * 2 : ℝ) : ℂ) • heisOr0 N0 p.vE (N + 2 * k + 1)))) +
    ((((2 * (p.wH : ℝ)) * (2 * (p.wV : ℝ)) : ℝ) : ℂ) • heisOr0 N0 p.vW p.vN +
     (((2 * 2 : ℝ) : ℂ) • heisOr0 N0 p.vS p.vE +
     (((-(2 * (p.wH : ℝ) * 2) : ℝ) : ℂ) • heisOr0 N0 p.vW p.vS +
      ((-(2 * (p.wV : ℝ) * 2) : ℝ) : ℂ) • heisOr0 N0 p.vN p.vE))) := by
  have horient_m : ∀ {u v : ℕ} (huv : u ≠ v) (w : ℤ) (pts : List Point),
      (((orientPathItem u v w pts).1.2.2 : ℂ) • heisOr0 N0 (orientPathItem u v w pts).1.1 (orientPathItem u v w pts).1.2.1) =
      (w : ℂ) • heisOr0 N0 u v := by
    intro u v huv w pts
    unfold orientPathItem; split_ifs
    · rfl
    · exact congrArg ((w : ℂ) • ·) (heisOr0_symm huv.symm)
  dsimp only [crossEmitOneStruct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [horient_m h1, horient_m h2, horient_m h3, horient_m h4]
  have hc0 : (((2 * (s0 * s0) : ℕ) : ℤ) : ℂ) = (((((2 * s0 : ℕ) : ℝ) ^ 2 * (1 / 2) : ℝ)) : ℂ) := by push_cast; ring
  have hc1 : (((4 * s0 : ℕ) * p.wH : ℤ) : ℂ) = ((((2 * s0 : ℕ) : ℝ) * (2 * (p.wH : ℝ)) : ℝ) : ℂ) := by push_cast; ring
  have hc2 : (((4 * s0 : ℕ) * p.wV : ℤ) : ℂ) = ((((2 * s0 : ℕ) : ℝ) * (2 * (p.wV : ℝ)) : ℝ) : ℂ) := by push_cast; ring
  have hc3 : (((4 * s0 : ℕ) : ℤ) : ℂ) = ((((2 * s0 : ℕ) : ℝ) * 2 : ℝ) : ℂ) := by push_cast; ring
  have hc4 : ((4 * (p.wH * p.wV) : ℤ) : ℂ) = (((2 * (p.wH : ℝ)) * (2 * (p.wV : ℝ)) : ℝ) : ℂ) := by push_cast; ring
  have hc5 : ((4 : ℤ) : ℂ) = ((2 * 2 : ℝ) : ℂ) := by push_cast; ring
  have hc6 : ((-(4 * p.wH) : ℤ) : ℂ) = ((-(2 * (p.wH : ℝ) * 2) : ℝ) : ℂ) := by push_cast; ring
  have hc7 : ((-(4 * p.wV) : ℤ) : ℂ) = ((-(2 * (p.wV : ℝ) * 2) : ℝ) : ℂ) := by push_cast; ring
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  abel

set_option maxHeartbeats 1600000 in
/-- **Spectral & Weight-Bound Specification for `crossingStepStruct`**. -/
lemma crossingStepStruct_spectral (G : GridHeisInt) (cs : List Point)
    (hinv : G.CrossingInv cs) (hgap : G.alpha + 4 ≤ G.beta)
    (hwfP : (crossingStepStruct G).toGridHeisInt.WellFormed) :
    let P := crossingStepStruct G
    dimerW P.constShift (P.items.map Prod.fst) ≤
      10 ^ 20 * ((G.edges.length + 1) * dimerW G.constShift G.edges) ^ 20 ∧
    P.alpha + 4 ≤ P.beta ∧
    P.alpha.natAbs ≤ 4 * G.alpha.natAbs + 1 ∧
    P.beta.natAbs ≤ 4 * G.beta.natAbs + 1 ∧
    (groundEnergy (G.toSignedHeisHam hinv.1).toMatrix ≤ (G.alpha : ℝ) →
      groundEnergy (P.toGridHeisInt.toSignedHeisHam hwfP).toMatrix ≤ (P.alpha : ℝ)) ∧
    ((G.beta : ℝ) ≤ groundEnergy (G.toSignedHeisHam hinv.1).toMatrix →
      (P.beta : ℝ) ≤ groundEnergy (P.toGridHeisInt.toSignedHeisHam hwfP).toMatrix) := by
  intro P
  obtain ⟨_, hcnt, _, hpairs_ok, _, hmat_split⟩ := crossingStepStruct_pairs_spec G cs hinv
  have hwf : G.WellFormed := hinv.1
  have hE_ok := hwf.2.2.1
  set triEdges := G.edges.filter fun e => crossKindG G e == 0
  set pairs := extractCrossPairsG G
  set M := pairs.length
  set W := dimerW G.constShift G.edges
  set s0 := dimerS0 M W
  have hW_ge1 : 1 ≤ W := by dsimp only [W, dimerW]; omega
  have hpair_w_le : ∀ p ∈ pairs, p.wH.natAbs ≤ W ∧ p.wV.natAbs ≤ W := by
    have hmem_sum : ∀ (l : List (ℕ × ℕ × ℤ)) (e : ℕ × ℕ × ℤ), e ∈ l → e.2.2.natAbs ≤ (l.map fun x => x.2.2.natAbs).sum := by
      intro l e he; induction l with
      | nil => cases he
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp he with rfl | htl
        · omega
        · have := ih htl; omega
    intro p hp
    dsimp only [pairs, extractCrossPairsG] at hp
    rcases List.mem_flatMap.mp hp with ⟨k, hk, hkp⟩
    rw [List.mem_range] at hk
    split_ifs at hkp with hk1
    · simp only [List.mem_singleton] at hkp; subst hkp
      have he1 : G.edges[k]?.getD (0, 0, 0) ∈ G.edges := by simp [List.getElem?_eq_getElem hk]
      have h1 : (crossPairOfEdge G k).wH.natAbs ≤ (G.edges.map fun x => x.2.2.natAbs).sum :=
        hmem_sum G.edges _ he1
      have h2 : (crossPairOfEdge G k).wV.natAbs ≤ (G.edges.map fun x => x.2.2.natAbs).sum := by
        dsimp only [crossPairOfEdge]
        by_cases hlt : crossFindVG G ((if (G.sites[(G.edges[k]?.getD (0, 0, 0)).1]?.getD (0, 0)).1 <
            (G.sites[(G.edges[k]?.getD (0, 0, 0)).2.1]?.getD (0, 0)).1
            then (G.sites[(G.edges[k]?.getD (0, 0, 0)).1]?.getD (0, 0)).1
            else (G.sites[(G.edges[k]?.getD (0, 0, 0)).2.1]?.getD (0, 0)).1) + 5,
            (G.sites[(G.edges[k]?.getD (0, 0, 0)).1]?.getD (0, 0)).2) G.edges.length < G.edges.length
        · exact hmem_sum G.edges _ (by simp [List.getElem?_eq_getElem hlt])
        · have hge : G.edges.length ≤ crossFindVG G ((if (G.sites[(G.edges[k]?.getD (0, 0, 0)).1]?.getD (0, 0)).1 <
              (G.sites[(G.edges[k]?.getD (0, 0, 0)).2.1]?.getD (0, 0)).1
              then (G.sites[(G.edges[k]?.getD (0, 0, 0)).1]?.getD (0, 0)).1
              else (G.sites[(G.edges[k]?.getD (0, 0, 0)).2.1]?.getD (0, 0)).1) + 5,
              (G.sites[(G.edges[k]?.getD (0, 0, 0)).1]?.getD (0, 0)).2) G.edges.length := Nat.le_of_not_lt hlt
          simp [List.getElem?_eq_none hge]
      dsimp only [W, dimerW]; omega
    · simp at hkp
  have hpair_ne : ∀ k : Fin M,
      let p := pairs[k.val]
      let hok := hpairs_ok p (List.getElem_mem k.isLt)
      let vW : Fin G.N := ⟨p.vW, hok.2.1⟩
      let vN : Fin G.N := ⟨p.vN, hok.2.2.2.2.1⟩
      let vS : Fin G.N := ⟨p.vS, hok.2.2.2.1⟩
      let vE : Fin G.N := ⟨p.vE, hok.2.2.1⟩
      vW ≠ vN ∧ vW ≠ vS ∧ vW ≠ vE ∧ vN ≠ vS ∧ vN ≠ vE ∧ vS ≠ vE := by
    intro k
    set p := pairs[k.val]
    have hok := hpairs_ok p (List.getElem_mem k.isLt)
    have hne : ∀ (u v : Fin G.N) d1 d2, G.sites[u.val]?.getD (0, 0) = ptAdd p.center d1 →
        G.sites[v.val]?.getD (0, 0) = ptAdd p.center d2 → d1 ≠ d2 → u ≠ v := fun u v d1 d2 h1 h2 hd huv => by
      subst huv
      have heq := h1.symm.trans h2
      have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
      simp only [ptAdd] at hx hy; exact hd (Prod.ext (by omega) (by omega))
    exact ⟨hne _ _ cW cN hok.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2 (by decide),
           hne _ _ cW cS hok.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.1 (by decide),
           hne _ _ cW cE hok.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.1 (by decide),
           hne _ _ cN cS hok.2.2.2.2.2.2.2.2.2.2 hok.2.2.2.2.2.2.2.2.2.1 (by decide),
           hne _ _ cN cE hok.2.2.2.2.2.2.2.2.2.2 hok.2.2.2.2.2.2.2.2.1 (by decide),
           hne _ _ cS cE hok.2.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.1 (by decide)⟩
  let H_keep : SignedHeisHam G.N :=
    ⟨4 * (G.constShift : ℝ),
     triEdges.attach.map fun ⟨e, he⟩ =>
       let he' := hE_ok e (List.mem_filter.mp he).1
       ⟨⟨e.1, by omega⟩, ⟨e.2.1, he'.2.1⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega, 4 * (e.2.2 : ℝ)⟩⟩
  let gs : Fin M → DimerGadget G.N := fun k =>
    let p := pairs[k.val]
    let hok := hpairs_ok p (List.getElem_mem k.isLt)
    let hne := hpair_ne k
    DimerGadget.crossing ⟨p.vW, hok.2.1⟩ ⟨p.vN, hok.2.2.2.2.1⟩ ⟨p.vS, hok.2.2.2.1⟩ ⟨p.vE, hok.2.2.1⟩
      hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2
      (2 * (p.wH : ℝ)) (2 * (p.wV : ℝ)) 2 2
  set Λ_nat := 100 * (M + 1) * W * W + 1
  have hM_W_real : ∀ k : Fin M, |(pairs[k.val].wH : ℝ)| ≤ (W : ℝ) ∧ |(pairs[k.val].wV : ℝ)| ≤ (W : ℝ) := fun k => by
    have ⟨h1, h2⟩ := hpair_w_le pairs[k.val] (List.getElem_mem k.isLt)
    rw [abs_intCast_eq_natAbs, abs_intCast_eq_natAbs]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have htri_sum_le : (triEdges.map fun e => (e.2.2.natAbs : ℝ)).sum ≤ (W : ℝ) := by
    have h1 : (triEdges.map fun e => e.2.2.natAbs).sum ≤ (G.edges.map fun e => e.2.2.natAbs).sum := by
      have hgen : ∀ l : List (ℕ × ℕ × ℤ), ((l.filter fun e => crossKindG G e == 0).map fun e => e.2.2.natAbs).sum ≤
          (l.map fun e => e.2.2.natAbs).sum := by
        intro l; induction l with
        | nil => simp
        | cons e tl ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases h0 : crossKindG G e = 0 <;> simp [h0] <;> omega
      exact hgen G.edges
    have h2 : (triEdges.map fun e => e.2.2.natAbs).sum ≤ W := by dsimp only [W, dimerW]; omega
    have h3 : ∀ l : List (ℕ × ℕ × ℤ), (((l.map fun e => e.2.2.natAbs).sum : ℕ) : ℝ) = (l.map fun e => (e.2.2.natAbs : ℝ)).sum := by
      intro l; induction l with | nil => simp | cons a tl ih => simp [ih]
    rw [← h3 triEdges]; exact Nat.cast_le.mpr h2
  have hW_real : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW_ge1
  have hcs_real : |(G.constShift : ℝ)| ≤ (W : ℝ) := by
    have : G.constShift.natAbs ≤ W := by dsimp only [W, dimerW]; omega
    rw [abs_intCast_eq_natAbs]; exact_mod_cast this
  have hkeep_e : (H_keep.edges.map fun e => 3 * |e.w|).sum ≤ 12 * (W : ℝ) := by
    have h1 : (H_keep.edges.map fun e => 3 * |e.w|).sum = 12 * (triEdges.map fun e => (e.2.2.natAbs : ℝ)).sum := by
      dsimp only [H_keep]
      rw [List.map_map]
      have hgen : ∀ l : List (ℕ × ℕ × ℤ),
          (l.map fun e => 3 * |4 * (e.2.2 : ℝ)|).sum = 12 * (l.map fun e => (e.2.2.natAbs : ℝ)).sum := by
        intro l; induction l with
        | nil => simp
        | cons e tl ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_intCast_eq_natAbs]; ring
      rw [← hgen triEdges]
      congr 1; apply List.ext_getElem (by simp)
      intro i hi _; simp [Function.comp_apply]
    rw [h1]; linarith
  have hvm_le : (parallelDimerVmHam gs).totNorm ≤ 24 * (M : ℝ) * (W : ℝ) := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerVmHam
    simp only [abs_zero, zero_add, List.map_flatMap]
    have hgen : ∀ l : List (Fin M),
        (l.flatMap fun k => ((gs k).vmEdges k).map fun e => 3 * |e.w|).sum ≤ 24 * (l.length : ℝ) * (W : ℝ) := by
      intro l; induction l with
      | nil => simp
      | cons k tl ih =>
        simp only [List.flatMap_cons, List.sum_append, List.length_cons, Nat.cast_add, Nat.cast_one]
        have ⟨h1, h2⟩ := hM_W_real k
        have hterm : (((gs k).vmEdges k).map fun e => 3 * |e.w|).sum ≤ 24 * (W : ℝ) := by
          dsimp only [gs, DimerGadget.vmEdges]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        linarith
    simpa using hgen (List.finRange M)
  have hve_le : (parallelDimerVeHam H_keep gs).totNorm ≤ 84 * ((M : ℝ) + 1) * (W : ℝ) ^ 2 := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerVeHam
    simp only [List.map_append, List.sum_append, List.map_map, List.map_flatMap]
    have hself : ∑ k : Fin M, (gs k).selfShift ≤ 24 * (M : ℝ) * (W : ℝ) ^ 2 ∧
        0 ≤ ∑ k : Fin M, (gs k).selfShift := by
      have hterm : ∀ k : Fin M, 0 ≤ (gs k).selfShift ∧ (gs k).selfShift ≤ 24 * (W : ℝ) ^ 2 := fun k => by
        dsimp only [gs, DimerGadget.selfShift]
        have ⟨h1, h2⟩ := hM_W_real k
        have hs1 : (pairs[k.val].wH : ℝ) ^ 2 ≤ (W : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (pairs[k.val].wH : ℝ)]
        have hs2 : (pairs[k.val].wV : ℝ) ^ 2 ≤ (W : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (pairs[k.val].wV : ℝ)]
        constructor <;> nlinarith
      refine ⟨?_, Finset.sum_nonneg fun k _ => (hterm k).1⟩
      calc ∑ k : Fin M, (gs k).selfShift
          ≤ ∑ _k : Fin M, (24 * (W : ℝ) ^ 2) := Finset.sum_le_sum fun k _ => (hterm k).2
        _ = 24 * (M : ℝ) * (W : ℝ) ^ 2 := by simp [Finset.sum_const]; ring
    have hve_e : ((List.finRange M).flatMap fun k =>
        ((gs k).veEdges.map fun e => 3 * |e.w|)).sum ≤ 48 * (M : ℝ) * (W : ℝ) ^ 2 := by
      have hgen : ∀ l : List (Fin M),
          (l.flatMap fun k => ((gs k).veEdges.map fun e => 3 * |e.w|)).sum ≤ 48 * (l.length : ℝ) * (W : ℝ) ^ 2 := by
        intro l; induction l with
        | nil => simp
        | cons k tl ih =>
          simp only [List.flatMap_cons, List.sum_append, List.length_cons, Nat.cast_add, Nat.cast_one]
          have ⟨h1, h2⟩ := hM_W_real k
          have hprod : |(pairs[k.val].wH : ℝ)| * |(pairs[k.val].wV : ℝ)| ≤ (W : ℝ) ^ 2 := by
            nlinarith [abs_nonneg (pairs[k.val].wH : ℝ), abs_nonneg (pairs[k.val].wV : ℝ)]
          have hterm : ((gs k).veEdges.map fun e => 3 * |e.w|).sum ≤ 48 * (W : ℝ) ^ 2 := by
            dsimp only [gs, DimerGadget.veEdges]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            nlinarith
          linarith
      simpa using hgen (List.finRange M)
    have hconst : |H_keep.const + ∑ k : Fin M, (gs k).selfShift| ≤ 4 * (W : ℝ) + 24 * (M : ℝ) * (W : ℝ) ^ 2 := by
      have habs := abs_add_le H_keep.const (∑ k : Fin M, (gs k).selfShift)
      rw [abs_of_nonneg hself.2] at habs
      have hkc : |H_keep.const| ≤ 4 * (W : ℝ) := by
        dsimp only [H_keep]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
      linarith
    have hlift_eq : (H_keep.edges.map ((fun e : SignedHeisEdge (G.N + 2 * M) => 3 * |e.w|) ∘ SignedHeisEdge.liftOrig)).sum =
        (H_keep.edges.map fun e => 3 * |e.w|).sum := rfl
    have hve_lift : ((List.finRange M).flatMap fun k =>
        ((gs k).veEdges.map ((fun e : SignedHeisEdge (G.N + 2 * M) => 3 * |e.w|) ∘ SignedHeisEdge.liftOrig))).sum =
        ((List.finRange M).flatMap fun k => ((gs k).veEdges.map fun e => 3 * |e.w|)).sum := rfl
    change |H_keep.const + ∑ k : Fin M, (gs k).selfShift| +
      ((H_keep.edges.map ((fun e : SignedHeisEdge (G.N + 2 * M) => 3 * |e.w|) ∘ SignedHeisEdge.liftOrig)).sum +
       ((List.finRange M).flatMap fun k => ((gs k).veEdges.map ((fun e : SignedHeisEdge (G.N + 2 * M) => 3 * |e.w|) ∘ SignedHeisEdge.liftOrig))).sum) ≤ _
    rw [hlift_eq, hve_lift]
    nlinarith
  have htgt_le : (parallelDimerTargetHam H_keep gs).totNorm ≤ 40 * ((M : ℝ) + 1) * (W : ℝ) := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerTargetHam
    simp only [List.map_append, List.sum_append, List.map_flatMap]
    have hkc : |H_keep.const| ≤ 4 * (W : ℝ) := by
      dsimp only [H_keep]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    have ht_e : ((List.finRange M).flatMap fun k => (gs k).targetEdges.map fun e => 3 * |e.w|).sum ≤ 24 * (M : ℝ) * (W : ℝ) := by
      have hgen : ∀ l : List (Fin M),
          (l.flatMap fun k => (gs k).targetEdges.map fun e => 3 * |e.w|).sum ≤ 24 * (l.length : ℝ) * (W : ℝ) := by
        intro l; induction l with
        | nil => simp
        | cons k tl ih =>
          simp only [List.flatMap_cons, List.sum_append, List.length_cons, Nat.cast_add, Nat.cast_one]
          have ⟨h1, h2⟩ := hM_W_real k
          have hterm : ((gs k).targetEdges.map fun e => 3 * |e.w|).sum ≤ 24 * (W : ℝ) := by
            dsimp only [gs, DimerGadget.targetEdges]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith
          linarith
      simpa using hgen (List.finRange M)
    nlinarith
  have hΛ_bound : max (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm)
      (parallelDimerTargetHam H_keep gs).totNorm + 1 ≤ (Λ_nat : ℝ) := by
    have hΛ_eq : (Λ_nat : ℝ) = 100 * ((M : ℝ) + 1) * (W : ℝ) ^ 2 + 1 := by
      dsimp only [Λ_nat]; push_cast; ring
    rw [hΛ_eq]
    have h1 : (parallelDimerVmHam gs).totNorm ≤ 100 * ((M : ℝ) + 1) * (W : ℝ) ^ 2 := by nlinarith
    have h2 : (parallelDimerVeHam H_keep gs).totNorm ≤ 100 * ((M : ℝ) + 1) * (W : ℝ) ^ 2 := by nlinarith
    have h3 : (parallelDimerTargetHam H_keep gs).totNorm ≤ 100 * ((M : ℝ) + 1) * (W : ℝ) ^ 2 := by nlinarith
    linarith [max_le (max_le h1 h2) h3]
  have hs0_bd := dimerS0_ge_bound M W
  have hbdl := parallel_dimer_bdl_simulation_of_le H_keep gs hΛ_bound hs0_bd.2.2
  have htgt_mat : (parallelDimerTargetHam H_keep gs).toMatrix =
      (4 : ℂ) • (G.toSignedHeisHam hwf).toMatrix := by
    have hG4 := (signedHeisHam_smul4_groundEnergy (G.toSignedHeisHam hwf)).1
    rw [← hG4]
    dsimp only [parallelDimerTargetHam, SignedHeisHam.toMatrix]
    congr 1
    rw [List.map_append, List.sum_append, List.map_flatMap]
    have hsm4 : ∀ (l : List (Matrix (Fin (2 ^ G.N)) (Fin (2 ^ G.N)) ℂ)),
        (l.map fun A => (4 : ℂ) • A).sum = (4 : ℂ) • l.sum := by
      intro l; induction l with | nil => simp | cons a tl ih => simp [ih, smul_add]
    have hRHS : (((G.toSignedHeisHam hwf).edges.map fun e => { e with w := 4 * e.w }).map
          fun e => (e.w : ℂ) • heisenberg G.N e.u e.v).sum =
        (4 : ℂ) • (G.edges.map fun e => (e.2.2 : ℂ) • heisOr0 G.N e.1 e.2.1).sum := by
      dsimp only [GridHeisInt.toSignedHeisHam]
      rw [← hsm4, List.map_map, List.map_map, List.map_map]
      congr 1; apply List.ext_getElem (by simp)
      intro i hi _
      have hiG : i < G.edges.length := by simpa using hi
      have he := hE_ok (G.edges[i]'hiG) (List.getElem_mem hiG)
      simp only [List.getElem_map, List.getElem_attach, Function.comp_apply]
      rw [heisOr0_of_lt (by omega) he.2.1, smul_smul]; push_cast; rfl
    have hLHS1 : (H_keep.edges.map fun e => (e.w : ℂ) • heisenberg G.N e.u e.v).sum =
        (4 : ℂ) • (triEdges.map fun e => (e.2.2 : ℂ) • heisOr0 G.N e.1 e.2.1).sum := by
      dsimp only [H_keep]
      rw [← hsm4, List.map_map, List.map_map]
      congr 1; apply List.ext_getElem (by simp)
      intro i hi _
      have hiT : i < triEdges.length := by simpa using hi
      have he := hE_ok (triEdges[i]'hiT) (List.mem_filter.mp (List.getElem_mem hiT)).1
      simp only [List.getElem_map, List.getElem_attach, Function.comp_apply]
      rw [heisOr0_of_lt (by omega) he.2.1, smul_smul]; push_cast; rfl
    have hLHS2 : ((List.finRange M).flatMap fun k =>
          (gs k).targetEdges.map fun e => (e.w : ℂ) • heisenberg G.N e.u e.v).sum =
        (4 : ℂ) • (pairs.map fun p => (p.wH : ℂ) • heisOr0 G.N p.vW p.vE + (p.wV : ℂ) • heisOr0 G.N p.vN p.vS).sum := by
      rw [← hsm4, List.map_map]
      have hgen : ∀ (l : List (Fin M)),
          (l.flatMap fun k => (gs k).targetEdges.map fun e => (e.w : ℂ) • heisenberg G.N e.u e.v).sum =
          (l.map fun k =>
            let p := pairs[k.val]
            (4 : ℂ) • ((p.wH : ℂ) • heisOr0 G.N p.vW p.vE + (p.wV : ℂ) • heisOr0 G.N p.vN p.vS)).sum := by
        intro l; induction l with
        | nil => simp
        | cons k tl ih =>
          simp only [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
          congr 1
          have hok := hpairs_ok pairs[k.val] (List.getElem_mem k.isLt)
          dsimp only [gs, DimerGadget.targetEdges]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_add, smul_smul]
          rw [heisOr0_of_lt hok.2.1 hok.2.2.1, heisOr0_of_lt hok.2.2.2.2.1 hok.2.2.2.1]
          congr 1 <;> (congr 1; push_cast; ring)
      rw [hgen (List.finRange M)]
      congr 1; apply List.ext_getElem (by simp [M])
      intro i hi _; simp [Function.comp_apply]
    rw [hRHS, hmat_split, smul_add, ← hLHS2, ← hLHS1]
  have hsim_mat : (P.toGridHeisInt.toSignedHeisHam hwfP).toMatrix =
      (parallelDimerSimHam H_keep gs (((2 * s0 : ℕ) : ℝ) ^ 2)).toMatrix := by
    dsimp only [SignedHeisHam.toMatrix, GridHeisInt.toSignedHeisHam, parallelDimerSimHam, dimerH0Ham,
      parallelDimerVeHam, parallelDimerVmHam]
    congr 1
    · congr 1
      have hself_eq : (∑ k : Fin M, (gs k).selfShift) =
          ((pairs.map fun p => 6 * (p.wH.natAbs * p.wH.natAbs + p.wV.natAbs * p.wV.natAbs + 2)).sum : ℕ) := by
        have h1 : ∀ k : Fin M, (gs k).selfShift =
            ((6 * (pairs[k.val].wH.natAbs * pairs[k.val].wH.natAbs +
              pairs[k.val].wV.natAbs * pairs[k.val].wV.natAbs + 2) : ℕ) : ℝ) := fun k => by
          dsimp only [gs, DimerGadget.selfShift]
          have hH : ((pairs[k.val].wH.natAbs * pairs[k.val].wH.natAbs : ℕ) : ℝ) = (pairs[k.val].wH : ℝ) ^ 2 := by
            push_cast; rw [← sq, ← abs_intCast_eq_natAbs, sq_abs]
          have hV : ((pairs[k.val].wV.natAbs * pairs[k.val].wV.natAbs : ℕ) : ℝ) = (pairs[k.val].wV : ℝ) ^ 2 := by
            push_cast; rw [← sq, ← abs_intCast_eq_natAbs, sq_abs]
          push_cast at hH hV ⊢; linarith
        simp_rw [h1]
        rw [← Nat.cast_sum]; congr 1
        rw [← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp [M])
        intro i hi _; simp [List.getElem_ofFn, M]
      dsimp only [P, GridPathInt.toGridHeisInt, crossingStepStruct, H_keep]
      rw [hself_eq]
      generalize (pairs.map fun p => 6 * (p.wH.natAbs * p.wH.natAbs + p.wV.natAbs * p.wV.natAbs + 2)).sum = S_val
      change (((4 * G.constShift + ((6 * (s0 * s0 * M) + S_val : ℕ) : ℤ) : ℤ) : ℝ) : ℂ) =
        (((((2 * s0 : ℕ) : ℝ) ^ 2) * (3 * (M : ℝ) / 2) + (4 * (G.constShift : ℝ) + (S_val : ℝ)) : ℝ) : ℂ)
      push_cast; ring
    · have hsqrt : Real.sqrt (((2 * s0 : ℕ) : ℝ) ^ 2) = ((2 * s0 : ℕ) : ℝ) :=
        Real.sqrt_sq (Nat.cast_nonneg _)
      rw [hsqrt]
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
      have hsum_fm_M : ∀ {α : Type} (l : List α) (f : α → List (Matrix (Fin (2 ^ (G.N + 2 * M))) (Fin (2 ^ (G.N + 2 * M))) ℂ)),
          (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
        intro α l f; induction l with | nil => simp | cons a tl ih => simp [List.flatMap_cons, List.sum_append, ih]
      rw [hattach_eq P.toGridHeisInt.N P.toGridHeisInt.edges hwfP.2.2.1]
      dsimp only [P, GridPathInt.toGridHeisInt, crossingStepStruct]
      simp only [List.map_append, List.sum_append]
      have htri_mat : (((triEdges.map fun e => ((e.1, e.2.1, (4 * e.2.2 : ℤ)), ([] : List Point))).map Prod.fst).map fun e =>
            (e.2.2 : ℂ) • heisOr0 (G.N + 2 * M) e.1 e.2.1).sum =
          ((H_keep.edges.map (SignedHeisEdge.liftOrig (M := M))).map fun e => (e.w : ℂ) • heisenberg (G.N + 2 * M) e.u e.v).sum := by
        dsimp only [H_keep]
        rw [List.map_map, List.map_map, List.map_map, List.map_map]
        congr 1; apply List.ext_getElem (by simp)
        intro i hi _
        have hiT : i < triEdges.length := by simpa using hi
        have he := hE_ok (triEdges[i]'hiT) (List.mem_filter.mp (List.getElem_mem hiT)).1
        simp only [List.getElem_map, List.getElem_attach, Function.comp_apply, SignedHeisEdge.liftOrig, origEmb]
        rw [heisOr0_of_lt (by omega) (by omega)]; push_cast; rfl
      let mH0 : Fin M → Matrix (Fin (2 ^ (G.N + 2 * M))) (Fin (2 ^ (G.N + 2 * M))) ℂ := fun k =>
        ((((((2 * s0 : ℕ) : ℝ) ^ 2 * (1 / 2) : ℝ) : ℂ)) • heisenberg (G.N + 2 * M) (dimerA G.N M k) (dimerB G.N M k))
      let mVm : Fin M → Matrix (Fin (2 ^ (G.N + 2 * M))) (Fin (2 ^ (G.N + 2 * M))) ℂ := fun k =>
        (((gs k).vmEdges k).map fun e => ((((2 * s0 : ℕ) : ℝ) * e.w : ℝ) : ℂ) • heisenberg (G.N + 2 * M) e.u e.v).sum
      let mVe : Fin M → Matrix (Fin (2 ^ (G.N + 2 * M))) (Fin (2 ^ (G.N + 2 * M))) ℂ := fun k =>
        (((gs k).veEdges.map (SignedHeisEdge.liftOrig (M := M))).map fun e => (e.w : ℂ) • heisenberg (G.N + 2 * M) e.u e.v).sum
      have hH0_s : (((List.finRange M).map fun k =>
            ({ u := dimerA G.N M k, v := dimerB G.N M k, hne := dimerA_ne_dimerB G.N M k, w := (1 / 2 : ℝ) } :
              SignedHeisEdge (G.N + 2 * M))).map (fun e => { e with w := (((2 * s0 : ℕ) : ℝ) ^ 2) * e.w }) |>.map
            fun e => (e.w : ℂ) • heisenberg (G.N + 2 * M) e.u e.v).sum = ((List.finRange M).map mH0).sum := by
        rw [List.map_map, List.map_map]; rfl
      have hVm_s : ((((List.finRange M).flatMap fun k => (gs k).vmEdges k).map fun e =>
            { e with w := ((2 * s0 : ℕ) : ℝ) * e.w }).map
            fun e => (e.w : ℂ) • heisenberg (G.N + 2 * M) e.u e.v).sum = ((List.finRange M).map mVm).sum := by
        simp only [List.map_flatMap, hsum_fm_M, List.map_map]; rfl
      have hVe_s : ((((List.finRange M).flatMap fun k => (gs k).veEdges).map
            (SignedHeisEdge.liftOrig (M := M))).map
            fun e => (e.w : ℂ) • heisenberg (G.N + 2 * M) e.u e.v).sum = ((List.finRange M).map mVe).sum := by
        rw [List.map_flatMap, List.map_flatMap, hsum_fm_M]
      have hcp_mat : (((((List.range M).flatMap fun k =>
            match pairs[k]? with | some p => crossEmitOneStruct G.N s0 p k | none => []).map Prod.fst).map fun (e : ℕ × ℕ × ℤ) =>
            (e.2.2 : ℂ) • heisOr0 (G.N + 2 * M) e.1 e.2.1)).sum =
          ((List.finRange M).map fun k => mH0 k + mVm k + mVe k).sum := by
        rw [List.map_flatMap, List.map_flatMap, hsum_fm_M]
        have hfl_eq : ((List.range M).map fun k =>
            (((match pairs[k]? with | some p => crossEmitOneStruct G.N s0 p k | none => []).map Prod.fst).map fun (e : ℕ × ℕ × ℤ) =>
              (e.2.2 : ℂ) • heisOr0 (G.N + 2 * M) e.1 e.2.1).sum) =
            (List.finRange M).map fun k => mH0 k + mVm k + mVe k := by
          apply List.ext_getElem (by simp)
          intro k hk _
          have hkM : k < M := by simpa using hk
          simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, List.getElem?_eq_getElem hkM]
          set kf : Fin M := ⟨k, hkM⟩
          set p := pairs[k]'hkM
          have hne := hpair_ne kf
          dsimp only [mH0, mVm, mVe, gs, DimerGadget.vmEdges, DimerGadget.veEdges,
            SignedHeisEdge.liftOrig, origEmb, dimerA, dimerB, kf]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hheis : ∀ (u v : ℕ) (hu : u < G.N + 2 * M) (hv : v < G.N + 2 * M),
              heisenberg (G.N + 2 * M) ⟨u, hu⟩ ⟨v, hv⟩ = heisOr0 (G.N + 2 * M) u v := fun u v hu hv =>
            (heisOr0_of_lt hu hv).symm
          simp only [hheis]
          exact crossEmitOneStruct_sum_eq (G.N + 2 * M) G.N s0 k p
                (fun h => hne.1 (Fin.ext h)) (fun h => hne.2.2.2.2.2 (Fin.ext h))
                (fun h => hne.2.1 (Fin.ext h)) (fun h => hne.2.2.2.2.1 (Fin.ext h))
        rw [hfl_eq]
      have hsum3 : ∀ (l : List (Fin M)) (f g h : Fin M → Matrix (Fin (2 ^ (G.N + 2 * M))) (Fin (2 ^ (G.N + 2 * M))) ℂ),
          (l.map fun x => f x + g x + h x).sum = (l.map f).sum + (l.map g).sum + (l.map h).sum := by
        intro l f g h; induction l with
        | nil => simp
        | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; abel
      rw [htri_mat, hcp_mat, hsum3, hH0_s, hVm_s, hVe_s]
      abel
  have herr : |groundEnergy (P.toGridHeisInt.toSignedHeisHam hwfP).toMatrix -
      4 * groundEnergy (G.toSignedHeisHam hwf).toMatrix| ≤ 1 := by
    rw [hsim_mat]
    have hE4 := (signedHeisHam_smul4_groundEnergy (G.toSignedHeisHam hwf)).2
    have hE4' := (signedHeisHam_smul4_groundEnergy (G.toSignedHeisHam hwf)).1
    rw [← hE4, hE4', ← htgt_mat]
    exact hbdl
  obtain ⟨hgapP, hYP, hNP⟩ := gap4_step hgap herr
  have hdimerW_bd : dimerW P.constShift (P.items.map Prod.fst) ≤
      10 ^ 20 * ((G.edges.length + 1) * W) ^ 20 := by
    set U := (G.edges.length + 1) * W
    have hU_ge1 : 1 ≤ U := Nat.mul_pos (Nat.succ_pos _) hW_ge1
    have hW_U : W ≤ U := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hM_U : M + 1 ≤ U := le_trans (by omega : M + 1 ≤ G.edges.length + 1) (Nat.le_mul_of_pos_right _ hW_ge1)
    have hΛ_U : Λ_nat ≤ 101 * U ^ 3 := by
      have h1 : (M + 1) * W * W ≤ U ^ 3 := by
        rw [show U ^ 3 = U * U * U by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul hM_U hW_U) hW_U
      have h2 : 1 ≤ U ^ 3 := one_le_pow₀ hU_ge1
      have h100 : 100 * (M + 1) * W * W = 100 * ((M + 1) * W * W) := by ring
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
    have hadd_sum_le : (pairs.map fun p => 6 * (p.wH.natAbs * p.wH.natAbs + p.wV.natAbs * p.wV.natAbs + 2)).sum ≤
        24 * M * (W * W) := by
      have hgen : ∀ l : List CrossPairS, (∀ p ∈ l, p.wH.natAbs ≤ W ∧ p.wV.natAbs ≤ W) →
          (l.map fun p => 6 * (p.wH.natAbs * p.wH.natAbs + p.wV.natAbs * p.wV.natAbs + 2)).sum ≤
          24 * l.length * (W * W) := by
        intro l hl; induction l with
        | nil => simp
        | cons p tl ih =>
          have ⟨h1, h2⟩ := hl p (List.mem_cons_self ..)
          have h1sq := Nat.mul_le_mul h1 h1
          have h2sq := Nat.mul_le_mul h2 h2
          have h1w : 1 ≤ W * W := Nat.mul_pos hW_ge1 hW_ge1
          have ihtl := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          nlinarith only [h1sq, h2sq, h1w, ihtl]
      exact hgen pairs hpair_w_le
    have hcs_bd : P.constShift.natAbs ≤ 4 * W + 6 * (s0 * s0) * M + 24 * M * (W * W) := by
      dsimp only [P, crossingStepStruct]
      have h1 := Int.natAbs_add_le (4 * G.constShift)
        (((6 * (s0 * s0 * M) + (pairs.map fun p => 6 * (p.wH.natAbs * p.wH.natAbs + p.wV.natAbs * p.wV.natAbs + 2)).sum : ℕ) : ℤ))
      have h2 : (4 * G.constShift).natAbs = 4 * G.constShift.natAbs := by
        rw [Int.natAbs_mul]; rfl
      have h3 : G.constShift.natAbs ≤ W := by dsimp only [W, dimerW]; omega
      rw [h2, Int.natAbs_natCast] at h1
      have h4 : 6 * (s0 * s0 * M) = 6 * (s0 * s0) * M := by ring
      linarith only [h1, h3, h4, hadd_sum_le]
    have htri_w : (((triEdges.map fun e => ((e.1, e.2.1, 4 * e.2.2), ([] : List Point))).map Prod.fst).map
        fun e => e.2.2.natAbs).sum ≤ 4 * W := by
      rw [List.map_map, List.map_map]
      have hgen : ∀ l : List (ℕ × ℕ × ℤ),
          (l.map fun e => (4 * e.2.2).natAbs).sum = 4 * (l.map fun e => e.2.2.natAbs).sum := by
        intro l; induction l with
        | nil => simp
        | cons e tl ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih, Int.natAbs_mul]
          have h4 : (4 : ℤ).natAbs = 4 := rfl
          rw [h4]; ring
      have hfilt : (triEdges.map fun e => e.2.2.natAbs).sum ≤ (G.edges.map fun e => e.2.2.natAbs).sum := by
        have hgen2 : ∀ l : List (ℕ × ℕ × ℤ), ((l.filter fun e => crossKindG G e == 0).map fun e => e.2.2.natAbs).sum ≤
            (l.map fun e => e.2.2.natAbs).sum := by
          intro l; induction l with
          | nil => simp
          | cons e tl ih =>
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            by_cases h0 : crossKindG G e = 0 <;> simp [h0] <;> omega
        exact hgen2 G.edges
      change (triEdges.map fun e => (4 * e.2.2).natAbs).sum ≤ 4 * W
      rw [hgen]; dsimp only [W, dimerW]; omega
    have hcp_w : (((((List.range M).flatMap fun k =>
          match pairs[k]? with | some p => crossEmitOneStruct G.N s0 p k | none => []).map Prod.fst).map
        fun e => e.2.2.natAbs)).sum ≤ M * (2 * (s0 * s0) + 16 * s0 * W + 16 * (W * W)) := by
      have hsum_fm_N : ∀ (l : List ℕ) (f : ℕ → List ℕ),
          (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
        intro l f; induction l with | nil => simp | cons a tl ih => simp [List.flatMap_cons, List.sum_append, ih]
      rw [List.map_flatMap, List.map_flatMap, hsum_fm_N]
      have horient_na : ∀ (u v : ℕ) (w : ℤ) (pts : List Point), (orientPathItem u v w pts).1.2.2.natAbs = w.natAbs := by
        intro u v w pts; unfold orientPathItem; split_ifs <;> rfl
      have hterm : ∀ k ∈ List.range M,
          ((((match pairs[k]? with | some p => crossEmitOneStruct G.N s0 p k | none => []).map Prod.fst).map
            fun (e : ℕ × ℕ × ℤ) => e.2.2.natAbs).sum) ≤ 2 * (s0 * s0) + 16 * s0 * W + 16 * (W * W) := by
        intro k hk; rw [List.mem_range] at hk
        simp only [List.getElem?_eq_getElem hk, crossEmitOneStruct, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, horient_na]
        have ⟨h1, h2⟩ := hpair_w_le (pairs[k]'hk) (List.getElem_mem hk)
        have h1w : 1 ≤ W := hW_ge1
        have hww : 1 ≤ W * W := Nat.mul_pos hW_ge1 hW_ge1
        have hmul_w : (pairs[k]'hk).wH.natAbs * (pairs[k]'hk).wV.natAbs ≤ W * W := Nat.mul_le_mul h1 h2
        simp only [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_neg]
        have h4 : (4 : ℤ).natAbs = 4 := rfl
        rw [h4]
        nlinarith only [h1, h2, h1w, hww, hmul_w]
      have hsum_le : ∀ (l : List ℕ) (f : ℕ → ℕ) (B : ℕ), (∀ k ∈ l, f k ≤ B) → (l.map f).sum ≤ l.length * B := by
        intro l f B hB; induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := hB a (List.mem_cons_self ..)
          have h2 := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
          nlinarith only [h1, h2]
      simpa [List.length_range] using hsum_le (List.range M) _ _ hterm
    have hpow_mono : ∀ {a b : ℕ}, a ≤ b → U ^ a ≤ U ^ b := fun h => Nat.pow_le_pow_right hU_ge1 h
    have hU1_19 : U ≤ U ^ 19 := by simpa using hpow_mono (a := 1) (b := 19) (by omega)
    have hU3_19 : U ^ 3 ≤ U ^ 19 := hpow_mono (by omega)
    have hU11_19 : U ^ 11 ≤ U ^ 19 := hpow_mono (by omega)
    have hU19_20 : U ^ 19 ≤ U ^ 20 := hpow_mono (by omega)
    have h1_19 : 1 ≤ U ^ 19 := one_le_pow₀ hU_ge1
    have hM_le_U : M ≤ U := by clear * - hM_U; omega
    have hM_s0sq : M * (s0 * s0) ≤ (400 * 101 ^ 3) ^ 2 * U ^ 19 := by
      have h1 := Nat.mul_le_mul hM_le_U hs0sq_U
      have h2 : U * ((400 * 101 ^ 3) ^ 2 * U ^ 18) = (400 * 101 ^ 3) ^ 2 * U ^ 19 := by ring
      linarith only [h1, h2]
    have hM_s0_W : M * s0 * W ≤ 400 * 101 ^ 3 * U ^ 11 := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul hM_le_U hs0_U) hW_U
      have h2 : U * (400 * 101 ^ 3 * U ^ 9) * U = 400 * 101 ^ 3 * U ^ 11 := by ring
      linarith only [h1, h2]
    have hM_WW : M * (W * W) ≤ U ^ 3 := by
      have h1 := Nat.mul_le_mul hM_le_U (Nat.mul_le_mul hW_U hW_U)
      have h2 : U * (U * U) = U ^ 3 := by ring
      linarith only [h1, h2]
    have htot_edges : ((P.items.map Prod.fst).map fun e => e.2.2.natAbs).sum ≤
        4 * W + M * (2 * (s0 * s0) + 16 * s0 * W + 16 * (W * W)) := by
      dsimp only [P, crossingStepStruct]
      rw [List.map_append, List.map_append, List.sum_append]
      exact Nat.add_le_add htri_w hcp_w
    dsimp only [dimerW]
    have hcoeff_bd : 8 * (400 * 101 ^ 3) ^ 2 + 16 * (400 * 101 ^ 3) + 50 ≤ 10 ^ 20 := by decide
    have hsum_bd : 1 + P.constShift.natAbs + ((P.items.map Prod.fst).map fun e => e.2.2.natAbs).sum ≤
        (8 * (400 * 101 ^ 3) ^ 2 + 16 * (400 * 101 ^ 3) + 50) * U ^ 19 := by
      have hM_exp : M * (2 * (s0 * s0) + 16 * s0 * W + 16 * (W * W)) =
          2 * (M * (s0 * s0)) + 16 * (M * s0 * W) + 16 * (M * (W * W)) := by ring
      have hcs_exp : 6 * (s0 * s0) * M = 6 * (M * (s0 * s0)) := by ring
      nlinarith only [hcs_bd, htot_edges, hM_exp, hcs_exp, hM_s0sq, hM_s0_W, hM_WW, hW_U, h1_19, hU1_19, hU3_19, hU11_19]
    calc 1 + P.constShift.natAbs + ((P.items.map Prod.fst).map fun e => e.2.2.natAbs).sum
        ≤ (8 * (400 * 101 ^ 3) ^ 2 + 16 * (400 * 101 ^ 3) + 50) * U ^ 19 := hsum_bd
      _ ≤ 10 ^ 20 * U ^ 19 := Nat.mul_le_mul_right _ hcoeff_bd
      _ ≤ 10 ^ 20 * U ^ 20 := Nat.mul_le_mul_left _ hU19_20
  refine ⟨hdimerW_bd, hgapP, ?_, ?_, hYP, hNP⟩
  · dsimp only [P, crossingStepStruct]; omega
  · dsimp only [P, crossingStepStruct]; omega

/-- **MASTER STAGE 9 SPECIFICATION (`stage9Struct` / `stage9Flat`)**:
    Given ANY `PathInv 0` `GridPathInt` whose underlying `GridHeisInt` satisfies `CrossingInv cs`
    (the exact output of `stage8Struct_spec`!), produces a well-formed `GridHeisInt` where
    **EVERY EDGE IS A UNIT TRIANGULAR-LATTICE EDGE (`triAdj`)**, with exact `stage9Flat` agreement,
    linear site/edge blowup, explicit polynomial weight bound, gap `≥ 4`, and exact YES/NO soundness! -/
theorem stage9Struct_spec (P : GridPathInt) (cs : List Point)
    (hpath0 : P.PathInv 0) (hcross : P.toGridHeisInt.CrossingInv cs)
    (hgap : P.alpha + 4 ≤ P.beta) :
    let G' := stage9Struct P
    stage9Flat (gridPathIntToNatList P) = gridHeisIntToNatList G' ∧
    G'.WellFormed ∧
    (∀ e ∈ G'.edges, triAdj (G'.sites[e.1]?.getD (0, 0)) (G'.sites[e.2.1]?.getD (0, 0))) ∧
    G'.N ≤ P.N + 131 * P.items.length ∧
    G'.edges.length ≤ 135 * P.items.length ∧
    dimerW G'.constShift G'.edges ≤
      dimerWIter 4 ((P.items.length + 1) * dimerW P.constShift (P.items.map Prod.fst)) ∧
    G'.alpha + 4 ≤ G'.beta ∧
    G'.alpha.natAbs ≤ 256 * (P.alpha.natAbs + 1) ∧
    G'.beta.natAbs ≤ 256 * (P.beta.natAbs + 1) ∧
    ∀ (hwf' : G'.WellFormed),
      (groundEnergy (P.toGridHeisInt.toSignedHeisHam hpath0.1).toMatrix ≤ (P.alpha : ℝ) →
        groundEnergy (G'.toSignedHeisHam hwf').toMatrix ≤ (G'.alpha : ℝ)) ∧
      ((P.beta : ℝ) ≤ groundEnergy (P.toGridHeisInt.toSignedHeisHam hpath0.1).toMatrix →
        (G'.beta : ℝ) ≤ groundEnergy (G'.toSignedHeisHam hwf').toMatrix) := by
  intro G'
  have hstrip0 := stripEmptyPathsFlat_eq P hpath0
  have hcross_fl := crossingStepFlat_eq P.toGridHeisInt cs hcross
  obtain ⟨hinv1, hch1, hN1, hE1⟩ := crossingStepStruct_geom P.toGridHeisInt cs hcross
  obtain ⟨hW1, hgap1, ha1, hb1, hY1, hN1_sp⟩ :=
    crossingStepStruct_spectral P.toGridHeisInt cs hcross hgap hinv1.1
  set P1 := crossingStepStruct P.toGridHeisInt
  obtain ⟨hsub_fl, hinv2, hN2, hE2, hW2, hgap2, ha2, hb2, hch2, hsp2⟩ :=
    subdivPathStepIter_spec 3 P1 10 hinv1 (by decide) hgap1
  set P2 := subdivPathStepStruct^[3] P1
  have hstrip2 := stripEmptyPathsFlat_eq P2 hinv2
  -- Flat agreement:
  have hflat : stage9Flat (gridPathIntToNatList P) = gridHeisIntToNatList G' := by
    unfold stage9Flat
    rw [hstrip0, hcross_fl, hsub_fl, hstrip2]
    rfl
  -- Every edge of `G' = P2.toGridHeisInt` is `triAdj`!
  have htri : ∀ e ∈ G'.edges, triAdj (G'.sites[e.1]?.getD (0, 0)) (G'.sites[e.2.1]?.getD (0, 0)) := by
    intro e he
    rcases List.mem_map.mp he with ⟨it, hit, rfl⟩
    have hpts0 : it.2 = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hinv2.2.1 it hit).2)
    have hstep : isChainStep (P2.sites[it.1.1]?.getD (0, 0)) (P2.sites[it.1.2.1]?.getD (0, 0)) (P2.itemChain it) := by
      dsimp only [GridPathInt.itemChain]; rw [hpts0]; exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨it1, hit1, hstep1⟩ := (hch2 _ _).mp ⟨it, hit, hstep⟩
    exact hch1 it1 hit1 _ _ hstep1
  -- Weight bound via `dimerWIter_mono 3`:
  have hdimerW : dimerW G'.constShift G'.edges ≤
      dimerWIter 4 ((P.items.length + 1) * dimerW P.constShift (P.items.map Prod.fst)) := by
    set U := (P.items.length + 1) * dimerW P.constShift (P.items.map Prod.fst)
    have hW_pos : 1 ≤ dimerW P.constShift (P.items.map Prod.fst) := by unfold dimerW; omega
    have hE1_U : P1.items.length + 1 ≤ 5 * U := by
      have h1 : P.items.length + 1 ≤ U := Nat.le_mul_of_pos_right _ hW_pos
      have h2 : P1.items.length ≤ 5 * P.items.length := by simpa [GridPathInt.toGridHeisInt] using hE1
      clear * - h1 h2; omega
    have hstep : (P1.items.length + 1) * dimerW P1.constShift (P1.items.map Prod.fst) ≤ 10 ^ 21 * U ^ 21 := by
      have hW1' : dimerW P1.constShift (P1.items.map Prod.fst) ≤ 10 ^ 20 * U ^ 20 := by
        simpa [GridPathInt.toGridHeisInt] using hW1
      have h1 := Nat.mul_le_mul hE1_U hW1'
      have h2 : 5 * U * (10 ^ 20 * U ^ 20) = 5 * 10 ^ 20 * U ^ 21 := by ring
      have h3 : 5 * 10 ^ 20 * U ^ 21 ≤ 10 ^ 21 * U ^ 21 := Nat.mul_le_mul_right _ (by decide)
      clear * - h1 h2 h3; omega
    exact le_trans hW2 (dimerWIter_mono 3 hstep)
  have hE1' : P1.items.length ≤ 5 * P.items.length := by simpa [GridPathInt.toGridHeisInt] using hE1
  have hN1' : P1.N ≤ P.N + P.items.length := by simpa [GridPathInt.toGridHeisInt] using hN1
  have ha1' : P1.alpha.natAbs + 1 ≤ 4 * (P.alpha.natAbs + 1) := by
    have : P1.alpha.natAbs ≤ 4 * P.alpha.natAbs + 1 := ha1; clear * - this; omega
  have hb1' : P1.beta.natAbs + 1 ≤ 4 * (P.beta.natAbs + 1) := by
    have : P1.beta.natAbs ≤ 4 * P.beta.natAbs + 1 := hb1; clear * - this; omega
  have hG'N : G'.N = P2.N := rfl
  have hG'E : G'.edges.length = P2.items.length := by simp [G', stage9Struct, P2, P1, GridPathInt.toGridHeisInt]
  have hG'a : G'.alpha = P2.alpha := rfl
  have hG'b : G'.beta = P2.beta := rfl
  refine ⟨hflat, hinv2.1, htri,
    by rw [hG'N]; clear * - hN1' hN2 hE1'; omega,
    by rw [hG'E]; clear * - hE1' hE2; omega,
    hdimerW, hgap2,
    by rw [hG'a]; clear * - ha1' ha2; omega,
    by rw [hG'b]; clear * - hb1' hb2; omega,
    fun hwf' => ⟨fun h => (hsp2 hwf').1 (hY1 h), fun h => (hsp2 hwf').2 (hN1_sp h)⟩⟩


end Stage9

end QMC.QMA
