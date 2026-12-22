import QMC.QMA.Sec8Stage1Params

set_option backward.isDefEq.respectTransparency false

/-!
# `prependFalse` Verified `RAMProg 2` Adapter (`Sec8Stage1RAM.lean`)
-/

namespace QMC.QMA.Sec8Stage1

open QAlgorithms.Complexity QMC.QMA.PolyRAM QMC.QMA.RoutingRAM QMC.QMA.RoutingCompile

/-! ### 1. `prependFalse`: `encNatList xs ↦ encBudgetList 0 xs` -/

/-- Prepend `false` (`= encNat 0`) to any bitstring. -/
def prependFalse (s : Str) : Str := false :: s

lemma liftBudgetListFn_prependFalse (f : List ℕ → Option (ℕ × List ℕ)) (s : Str) :
    liftBudgetListFn (fun _ xs => f xs) (prependFalse s) =
      match decNatList s with
      | none => []
      | some xs =>
        match f xs with
        | none => []
        | some (b, outXs) => encBudgetList b outXs := by
  unfold liftBudgetListFn decBudgetList prependFalse
  have h0 : decNat (false :: s) = some (0, s) := by
    simpa [encNat] using decNat_encNat 0 s
  rw [h0]
  dsimp only
  cases decNatList s <;> rfl

/-- 2-register `RAMProg 2` computing `prependFalse s = false :: s` in `O(|s|)` steps. -/
private def progPrependFalse : RAMProg 2 :=
  rSeq [
    .setConst 0 0,
    .writeOut 0,
    .readInp 0,
    .whileNz 0 (rSeq [
      .setConst 1 1,
      .sub 0 1 1,
      .writeOut 1,
      .readInp 0
    ])
  ]

theorem prependFalse_polyTimeComputable : PolyTimeComputable prependFalse := by
  refine RAMProg.polyTimeComputable progPrependFalse prependFalse
    (Polynomial.C 6 * Polynomial.X + Polynomial.C 10) (Polynomial.C 4) (Polynomial.C 1) fun x => ?_
  have hB : ∀ v ≤ 2, (bitsOfNat v).length ≤ 4 := fun v hv =>
    bitsOfNat_length_le_of_lt (by omega : v < 2 ^ 4)
  have hrv_le : ∀ l : Str, readInpVal l ≤ 2 := fun l => by
    cases l with
    | nil => simp [readInpVal]
    | cons b _ => cases b <;> simp [readInpVal]
  have hinit : ValBounded (RAMState.init (R := 2) x) 2 1 := ValBounded.init x 2 1
  -- Step 1: setConst 0 0; writeOut 0; readInp 0
  let s1 := (RAMState.init (R := 2) x).setReg 0 0
  have hbd1 : ValBounded s1 2 1 := hinit.setReg (by omega)
  let s2 : RAMState 2 := { s1 with out := s1.out ++ [false] }
  have hbd2 : ValBounded s2 2 1 := ⟨hbd1.1, hbd1.2.1, hbd1.2.2⟩
  let s3 : RAMState 2 := { s2 with regs := Function.update s2.regs 0 (readInpVal s2.inp), inp := s2.inp.tail }
  have hbd3 : ValBounded s3 2 1 := by
    refine ⟨fun i => ?_, hbd2.2.1, hbd2.2.2⟩
    dsimp only [s3]; by_cases hi : i = 0
    · subst hi; simp [hrv_le]
    · simp [hi, hbd2.1 i]
  -- Loop invariant for copying remaining `rem` into `out`
  have hloop : ∀ (rem : Str) (st : RAMState 2),
      ValBounded st 2 1 →
      st.regs 0 = readInpVal rem →
      st.inp = rem.tail →
      ∃ st' : RAMState 2, st'.out = st.out ++ rem ∧
        (RAMProg.whileNz 0 (rSeq [.setConst 1 1, .sub 0 1 1, .writeOut 1, .readInp 0])).ExecIn
          st st' (5 * rem.length + 2) 4 1 := by
    intro rem
    induction rem with
    | nil =>
      intro st hbd hr0 _
      have hz : st.regs 0 = 0 := by simpa [readInpVal] using hr0
      exact ⟨st, by simp, ⟨1, by omega, .whileNz_false (hbd.toBounded hB) hz⟩⟩
    | cons b tl ih =>
      intro st hbd hr0 hinp
      have hnz : st.regs 0 ≠ 0 := by cases b <;> simp [readInpVal] at hr0 <;> omega
      let t1 := st.setReg 1 1
      have hb1 : ValBounded t1 2 1 := hbd.setReg (by omega)
      let t2 := t1.setReg 1 (t1.regs 0 - t1.regs 1)
      have hb2 : ValBounded t2 2 1 := hb1.setReg (by have := hb1.1 0; omega)
      have ht2_1 : t2.regs 1 = if b then 1 else 0 := by
        cases b <;> simp [t2, t1, RAMState.setReg, hr0, readInpVal]
      let t3 : RAMState 2 := { t2 with out := t2.out ++ [decide (t2.regs 1 ≠ 0)] }
      have hb3 : ValBounded t3 2 1 := ⟨hb2.1, hb2.2.1, hb2.2.2⟩
      have ht3_inp : t3.inp = tl := by simpa [t3, t2, t1, RAMState.setReg] using hinp
      let t4 : RAMState 2 := { t3 with regs := Function.update t3.regs 0 (readInpVal t3.inp), inp := t3.inp.tail }
      have hb4 : ValBounded t4 2 1 := by
        refine ⟨fun i => ?_, hb3.2.1, hb3.2.2⟩
        dsimp only [t4]; by_cases hi : i = 0
        · subst hi; simp [hrv_le]
        · simp [hi, hb3.1 i]
      have ht4_r0 : t4.regs 0 = readInpVal tl := by simp [t4, ht3_inp]
      have ht4_inp : t4.inp = tl.tail := by simp [t4, ht3_inp]
      obtain ⟨st', hout', hex'⟩ := ih t4 hb4 ht4_r0 ht4_inp
      have hbody : (rSeq [.setConst 1 1, .sub 0 1 1, .writeOut 1, .readInp 0]).ExecIn st t4 4 4 1 := by
        have h1 : (RAMProg.setConst 1 1).ExecIn st t1 1 4 1 :=
          ⟨1, le_rfl, .setConst (hbd.toBounded hB) (hb1.toBounded hB)⟩
        have h2 : (RAMProg.sub 0 1 1).ExecIn t1 t2 1 4 1 :=
          ⟨1, le_rfl, .sub (hb1.toBounded hB) (hb2.toBounded hB)⟩
        have h3 : (RAMProg.writeOut 1).ExecIn t2 t3 1 4 1 :=
          ⟨1, le_rfl, .writeOut (hb2.toBounded hB)⟩
        have h4 : (RAMProg.readInp 0).ExecIn t3 t4 1 4 1 :=
          ⟨1, le_rfl, .readInp (hb3.toBounded hB) (hb4.toBounded hB)⟩
        exact (h1.seq (h2.seq (h3.seq h4))).mono (by omega) le_rfl le_rfl
      obtain ⟨kb, hkb, hxb⟩ := hbody
      obtain ⟨kl, hkl, hxl⟩ := hex'
      refine ⟨st', ?_, ⟨1 + kb + kl, by simp only [List.length_cons]; omega, .whileNz_true hnz hxb hxl⟩⟩
      have hb_eq : decide (t2.regs 1 ≠ 0) = b := by rw [ht2_1]; cases b <;> rfl
      have ht4_out : t4.out = st.out ++ [b] := by dsimp only [t4, t3]; rw [hb_eq]; rfl
      rw [hout', ht4_out, List.append_assoc]; rfl
  have hs3_r0 : s3.regs 0 = readInpVal x := by simp [s3, s2, s1, RAMState.setReg, RAMState.init]
  have hs3_inp : s3.inp = x.tail := by simp [s3, s2, s1, RAMState.setReg, RAMState.init]
  obtain ⟨st', hout', hex_loop⟩ := hloop x s3 hbd3 hs3_r0 hs3_inp
  have h1 : (RAMProg.setConst 0 0).ExecIn (RAMState.init x) s1 1 4 1 :=
    ⟨1, le_rfl, .setConst (hinit.toBounded hB) (hbd1.toBounded hB)⟩
  have h2 : (RAMProg.writeOut 0).ExecIn s1 s2 1 4 1 := by
    refine ⟨1, le_rfl, ?_⟩
    have h := RAMProg.ExecExact.writeOut (src := (0 : Fin 2)) (hbd1.toBounded hB)
    have h0 : decide (s1.regs 0 ≠ 0) = false := by simp [s1, RAMState.setReg]
    simpa [s2, h0] using h
  have h3 : (RAMProg.readInp 0).ExecIn s2 s3 1 4 1 :=
    ⟨1, le_rfl, .readInp (hbd2.toBounded hB) (hbd3.toBounded hB)⟩
  have hs3_out : s3.out = [false] := by simp [s3, s2, s1, RAMState.setReg, RAMState.init]
  refine ⟨st', ?_, ?_⟩
  · rw [hout', hs3_out]; rfl
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact (h1.seq (h2.seq (h3.seq hex_loop))).mono (by omega) le_rfl le_rfl

end QMC.QMA.Sec8Stage1
