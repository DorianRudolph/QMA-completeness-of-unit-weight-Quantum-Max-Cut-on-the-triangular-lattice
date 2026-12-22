import QMC.QMA.Sec8MatRAM
import QMC.QMA.RoutingCompile

set_option backward.isDefEq.respectTransparency false

/-!
# Polymorphic-Register Stage Compiler and Log2/Pow2 RAM Primitives (`Sec8Stage2RAM_Prim.lean`)
-/

namespace QMC.QMA.Sec8Stage2RAM

open QAlgorithms.Complexity
open QMC.QMA.PolyRAM QMC.QMA.RoutingRAM QMC.QMA.RoutingCompile
open QMC.QMA.SpectralApprox QMC.QMA.Sec8MatRAM

/-! ## Section 1: Prefix-Sum Helper, Encoding & Polymorphic-Register Stage Compiler -/

/-- Prefix sum `∑_{i < k} f i` over `Fin d` (for loop invariants). -/
def finPrefSum {d : ℕ} (f : Fin d → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => finPrefSum f k + if hk : k < d then f ⟨k, hk⟩ else 0

lemma finPrefSum_zero {d : ℕ} (f : Fin d → ℤ) : finPrefSum f 0 = 0 := rfl

lemma finPrefSum_succ {d : ℕ} (f : Fin d → ℤ) {k : ℕ} (hk : k < d) :
    finPrefSum f (k + 1) = finPrefSum f k + f ⟨k, hk⟩ := by
  simp [finPrefSum, hk]

lemma finPrefSum_eq_sum {d : ℕ} (f : Fin d → ℤ) :
    finPrefSum f d = ∑ i : Fin d, f i := by
  have hgen : ∀ k ≤ d, finPrefSum f k = ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), f i := by
    intro k
    induction k with
    | zero => intro _; simp [finPrefSum]
    | succ k ih =>
      intro hk
      rw [finPrefSum_succ f (by omega), ih (by omega)]
      have hset : Finset.univ.filter (fun i : Fin d => i.val < k + 1) =
          insert ⟨k, by omega⟩ (Finset.univ.filter (fun i : Fin d => i.val < k)) := by
        ext x; simp [Fin.ext_iff]; omega
      rw [hset, Finset.sum_insert (by simp), add_comm]
  rw [hgen d le_rfl]
  congr 1; ext i; simp [i.isLt]

lemma finPrefSum_natAbs_le {d V : ℕ} {f : Fin d → ℤ} (hf : ∀ i, (f i).natAbs ≤ V) :
    ∀ k ≤ d, (finPrefSum f k).natAbs ≤ k * V := by
  intro k
  induction k with
  | zero => intro _; simp [finPrefSum]
  | succ k ih =>
    intro hk
    rw [finPrefSum_succ f (by omega)]
    have h1 := Int.natAbs_add_le (finPrefSum f k) (f ⟨k, by omega⟩)
    have h2 := ih (by omega)
    have h3 := hf ⟨k, by omega⟩
    have h4 : (k + 1) * V = k * V + V := by ring
    omega

lemma encInt_eq_zEnc (z : ℤ) : encInt z = zEnc z := by
  unfold encInt zEnc
  by_cases h : 0 ≤ z
  · have hlt : ¬ z < 0 := not_lt.mpr h
    simp [h, hlt]
  · have hlt : z < 0 := lt_of_not_ge h
    simp [h, hlt]

lemma lt_two_pow_of_bitsOfNat_length_le : ∀ {n B : ℕ}, (bitsOfNat n).length ≤ B → n < 2 ^ B
  | 0, B, _ => Nat.two_pow_pos B
  | n + 1, 0, h => by
      rw [bitsOfNat.eq_def] at h
      simp at h
  | n + 1, B + 1, h => by
      rw [bitsOfNat.eq_def] at h
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, List.length_cons] at h
      have hdiv : (n + 1) / 2 < 2 ^ B :=
        lt_two_pow_of_bitsOfNat_length_le (Nat.le_of_succ_le_succ h)
      have hpow : 2 ^ (B + 1) = 2 * 2 ^ B := by ring
      omega

lemma bounded_to_valBounded {R : ℕ} {s : RAMState R} {B M : ℕ} (hs : s.Bounded B M) :
    ValBounded s (2 ^ B) M :=
  ⟨fun r => (lt_two_pow_of_bitsOfNat_length_le (hs.1 r)).le, hs.2.1,
    fun v hv => (lt_two_pow_of_bitsOfNat_length_le (hs.2.2 v hv)).le⟩

lemma bitsOfNat_length_le_of_le_two_pow {v B : ℕ} (h : v ≤ 2 ^ B) :
    (bitsOfNat v).length ≤ B + 1 :=
  bitsLen_of_lt (by have := Nat.two_pow_pos B; rw [pow_succ]; omega)

/-- Polymorphic-register stage compiler (`R ≥ 32`): lifts `rReadBudgetList` and `rWriteBudgetList`
    via `embCast`, allowing `body : RAMProg R` to operate directly under `RAMState.Bounded B M`! -/
theorem rBudgetListStage_polyTimeComputable_R {R : ℕ} (hR : 32 ≤ R)
    (inBase : ℕ) (f : ℕ → List ℕ → Option (ℕ × List ℕ)) (body : RAMProg R)
    (pSteps pBits pMem : Polynomial ℕ)
    (hB_ge : ∀ L, L + inBase + 16 ≤ pBits.eval L)
    (hM_ge : ∀ L, inBase + L + 1 ≤ pMem.eval L)
    (hbody : ∀ (L budget : ℕ) (xs : List ℕ) (st : RAMState R),
      budget ≤ L → xs.length ≤ L → (∀ x ∈ xs, x < 2 ^ (L / 2)) →
      st.regs (embCast hR (uReg 0)) = budget →
      st.regs (embCast hR (uReg 1)) = xs.length →
      st.regs (embCast hR (uReg 2)) = 1 →
      st.out = [] →
      (∀ j (hj : j < xs.length), memRead st.mem (inBase + j) = xs[j]) →
      st.Bounded (pBits.eval L) (pMem.eval L) →
      ∃ st' : RAMState R, st'.Bounded (pBits.eval L) (pMem.eval L) ∧
        st'.out = [] ∧
        (match f budget xs with
         | none => st'.regs (embCast hR (uReg 2)) = 0
         | some (bOut, outXs) =>
             st'.regs (embCast hR (uReg 2)) = 1 ∧
             st'.regs (embCast hR (uReg 18)) = bOut ∧
             ∃ B_out : ℕ, st'.regs (embCast hR (uReg 19)) = B_out ∧
               st'.regs (embCast hR (uReg 20)) = outXs.length ∧
               bOut ≤ pSteps.eval L ∧ outXs.length ≤ pSteps.eval L ∧
               B_out + outXs.length ≤ 2 ^ (pBits.eval L) ∧
               (∀ j (hj : j < outXs.length), memRead st'.mem (B_out + j) = outXs[j])) ∧
        body.ExecIn st st' (pSteps.eval L) (pBits.eval L) (pMem.eval L)) :
    PolyTimeComputable (liftBudgetListFn f) := by
  let prog : RAMProg R := seqList [
    mapRegs (embCast hR) (rReadBudgetList inBase),
    .ifNz (embCast hR (uReg 2)) (seqList [
      body,
      .ifNz (embCast hR (uReg 2))
        (mapRegs (embCast hR) (rWriteBudgetList 18 19 20 21 22 23)) .skip
    ]) .skip
  ]
  let pBits' : Polynomial ℕ := pBits + 1
  let pTotal : Polynomial ℕ :=
    Polynomial.C 25 * Polynomial.X ^ 2 + Polynomial.C 60 * Polynomial.X + Polynomial.C 120 +
      Polynomial.C 4 * pSteps + (pSteps + 1) * (Polynomial.C 7 * pBits' + Polynomial.C 15)
  refine RAMProg.polyTimeComputable prog (liftBudgetListFn f) pTotal pBits' pMem fun x => ?_
  set L := x.length
  set B := pBits.eval L
  set B' := pBits'.eval L
  set M := pMem.eval L
  have hB'_eq : B' = B + 1 := by simp [B', B, pBits']
  have hB_L : L + inBase + 16 ≤ B := hB_ge L
  have hM_L : inBase + L + 1 ≤ M := hM_ge L
  have hV_read : 2 ^ (L + 1) + inBase + L + 10 ≤ 2 ^ B - 1 := by
    have h1 : 2 ^ (L + 1) ≤ 2 ^ (L + inBase + 15) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : inBase + L + 11 < 2 ^ (L + inBase + 15) := by
      have := Nat.lt_two_pow_self (n := L + inBase + 15); omega
    have h3 : 2 ^ (L + inBase + 15) + 2 ^ (L + inBase + 15) = 2 ^ (L + inBase + 16) := by
      rw [pow_succ]; ring
    have h4 : 2 ^ (L + inBase + 16) ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB_L
    have hpos : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    omega
  have hinit32 : ValBounded (RAMState.init (R := 32) x) (2 ^ B - 1) M := ValBounded.init x _ _
  have hbitsB : ∀ v ≤ 2 ^ B - 1, (bitsOfNat v).length ≤ B := fun v hv =>
    bitsOfNat_length_le_of_le_pow hv
  obtain ⟨s1_32, hbd1_32, ho1_32, hdec1_32, hex1_32⟩ :=
    rReadBudgetList_execV inBase hinit32 (by simpa [RAMState.init] using hV_read) (by simpa [RAMState.init] using hM_L)
  have hproj_init : projCast hR (RAMState.init (R := R) x) = RAMState.init (R := 32) x := rfl
  have hex1_B : (rReadBudgetList inBase).ExecIn (projCast hR (RAMState.init (R := R) x)) s1_32
      (25 * L ^ 2 + 60 * L + 80) B M := by
    rw [hproj_init]; exact hex1_32 B hbitsB
  obtain ⟨s1, hex1, hbd1, hr1, _, hm1, _, ho1⟩ :=
    mapRegs_execIn_cast_ex hR (RAMState.init_bounded x B M) (hbd1_32.toBounded hbitsB) hex1_B
  unfold liftBudgetListFn
  cases hdec : decBudgetList x with
  | none =>
      simp only [RAMState.init, hdec] at hdec1_32
      have hs1_2 : s1.regs (embCast hR (uReg 2)) = 0 := by rw [hr1 (uReg 2), hdec1_32]
      have hif : (RAMProg.ifNz (embCast hR (uReg 2))
          (seqList [body, .ifNz (embCast hR (uReg 2))
            (mapRegs (embCast hR) (rWriteBudgetList 18 19 20 21 22 23)) .skip]) .skip).ExecIn
          s1 s1 2 B' M :=
        execIn_ifNz_false hs1_2 (execIn_skip (hbd1.mono (by omega) le_rfl))
      refine ⟨s1, by rw [ho1, ho1_32]; rfl, ?_⟩
      refine ((hex1.mono le_rfl (by omega) le_rfl).seq hif).mono ?_ le_rfl le_rfl
      simp only [pTotal, pBits', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, L]
      omega
  | some p =>
      rcases p with ⟨budget, xs⟩
      simp only [RAMState.init, hdec] at hdec1_32
      rcases hdec1_32 with ⟨hok1, hbud1, hlen1, hmem1, _⟩
      obtain ⟨hbud_L, hxs_L, hxs_lt⟩ := decBudgetList_bounds hdec
      obtain ⟨s2, hbd2, ho2, hf2, hex2⟩ :=
        hbody L budget xs s1 hbud_L hxs_L hxs_lt
          (by rw [hr1 (uReg 0), hbud1])
          (by rw [hr1 (uReg 1), hlen1])
          (by rw [hr1 (uReg 2), hok1])
          (by rw [ho1, ho1_32]; rfl)
          (fun j hj => by rw [hm1]; exact hmem1 j hj)
          hbd1
      cases hf : f budget xs with
      | none =>
          rw [hf] at hf2
          have hif2 : (RAMProg.ifNz (embCast hR (uReg 2))
              (mapRegs (embCast hR) (rWriteBudgetList 18 19 20 21 22 23)) .skip).ExecIn s2 s2 2 B' M :=
            execIn_ifNz_false hf2 (execIn_skip (hbd2.mono (by omega) le_rfl))
          have hif1 : (RAMProg.ifNz (embCast hR (uReg 2)) (seqList [body,
              .ifNz (embCast hR (uReg 2))
                (mapRegs (embCast hR) (rWriteBudgetList 18 19 20 21 22 23)) .skip]) .skip).ExecIn
              s1 s2 (pSteps.eval L + 3) B' M :=
            execIn_ifNz_true (by rw [hr1 (uReg 2), hok1]; omega)
              ((hex2.mono le_rfl (by omega) le_rfl).seq hif2)
          refine ⟨s2, by simpa [hf] using ho2, ?_⟩
          refine ((hex1.mono le_rfl (by omega) le_rfl).seq hif1).mono ?_ le_rfl le_rfl
          simp only [pTotal, pBits', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, L]
          omega
      | some q =>
          rcases q with ⟨bOut, outXs⟩
          rw [hf] at hf2
          rcases hf2 with ⟨hok2, hbOut2, B_out, hBase2, hLen2, hbOut_le, hout_le, hBV2, hMem2⟩
          have hbd2_32 : ValBounded (projCast hR s2) (2 ^ B) M :=
            bounded_to_valBounded (projCast_bounded hR hbd2)
          have h2le : 2 ≤ 2 ^ B := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) (by omega)
          have hbitsB' : ∀ v ≤ 2 ^ B, (bitsOfNat v).length ≤ B' := fun v hv => by
            rw [hB'_eq]; exact bitsOfNat_length_le_of_le_two_pow hv
          obtain ⟨s3_32, hbd3_32, ho3_32, hex3_32⟩ :=
            rWriteBudgetList_execV (rBud := 18) (rBase := 19) (rLen := 20)
              (rIdx := 21) (rLim := 22) (rTmp := 23)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              hbd2_32 h2le hbitsB' hbOut2 hBase2 hLen2 hMem2 hBV2
          obtain ⟨s3, hex3, _, _, _, _, _, ho3⟩ :=
            mapRegs_execIn_cast_ex hR (hbd2.mono (by omega) le_rfl) (hbd3_32.toBounded hbitsB')
              (hex3_32 B' hbitsB')
          have hif2 : (RAMProg.ifNz (embCast hR (uReg 2))
              (mapRegs (embCast hR) (rWriteBudgetList 18 19 20 21 22 23)) .skip).ExecIn
              s2 s3 (3 * bOut + (outXs.length + 1) * (7 * B' + 15) + 21) B' M :=
            execIn_ifNz_true (by omega) hex3
          have hif1 : (RAMProg.ifNz (embCast hR (uReg 2)) (seqList [body,
              .ifNz (embCast hR (uReg 2))
                (mapRegs (embCast hR) (rWriteBudgetList 18 19 20 21 22 23)) .skip]) .skip).ExecIn
              s1 s3 (pSteps.eval L + (3 * bOut + (outXs.length + 1) * (7 * B' + 15) + 21) + 1) B' M :=
            execIn_ifNz_true (by rw [hr1 (uReg 2), hok1]; omega)
              ((hex2.mono le_rfl (by omega) le_rfl).seq hif2)
          refine ⟨s3, ?_, ?_⟩
          · simp only [hf]
            rw [ho3, ho3_32, projCast_out, ho2, List.nil_append]
          · refine ((hex1.mono le_rfl (by omega) le_rfl).seq hif1).mono ?_ le_rfl le_rfl
            have hmul_le : (outXs.length + 1) * (7 * B' + 15) ≤ (pSteps.eval L + 1) * (7 * B' + 15) :=
              Nat.mul_le_mul_right _ (by omega)
            simp only [pTotal, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, L]
            dsimp only [B'] at hmul_le ⊢
            nlinarith

/-! ## Section 3: `progLog2` and `progPow2` (`RAMProg 28`) -/

/-- Compute `dst := Nat.log2 (reg a)` using scratch regs `rZ0..rZ3`, preserving all regs `< 19` except `dst`. -/
def progLog2 (a dst : MatReg) : RAMProg 28 :=
  seqList [
    .copy a rZ0,
    .setConst dst 0,
    .setConst rZ1 1,
    .setConst rZ2 2,
    .lt rZ1 rZ0 rZ3,
    .whileNz rZ3 (seqList [
      .div rZ0 rZ2 rZ0,
      .add dst rZ1 dst,
      .lt rZ1 rZ0 rZ3
    ])
  ]

theorem progLog2_execIn (a dst : MatReg) (ha : a.val < 19) (hdst : dst.val < 19)
    {s : RAMState 28} {n B M : ℕ}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B) (hax : s.regs a = n) :
    ∃ s' : RAMState 28,
      (progLog2 a dst).ExecIn s s' (4 * n + 7) B M ∧
      s'.Bounded B M ∧
      s'.regs dst = Nat.log2 n ∧
      (∀ r : MatReg, r.val < 19 → r ≠ dst → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  have h2B : 4 ≤ 2 ^ B := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
  have h0_len : (bitsOfNat 0).length ≤ B := by simp [bitsOfNat]
  have h1_len : (bitsOfNat 1).length ≤ B := by simp [bitsOfNat]; omega
  have h2_len : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by omega)
  have hval_ne : ∀ (r z : MatReg), r.val < 19 → 19 ≤ z.val → r.val ≠ z.val := fun _ _ hr hz => by omega
  have hn_len : (bitsOfNat n).length ≤ B := by rw [← hax]; exact hs_bd.1 a
  let s1 := s.setReg rZ0 n
  let s2 := s1.setReg dst 0
  let s3 := s2.setReg rZ1 1
  let s4 := s3.setReg rZ2 2
  let c0 := if 1 < n then 1 else 0
  let s5 := s4.setReg rZ3 c0
  have hp1 : (RAMProg.copy a rZ0).ExecIn s s1 1 B M := by
    have h := execIn_copy (src := a) (dst := rZ0) hs_bd; rwa [hax] at h
  have bd1 : s1.Bounded B M := hs_bd.setReg hn_len
  have hp2 : (RAMProg.setConst dst 0).ExecIn s1 s2 1 B M := execIn_setConst bd1 h0_len
  have bd2 : s2.Bounded B M := bd1.setReg h0_len
  have hp3 : (RAMProg.setConst rZ1 1).ExecIn s2 s3 1 B M := execIn_setConst bd2 h1_len
  have bd3 : s3.Bounded B M := bd2.setReg h1_len
  have hp4 : (RAMProg.setConst rZ2 2).ExecIn s3 s4 1 B M := execIn_setConst bd3 h2_len
  have bd4 : s4.Bounded B M := bd3.setReg h2_len
  have h4z0 : s4.regs rZ0 = n := by
    have hne : rZ0.val ≠ dst.val := (hval_ne dst rZ0 hdst (by decide)).symm
    simp only [s4, s3, s2, s1, setReg_regs_apply, hne]
    simp [rZ0, rZ1, rZ2]
  have h4z1 : s4.regs rZ1 = 1 := by simp [s4, s3, rZ1, rZ2]
  have hc0_len : (bitsOfNat c0).length ≤ B := by dsimp [c0]; split_ifs <;> assumption
  have hp5 : (RAMProg.lt rZ1 rZ0 rZ3).ExecIn s4 s5 1 B M := by
    have h := execIn_lt (a := rZ1) (b := rZ0) (dst := rZ3) bd4 (by omega)
    rwa [h4z1, h4z0] at h
  have bd5 : s5.Bounded B M := bd4.setReg hc0_len
  have hlog_le : ∀ m : ℕ, Nat.log2 m ≤ m := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases h : m < 2
      · have : m = 0 ∨ m = 1 := by omega
        rcases this with rfl | rfl <;> decide
      · rw [Nat.log2_def]; simp [show 2 ≤ m by omega]
        have hlt : m / 2 < m := Nat.div_lt_self (by omega) (by decide)
        have := ih (m / 2) hlt; omega
  have hloop : ∀ (m : ℕ) (t : RAMState 28),
      t.Bounded B M → t.regs rZ0 = m → t.regs rZ1 = 1 → t.regs rZ2 = 2 →
      t.regs dst + Nat.log2 m = Nat.log2 n →
      t.regs rZ3 = (if 1 < m then 1 else 0) →
      ∃ t' : RAMState 28,
        (RAMProg.whileNz rZ3 (seqList [.div rZ0 rZ2 rZ0, .add dst rZ1 dst, .lt rZ1 rZ0 rZ3])).ExecIn
          t t' (4 * m + 1) B M ∧
        t'.Bounded B M ∧
        t'.regs dst = Nat.log2 n ∧
        (∀ r : MatReg, r.val < 19 → r ≠ dst → t'.regs r = t.regs r) ∧
        t'.mem = t.mem ∧ t'.inp = t.inp ∧ t'.out = t.out := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro t tbd tz0 tz1 tz2 tacc tz3
      by_cases hm : 1 < m
      · have hnz : t.regs rZ3 ≠ 0 := by simp [tz3, hm]
        let t1 := t.setReg rZ0 (m / 2)
        have hq1 : (RAMProg.div rZ0 rZ2 rZ0).ExecIn t t1 1 B M := by
          have h := execIn_div (a := rZ0) (b := rZ2) (dst := rZ0) tbd
          rwa [tz0, tz2] at h
        have bdt1 : t1.Bounded B M := (hq1.choose_spec.2.invariants).2.1
        have hlogm : Nat.log2 m = Nat.log2 (m / 2) + 1 := by
          rw [Nat.log2_def]; simp [show 2 ≤ m by omega]
        have hdst1_le : t.regs dst + 1 ≤ n := by have := hlog_le n; omega
        have hdst1_len : (bitsOfNat (t.regs dst + 1)).length ≤ B :=
          (bitsOfNat_length_mono hdst1_le).trans hn_len
        have ht1_dst : t1.regs dst = t.regs dst := by
          simp only [t1, setReg_regs_apply, hval_ne dst rZ0 hdst (by decide), ↓reduceIte]
        have ht1_z1 : t1.regs rZ1 = 1 := by simp [t1, tz1, rZ1, rZ0]
        let t2 := t1.setReg dst (t.regs dst + 1)
        have hq2 : (RAMProg.add dst rZ1 dst).ExecIn t1 t2 1 B M := by
          have h := execIn_add (a := dst) (b := rZ1) (dst := dst) bdt1
            (by rw [ht1_dst, ht1_z1]; exact hdst1_len)
          rwa [ht1_dst, ht1_z1] at h
        have bdt2 : t2.Bounded B M := bdt1.setReg hdst1_len
        let c1 := if 1 < m / 2 then 1 else 0
        have hc1_len : (bitsOfNat c1).length ≤ B := by dsimp [c1]; split_ifs <;> assumption
        have ht2_z1 : t2.regs rZ1 = 1 := by
          simp only [t2, setReg_regs_apply, (hval_ne dst rZ1 hdst (by decide)).symm, ↓reduceIte, ht1_z1]
        have ht2_z0 : t2.regs rZ0 = m / 2 := by
          simp only [t2, t1, setReg_regs_apply, (hval_ne dst rZ0 hdst (by decide)).symm, ↓reduceIte]
        let t3 := t2.setReg rZ3 c1
        have hq3 : (RAMProg.lt rZ1 rZ0 rZ3).ExecIn t2 t3 1 B M := by
          have h := execIn_lt (a := rZ1) (b := rZ0) (dst := rZ3) bdt2 (by omega)
          rwa [ht2_z1, ht2_z0] at h
        have bdt3 : t3.Bounded B M := bdt2.setReg hc1_len
        have hm2_lt : m / 2 < m := Nat.div_lt_self (by omega) (by decide)
        obtain ⟨t', ht'ex, bdt', ht'dst, ht'oth, ht'm, ht'i, ht'o⟩ :=
          ih (m / 2) hm2_lt t3 bdt3
            (by simp [t3, ht2_z0, rZ0, rZ3])
            (by simp [t3, ht2_z1, rZ1, rZ3])
            (by
              have hne2 : rZ2.val ≠ dst.val := (hval_ne dst rZ2 hdst (by decide)).symm
              simp only [t3, t2, t1, setReg_regs_apply, hne2]
              simp [tz2, rZ2, rZ3, rZ0])
            (by
              simp only [t3, t2, setReg_regs_apply, hval_ne dst rZ3 hdst (by decide), ↓reduceIte]
              omega)
            (by simp [t3, c1])
        obtain ⟨kb, hkb, hxb⟩ := (hq1.seq (hq2.seq hq3))
        obtain ⟨kl, hkl, hxl⟩ := ht'ex
        refine ⟨t', ⟨1 + kb + kl, by omega, .whileNz_true hnz hxb hxl⟩, bdt', ht'dst, ?_, ht'm, ht'i, ht'o⟩
        intro r hr hne
        have hnev : r.val ≠ dst.val := fun h => hne (Fin.ext h)
        rw [ht'oth r hr hne]
        simp only [t3, t2, t1, setReg_regs_apply, hnev, hval_ne r rZ3 hr (by decide), hval_ne r rZ0 hr (by decide), ↓reduceIte]
      · have hz : t.regs rZ3 = 0 := by simp [tz3, hm]
        have hlog0 : Nat.log2 m = 0 := by
          have : m = 0 ∨ m = 1 := by omega
          rcases this with rfl | rfl <;> decide
        exact ⟨t, ⟨1, by omega, .whileNz_false tbd hz⟩, tbd, by omega, fun _ _ _ => rfl, rfl, rfl, rfl⟩
  obtain ⟨s', hsex, bds', hs'dst, hs'oth, hs'm, hs'i, hs'o⟩ :=
    hloop n s5 bd5
      (by simp [s5, h4z0, rZ0, rZ3])
      (by simp [s5, h4z1, rZ1, rZ3])
      (by simp [s5, s4, rZ2, rZ3])
      (by
        simp only [s5, s4, s3, s2, setReg_regs_apply, hval_ne dst rZ3 hdst (by decide),
          hval_ne dst rZ2 hdst (by decide), hval_ne dst rZ1 hdst (by decide), ↓reduceIte, zero_add])
      (by simp [s5, c0])
  refine ⟨s', (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq hsex))))).mono (by omega) le_rfl le_rfl,
    bds', hs'dst, ?_, hs'm, hs'i, hs'o⟩
  intro r hr hne
  have hnev : r.val ≠ dst.val := fun h => hne (Fin.ext h)
  rw [hs'oth r hr hne]
  simp only [s5, s4, s3, s2, s1, setReg_regs_apply, hnev, hval_ne r rZ3 hr (by decide),
    hval_ne r rZ2 hr (by decide), hval_ne r rZ1 hr (by decide), hval_ne r rZ0 hr (by decide), ↓reduceIte]

/-- Compute `dst := 2 ^ (reg expReg)` in `3 * e + 6` steps, preserving all registers `< 19` except `dst`! -/
def progPow2 (expReg dst : MatReg) : RAMProg 28 :=
  seqList [
    .copy expReg rZ0,
    .setConst dst 1,
    .setConst rZ1 1,
    .setConst rZ2 2,
    .whileNz rZ0 (seqList [
      .mul dst rZ2 dst,
      .sub rZ0 rZ1 rZ0
    ])
  ]

theorem progPow2_execIn (expReg dst : MatReg) (he : expReg.val < 19) (hdst : dst.val < 19)
    {s : RAMState 28} {e B M : ℕ}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B) (hexp : s.regs expReg = e)
    (heB : e < B) :
    ∃ s' : RAMState 28,
      (progPow2 expReg dst).ExecIn s s' (3 * e + 6) B M ∧
      s'.Bounded B M ∧
      s'.regs dst = 2 ^ e ∧
      (∀ r : MatReg, r.val < 19 → r ≠ dst → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  have h2B : 4 ≤ 2 ^ B := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
  have h1_len : (bitsOfNat 1).length ≤ B := by simp [bitsOfNat]; omega
  have h2_len : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by omega)
  have hval_ne : ∀ (r z : MatReg), r.val < 19 → 19 ≤ z.val → r.val ≠ z.val := fun _ _ hr hz => by omega
  have he_len : (bitsOfNat e).length ≤ B := by rw [← hexp]; exact hs_bd.1 expReg
  let s1 := s.setReg rZ0 e
  let s2 := s1.setReg dst 1
  let s3 := s2.setReg rZ1 1
  let s4 := s3.setReg rZ2 2
  have hp1 : (RAMProg.copy expReg rZ0).ExecIn s s1 1 B M := by
    have h := execIn_copy (src := expReg) (dst := rZ0) hs_bd; rwa [hexp] at h
  have bd1 : s1.Bounded B M := hs_bd.setReg he_len
  have hp2 : (RAMProg.setConst dst 1).ExecIn s1 s2 1 B M := execIn_setConst bd1 h1_len
  have bd2 : s2.Bounded B M := bd1.setReg h1_len
  have hp3 : (RAMProg.setConst rZ1 1).ExecIn s2 s3 1 B M := execIn_setConst bd2 h1_len
  have bd3 : s3.Bounded B M := bd2.setReg h1_len
  have hp4 : (RAMProg.setConst rZ2 2).ExecIn s3 s4 1 B M := execIn_setConst bd3 h2_len
  have bd4 : s4.Bounded B M := bd3.setReg h2_len
  have hloop : ∀ (rem cur : ℕ) (t : RAMState 28),
      cur + rem = e → t.Bounded B M →
      t.regs rZ0 = rem → t.regs rZ1 = 1 → t.regs rZ2 = 2 → t.regs dst = 2 ^ cur →
      ∃ t' : RAMState 28,
        (RAMProg.whileNz rZ0 (seqList [.mul dst rZ2 dst, .sub rZ0 rZ1 rZ0])).ExecIn
          t t' (3 * rem + 1) B M ∧
        t'.Bounded B M ∧
        t'.regs dst = 2 ^ e ∧
        (∀ r : MatReg, r.val < 19 → r ≠ dst → t'.regs r = t.regs r) ∧
        t'.mem = t.mem ∧ t'.inp = t.inp ∧ t'.out = t.out := by
    intro rem
    induction rem with
    | zero =>
      intro cur t hsum tbd tz0 _ _ tdst
      have hce : cur = e := by omega
      subst hce
      exact ⟨t, ⟨1, by omega, .whileNz_false tbd tz0⟩, tbd, tdst, fun _ _ _ => rfl, rfl, rfl, rfl⟩
    | succ r ih =>
      intro cur t hsum tbd tz0 tz1 tz2 tdst
      have hpow_lt : 2 ^ (cur + 1) < 2 ^ B := Nat.pow_lt_pow_right (by omega) (by omega)
      have hpow_len : (bitsOfNat (2 ^ (cur + 1))).length ≤ B := bitsLen_of_lt hpow_lt
      let t1 := t.setReg dst (2 ^ (cur + 1))
      have hq1 : (RAMProg.mul dst rZ2 dst).ExecIn t t1 1 B M := by
        have h := execIn_mul (a := dst) (b := rZ2) (dst := dst) tbd
          (by rw [tdst, tz2, ← pow_succ]; exact hpow_len)
        rwa [tdst, tz2, ← pow_succ] at h
      have bdt1 : t1.Bounded B M := tbd.setReg hpow_len
      have ht1_z0 : t1.regs rZ0 = r + 1 := by
        simp only [t1, setReg_regs_apply, (hval_ne dst rZ0 hdst (by decide)).symm, ↓reduceIte, tz0]
      have ht1_z1 : t1.regs rZ1 = 1 := by
        simp only [t1, setReg_regs_apply, (hval_ne dst rZ1 hdst (by decide)).symm, ↓reduceIte, tz1]
      let t2 := t1.setReg rZ0 r
      have hr_len : (bitsOfNat r).length ≤ B := (bitsOfNat_length_mono (by omega : r ≤ e)).trans he_len
      have hq2 : (RAMProg.sub rZ0 rZ1 rZ0).ExecIn t1 t2 1 B M := by
        have h := execIn_sub (a := rZ0) (b := rZ1) (dst := rZ0) bdt1
        simpa [t2, ht1_z0, ht1_z1] using h
      have bdt2 : t2.Bounded B M := bdt1.setReg hr_len
      obtain ⟨t', ht'ex, bdt', ht'dst, ht'oth, ht'm, ht'i, ht'o⟩ :=
        ih (cur + 1) t2 (by omega) bdt2
          (by simp [t2])
          (by simp [t2, ht1_z1, rZ1, rZ0])
          (by
            have hne2 : rZ2.val ≠ dst.val := (hval_ne dst rZ2 hdst (by decide)).symm
            simp only [t2, t1, setReg_regs_apply, hne2]
            simp [tz2, rZ2, rZ0])
          (by simp only [t2, t1, setReg_regs_apply, hval_ne dst rZ0 hdst (by decide), ↓reduceIte])
      obtain ⟨kb, hkb, hxb⟩ := hq1.seq hq2
      obtain ⟨kl, hkl, hxl⟩ := ht'ex
      refine ⟨t', ⟨1 + kb + kl, by omega, .whileNz_true (by omega) hxb hxl⟩, bdt', ht'dst, ?_, ht'm, ht'i, ht'o⟩
      intro u hu hne
      have hnev : u.val ≠ dst.val := fun h => hne (Fin.ext h)
      rw [ht'oth u hu hne]
      simp only [t2, t1, setReg_regs_apply, hnev, hval_ne u rZ0 hu (by decide), ↓reduceIte]
  obtain ⟨s', hsex, bds', hs'dst, hs'oth, hs'm, hs'i, hs'o⟩ :=
    hloop e 0 s4 (by omega) bd4
      (by
        have hne0 : rZ0.val ≠ dst.val := (hval_ne dst rZ0 hdst (by decide)).symm
        simp only [s4, s3, s2, s1, setReg_regs_apply, hne0]
        simp [rZ0, rZ1, rZ2])
      (by simp [s4, s3, rZ1, rZ2])
      (by simp [s4])
      (by simp only [s4, s3, s2, setReg_regs_apply, hval_ne dst rZ2 hdst (by decide),
            hval_ne dst rZ1 hdst (by decide), ↓reduceIte, pow_zero])
  refine ⟨s', (hp1.seq (hp2.seq (hp3.seq (hp4.seq hsex)))).mono (by omega) le_rfl le_rfl,
    bds', hs'dst, ?_, hs'm, hs'i, hs'o⟩
  intro r hr hne
  have hnev : r.val ≠ dst.val := fun h => hne (Fin.ext h)
  rw [hs'oth r hr hne]
  simp only [s4, s3, s2, s1, setReg_regs_apply, hnev, hval_ne r rZ2 hr (by decide),
    hval_ne r rZ1 hr (by decide), hval_ne r rZ0 hr (by decide), ↓reduceIte]

end QMC.QMA.Sec8Stage2RAM
