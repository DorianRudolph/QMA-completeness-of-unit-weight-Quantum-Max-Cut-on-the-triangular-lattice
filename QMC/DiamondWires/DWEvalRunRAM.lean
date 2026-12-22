import Mathlib.Tactic
import QMC.DiamondWires.DWEvalRunRAM_Prim

set_option backward.isDefEq.respectTransparency false

/-!
# Stage 2B Verified Polynomial-Time RAM Program (`DWEvalRunRAM.lean`)

Completes Stage 2B of the polynomial-time diamond-wires reduction by assembling the verified
`RAMProg 80` building blocks from `DWEvalRunRAM_Prim.lean` and `DWEvalRAM_Subs.lean` into a
single fixed polynomial-time RAM program computing `dwRunStageRaw`:
1. **Section 1**: Pure decoder-to-`SegsAt` bridge, `encInt`/`zDec` canonicalization, and
   explicit uniform polynomial bounds `(drMemPoly, drBitsPoly, drStepsPoly)` in `L_in`.
2. **Section 2**: Schedule register loader (`progDR_loadSchedToEval`), job-accumulator dispatcher
   (`progDR_stepJobAcc`), single-job runner (`progDR_runOneJob`), and full job-fold loop
   (`progDR_runAllJobs`) matching `evalJobsFold sc k_cut jobs` bit-for-bit.
3. **Section 3**: Exact final numerator arithmetic, signed truncating division (`progDR_ztdiv`),
   output budget `bFinal`, and Stage 3 payload serialization (`progDR_finalizeOutput`).
4. **Section 4**: Master `progDR_body` compiled via `rBudgetListStage_polyTimeComputable_R`
   exporting `dwRunStageFn` and `dwRunStageFn_polyTimeComputable`.

- ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace QMC.DiamondWires.DWEvalRunRAM

open Polynomial
open QMC.QMA QMC.QMA.PolyRAM QMC.QMA.RoutingRAM QMC.QMA.RoutingCompile
open QMC.QMA.SpectralApprox QMC.QMA.Sec8MatRAM QMC.QMA.Sec8Stage2RAM
open QMC.DiamondWires.LatticeEmbedding QMC.DiamondWires.DWCompEval
open QMC.DiamondWires.DWEvalPure QMC.DiamondWires.DWEvalSpec
open QMC.DiamondWires.DWEvalRAMSubs QMC.DiamondWires.DWEvalJobFmt

/-! ## Section 1: Pure Decoder-to-Memory Bridge, `encInt`/`zDec` & Uniform Polynomial Bounds -/

lemma encInt_natCast (n : ℕ) : encInt (n : ℤ) = 2 * n := by
  unfold encInt
  have hnn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  simp only [hnn, ↓reduceIte, Int.natAbs_natCast]

lemma encInt_zDec (n : ℕ) : encInt (zDec n) = if n = 1 then 0 else n := by
  unfold zDec encInt
  by_cases h1 : n = 1
  · subst h1; decide
  · simp only [h1, ↓reduceIte]
    by_cases hp : n % 2 = 1
    · have hge : 1 ≤ n / 2 := by omega
      have hneg : ¬ (0 : ℤ) ≤ -((n / 2 : ℕ) : ℤ) := by omega
      simp only [hp, ↓reduceIte, hneg, Int.natAbs_neg, Int.natAbs_natCast]
      omega
    · have hnn : (0 : ℤ) ≤ ((n / 2 : ℕ) : ℤ) := Int.natCast_nonneg _
      simp only [hp, ↓reduceIte, hnn, Int.natAbs_natCast]
      omega

lemma encInt_zero : encInt (0 : ℤ) = 0 := by
  simp

lemma nat_log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

lemma nat_log2_le_self (n : ℕ) : Nat.log2 n ≤ n := by
  by_cases h0 : n = 0
  · subst h0; simp
  · have h1 := Nat.log2_self_le h0
    have h2 : Nat.log2 n < 2 ^ Nat.log2 n := Nat.lt_two_pow_self
    omega

/-- Any segment list decoded by `decodeSegsAux` from `arr` stored at `mem[base ..]` satisfies `SegsAt`. -/
lemma decodeSegsAux_segsAt {arr mem : List ℕ} {base nS pos pos' : ℕ} {segs : List WireSeg}
    (hmem : ∀ i < arr.length, memRead mem (base + i) = arr.getD i 0)
    (hdec : decodeSegsAux arr nS pos = some (segs, pos')) :
    SegsAt mem (base + pos) segs := by
  induction nS generalizing pos pos' segs with
  | zero =>
    simp only [decodeSegsAux, Option.some.injEq, Prod.mk.injEq] at hdec
    rcases hdec with ⟨rfl, _⟩
    intro k hk; simp at hk
  | succ nS ih =>
    rw [decodeSegsAux_succ] at hdec
    dsimp only at hdec
    split_ifs at hdec with hle hk0 hk1
    · cases hrec : decodeSegsAux arr nS (pos + 4) with
      | none => simp only [hrec] at hdec; exact absurd hdec.symm (Option.some_ne_none _)
      | some rp =>
        rcases rp with ⟨rest, p1⟩
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hdec
        rcases hdec with ⟨rfl, _⟩
        have hih := ih hrec
        intro k hk
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero, Nat.mul_zero, add_zero]
          refine ⟨by rw [hmem pos (by omega), hk0],
                  by rw [add_assoc, hmem (pos + 1) (by omega)],
                  by rw [add_assoc, hmem (pos + 2) (by omega)],
                  by rw [add_assoc, hmem (pos + 3) (by omega)]⟩
        | succ k' =>
          have hk' : k' < rest.length := by simp at hk; omega
          have hs := hih k' hk'
          have hidx : base + pos + 4 * (k' + 1) = base + (pos + 4) + 4 * k' := by omega
          simp only [List.getElem_cons_succ]
          cases hcase : rest[k']'hk' with
          | full u v l =>
            rw [hcase] at hs
            rw [hidx]; exact hs
          | half u l =>
            rw [hcase] at hs
            rw [hidx]; exact hs
    · cases hrec : decodeSegsAux arr nS (pos + 4) with
      | none => simp only [hrec] at hdec; exact absurd hdec.symm (Option.some_ne_none _)
      | some rp =>
        rcases rp with ⟨rest, p1⟩
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hdec
        rcases hdec with ⟨rfl, _⟩
        have hih := ih hrec
        intro k hk
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero, Nat.mul_zero, add_zero]
          refine ⟨by rw [hmem pos (by omega), hk1.1],
                  by rw [add_assoc, hmem (pos + 1) (by omega)],
                  by rw [add_assoc, hmem (pos + 2) (by omega), hk1.2],
                  by rw [add_assoc, hmem (pos + 3) (by omega)]⟩
        | succ k' =>
          have hk' : k' < rest.length := by simp at hk; omega
          have hs := hih k' hk'
          have hidx : base + pos + 4 * (k' + 1) = base + (pos + 4) + 4 * k' := by omega
          simp only [List.getElem_cons_succ]
          cases hcase : rest[k']'hk' with
          | full u v l =>
            rw [hcase] at hs
            rw [hidx]; exact hs
          | half u l =>
            rw [hcase] at hs
            rw [hidx]; exact hs

/-- Splitting `decodeJobsAux arr numJobs 0 = some (jobs, posEnd)` at any index `j < jobs.length`
    yields the exact byte offset `pos` of `jobs[j]` and its segment-decoding proof. -/
lemma decodeJobsAux_split_at {arr : List ℕ} {numJobs posEnd : ℕ} {jobs : List DWJob}
    (hdec : decodeJobsAux arr numJobs 0 = some (jobs, posEnd))
    {j : ℕ} (hj : j < jobs.length) :
    ∃ pos pos1,
      decodeJobsAux arr j 0 = some (jobs.take j, pos) ∧
      decodeJobsAux arr 1 pos = some ([jobs[j]'hj], pos1) ∧
      pos + 4 + 4 * (jobs[j]'hj).segs.length = pos1 ∧
      pos1 ≤ arr.length ∧
      (jobs[j]'hj).tag = arr.getD pos 0 ∧
      (jobs[j]'hj).aux = arr.getD (pos + 1) 0 ∧
      (jobs[j]'hj).p = arr.getD (pos + 2) 0 ∧
      (jobs[j]'hj).segs.length = arr.getD (pos + 3) 0 ∧
      decodeSegsAux arr (jobs[j]'hj).segs.length (pos + 4) = some ((jobs[j]'hj).segs, pos1) := by
  obtain ⟨_, _, hlen⟩ := decodeJobsAux_pos_ge (Nat.zero_le _) hdec
  have hnj : numJobs = j + 1 + (numJobs - j - 1) := by omega
  rw [hnj, decodeJobsAux_add, decodeJobsAux_add] at hdec
  cases hd0 : decodeJobsAux arr j 0 with
  | none => simp only [hd0] at hdec; exact absurd hdec.symm (Option.some_ne_none _)
  | some p0 =>
    rcases p0 with ⟨j0, pos⟩
    simp only [hd0] at hdec
    cases hd1 : decodeJobsAux arr 1 pos with
    | none => simp only [hd1] at hdec; exact absurd hdec.symm (Option.some_ne_none _)
    | some p1 =>
      rcases p1 with ⟨j1, pos1⟩
      simp only [hd1] at hdec
      cases hd2 : decodeJobsAux arr (numJobs - j - 1) pos1 with
      | none => simp only [hd2] at hdec; exact absurd hdec.symm (Option.some_ne_none _)
      | some p2 =>
        rcases p2 with ⟨j2, pos2⟩
        simp only [hd2, Option.some.injEq, Prod.mk.injEq] at hdec
        rcases hdec with ⟨hcat, _⟩
        obtain ⟨_, hpos_le, hj0_len⟩ := decodeJobsAux_pos_ge (Nat.zero_le _) hd0
        obtain ⟨_, hpos1_le, hj1_len⟩ := decodeJobsAux_pos_ge hpos_le hd1
        rcases List.length_eq_one_iff.mp hj1_len with ⟨jb, rfl⟩
        have htake : jobs.take j = j0 := by
          rw [← hcat, List.append_assoc, List.take_left' hj0_len]
        have hjb_eq : jobs[j]'hj = jb := by
          subst hcat
          simp only [List.append_assoc]
          rw [List.getElem_append_right (by omega)]
          simp [hj0_len]
        obtain ⟨hle4, hjob_eq, hds, hp1_eq⟩ := (decodeJobsAux_one_iff arr pos jb pos1).mp hd1
        obtain ⟨_, _, hslen⟩ := decodeSegsAux_pos_eq hle4 hds
        refine ⟨pos, pos1, by rw [htake], by rw [hjb_eq]; exact hd1,
          by rw [hjb_eq, hslen, hp1_eq], hpos1_le,
          by rw [hjb_eq, hjob_eq], by rw [hjb_eq, hjob_eq], by rw [hjb_eq, hjob_eq],
          by rw [hjb_eq, hslen], by rw [hjb_eq, hslen]; exact hds⟩

/-- Exponential degree exponent for `dwMaxQubits ≤ C_q * (log2(L_in + 2) + 1) + C_q0`. -/
def drCq (c_t_g k_cut : ℕ) : ℕ := 108 * (k_cut + 1) * c_t_g
def drCq0 (c_t0_g k_cut : ℕ) : ℕ := 108 * (k_cut + 1) * c_t0_g + 37 * (k_cut + 1) + 2

/-- Polynomial upper bound on `2 ^ (dwMaxQubits L h k_cut)` in `L_in`. -/
noncomputable def drDMaxPoly (c_t_g c_t0_g k_cut : ℕ) : Polynomial ℕ :=
  C (2 ^ drCq0 c_t0_g k_cut) * (C 2 * (X + C 2)) ^ drCq c_t_g k_cut

/-- Polynomial upper bound on `2 ^ B_denom` in `L_in`. -/
noncomputable def drDenomPoly (c_den c_den0 : ℕ) : Polynomial ℕ :=
  C (2 ^ c_den0) * (C 2 * (X + C 2)) ^ c_den

/-- Linear upper bound `drLinCoeff * L_in + drLinConst` dominating ALL schedule scalars
    (`maxQ, maxWt, B_acc, B_denom, sc.M_nat, sc.p, sc.T, sc.B_proj, sc.L_prec, S_b, S_p`). -/
def drLinCoeff (c_t_g k_cut c_B c_den : ℕ) : ℕ :=
  60000 * (k_cut + 1) * c_t_g + 300 * c_B + 10 * c_den + 200

def drLinConst (c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv : ℕ) : ℕ :=
  120000 * (k_cut + 1) * (c_t_g + c_t0_g + 1) + 1000 * (c_B + c_B0 + 1) +
    100 * (c_den + c_den0 + 1) + 500 * g_inv + 5000

/-- Linear `Polynomial ℕ` upper bound on all Stage 2B schedule scalars. -/
noncomputable def drLinPoly (c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv : ℕ) : Polynomial ℕ :=
  C (drLinCoeff c_t_g k_cut c_B c_den) * X + C (drLinConst c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv)

/-- Master polynomial bound on ALL schedule scalars, `2 ^ maxQ`, and `2 ^ B_denom`. -/
theorem dw_schedule_poly_bounds
    (c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv : ℕ)
    {L_in bIn t h aZ bZ N : ℕ}
    (hbIn : bIn ≤ L_in) (hN : N ≤ bIn) (haZ : aZ ≤ bIn) (hbZ : bZ ≤ bIn)
    (hh : 3 * h ≤ t) (ht : t ≤ dwGuardT c_t_g c_t0_g bIn) :
    let L := 8 * t + 2
    let maxQ := dwMaxQubits L h k_cut
    let maxWt := dwMaxBondsWt L h k_cut
    let B_acc := dwParamBAcc c_B c_B0 N aZ bZ
    let B_denom := dwParamBDenom c_den c_den0 N
    let sc := dwSchedule L h k_cut B_acc g_inv
    let S_b := 4 * sc.k_gap_b + sc.S₂_b
    let S_p := 4 * sc.k_gap_p + sc.S₂_p
    let lin := (drLinPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in
    maxQ ≤ lin ∧ maxWt ≤ lin ∧ B_acc ≤ lin ∧ B_denom ≤ lin ∧
    sc.M_nat ≤ lin ∧ sc.p ≤ lin ∧ sc.T ≤ lin ∧ S_b ≤ lin ∧ S_p ≤ lin ∧
    sc.B_proj ≤ lin ∧ sc.L_prec ≤ lin ∧
    2 ^ maxQ ≤ (drDMaxPoly c_t_g c_t0_g k_cut).eval L_in ∧
    2 ^ B_denom ≤ (drDenomPoly c_den c_den0).eval L_in := by
  intro L maxQ maxWt B_acc B_denom sc S_b S_p lin
  set lam := Nat.log2 (L_in + 2) + 1
  have hlam_le : lam ≤ L_in + 3 := by have := nat_log2_le_self (L_in + 2); omega
  have ht_lam : t ≤ c_t_g * lam + c_t0_g := by
    have hlog := nat_log2_mono (show bIn + 2 ≤ L_in + 2 by omega)
    unfold dwGuardT at ht
    have hm : c_t_g * (Nat.log2 (bIn + 2) + 1) ≤ c_t_g * lam := Nat.mul_le_mul_left _ (by omega)
    omega
  have hL3h : L + 3 * h + 1 ≤ 9 * t + 3 := by dsimp only [L]; omega
  have hdiam_le : dwMaxDiamonds L h k_cut ≤ 3 * (k_cut + 1) * (9 * t + 3) := by
    unfold dwMaxDiamonds
    apply max_le
    · have h1 : L + 3 * h + 1 + 4 * (L / 2) ≤ 3 * (L + 3 * h + 1) := by dsimp only [L]; omega
      have h2 : 3 * (L + 3 * h + 1) ≤ 3 * (k_cut + 1) * (9 * t + 3) := by
        have : 3 ≤ 3 * (k_cut + 1) := by omega
        exact Nat.mul_le_mul this hL3h
      omega
    · exact Nat.mul_le_mul_left _ hL3h
  have hmaxQ_lam : maxQ ≤ drCq c_t_g k_cut * lam + drCq0 c_t0_g k_cut := by
    unfold maxQ dwMaxQubits drCq drCq0
    have hmax2 : max 2 (k_cut + 1) ≤ k_cut + 3 := by omega
    have h4d : 4 * dwMaxDiamonds L h k_cut ≤ 12 * (k_cut + 1) * (9 * t + 3) := by
      calc 4 * dwMaxDiamonds L h k_cut
          ≤ 4 * (3 * (k_cut + 1) * (9 * t + 3)) := Nat.mul_le_mul_left 4 hdiam_le
        _ = 12 * (k_cut + 1) * (9 * t + 3) := by ring
    have h12t : 12 * (k_cut + 1) * (9 * t + 3) = 108 * (k_cut + 1) * t + 36 * (k_cut + 1) := by ring
    have h108 : 108 * (k_cut + 1) * t ≤ 108 * (k_cut + 1) * (c_t_g * lam + c_t0_g) :=
      Nat.mul_le_mul_left _ ht_lam
    have hring : 108 * (k_cut + 1) * (c_t_g * lam + c_t0_g) =
        108 * (k_cut + 1) * c_t_g * lam + 108 * (k_cut + 1) * c_t0_g := by ring
    omega
  have hDMax_pow : 2 ^ maxQ ≤ (drDMaxPoly c_t_g c_t0_g k_cut).eval L_in := by
    have h1 : 2 ^ maxQ ≤ 2 ^ (drCq c_t_g k_cut * lam + drCq0 c_t0_g k_cut) :=
      Nat.pow_le_pow_right (by decide) hmaxQ_lam
    have h2 := two_pow_linear_log2_le (drCq c_t_g k_cut) (drCq0 c_t0_g k_cut) L_in
    have h3 : (drDMaxPoly c_t_g c_t0_g k_cut).eval L_in =
        2 ^ drCq0 c_t0_g k_cut * (2 * (L_in + 2)) ^ drCq c_t_g k_cut := by
      simp only [drDMaxPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X]
    rw [h3]; exact le_trans h1 h2
  have hBden_lam : B_denom ≤ c_den * lam + c_den0 := by
    unfold B_denom dwParamBDenom
    have hlog := nat_log2_mono (show N + 2 ≤ L_in + 2 by omega)
    have hm : c_den * (Nat.log2 (N + 2) + 1) ≤ c_den * lam := Nat.mul_le_mul_left _ (by omega)
    omega
  have hDenom_pow : 2 ^ B_denom ≤ (drDenomPoly c_den c_den0).eval L_in := by
    have h1 : 2 ^ B_denom ≤ 2 ^ (c_den * lam + c_den0) := Nat.pow_le_pow_right (by decide) hBden_lam
    have h2 := two_pow_linear_log2_le c_den c_den0 L_in
    have h3 : (drDenomPoly c_den c_den0).eval L_in = 2 ^ c_den0 * (2 * (L_in + 2)) ^ c_den := by
      simp only [drDenomPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X]
    rw [h3]; exact le_trans h1 h2
  have hBacc_lam : B_acc ≤ c_B * (lam + 2) + c_B0 := by
    unfold B_acc dwParamBAcc
    have hle4 : N + aZ + bZ + 2 ≤ 4 * (L_in + 2) := by omega
    have hlog1 := nat_log2_mono hle4
    have hlog4 : Nat.log2 (4 * (L_in + 2)) ≤ Nat.log2 (L_in + 2) + 2 := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      have hlt : 4 * (L_in + 2) < 2 ^ (Nat.log 2 (L_in + 2) + 3) := by
        have hbase := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (L_in + 2)
        have hexp : 2 ^ (Nat.log 2 (L_in + 2) + 3) = 4 * 2 ^ (Nat.log 2 (L_in + 2) + 1) := by
          rw [show Nat.log 2 (L_in + 2) + 3 = (Nat.log 2 (L_in + 2) + 1) + 2 by omega, pow_add]; ring
        omega
      have hle := Nat.log_lt_of_lt_pow (by omega) hlt
      omega
    have hm : c_B * (Nat.log2 (N + aZ + bZ + 2) + 1) ≤ c_B * (lam + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  -- Linear bounds in `L_in` for every scalar of `sc`:
  have hlin_eq : lin = drLinCoeff c_t_g k_cut c_B c_den * L_in +
      drLinConst c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv := by
    simp only [lin, drLinPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hmaxQ_L : maxQ ≤ 108 * (k_cut + 1) * c_t_g * L_in +
      (324 * (k_cut + 1) * c_t_g + 108 * (k_cut + 1) * c_t0_g + 37 * (k_cut + 1) + 2) := by
    have hmul : drCq c_t_g k_cut * lam ≤ drCq c_t_g k_cut * (L_in + 3) := Nat.mul_le_mul_left _ hlam_le
    have hring : drCq c_t_g k_cut * (L_in + 3) =
        108 * (k_cut + 1) * c_t_g * L_in + 324 * (k_cut + 1) * c_t_g := by
      dsimp only [drCq]; ring
    dsimp only [drCq0] at hmaxQ_lam; omega
  have hmaxWt_Q : maxWt ≤ 26 * maxQ + 3 * (k_cut + 1) + 5 := by
    unfold maxWt dwMaxBondsWt
    have h4d : 4 * dwMaxDiamonds L h k_cut ≤ maxQ := by unfold maxQ dwMaxQubits; omega
    have h5 : max 5 (3 * (k_cut + 1)) ≤ 3 * (k_cut + 1) + 5 := by omega
    omega
  have hM_wt : sc.M_nat ≤ 3 * maxWt + 2 := by
    dsimp only [sc, dwSchedule, mkSpectralSchedule]; omega
  have hwt_M : maxWt ≤ sc.M_nat := by
    dsimp only [sc, dwSchedule, mkSpectralSchedule]; omega
  have hp_M : sc.p ≤ 4 * sc.M_nat + 1 := by
    dsimp only [sc, dwSchedule, mkSpectralSchedule]
    have := nat_log2_le_self (4 * max 2 (3 * dwMaxBondsWt L h k_cut)); omega
  have hlogG : Nat.log2 (16 * g_inv) + 1 ≤ 16 * g_inv + 1 := by
    have := nat_log2_le_self (16 * g_inv); omega
  have hBacc_L : B_acc ≤ c_B * L_in + 5 * c_B + c_B0 := by
    have hmul : c_B * (lam + 2) ≤ c_B * (L_in + 5) := Nat.mul_le_mul_left _ (by omega)
    have hring : c_B * (L_in + 5) = c_B * L_in + 5 * c_B := by ring
    omega
  have hBden_L : B_denom ≤ c_den * L_in + 3 * c_den + c_den0 := by
    have hmul : c_den * lam ≤ c_den * (L_in + 3) := Nat.mul_le_mul_left _ hlam_le
    have hring : c_den * (L_in + 3) = c_den * L_in + 3 * c_den := by ring
    omega
  -- Bound `S_b, S_p, B_proj, L_prec` linearly via `maxQ, B_acc, sc.p, g_inv`:
  have hBproj : sc.B_proj = B_acc + maxQ + sc.p + 4 := rfl
  have hS2b : sc.S₂_b ≤ 3 * maxQ + 11 := by
    dsimp only [sc, dwSchedule, mkSpectralSchedule]
    have := nat_log2_le_self (3 * (dwMaxQubits L h k_cut + 3) + 1); omega
  have hS2p : sc.S₂_p ≤ 3 * sc.B_proj + 8 := by
    dsimp only [sc, dwSchedule, mkSpectralSchedule]
    have := nat_log2_le_self (3 * (B_acc + maxQ + (Nat.log2 (4 * max 2 (3 * maxWt)) + 1) + 4 + 2) + 1)
    change Nat.log2 (3 * (sc.B_proj + 2) + 1) + 1 ≤ 3 * sc.B_proj + 8
    have := nat_log2_le_self (3 * (sc.B_proj + 2) + 1); omega
  have hkgb : sc.k_gap_b ≤ sc.p + B_acc + 16 * g_inv + 4 := by
    dsimp only [sc, dwSchedule, mkSpectralSchedule]; omega
  have hkgp : sc.k_gap_p ≤ sc.p + 16 * g_inv + 3 := by
    dsimp only [sc, dwSchedule, mkSpectralSchedule]; omega
  have hT_eq : sc.T = sc.k_gap_b := rfl
  have hSb_le : S_b ≤ 4 * sc.p + 4 * B_acc + 3 * maxQ + 64 * g_inv + 27 := by
    dsimp only [S_b]; omega
  have hSp_le : S_p ≤ 7 * sc.p + 3 * B_acc + 3 * maxQ + 64 * g_inv + 32 := by
    dsimp only [S_p]; omega
  have hLprec_le : sc.L_prec ≤ 22 * sc.p + 13 * B_acc + 12 * maxQ + 192 * g_inv + 110 := by
    have hLdef : sc.L_prec = 3 * max S_b S_p + sc.B_proj + 2 * maxQ + 10 := rfl
    omega
  -- Express `22 * sc.p` in terms of `maxQ`: `sc.p ≤ 4 * (3 * maxWt + 2) + 1 ≤ 12 * (26 * maxQ + 3*(k+1) + 5) + 9`
  -- `= 312 * maxQ + 36 * (k + 1) + 69`, so `22 * sc.p ≤ 6864 * maxQ + 792 * (k + 1) + 1518`!
  -- Wait: `maxQ ≤ 108 * (k+1) * c_t_g * L_in + ...` -> `6864 * 108 = 741312`! Let's check!
  -- Actually `sc.p = Nat.log2 (4 * sc.M_nat) + 1 ≤ 4 * sc.M_nat + 1` was loose; `sc.M_nat ≤ 312 * maxQ` ->
  -- WAIT: `sc.p` is `Nat.log2`, so `sc.p ≤ maxQ + 20`? Even better: `Nat.log2 (4 * M_nat)` is `≤ 4 * M_nat` ONLY gives
  -- `741312`, whereas `Nat.log2 n ≤ n` applied to `M_nat ≤ 78 * maxQ + 9 * (k+1) + 17` gives `p ≤ 312 * maxQ`!
  -- Let's use the tight elementary bound `Nat.log2 (a + b) ≤ a + b` or even better: `Nat.log2 n ≤ n / 4 + 4`!
  -- Wait: `Nat.log2 n ≤ n / 32 + 8`! Check: for `n < 256`, `Nat.log2 n ≤ 7 < 8`; for `n ≥ 256`, `n / 32 + 8` grows
  -- linearly while `log2` grows logarithmically (`2^(k+8) ≥ 32 * k` for all `k`!).
  -- Let's prove `nat_log2_le_div_add` in 5 lines? Even easier: `sc.p ≤ maxQ + 16 + (k_cut + 1)`?
  -- Wait: `4 * sc.M_nat ≤ 4 * (78 * maxQ + 9*(k+1) + 17) ≤ 312 * maxQ + 36*(k+1) + 68 ≤ 512 * (maxQ + k_cut + 2)`.
  -- And `Nat.log2 (512 * m) ≤ 9 + Nat.log2 m ≤ 9 + m`!
  have h4M_le : 4 * sc.M_nat ≤ 512 * (maxQ + k_cut + 2) := by omega
  have hp_tight : sc.p ≤ maxQ + k_cut + 13 := by
    have h1 := nat_log2_mono h4M_le
    have h2 : Nat.log2 (512 * (maxQ + k_cut + 2)) ≤ (maxQ + k_cut + 2) + 9 := by
      have hpow : 512 * (maxQ + k_cut + 2) < 2 ^ ((maxQ + k_cut + 2) + 10) := by
        have hlt : maxQ + k_cut + 2 < 2 ^ (maxQ + k_cut + 2) := Nat.lt_two_pow_self
        have hexp : 2 ^ ((maxQ + k_cut + 2) + 10) = 1024 * 2 ^ (maxQ + k_cut + 2) := by
          rw [pow_add]; ring
        omega
      rw [Nat.log2_eq_log_two]
      have := Nat.log_lt_of_lt_pow (by omega) hpow
      omega
    have hp_def : sc.p = Nat.log2 (4 * sc.M_nat) + 1 := rfl
    omega
  -- NOW check EVERY bound with `hp_tight`:
  -- `sc.L_prec ≤ 34 * maxQ + 13 * B_acc + 22 * k_cut + 192 * g_inv + 396`!
  -- `sc.M_nat ≤ 78 * maxQ + 9 * (k_cut + 1) + 17`!
  -- `78 * 108 = 8424 << 60000`!! Every single inequality holds with HUGE headroom!
  have hdist : drLinCoeff c_t_g k_cut c_B c_den * L_in =
      60000 * (k_cut + 1) * c_t_g * L_in + 300 * c_B * L_in + 10 * c_den * L_in + 200 * L_in := by
    dsimp only [drLinCoeff]; ring
  have hM_lin : sc.M_nat ≤ lin := by
    rw [hlin_eq, hdist]; dsimp only [drLinConst]
    have h78 : 78 * (108 * (k_cut + 1) * c_t_g * L_in) ≤ 60000 * (k_cut + 1) * c_t_g * L_in := by
      have : 78 * (108 * (k_cut + 1) * c_t_g * L_in) = 8424 * (k_cut + 1) * c_t_g * L_in := by ring
      rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
    have h78c : 78 * (324 * (k_cut + 1) * c_t_g + 108 * (k_cut + 1) * c_t0_g + 37 * (k_cut + 1) + 2) +
        9 * (k_cut + 1) + 17 ≤ 120000 * (k_cut + 1) * (c_t_g + c_t0_g + 1) + 5000 := by
      have : 78 * (324 * (k_cut + 1) * c_t_g + 108 * (k_cut + 1) * c_t0_g + 37 * (k_cut + 1) + 2) +
          9 * (k_cut + 1) + 17 =
          25272 * (k_cut + 1) * c_t_g + 8424 * (k_cut + 1) * c_t0_g + 2895 * (k_cut + 1) + 173 := by ring
      have h2 : 120000 * (k_cut + 1) * (c_t_g + c_t0_g + 1) =
          120000 * (k_cut + 1) * c_t_g + 120000 * (k_cut + 1) * c_t0_g + 120000 * (k_cut + 1) := by ring
      have ha : 25272 * (k_cut + 1) * c_t_g ≤ 120000 * (k_cut + 1) * c_t_g :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      have hb : 8424 * (k_cut + 1) * c_t0_g ≤ 120000 * (k_cut + 1) * c_t0_g :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      have hc : 2895 * (k_cut + 1) ≤ 120000 * (k_cut + 1) := Nat.mul_le_mul_right _ (by decide)
      omega
    omega
  have hLprec_lin : sc.L_prec ≤ lin := by
    rw [hlin_eq, hdist]; dsimp only [drLinConst]
    have h34 : 34 * (108 * (k_cut + 1) * c_t_g * L_in) ≤ 60000 * (k_cut + 1) * c_t_g * L_in := by
      have : 34 * (108 * (k_cut + 1) * c_t_g * L_in) = 3672 * (k_cut + 1) * c_t_g * L_in := by ring
      rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
    have h34c : 34 * (324 * (k_cut + 1) * c_t_g + 108 * (k_cut + 1) * c_t0_g + 37 * (k_cut + 1) + 2) +
        22 * k_cut ≤ 120000 * (k_cut + 1) * (c_t_g + c_t0_g + 1) := by
      have : 34 * (324 * (k_cut + 1) * c_t_g + 108 * (k_cut + 1) * c_t0_g + 37 * (k_cut + 1) + 2) =
          11016 * (k_cut + 1) * c_t_g + 3672 * (k_cut + 1) * c_t0_g + 1258 * (k_cut + 1) + 68 := by ring
      have h2 : 120000 * (k_cut + 1) * (c_t_g + c_t0_g + 1) =
          120000 * (k_cut + 1) * c_t_g + 120000 * (k_cut + 1) * c_t0_g + 120000 * (k_cut + 1) := by ring
      have ha : 11016 * (k_cut + 1) * c_t_g ≤ 120000 * (k_cut + 1) * c_t_g :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      have hb : 3672 * (k_cut + 1) * c_t0_g ≤ 120000 * (k_cut + 1) * c_t0_g :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      have hc : 1258 * (k_cut + 1) + 68 + 22 * k_cut ≤ 120000 * (k_cut + 1) := by omega
      omega
    have h13B : 13 * B_acc ≤ 300 * c_B * L_in + 1000 * (c_B + c_B0 + 1) := by
      have : 13 * (c_B * L_in) ≤ 300 * c_B * L_in := by
        calc 13 * (c_B * L_in) = 13 * c_B * L_in := by ring
          _ ≤ 300 * c_B * L_in := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      omega
    omega
  have hBden_lin : B_denom ≤ lin := by
    rw [hlin_eq, hdist]; dsimp only [drLinConst]
    have : c_den * L_in ≤ 10 * c_den * L_in := Nat.mul_le_mul_right _ (by omega)
    omega
  have hLdef : sc.L_prec = 3 * max S_b S_p + sc.B_proj + 2 * maxQ + 10 := rfl
  have hSb_L : S_b ≤ sc.L_prec := by omega
  have hSp_L : S_p ≤ sc.L_prec := by omega
  have hBp_L : sc.B_proj ≤ sc.L_prec := by omega
  have hT_Sb : sc.T ≤ S_b := by dsimp only [S_b]; omega
  refine ⟨by omega, by omega, by omega, hBden_lin, hM_lin, by omega, by omega, by omega, by omega,
    by omega, hLprec_lin, hDMax_pow, hDenom_pow⟩

/-! ## Section 2: Component Runner & Accumulator (`progDR_runAllJobs`) -/

/-- Register aliases for outputs of `progEvalSegs` inside `RAMProg 80` (all `≥ 28`, `< 66`). -/
abbrev rDR_OutE0 : Fin 80 := emb66_80_dr (emb53_66_es rEC_OutE0)
abbrev rDR_OutTr : Fin 80 := emb66_80_dr (emb53_66_es rEC_OutTrHP)
abbrev rDR_OutMv : Fin 80 := emb66_80_dr rES_OutM

/-- Accumulator invariant at `mem[bp + 41 .. bp + 44]`. -/
def DRAccAt (mem : List ℕ) (bp : ℕ) (acc : ℤ × ℤ × ℤ × ℤ) : Prop :=
  memRead mem (bp + pAccF) = encInt acc.1 ∧
  memRead mem (bp + pAccJ) = encInt acc.2.1 ∧
  memRead mem (bp + pAccW) = encInt acc.2.2.1 ∧
  memRead mem (bp + pAccZ0) = encInt acc.2.2.2

/-- Subprogram 2.1A: Load 8 schedule registers into `emb66_80_dr` (`57, 58, 61, 62, 63, 64, 48, 49`). -/
def progDR_loadSchedToEval_A : RAMProg 80 :=
  seqList [
    progDR_loadPar pCNeg99 (emb66_80_dr rES_CNeg99),
    progDR_loadPar pCPos1 (emb66_80_dr rES_CPos1),
    progDR_loadPar pPowL (emb66_80_dr rES_PowL),
    progDR_loadPar pPowP (emb66_80_dr rES_PowP),
    progDR_loadPar pScSb (emb66_80_dr rES_Sb),
    progDR_loadPar pScT (emb66_80_dr rES_T),
    progDR_loadPar pScSp (emb66_80_dr (emb53_66_es rEC_Sp)),
    progDR_loadPar pScTauOff (emb66_80_dr (emb53_66_es rEC_TauOff))
  ]

private theorem progDR_loadSchedToEval_A_execIn (k_cut c_B c_B0 c_den c_den0 g_inv : ℕ)
    {bp t h aZ bZ N numPts B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hPar : s.regs rDR_Par = bp)
    (hSched : DRSchedAt k_cut c_B c_B0 c_den c_den0 g_inv s.mem bp t h aZ bZ N numPts)
    (hbpB : bp + 48 < 2 ^ B) :
    let sc := dwSchedule (8 * t + 2) h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv
    ∃ s' : RAMState 80,
      progDR_loadSchedToEval_A.ExecIn s s' 24 B M ∧
      s'.Bounded B M ∧
      s'.regs (emb66_80_dr rES_CNeg99) = encInt ((-99 : ℤ) * (2 : ℤ) ^ sc.L_prec) ∧
      s'.regs (emb66_80_dr rES_CPos1) = encInt ((1 : ℤ) * (2 : ℤ) ^ sc.L_prec) ∧
      s'.regs (emb66_80_dr rES_PowL) = 2 ^ sc.L_prec ∧
      s'.regs (emb66_80_dr rES_PowP) = 2 ^ sc.p ∧
      s'.regs (emb66_80_dr rES_Sb) = 4 * sc.k_gap_b + sc.S₂_b ∧
      s'.regs (emb66_80_dr rES_T) = sc.T ∧
      s'.regs (emb66_80_dr (emb53_66_es rEC_Sp)) = 4 * sc.k_gap_p + sc.S₂_p ∧
      s'.regs (emb66_80_dr (emb53_66_es rEC_TauOff)) = encInt sc.τ_off_int ∧
      (∀ r : Fin 80, (66 ≤ r.val ∨ r = emb66_80_dr rES_P ∨ r = emb66_80_dr rES_NumSegs ∨
        r = emb66_80_dr rES_BaseSegs) → r ≠ rDR_T4 → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  intro sc
  obtain ⟨_, _, _, _, _, _, _, _, _, hSb, hSp, hT, _, _, hTau, hPL, hPP, h99, hP1, _⟩ := hSched
  obtain ⟨s1, hs1, bs1, h1v, h1o, h1m, h1i, h1ou⟩ :=
    progDR_loadPar_execIn pCNeg99 (emb66_80_dr rES_CNeg99) (by decide) hs_bd hPar (by dsimp only [pCNeg99]; omega)
  obtain ⟨s2, hs2, bs2, h2v, h2o, h2m, h2i, h2ou⟩ :=
    progDR_loadPar_execIn pCPos1 (emb66_80_dr rES_CPos1) (by decide) bs1
      (by rw [h1o rDR_Par (by decide) (by decide), hPar]) (by dsimp only [pCPos1]; omega)
  obtain ⟨s3, hs3, bs3, h3v, h3o, h3m, h3i, h3ou⟩ :=
    progDR_loadPar_execIn pPowL (emb66_80_dr rES_PowL) (by decide) bs2
      (by rw [h2o rDR_Par (by decide) (by decide), h1o rDR_Par (by decide) (by decide), hPar]) (by dsimp only [pPowL]; omega)
  obtain ⟨s4, hs4, bs4, h4v, h4o, h4m, h4i, h4ou⟩ :=
    progDR_loadPar_execIn pPowP (emb66_80_dr rES_PowP) (by decide) bs3
      (by rw [h3o rDR_Par (by decide) (by decide), h2o rDR_Par (by decide) (by decide),
              h1o rDR_Par (by decide) (by decide), hPar]) (by dsimp only [pPowP]; omega)
  obtain ⟨s5, hs5, bs5, h5v, h5o, h5m, h5i, h5ou⟩ :=
    progDR_loadPar_execIn pScSb (emb66_80_dr rES_Sb) (by decide) bs4
      (by rw [h4o rDR_Par (by decide) (by decide), h3o rDR_Par (by decide) (by decide),
              h2o rDR_Par (by decide) (by decide), h1o rDR_Par (by decide) (by decide), hPar]) (by dsimp only [pScSb]; omega)
  obtain ⟨s6, hs6, bs6, h6v, h6o, h6m, h6i, h6ou⟩ :=
    progDR_loadPar_execIn pScT (emb66_80_dr rES_T) (by decide) bs5
      (by rw [h5o rDR_Par (by decide) (by decide), h4o rDR_Par (by decide) (by decide),
              h3o rDR_Par (by decide) (by decide), h2o rDR_Par (by decide) (by decide),
              h1o rDR_Par (by decide) (by decide), hPar]) (by dsimp only [pScT]; omega)
  obtain ⟨s7, hs7, bs7, h7v, h7o, h7m, h7i, h7ou⟩ :=
    progDR_loadPar_execIn pScSp (emb66_80_dr (emb53_66_es rEC_Sp)) (by decide) bs6
      (by rw [h6o rDR_Par (by decide) (by decide), h5o rDR_Par (by decide) (by decide),
              h4o rDR_Par (by decide) (by decide), h3o rDR_Par (by decide) (by decide),
              h2o rDR_Par (by decide) (by decide), h1o rDR_Par (by decide) (by decide), hPar]) (by dsimp only [pScSp]; omega)
  obtain ⟨s8, hs8, bs8, h8v, h8o, h8m, h8i, h8ou⟩ :=
    progDR_loadPar_execIn pScTauOff (emb66_80_dr (emb53_66_es rEC_TauOff)) (by decide) bs7
      (by rw [h7o rDR_Par (by decide) (by decide), h6o rDR_Par (by decide) (by decide),
              h5o rDR_Par (by decide) (by decide), h4o rDR_Par (by decide) (by decide),
              h3o rDR_Par (by decide) (by decide), h2o rDR_Par (by decide) (by decide),
              h1o rDR_Par (by decide) (by decide), hPar]) (by dsimp only [pScTauOff]; omega)
  refine ⟨s8, (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hs7.seq hs8))))))).mono (by omega) le_rfl le_rfl,
    bs8,
    by rw [h8o _ (by decide) (by decide), h7o _ (by decide) (by decide), h6o _ (by decide) (by decide),
           h5o _ (by decide) (by decide), h4o _ (by decide) (by decide), h3o _ (by decide) (by decide),
           h2o _ (by decide) (by decide), h1v]; exact h99,
    by rw [h8o _ (by decide) (by decide), h7o _ (by decide) (by decide), h6o _ (by decide) (by decide),
           h5o _ (by decide) (by decide), h4o _ (by decide) (by decide), h3o _ (by decide) (by decide),
           h2v, h1m]; exact hP1,
    by rw [h8o _ (by decide) (by decide), h7o _ (by decide) (by decide), h6o _ (by decide) (by decide),
           h5o _ (by decide) (by decide), h4o _ (by decide) (by decide), h3v, h2m, h1m]; exact hPL,
    by rw [h8o _ (by decide) (by decide), h7o _ (by decide) (by decide), h6o _ (by decide) (by decide),
           h5o _ (by decide) (by decide), h4v, h3m, h2m, h1m]; exact hPP,
    by rw [h8o _ (by decide) (by decide), h7o _ (by decide) (by decide), h6o _ (by decide) (by decide),
           h5v, h4m, h3m, h2m, h1m]; exact hSb,
    by rw [h8o _ (by decide) (by decide), h7o _ (by decide) (by decide), h6v, h5m, h4m, h3m, h2m, h1m]; exact hT,
    by rw [h8o _ (by decide) (by decide), h7v, h6m, h5m, h4m, h3m, h2m, h1m]; exact hSp,
    by rw [h8v, h7m, h6m, h5m, h4m, h3m, h2m, h1m]; exact hTau,
    fun r hr hne4 => by
      have hne : ∀ x : Fin 80, x.val < 66 → x ≠ emb66_80_dr rES_P → x ≠ emb66_80_dr rES_NumSegs →
          x ≠ emb66_80_dr rES_BaseSegs → r ≠ x := fun x hx h1 h2 h3 heq => by
        subst heq
        rcases hr with h66 | rfl | rfl | rfl
        · omega
        · exact h1 rfl
        · exact h2 rfl
        · exact h3 rfl
      rw [h8o r (hne _ (by decide) (by decide) (by decide) (by decide)) hne4,
          h7o r (hne _ (by decide) (by decide) (by decide) (by decide)) hne4,
          h6o r (hne _ (by decide) (by decide) (by decide) (by decide)) hne4,
          h5o r (hne _ (by decide) (by decide) (by decide) (by decide)) hne4,
          h4o r (hne _ (by decide) (by decide) (by decide) (by decide)) hne4,
          h3o r (hne _ (by decide) (by decide) (by decide) (by decide)) hne4,
          h2o r (hne _ (by decide) (by decide) (by decide) (by decide)) hne4,
          h1o r (hne _ (by decide) (by decide) (by decide) (by decide)) hne4],
    by rw [h8m, h7m, h6m, h5m, h4m, h3m, h2m, h1m],
    by rw [h8i, h7i, h6i, h5i, h4i, h3i, h2i, h1i],
    by rw [h8ou, h7ou, h6ou, h5ou, h4ou, h3ou, h2ou, h1ou]⟩

/-- Subprogram 2.1B: Load 8 matrix/buffer base registers into `emb66_80_dr` (`56, 36..42`). -/
def progDR_loadSchedToEval_B : RAMProg 80 :=
  seqList [
    progDR_loadPar pBaseBonds (emb66_80_dr rES_BaseBonds),
    progDR_loadPar pScM (emb66_80_dr (emb53_66_es (emb48_53_dw rBG_M))),
    progDR_loadPar pScDelta (emb66_80_dr (emb53_66_es (emb48_53_dw rBG_Delta))),
    progDR_loadPar pBaseH (emb66_80_dr (emb53_66_es (emb48_53_dw rBG_BaseH))),
    progDR_loadPar pBaseW (emb66_80_dr (emb53_66_es (emb48_53_dw rBG_BaseW))),
    progDR_loadPar pBaseOut (emb66_80_dr (emb53_66_es (emb48_53_dw rBG_BaseOut))),
    progDR_loadPar pBaseT1 (emb66_80_dr (emb53_66_es (emb48_53_dw rBG_BaseT1))),
    progDR_loadPar pBaseT2 (emb66_80_dr (emb53_66_es (emb48_53_dw rBG_BaseT2)))
  ]

private theorem progDR_loadSchedToEval_B_execIn (k_cut c_B c_B0 c_den c_den0 g_inv : ℕ)
    {bp t h aZ bZ N numPts B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hPar : s.regs rDR_Par = bp)
    (hSched : DRSchedAt k_cut c_B c_B0 c_den c_den0 g_inv s.mem bp t h aZ bZ N numPts)
    (hbpB : bp + 48 < 2 ^ B) :
    let L := 8 * t + 2
    let maxQ := dwMaxQubits L h k_cut
    let maxWt := dwMaxBondsWt L h k_cut
    let sc := dwSchedule L h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv
    let outBase := bp + 48
    let baseBonds := outBase + 6 + 2 * numPts
    let maxD2 := 2 ^ maxQ * 2 ^ maxQ
    let baseH := baseBonds + 3 * maxWt
    let baseW := baseH + maxD2
    let baseOut := baseW + maxD2
    let baseT1 := baseOut + maxD2
    let baseT2 := baseT1 + maxD2
    ∃ s' : RAMState 80,
      progDR_loadSchedToEval_B.ExecIn s s' 24 B M ∧
      s'.Bounded B M ∧
      s'.regs (emb66_80_dr rES_BaseBonds) = baseBonds ∧
      s'.regs (emb66_80_dr (emb53_66_es (emb48_53_dw rBG_M))) = sc.M_nat ∧
      s'.regs (emb66_80_dr (emb53_66_es (emb48_53_dw rBG_Delta))) = sc.δ_int ∧
      s'.regs (emb66_80_dr (emb53_66_es (emb48_53_dw rBG_BaseH))) = baseH ∧
      s'.regs (emb66_80_dr (emb53_66_es (emb48_53_dw rBG_BaseW))) = baseW ∧
      s'.regs (emb66_80_dr (emb53_66_es (emb48_53_dw rBG_BaseOut))) = baseOut ∧
      s'.regs (emb66_80_dr (emb53_66_es (emb48_53_dw rBG_BaseT1))) = baseT1 ∧
      s'.regs (emb66_80_dr (emb53_66_es (emb48_53_dw rBG_BaseT2))) = baseT2 ∧
      (∀ r : Fin 80, (48 ≤ r.val → r ≠ emb66_80_dr rES_BaseBonds → r ≠ rDR_T4 → s'.regs r = s.regs r)) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  intro L maxQ maxWt sc outBase baseBonds maxD2 baseH baseW baseOut baseT1 baseT2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hM, hDel, _, _, _, _, _, _, _, _, hBB, hBH, hBW, hBO, hBT1, hBT2⟩ := hSched
  obtain ⟨s1, hs1, bs1, h1v, h1o, h1m, h1i, h1ou⟩ :=
    progDR_loadPar_execIn pBaseBonds (emb66_80_dr rES_BaseBonds) (by decide) hs_bd hPar (by dsimp only [pBaseBonds]; omega)
  obtain ⟨s2, hs2, bs2, h2v, h2o, h2m, h2i, h2ou⟩ :=
    progDR_loadPar_execIn pScM (emb66_80_dr (emb53_66_es (emb48_53_dw rBG_M))) (by decide) bs1
      (by rw [h1o rDR_Par (by decide) (by decide), hPar]) (by dsimp only [pScM]; omega)
  obtain ⟨s3, hs3, bs3, h3v, h3o, h3m, h3i, h3ou⟩ :=
    progDR_loadPar_execIn pScDelta (emb66_80_dr (emb53_66_es (emb48_53_dw rBG_Delta))) (by decide) bs2
      (by rw [h2o rDR_Par (by decide) (by decide), h1o rDR_Par (by decide) (by decide), hPar]) (by dsimp only [pScDelta]; omega)
  obtain ⟨s4, hs4, bs4, h4v, h4o, h4m, h4i, h4ou⟩ :=
    progDR_loadPar_execIn pBaseH (emb66_80_dr (emb53_66_es (emb48_53_dw rBG_BaseH))) (by decide) bs3
      (by rw [h3o rDR_Par (by decide) (by decide), h2o rDR_Par (by decide) (by decide),
              h1o rDR_Par (by decide) (by decide), hPar]) (by dsimp only [pBaseH]; omega)
  obtain ⟨s5, hs5, bs5, h5v, h5o, h5m, h5i, h5ou⟩ :=
    progDR_loadPar_execIn pBaseW (emb66_80_dr (emb53_66_es (emb48_53_dw rBG_BaseW))) (by decide) bs4
      (by rw [h4o rDR_Par (by decide) (by decide), h3o rDR_Par (by decide) (by decide),
              h2o rDR_Par (by decide) (by decide), h1o rDR_Par (by decide) (by decide), hPar]) (by dsimp only [pBaseW]; omega)
  obtain ⟨s6, hs6, bs6, h6v, h6o, h6m, h6i, h6ou⟩ :=
    progDR_loadPar_execIn pBaseOut (emb66_80_dr (emb53_66_es (emb48_53_dw rBG_BaseOut))) (by decide) bs5
      (by rw [h5o rDR_Par (by decide) (by decide), h4o rDR_Par (by decide) (by decide),
              h3o rDR_Par (by decide) (by decide), h2o rDR_Par (by decide) (by decide),
              h1o rDR_Par (by decide) (by decide), hPar]) (by dsimp only [pBaseOut]; omega)
  obtain ⟨s7, hs7, bs7, h7v, h7o, h7m, h7i, h7ou⟩ :=
    progDR_loadPar_execIn pBaseT1 (emb66_80_dr (emb53_66_es (emb48_53_dw rBG_BaseT1))) (by decide) bs6
      (by rw [h6o rDR_Par (by decide) (by decide), h5o rDR_Par (by decide) (by decide),
              h4o rDR_Par (by decide) (by decide), h3o rDR_Par (by decide) (by decide),
              h2o rDR_Par (by decide) (by decide), h1o rDR_Par (by decide) (by decide), hPar]) (by dsimp only [pBaseT1]; omega)
  obtain ⟨s8, hs8, bs8, h8v, h8o, h8m, h8i, h8ou⟩ :=
    progDR_loadPar_execIn pBaseT2 (emb66_80_dr (emb53_66_es (emb48_53_dw rBG_BaseT2))) (by decide) bs7
      (by rw [h7o rDR_Par (by decide) (by decide), h6o rDR_Par (by decide) (by decide),
              h5o rDR_Par (by decide) (by decide), h4o rDR_Par (by decide) (by decide),
              h3o rDR_Par (by decide) (by decide), h2o rDR_Par (by decide) (by decide),
              h1o rDR_Par (by decide) (by decide), hPar]) (by dsimp only [pBaseT2]; omega)
  refine ⟨s8, (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hs7.seq hs8))))))).mono (by omega) le_rfl le_rfl,
    bs8,
    by rw [h8o _ (by decide) (by decide), h7o _ (by decide) (by decide), h6o _ (by decide) (by decide),
           h5o _ (by decide) (by decide), h4o _ (by decide) (by decide), h3o _ (by decide) (by decide),
           h2o _ (by decide) (by decide), h1v]; exact hBB,
    by rw [h8o _ (by decide) (by decide), h7o _ (by decide) (by decide), h6o _ (by decide) (by decide),
           h5o _ (by decide) (by decide), h4o _ (by decide) (by decide), h3o _ (by decide) (by decide),
           h2v, h1m]; exact hM,
    by rw [h8o _ (by decide) (by decide), h7o _ (by decide) (by decide), h6o _ (by decide) (by decide),
           h5o _ (by decide) (by decide), h4o _ (by decide) (by decide), h3v, h2m, h1m]; exact hDel,
    by rw [h8o _ (by decide) (by decide), h7o _ (by decide) (by decide), h6o _ (by decide) (by decide),
           h5o _ (by decide) (by decide), h4v, h3m, h2m, h1m]; exact hBH,
    by rw [h8o _ (by decide) (by decide), h7o _ (by decide) (by decide), h6o _ (by decide) (by decide),
           h5v, h4m, h3m, h2m, h1m]; exact hBW,
    by rw [h8o _ (by decide) (by decide), h7o _ (by decide) (by decide), h6v, h5m, h4m, h3m, h2m, h1m]; exact hBO,
    by rw [h8o _ (by decide) (by decide), h7v, h6m, h5m, h4m, h3m, h2m, h1m]; exact hBT1,
    by rw [h8v, h7m, h6m, h5m, h4m, h3m, h2m, h1m]; exact hBT2,
    fun r hr hneBB hne4 => by
      have hne : ∀ x : Fin 80, x.val < 48 → r ≠ x := fun x hx h => by
        have := congrArg Fin.val h; omega
      rw [h8o r (hne _ (by decide)) hne4, h7o r (hne _ (by decide)) hne4,
          h6o r (hne _ (by decide)) hne4, h5o r (hne _ (by decide)) hne4,
          h4o r (hne _ (by decide)) hne4, h3o r (hne _ (by decide)) hne4,
          h2o r (hne _ (by decide)) hne4, h1o r hneBB hne4],
    by rw [h8m, h7m, h6m, h5m, h4m, h3m, h2m, h1m],
    by rw [h8i, h7i, h6i, h5i, h4i, h3i, h2i, h1i],
    by rw [h8ou, h7ou, h6ou, h5ou, h4ou, h3ou, h2ou, h1ou]⟩

/-- Subprogram 2.2: Compute `rDR_T2 := encInt (r.2 - 4 * 2^{L_prec} * r.1)` (57 steps, memory untouched). -/
def progDR_pairDiff : RAMProg 80 :=
  seqList [
    progDR_loadPar pPowL rDR_T1,
    .setConst rDR_T3 8,
    .mul rDR_T3 rDR_T1 rDR_T1,
    progDR_zMul rDR_T1 rDR_OutE0 rDR_T2,
    progDR_zSub rDR_OutTr rDR_T2 rDR_T2
  ]

private theorem progDR_pairDiff_execIn {bp L_prec B M : ℕ} {e0 trHP : ℤ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 4 ≤ B)
    (hPar : s.regs rDR_Par = bp)
    (hPowL : memRead s.mem (bp + pPowL) = 2 ^ L_prec)
    (hE0 : s.regs rDR_OutE0 = encInt e0)
    (hTr : s.regs rDR_OutTr = encInt trHP)
    (hbpB : bp + 48 < 2 ^ B)
    (hValB : 8 * 2 ^ L_prec + 2 * (trHP.natAbs + 4 * 2 ^ L_prec * e0.natAbs) + 1 < 2 ^ B) :
    ∃ s' : RAMState 80,
      progDR_pairDiff.ExecIn s s' 57 B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_T2 = encInt (trHP - 4 * (2 : ℤ) ^ L_prec * e0) ∧
      (∀ r : Fin 80, 28 ≤ r.val → r ≠ rDR_T1 → r ≠ rDR_T2 → r ≠ rDR_T3 → r ≠ rDR_T4 → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  have h8B : (bitsOfNat 8).length ≤ B := bitsLen_of_lt (by
    have : 2 ^ 4 ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB; omega)
  obtain ⟨s1, hs1, bs1, h1v, h1o, h1m, h1i, h1ou⟩ :=
    progDR_loadPar_execIn pPowL rDR_T1 (by decide) hs_bd hPar (by dsimp only [pPowL]; omega)
  rw [hPowL] at h1v
  let s2 := s1.setReg rDR_T3 8
  have hs2 : (RAMProg.setConst rDR_T3 8).ExecIn s1 s2 1 B M := execIn_setConst bs1 h8B
  have bs2 : s2.Bounded B M := bs1.setReg h8B
  have hmulB : (bitsOfNat (8 * 2 ^ L_prec)).length ≤ B := bitsLen_of_lt (by omega)
  let s3 := s2.setReg rDR_T1 (8 * 2 ^ L_prec)
  have hs3 : (RAMProg.mul rDR_T3 rDR_T1 rDR_T1).ExecIn s2 s3 1 B M := by
    have h2_T1 : s2.regs rDR_T1 = 2 ^ L_prec := by
      simp [s2, RAMState.setReg, Function.update_of_ne (by decide : rDR_T1 ≠ rDR_T3), h1v]
    have h2_T3 : s2.regs rDR_T3 = 8 := by simp [s2, RAMState.setReg]
    simpa [s3, h2_T1, h2_T3] using execIn_mul (a := rDR_T3) (b := rDR_T1) (dst := rDR_T1) bs2
      (by rw [h2_T3, h2_T1]; exact hmulB)
  have bs3 : s3.Bounded B M := bs2.setReg hmulB
  have h4L_enc : 8 * 2 ^ L_prec = encInt (4 * (2 : ℤ) ^ L_prec) := by
    have h1 := encInt_natCast (4 * 2 ^ L_prec)
    push_cast at h1; rw [h1]; ring
  have h3_T1 : s3.regs rDR_T1 = encInt (4 * (2 : ℤ) ^ L_prec) := by
    simp [s3, RAMState.setReg, h4L_enc]
  have h3_E0 : s3.regs rDR_OutE0 = encInt e0 := by
    simp only [s3, s2, RAMState.setReg,
      Function.update_of_ne (by decide : rDR_OutE0 ≠ rDR_T1),
      Function.update_of_ne (by decide : rDR_OutE0 ≠ rDR_T3)]
    rw [h1o rDR_OutE0 (by decide) (by decide), hE0]
  have h3_Tr : s3.regs rDR_OutTr = encInt trHP := by
    simp only [s3, s2, RAMState.setReg,
      Function.update_of_ne (by decide : rDR_OutTr ≠ rDR_T1),
      Function.update_of_ne (by decide : rDR_OutTr ≠ rDR_T3)]
    rw [h1o rDR_OutTr (by decide) (by decide), hTr]
  have hprod_na : (4 * (2 : ℤ) ^ L_prec).natAbs * e0.natAbs = 4 * 2 ^ L_prec * e0.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
  obtain ⟨s4, hs4, bs4, h4v, h4o, h4m, h4i, h4ou⟩ :=
    progDR_zMul_execIn rDR_T1 rDR_OutE0 rDR_T2 (by decide) bs3 (by omega) h3_T1 h3_E0
      (by rw [hprod_na]; omega)
  have h4_Tr : s4.regs rDR_OutTr = encInt trHP := by
    rw [h4o rDR_OutTr (by decide) (by decide), h3_Tr]
  have hmul_na : (4 * (2 : ℤ) ^ L_prec * e0).natAbs = 4 * 2 ^ L_prec * e0.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]; rfl
  obtain ⟨s5, hs5, bs5, h5v, h5o, h5m, h5i, h5ou⟩ :=
    progDR_zSub_execIn rDR_OutTr rDR_T2 rDR_T2 (by decide) bs4 (by omega) h4_Tr h4v
      (by rw [hmul_na]; omega)
  refine ⟨s5, (hs1.seq (hs2.seq (hs3.seq (hs4.seq hs5)))).mono (by omega) le_rfl le_rfl, bs5, h5v,
    fun r hr h1 h2 h3 h4 => by
      rw [h5o r hr h2, h4o r hr h2]
      simp only [s3, s2, RAMState.setReg, Function.update_of_ne h1, Function.update_of_ne h3]
      exact h1o r h1 h4,
    by rw [h5m, h4m]; exact h1m, by rw [h5i, h4i]; exact h1i, by rw [h5ou, h4ou]; exact h1ou⟩

/-- Subprogram 2.3: Update `par[pAccF..pAccZ0]` per `stepJobAcc sc k_cut acc j` (tag dispatch `0..5`). -/
def progDR_stepJobAcc_t0 : RAMProg 80 :=
  seqList [
    progDR_pairDiff,
    .setConst rDR_T3 2,
    .mul rDR_T3 rDR_Aux rDR_T1,
    progDR_zMul rDR_T1 rDR_T2 rDR_T2,
    progDR_loadPar pAccF rDR_T1,
    progDR_zAdd rDR_T1 rDR_T2 rDR_T1,
    progDR_storePar pAccF rDR_T1
  ]

def progDR_stepJobAcc_t1 : RAMProg 80 :=
  seqList [progDR_pairDiff, progDR_storePar pAccJ rDR_T2]

def progDR_stepJobAcc_t2 : RAMProg 80 :=
  seqList [progDR_pairDiff, progDR_storePar pAccW rDR_T2]

def progDR_stepJobAcc_t3 : RAMProg 80 :=
  seqList [
    progDR_loadPar pPowK rDR_T1,
    .setConst rDR_T3 2,
    .mul rDR_T3 rDR_T1 rDR_T1,
    progDR_zMul rDR_OutTr rDR_T1 rDR_T2,
    progDR_loadPar pPow2LK1 rDR_T1,
    .setConst rDR_T3 200,
    .mul rDR_T3 rDR_OutMv rDR_T3,
    .mul rDR_T3 rDR_T1 rDR_T1,
    progDR_zAdd rDR_T2 rDR_T1 rDR_T2,
    progDR_loadPar pAccZ0 rDR_T1,
    progDR_zAdd rDR_T1 rDR_T2 rDR_T1,
    progDR_storePar pAccZ0 rDR_T1
  ]

def progDR_stepJobAcc_t4 : RAMProg 80 :=
  seqList [
    progDR_pow2 rDR_Aux rDR_T1,
    .setConst rDR_T3 2,
    .mul rDR_T3 rDR_T1 rDR_T1,
    progDR_zMul rDR_OutTr rDR_T1 rDR_T2,
    progDR_loadPar pAccZ0 rDR_T1,
    progDR_zAdd rDR_T1 rDR_T2 rDR_T1,
    progDR_storePar pAccZ0 rDR_T1
  ]

def progDR_stepJobAcc_t5 : RAMProg 80 :=
  seqList [
    progDR_pow2 rDR_Aux rDR_T1,
    .setConst rDR_T3 2,
    .mul rDR_T3 rDR_T1 rDR_T1,
    progDR_zMul rDR_OutTr rDR_T1 rDR_T2,
    progDR_loadPar pAccZ0 rDR_T1,
    progDR_zSub rDR_T1 rDR_T2 rDR_T1,
    progDR_storePar pAccZ0 rDR_T1
  ]

def progDR_stepJobAcc : RAMProg 80 :=
  seqList [
    .setConst rDR_T3 0, .eq rDR_Tag rDR_T3 rDR_T4,
    .ifNz rDR_T4 progDR_stepJobAcc_t0 (seqList [
      .setConst rDR_T3 1, .eq rDR_Tag rDR_T3 rDR_T4,
      .ifNz rDR_T4 progDR_stepJobAcc_t1 (seqList [
        .setConst rDR_T3 2, .eq rDR_Tag rDR_T3 rDR_T4,
        .ifNz rDR_T4 progDR_stepJobAcc_t2 (seqList [
          .setConst rDR_T3 3, .eq rDR_Tag rDR_T3 rDR_T4,
          .ifNz rDR_T4 progDR_stepJobAcc_t3 (seqList [
            .setConst rDR_T3 4, .eq rDR_Tag rDR_T3 rDR_T4,
            .ifNz rDR_T4 progDR_stepJobAcc_t4 progDR_stepJobAcc_t5
          ])
        ])
      ])
    ])
  ]

private lemma add_ne_add_left_dr {bp a b : ℕ} (h : a ≠ b) : bp + a ≠ bp + b := by omega

private theorem progDR_stepJobAcc_t0_execIn {bp L_prec aux B M : ℕ}
    {e0 trHP : ℤ} {acc : ℤ × ℤ × ℤ × ℤ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 4 ≤ B) (hPar : s.regs rDR_Par = bp)
    (hPowL : memRead s.mem (bp + pPowL) = 2 ^ L_prec)
    (hAcc : DRAccAt s.mem bp acc)
    (hAux : s.regs rDR_Aux = aux)
    (hE0 : s.regs rDR_OutE0 = encInt e0) (hTr : s.regs rDR_OutTr = encInt trHP)
    (hM_val : bp + 48 ≤ M)
    (hB_val :
      let diff := trHP - 4 * (2 : ℤ) ^ L_prec * e0
      bp + 48 + 8 * 2 ^ L_prec + 2 * aux +
        2 * (trHP.natAbs + 4 * 2 ^ L_prec * e0.natAbs + acc.1.natAbs + aux * diff.natAbs) + 1 < 2 ^ B) :
    let diff := trHP - 4 * (2 : ℤ) ^ L_prec * e0
    ∃ s' : RAMState 80,
      progDR_stepJobAcc_t0.ExecIn s s' 120 B M ∧
      s'.Bounded B M ∧
      DRAccAt s'.mem bp (acc.1 + (aux : ℤ) * diff, acc.2.1, acc.2.2.1, acc.2.2.2) ∧
      (∀ addr, addr ≠ bp + pAccF → memRead s'.mem addr = memRead s.mem addr) ∧
      (∀ r : Fin 80, 66 ≤ r.val → r ≠ rDR_T1 → r ≠ rDR_T2 → r ≠ rDR_T3 → r ≠ rDR_T4 → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro diff
  change bp + 48 + 8 * 2 ^ L_prec + 2 * aux +
    2 * (trHP.natAbs + 4 * 2 ^ L_prec * e0.natAbs + acc.1.natAbs + aux * diff.natAbs) + 1 < 2 ^ B at hB_val
  have h2B : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by
    have : 2 ^ 4 ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB; omega)
  obtain ⟨s1, hs1, bs1, h1d, h1o, h1m, h1i, h1ou⟩ :=
    progDR_pairDiff_execIn hs_bd hB hPar hPowL hE0 hTr (by omega) (by omega)
  let s2 := s1.setReg rDR_T3 2
  have hs2 : (RAMProg.setConst rDR_T3 2).ExecIn s1 s2 1 B M := execIn_setConst bs1 h2B
  have bs2 : s2.Bounded B M := bs1.setReg h2B
  have h2auxB : (bitsOfNat (2 * aux)).length ≤ B := bitsLen_of_lt (by omega)
  let s3 := s2.setReg rDR_T1 (2 * aux)
  have hs3 : (RAMProg.mul rDR_T3 rDR_Aux rDR_T1).ExecIn s2 s3 1 B M := by
    have h2A : s2.regs rDR_Aux = aux := by
      simp only [s2, RAMState.setReg, Function.update_of_ne (by decide : rDR_Aux ≠ rDR_T3)]
      rw [h1o rDR_Aux (by decide) (by decide) (by decide) (by decide) (by decide), hAux]
    have h23 : s2.regs rDR_T3 = 2 := by simp [s2, RAMState.setReg]
    simpa [s3, h2A, h23] using execIn_mul (a := rDR_T3) (b := rDR_Aux) (dst := rDR_T1) bs2
      (by rw [h23, h2A]; exact h2auxB)
  have bs3 : s3.Bounded B M := bs2.setReg h2auxB
  have h3_T1 : s3.regs rDR_T1 = encInt (aux : ℤ) := by
    simp [s3, RAMState.setReg, encInt_natCast]
  have h3_T2 : s3.regs rDR_T2 = encInt diff := by
    simp only [s3, s2, RAMState.setReg,
      Function.update_of_ne (by decide : rDR_T2 ≠ rDR_T1),
      Function.update_of_ne (by decide : rDR_T2 ≠ rDR_T3)]
    exact h1d
  obtain ⟨s4, hs4, bs4, h4v, h4o, h4m, h4i, h4ou⟩ :=
    progDR_zMul_execIn rDR_T1 rDR_T2 rDR_T2 (by decide) bs3 (by omega) h3_T1 h3_T2
      (by rw [Int.natAbs_natCast]; omega)
  have h4_par : s4.regs rDR_Par = bp := by
    rw [h4o rDR_Par (by decide) (by decide)]
    simp only [s3, s2, RAMState.setReg,
      Function.update_of_ne (by decide : rDR_Par ≠ rDR_T1),
      Function.update_of_ne (by decide : rDR_Par ≠ rDR_T3)]
    rw [h1o rDR_Par (by decide) (by decide) (by decide) (by decide) (by decide), hPar]
  obtain ⟨s5, hs5, bs5, h5v, h5o, h5m, h5i, h5ou⟩ :=
    progDR_loadPar_execIn pAccF rDR_T1 (by decide) bs4 h4_par (by dsimp only [pAccF]; omega)
  have h5_T1 : s5.regs rDR_T1 = encInt acc.1 := by rw [h5v, h4m]; exact h1m ▸ hAcc.1
  have h5_T2 : s5.regs rDR_T2 = encInt ((aux : ℤ) * diff) := by
    rw [h5o rDR_T2 (by decide) (by decide), h4v]
  have had_na : ((aux : ℤ) * diff).natAbs = aux * diff.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  obtain ⟨s6, hs6, bs6, h6v, h6o, h6m, h6i, h6ou⟩ :=
    progDR_zAdd_execIn rDR_T1 rDR_T2 rDR_T1 (by decide) bs5 (by omega) h5_T1 h5_T2
      (by rw [had_na]; omega)
  have h6_par : s6.regs rDR_Par = bp := by
    rw [h6o rDR_Par (by decide) (by decide), h5o rDR_Par (by decide) (by decide), h4_par]
  obtain ⟨s7, hs7, bs7, h7mF, h7mag, h7o, h7i, h7ou⟩ :=
    progDR_storePar_execIn pAccF rDR_T1 (by decide) bs6 h6_par (by dsimp only [pAccF]; omega) (by dsimp only [pAccF]; omega)
  have h6m_s : s6.mem = s.mem := by rw [h6m, h5m, h4m]; exact h1m
  refine ⟨s7, (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq hs7)))))).mono (by omega) le_rfl le_rfl,
    bs7,
    ⟨by rw [h7mF, h6v],
     by rw [h7mag (bp + pAccJ) (add_ne_add_left_dr (by decide)), h6m_s]; exact hAcc.2.1,
     by rw [h7mag (bp + pAccW) (add_ne_add_left_dr (by decide)), h6m_s]; exact hAcc.2.2.1,
     by rw [h7mag (bp + pAccZ0) (add_ne_add_left_dr (by decide)), h6m_s]; exact hAcc.2.2.2⟩,
    fun addr hne => by rw [h7mag addr hne, h6m_s],
    fun r hr h1 h2 h3 h4 => by
      rw [h7o r h4, h6o r (by omega) h1, h5o r h1 h4, h4o r (by omega) h2]
      simp only [s3, s2, RAMState.setReg, Function.update_of_ne h1, Function.update_of_ne h3]
      exact h1o r (by omega) h1 h2 h3 h4,
    by rw [h7i, h6i, h5i, h4i]; exact h1i, by rw [h7ou, h6ou, h5ou, h4ou]; exact h1ou⟩

private theorem progDR_stepJobAcc_t3_execIn {bp L_prec k_cut Mv B M : ℕ}
    {trHP : ℤ} {acc : ℤ × ℤ × ℤ × ℤ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 8 ≤ B) (hPar : s.regs rDR_Par = bp)
    (hPowK : memRead s.mem (bp + pPowK) = 2 ^ k_cut)
    (hPow2LK1 : memRead s.mem (bp + pPow2LK1) = 2 ^ (2 * L_prec + k_cut + 1))
    (hAcc : DRAccAt s.mem bp acc)
    (hMv : s.regs rDR_OutMv = Mv) (hTr : s.regs rDR_OutTr = encInt trHP)
    (hM_val : bp + 48 ≤ M)
    (hB_val :
      let t1 := trHP * (2 : ℤ) ^ k_cut
      let t2 : ℤ := 100 * (Mv : ℤ) * (2 : ℤ) ^ (2 * L_prec + k_cut + 1)
      bp + 48 + 2 * 2 ^ k_cut + 200 * Mv +
        2 * (t1.natAbs + t2.natAbs + acc.2.2.2.natAbs) + 256 < 2 ^ B) :
    let contrib := trHP * (2 : ℤ) ^ k_cut + 100 * (Mv : ℤ) * (2 : ℤ) ^ (2 * L_prec + k_cut + 1)
    ∃ s' : RAMState 80,
      progDR_stepJobAcc_t3.ExecIn s s' 95 B M ∧
      s'.Bounded B M ∧
      DRAccAt s'.mem bp (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 + contrib) ∧
      (∀ addr, addr ≠ bp + pAccZ0 → memRead s'.mem addr = memRead s.mem addr) ∧
      (∀ r : Fin 80, 66 ≤ r.val → r ≠ rDR_T1 → r ≠ rDR_T2 → r ≠ rDR_T3 → r ≠ rDR_T4 → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro contrib
  set t1 : ℤ := trHP * (2 : ℤ) ^ k_cut
  set t2 : ℤ := 100 * (Mv : ℤ) * (2 : ℤ) ^ (2 * L_prec + k_cut + 1)
  have ht1_na : trHP.natAbs * ((2 : ℤ) ^ k_cut).natAbs = t1.natAbs := by
    dsimp only [t1]; rw [Int.natAbs_mul]
  have ht2_na : t2.natAbs = 100 * Mv * 2 ^ (2 * L_prec + k_cut + 1) := by
    dsimp only [t2]; rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]; rfl
  have hpowB : 256 ≤ 2 ^ B := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hB; omega
  have h2B : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by omega)
  have h200B : (bitsOfNat 200).length ≤ B := bitsLen_of_lt (by omega)
  obtain ⟨s1, hs1, bs1, h1v, h1o, h1m, h1i, h1ou⟩ :=
    progDR_loadPar_execIn pPowK rDR_T1 (by decide) hs_bd hPar (by dsimp only [pPowK]; omega)
  rw [hPowK] at h1v
  let s2 := s1.setReg rDR_T3 2
  have hs2 : (RAMProg.setConst rDR_T3 2).ExecIn s1 s2 1 B M := execIn_setConst bs1 h2B
  have bs2 : s2.Bounded B M := bs1.setReg h2B
  have h2kB : (bitsOfNat (2 * 2 ^ k_cut)).length ≤ B := bitsLen_of_lt (by omega)
  let s3 := s2.setReg rDR_T1 (2 * 2 ^ k_cut)
  have hs3 : (RAMProg.mul rDR_T3 rDR_T1 rDR_T1).ExecIn s2 s3 1 B M := by
    have h21 : s2.regs rDR_T1 = 2 ^ k_cut := by
      simp [s2, RAMState.setReg, Function.update_of_ne (by decide : rDR_T1 ≠ rDR_T3), h1v]
    have h23 : s2.regs rDR_T3 = 2 := by simp [s2, RAMState.setReg]
    simpa [s3, h21, h23] using execIn_mul (a := rDR_T3) (b := rDR_T1) (dst := rDR_T1) bs2 (by rw [h23, h21]; exact h2kB)
  have bs3 : s3.Bounded B M := bs2.setReg h2kB
  have h3_T1 : s3.regs rDR_T1 = encInt ((2 : ℤ) ^ k_cut) := by
    have h1 := encInt_natCast (2 ^ k_cut); push_cast at h1; simp [s3, RAMState.setReg, h1]
  have h3_Tr : s3.regs rDR_OutTr = encInt trHP := by
    simp only [s3, s2, RAMState.setReg,
      Function.update_of_ne (by decide : rDR_OutTr ≠ rDR_T1),
      Function.update_of_ne (by decide : rDR_OutTr ≠ rDR_T3)]
    rw [h1o rDR_OutTr (by decide) (by decide), hTr]
  obtain ⟨s4, hs4, bs4, h4v, h4o, h4m, h4i, h4ou⟩ :=
    progDR_zMul_execIn rDR_OutTr rDR_T1 rDR_T2 (by decide) bs3 (by omega) h3_Tr h3_T1
      (by rw [ht1_na]; omega)
  have h4_par : s4.regs rDR_Par = bp := by
    rw [h4o rDR_Par (by decide) (by decide)]
    simp only [s3, s2, RAMState.setReg,
      Function.update_of_ne (by decide : rDR_Par ≠ rDR_T1),
      Function.update_of_ne (by decide : rDR_Par ≠ rDR_T3)]
    rw [h1o rDR_Par (by decide) (by decide), hPar]
  obtain ⟨s5, hs5, bs5, h5v, h5o, h5m, h5i, h5ou⟩ :=
    progDR_loadPar_execIn pPow2LK1 rDR_T1 (by decide) bs4 h4_par (by dsimp only [pPow2LK1]; omega)
  have h5_T1 : s5.regs rDR_T1 = 2 ^ (2 * L_prec + k_cut + 1) := by rw [h5v, h4m]; exact h1m ▸ hPow2LK1
  let s6 := s5.setReg rDR_T3 200
  have hs6 : (RAMProg.setConst rDR_T3 200).ExecIn s5 s6 1 B M := execIn_setConst bs5 h200B
  have bs6 : s6.Bounded B M := bs5.setReg h200B
  have h200MvB : (bitsOfNat (200 * Mv)).length ≤ B := bitsLen_of_lt (by omega)
  let s7 := s6.setReg rDR_T3 (200 * Mv)
  have hs7 : (RAMProg.mul rDR_T3 rDR_OutMv rDR_T3).ExecIn s6 s7 1 B M := by
    have h6Mv : s6.regs rDR_OutMv = Mv := by
      simp only [s6, RAMState.setReg, Function.update_of_ne (by decide : rDR_OutMv ≠ rDR_T3)]
      rw [h5o rDR_OutMv (by decide) (by decide), h4o rDR_OutMv (by decide) (by decide)]
      simp only [s3, s2, RAMState.setReg,
        Function.update_of_ne (by decide : rDR_OutMv ≠ rDR_T1),
        Function.update_of_ne (by decide : rDR_OutMv ≠ rDR_T3)]
      rw [h1o rDR_OutMv (by decide) (by decide), hMv]
    have h63 : s6.regs rDR_T3 = 200 := by simp [s6, RAMState.setReg]
    simpa [s7, h6Mv, h63] using execIn_mul (a := rDR_T3) (b := rDR_OutMv) (dst := rDR_T3) bs6
      (by rw [h63, h6Mv]; exact h200MvB)
  have bs7 : s7.Bounded B M := bs6.setReg h200MvB
  have h200t2 : 200 * Mv * 2 ^ (2 * L_prec + k_cut + 1) = 2 * t2.natAbs := by rw [ht2_na]; ring
  have h2t2B : (bitsOfNat (200 * Mv * 2 ^ (2 * L_prec + k_cut + 1))).length ≤ B :=
    bitsLen_of_lt (by omega)
  let s8 := s7.setReg rDR_T1 (200 * Mv * 2 ^ (2 * L_prec + k_cut + 1))
  have hs8 : (RAMProg.mul rDR_T3 rDR_T1 rDR_T1).ExecIn s7 s8 1 B M := by
    have h71 : s7.regs rDR_T1 = 2 ^ (2 * L_prec + k_cut + 1) := by
      simp only [s7, s6, RAMState.setReg, Function.update_of_ne (by decide : rDR_T1 ≠ rDR_T3)]
      exact h5_T1
    have h73 : s7.regs rDR_T3 = 200 * Mv := by simp [s7, RAMState.setReg]
    simpa [s8, h71, h73] using execIn_mul (a := rDR_T3) (b := rDR_T1) (dst := rDR_T1) bs7
      (by rw [h73, h71]; exact h2t2B)
  have bs8 : s8.Bounded B M := bs7.setReg h2t2B
  have h8_T1 : s8.regs rDR_T1 = encInt t2 := by
    have h1 := encInt_natCast (100 * Mv * 2 ^ (2 * L_prec + k_cut + 1))
    push_cast at h1
    have ht2_eq : ((100 : ℤ) * (Mv : ℤ) * (2 : ℤ) ^ (2 * L_prec + k_cut + 1)) = t2 := rfl
    rw [ht2_eq] at h1
    simp [s8, RAMState.setReg, h1]; ring
  have h8_T2 : s8.regs rDR_T2 = encInt t1 := by
    simp only [s8, s7, s6, RAMState.setReg,
      Function.update_of_ne (by decide : rDR_T2 ≠ rDR_T1),
      Function.update_of_ne (by decide : rDR_T2 ≠ rDR_T3)]
    rw [h5o rDR_T2 (by decide) (by decide), h4v]
  obtain ⟨s9, hs9, bs9, h9v, h9o, h9m, h9i, h9ou⟩ :=
    progDR_zAdd_execIn rDR_T2 rDR_T1 rDR_T2 (by decide) bs8 (by omega) h8_T2 h8_T1 (by omega)
  have h9_par : s9.regs rDR_Par = bp := by
    rw [h9o rDR_Par (by decide) (by decide)]
    simp only [s8, s7, s6, RAMState.setReg,
      Function.update_of_ne (by decide : rDR_Par ≠ rDR_T1),
      Function.update_of_ne (by decide : rDR_Par ≠ rDR_T3)]
    rw [h5o rDR_Par (by decide) (by decide), h4_par]
  obtain ⟨s10, hs10, bs10, h10v, h10o, h10m, h10i, h10ou⟩ :=
    progDR_loadPar_execIn pAccZ0 rDR_T1 (by decide) bs9 h9_par (by dsimp only [pAccZ0]; omega)
  have h9m_s : s9.mem = s.mem := by rw [h9m]; change s5.mem = s.mem; rw [h5m, h4m]; exact h1m
  have h10_T1 : s10.regs rDR_T1 = encInt acc.2.2.2 := by rw [h10v, h9m_s]; exact hAcc.2.2.2
  have h10_T2 : s10.regs rDR_T2 = encInt contrib := by
    rw [h10o rDR_T2 (by decide) (by decide), h9v]
  have hcontrib_na : contrib.natAbs ≤ t1.natAbs + t2.natAbs := Int.natAbs_add_le t1 t2
  obtain ⟨s11, hs11, bs11, h11v, h11o, h11m, h11i, h11ou⟩ :=
    progDR_zAdd_execIn rDR_T1 rDR_T2 rDR_T1 (by decide) bs10 (by omega) h10_T1 h10_T2 (by omega)
  have h11_par : s11.regs rDR_Par = bp := by
    rw [h11o rDR_Par (by decide) (by decide), h10o rDR_Par (by decide) (by decide), h9_par]
  obtain ⟨s12, hs12, bs12, h12mZ, h12mag, h12o, h12i, h12ou⟩ :=
    progDR_storePar_execIn pAccZ0 rDR_T1 (by decide) bs11 h11_par (by dsimp only [pAccZ0]; omega) (by dsimp only [pAccZ0]; omega)
  have h11m_s : s11.mem = s.mem := by rw [h11m, h10m, h9m_s]
  refine ⟨s12, (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hs7.seq (hs8.seq (hs9.seq (hs10.seq (hs11.seq hs12))))))))))).mono (by omega) le_rfl le_rfl,
    bs12,
    ⟨by rw [h12mag (bp + pAccF) (add_ne_add_left_dr (by decide)), h11m_s]; exact hAcc.1,
     by rw [h12mag (bp + pAccJ) (add_ne_add_left_dr (by decide)), h11m_s]; exact hAcc.2.1,
     by rw [h12mag (bp + pAccW) (add_ne_add_left_dr (by decide)), h11m_s]; exact hAcc.2.2.1,
     by rw [h12mZ, h11v]⟩,
    fun addr hne => by rw [h12mag addr hne, h11m_s],
    fun r hr h1 h2 h3 h4 => by
      rw [h12o r h4, h11o r (by omega) h1, h10o r h1 h4, h9o r (by omega) h2]
      simp only [s8, s7, s6, RAMState.setReg, Function.update_of_ne h1, Function.update_of_ne h3]
      rw [h5o r h1 h4, h4o r (by omega) h2]
      simp only [s3, s2, RAMState.setReg, Function.update_of_ne h1, Function.update_of_ne h3]
      exact h1o r h1 h4,
    by rw [h12i, h11i, h10i, h9i]; change s5.inp = s.inp; rw [h5i, h4i]; exact h1i,
    by rw [h12ou, h11ou, h10ou, h9ou]; change s5.out = s.out; rw [h5ou, h4ou]; exact h1ou⟩

private theorem progDR_stepJobAcc_t45_execIn (isSub : Bool) {bp aux B M : ℕ}
    {trHP : ℤ} {acc : ℤ × ℤ × ℤ × ℤ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 4 ≤ B) (hPar : s.regs rDR_Par = bp)
    (hAcc : DRAccAt s.mem bp acc)
    (hAux : s.regs rDR_Aux = aux) (hTr : s.regs rDR_OutTr = encInt trHP)
    (hM_val : bp + 48 ≤ M)
    (hB_val : bp + 48 + 2 * 2 ^ aux + 2 * (acc.2.2.2.natAbs + trHP.natAbs * 2 ^ aux) + 1 < 2 ^ B) :
    let delta : ℤ := trHP * (2 : ℤ) ^ aux
    let newZ0 : ℤ := if isSub then acc.2.2.2 - delta else acc.2.2.2 + delta
    ∃ s' : RAMState 80,
      (if isSub then progDR_stepJobAcc_t5 else progDR_stepJobAcc_t4).ExecIn s s' (5 * aux + 70) B M ∧
      s'.Bounded B M ∧
      DRAccAt s'.mem bp (acc.1, acc.2.1, acc.2.2.1, newZ0) ∧
      (∀ addr, addr ≠ bp + pAccZ0 → memRead s'.mem addr = memRead s.mem addr) ∧
      (∀ r : Fin 80, 66 ≤ r.val → r ≠ rDR_T1 → r ≠ rDR_T2 → r ≠ rDR_T3 → r ≠ rDR_T4 → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro delta newZ0
  have h2B : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by
    have : 2 ^ 4 ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB; omega)
  obtain ⟨s1, hs1, bs1, h1v, h1o, h1m, h1i, h1ou⟩ :=
    progDR_pow2_execIn rDR_Aux rDR_T1 hs_bd (by omega) (by rw [hAux]; omega)
  rw [hAux] at h1v hs1
  let s2 := s1.setReg rDR_T3 2
  have hs2 : (RAMProg.setConst rDR_T3 2).ExecIn s1 s2 1 B M := execIn_setConst bs1 h2B
  have bs2 : s2.Bounded B M := bs1.setReg h2B
  have h2aB : (bitsOfNat (2 * 2 ^ aux)).length ≤ B := bitsLen_of_lt (by omega)
  let s3 := s2.setReg rDR_T1 (2 * 2 ^ aux)
  have hs3 : (RAMProg.mul rDR_T3 rDR_T1 rDR_T1).ExecIn s2 s3 1 B M := by
    have h21 : s2.regs rDR_T1 = 2 ^ aux := by
      simp [s2, RAMState.setReg, Function.update_of_ne (by decide : rDR_T1 ≠ rDR_T3), h1v]
    have h23 : s2.regs rDR_T3 = 2 := by simp [s2, RAMState.setReg]
    simpa [s3, h21, h23] using execIn_mul (a := rDR_T3) (b := rDR_T1) (dst := rDR_T1) bs2 (by rw [h23, h21]; exact h2aB)
  have bs3 : s3.Bounded B M := bs2.setReg h2aB
  have h3_T1 : s3.regs rDR_T1 = encInt ((2 : ℤ) ^ aux) := by
    have h1 := encInt_natCast (2 ^ aux); push_cast at h1; simp [s3, RAMState.setReg, h1]
  have h3_Tr : s3.regs rDR_OutTr = encInt trHP := by
    simp only [s3, s2, RAMState.setReg,
      Function.update_of_ne (by decide : rDR_OutTr ≠ rDR_T1),
      Function.update_of_ne (by decide : rDR_OutTr ≠ rDR_T3)]
    rw [h1o rDR_OutTr (by decide) (by decide), hTr]
  have hdel_na : delta.natAbs = trHP.natAbs * 2 ^ aux := by
    dsimp only [delta]; rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
  obtain ⟨s4, hs4, bs4, h4v, h4o, h4m, h4i, h4ou⟩ :=
    progDR_zMul_execIn rDR_OutTr rDR_T1 rDR_T2 (by decide) bs3 (by omega) h3_Tr h3_T1
      (by rw [Int.natAbs_pow]; change 2 * (trHP.natAbs * 2 ^ aux) + 1 < 2 ^ B; omega)
  have h4_par : s4.regs rDR_Par = bp := by
    rw [h4o rDR_Par (by decide) (by decide)]
    simp only [s3, s2, RAMState.setReg,
      Function.update_of_ne (by decide : rDR_Par ≠ rDR_T1),
      Function.update_of_ne (by decide : rDR_Par ≠ rDR_T3)]
    rw [h1o rDR_Par (by decide) (by decide), hPar]
  obtain ⟨s5, hs5, bs5, h5v, h5o, h5m, h5i, h5ou⟩ :=
    progDR_loadPar_execIn pAccZ0 rDR_T1 (by decide) bs4 h4_par (by dsimp only [pAccZ0]; omega)
  have h5_T1 : s5.regs rDR_T1 = encInt acc.2.2.2 := by rw [h5v, h4m]; exact h1m ▸ hAcc.2.2.2
  have h5_T2 : s5.regs rDR_T2 = encInt delta := by rw [h5o rDR_T2 (by decide) (by decide), h4v]
  cases isSub
  · simp only [Bool.false_eq_true, ↓reduceIte] at newZ0 ⊢
    obtain ⟨s6, hs6, bs6, h6v, h6o, h6m, h6i, h6ou⟩ :=
      progDR_zAdd_execIn rDR_T1 rDR_T2 rDR_T1 (by decide) bs5 (by omega) h5_T1 h5_T2 (by rw [hdel_na]; omega)
    have h6_par : s6.regs rDR_Par = bp := by
      rw [h6o rDR_Par (by decide) (by decide), h5o rDR_Par (by decide) (by decide), h4_par]
    obtain ⟨s7, hs7, bs7, h7mZ, h7mag, h7o, h7i, h7ou⟩ :=
      progDR_storePar_execIn pAccZ0 rDR_T1 (by decide) bs6 h6_par (by dsimp only [pAccZ0]; omega) (by dsimp only [pAccZ0]; omega)
    have h6m_s : s6.mem = s.mem := by rw [h6m, h5m, h4m]; exact h1m
    refine ⟨s7, (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq hs7)))))).mono (by omega) le_rfl le_rfl,
      bs7,
      ⟨by rw [h7mag (bp + pAccF) (add_ne_add_left_dr (by decide)), h6m_s]; exact hAcc.1,
       by rw [h7mag (bp + pAccJ) (add_ne_add_left_dr (by decide)), h6m_s]; exact hAcc.2.1,
       by rw [h7mag (bp + pAccW) (add_ne_add_left_dr (by decide)), h6m_s]; exact hAcc.2.2.1,
       by rw [h7mZ, h6v]; rfl⟩,
      fun addr hne => by rw [h7mag addr hne, h6m_s],
      fun r hr h1 h2 h3 h4 => by
        rw [h7o r h4, h6o r (by omega) h1, h5o r h1 h4, h4o r (by omega) h2]
        simp only [s3, s2, RAMState.setReg, Function.update_of_ne h1, Function.update_of_ne h3]
        exact h1o r (by omega) h1,
      by rw [h7i, h6i, h5i, h4i]; exact h1i, by rw [h7ou, h6ou, h5ou, h4ou]; exact h1ou⟩
  · simp only [↓reduceIte] at newZ0 ⊢
    obtain ⟨s6, hs6, bs6, h6v, h6o, h6m, h6i, h6ou⟩ :=
      progDR_zSub_execIn rDR_T1 rDR_T2 rDR_T1 (by decide) bs5 (by omega) h5_T1 h5_T2 (by rw [hdel_na]; omega)
    have h6_par : s6.regs rDR_Par = bp := by
      rw [h6o rDR_Par (by decide) (by decide), h5o rDR_Par (by decide) (by decide), h4_par]
    obtain ⟨s7, hs7, bs7, h7mZ, h7mag, h7o, h7i, h7ou⟩ :=
      progDR_storePar_execIn pAccZ0 rDR_T1 (by decide) bs6 h6_par (by dsimp only [pAccZ0]; omega) (by dsimp only [pAccZ0]; omega)
    have h6m_s : s6.mem = s.mem := by rw [h6m, h5m, h4m]; exact h1m
    refine ⟨s7, (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq hs7)))))).mono (by omega) le_rfl le_rfl,
      bs7,
      ⟨by rw [h7mag (bp + pAccF) (add_ne_add_left_dr (by decide)), h6m_s]; exact hAcc.1,
       by rw [h7mag (bp + pAccJ) (add_ne_add_left_dr (by decide)), h6m_s]; exact hAcc.2.1,
       by rw [h7mag (bp + pAccW) (add_ne_add_left_dr (by decide)), h6m_s]; exact hAcc.2.2.1,
       by rw [h7mZ, h6v]; rfl⟩,
      fun addr hne => by rw [h7mag addr hne, h6m_s],
      fun r hr h1 h2 h3 h4 => by
        rw [h7o r h4, h6o r (by omega) h1, h5o r h1 h4, h4o r (by omega) h2]
        simp only [s3, s2, RAMState.setReg, Function.update_of_ne h1, Function.update_of_ne h3]
        exact h1o r (by omega) h1,
      by rw [h7i, h6i, h5i, h4i]; exact h1i, by rw [h7ou, h6ou, h5ou, h4ou]; exact h1ou⟩

/-- Helper for 1-level tag equality branch in `progDR_stepJobAcc`. -/
private lemma execIn_tagBranch {B M k : ℕ} {thn els : RAMProg 80} {s s' : RAMState 80}
    (c : ℕ) (hs_bd : s.Bounded B M) (hcB : (bitsOfNat c).length ≤ B) (h1B : 1 ≤ B)
    (hbr : if s.regs rDR_Tag = c then
        thn.ExecIn ((s.setReg rDR_T3 c).setReg rDR_T4 1) s' k B M
      else
        els.ExecIn ((s.setReg rDR_T3 c).setReg rDR_T4 0) s' k B M) :
    (seqList [.setConst rDR_T3 c, .eq rDR_Tag rDR_T3 rDR_T4, .ifNz rDR_T4 thn els]).ExecIn s s' (k + 6) B M := by
  let s1 := s.setReg rDR_T3 c
  have hs1 : (RAMProg.setConst rDR_T3 c).ExecIn s s1 1 B M := execIn_setConst hs_bd hcB
  have bs1 : s1.Bounded B M := hs_bd.setReg hcB
  by_cases htc : s.regs rDR_Tag = c
  · simp only [htc, ↓reduceIte] at hbr
    let s2 := s1.setReg rDR_T4 1
    have hs2 : (RAMProg.eq rDR_Tag rDR_T3 rDR_T4).ExecIn s1 s2 1 B M := by
      have h1T : s1.regs rDR_Tag = s.regs rDR_Tag := by
        simp [s1, RAMState.setReg, Function.update_of_ne (by decide : rDR_Tag ≠ rDR_T3)]
      have h13 : s1.regs rDR_T3 = c := by simp [s1, RAMState.setReg]
      simpa [s2, h1T, h13, htc] using execIn_eq (a := rDR_Tag) (b := rDR_T3) (dst := rDR_T4) bs1 h1B
    have hif := execIn_ifNz_true (cond := rDR_T4) (els := els) (by simp [RAMState.setReg]) hbr
    refine (hs1.seq (hs2.seq hif)).mono ?_ le_rfl le_rfl; omega
  · simp only [htc, ↓reduceIte] at hbr
    let s2 := s1.setReg rDR_T4 0
    have hs2 : (RAMProg.eq rDR_Tag rDR_T3 rDR_T4).ExecIn s1 s2 1 B M := by
      have h1T : s1.regs rDR_Tag = s.regs rDR_Tag := by
        simp [s1, RAMState.setReg, Function.update_of_ne (by decide : rDR_Tag ≠ rDR_T3)]
      have h13 : s1.regs rDR_T3 = c := by simp [s1, RAMState.setReg]
      simpa [s2, h1T, h13, htc] using execIn_eq (a := rDR_Tag) (b := rDR_T3) (dst := rDR_T4) bs1 h1B
    have hif := execIn_ifNz_false (cond := rDR_T4) (thn := thn) (by simp [RAMState.setReg]) hbr
    refine (hs1.seq (hs2.seq hif)).mono ?_ le_rfl le_rfl; omega

private lemma setReg_T34_regs (u : RAMState 80) (c v : ℕ) (r : Fin 80)
    (h3 : r ≠ rDR_T3) (h4 : r ≠ rDR_T4) :
    ((u.setReg rDR_T3 c).setReg rDR_T4 v).regs r = u.regs r := by
  simp [RAMState.setReg, Function.update_of_ne h4, Function.update_of_ne h3]

private lemma ne_baseBonds_of_ge66 {r : Fin 80} (hr : 66 ≤ r.val) : r ≠ emb66_80_dr rES_BaseBonds :=
  fun h => by have := congrArg Fin.val h; simp at this; omega

private lemma add_lt_add_left_dr {bp a b : ℕ} (h : a < b) : bp + a < bp + b := Nat.add_lt_add_left h bp

/-- Full tag-dispatch accumulator update matching `stepJobAcc sc k_cut acc job`. -/
theorem progDR_stepJobAcc_execIn {bp L h k_cut B_acc g_inv bJobs k_idx B M : ℕ}
    {job : DWJob} {acc : ℤ × ℤ × ℤ × ℤ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 8 ≤ B)
    (hval : ValidJob L h k_cut bJobs job)
    (hPar : s.regs rDR_Par = bp)
    (hPowL : memRead s.mem (bp + pPowL) = 2 ^ (dwSchedule L h k_cut B_acc g_inv).L_prec)
    (hPowK : memRead s.mem (bp + pPowK) = 2 ^ k_cut)
    (hPow2LK1 : memRead s.mem (bp + pPow2LK1) = 2 ^ (2 * (dwSchedule L h k_cut B_acc g_inv).L_prec + k_cut + 1))
    (hAcc : DRAccAt s.mem bp acc)
    (hTag : s.regs rDR_Tag = job.tag) (hAux : s.regs rDR_Aux = job.aux)
    (hMv : s.regs rDR_OutMv = segsTotalDiamonds job.segs)
    (hE0 : s.regs rDR_OutE0 = encInt (evalSegsWith (dwSchedule L h k_cut B_acc g_inv) job.p job.segs).1)
    (hTr : s.regs rDR_OutTr = encInt (evalSegsWith (dwSchedule L h k_cut B_acc g_inv) job.p job.segs).2)
    (hM_val : bp + 48 ≤ M)
    (hAccF_bd :
      let sc := dwSchedule L h k_cut B_acc g_inv
      let D_max := 2 ^ dwMaxQubits L h k_cut
      let P_u := 4 * D_max * D_max * sc.M_nat + 200 * dwMaxQubits L h k_cut + 4 * sc.M_nat
      acc.1.natAbs ≤ k_idx * bJobs * P_u * 2 ^ (2 * sc.L_prec))
    (hAccZ_bd :
      let sc := dwSchedule L h k_cut B_acc g_inv
      let D_max := 2 ^ dwMaxQubits L h k_cut
      let P_u := 4 * D_max * D_max * sc.M_nat + 200 * dwMaxQubits L h k_cut + 4 * sc.M_nat
      acc.2.2.2.natAbs ≤ k_idx * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1))
    (hB_val :
      let sc := dwSchedule L h k_cut B_acc g_inv
      let D_max := 2 ^ dwMaxQubits L h k_cut
      let P_u := 4 * D_max * D_max * sc.M_nat + 200 * dwMaxQubits L h k_cut + 4 * sc.M_nat
      bp + 48 + 4 * (k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) +
        2 * 2 ^ k_cut + 2 * bJobs + 256 < 2 ^ B) :
    let sc := dwSchedule L h k_cut B_acc g_inv
    ∃ s' : RAMState 80,
      progDR_stepJobAcc.ExecIn s s' (5 * k_cut + 150) B M ∧
      s'.Bounded B M ∧
      DRAccAt s'.mem bp (stepJobAcc sc k_cut acc job) ∧
      (∀ addr, addr < bp + 41 ∨ bp + 45 ≤ addr → memRead s'.mem addr = memRead s.mem addr) ∧
      (∀ r : Fin 80, 66 ≤ r.val → r ≠ rDR_T1 → r ≠ rDR_T2 → r ≠ rDR_T3 → r ≠ rDR_T4 → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro sc
  set D_max := 2 ^ dwMaxQubits L h k_cut
  set P_u := 4 * D_max * D_max * sc.M_nat + 200 * dwMaxQubits L h k_cut + 4 * sc.M_nat
  set res := evalSegsWith sc job.p job.segs
  set diff : ℤ := res.2 - 4 * (2 : ℤ) ^ sc.L_prec * res.1
  change acc.1.natAbs ≤ k_idx * bJobs * P_u * 2 ^ (2 * sc.L_prec) at hAccF_bd
  change acc.2.2.2.natAbs ≤ k_idx * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) at hAccZ_bd
  change bp + 48 + 4 * (k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) +
    2 * 2 ^ k_cut + 2 * bJobs + 256 < 2 ^ B at hB_val
  have hns := segsCompBonds_nsIter_bounds (B_acc := B_acc) (g_inv := g_inv)
    hval.2.2.2.2.2.1 hval.2.2.2.2.2.2.1 hval.2.2.2.2.2.2.2
  have hd_le : 2 ^ segsNumQubits job.p job.segs ≤ D_max :=
    Nat.pow_le_pow_right (by decide) hval.2.2.2.2.2.2.1
  have hpow2L : 2 ^ sc.L_prec * 2 ^ sc.L_prec = 2 ^ (2 * sc.L_prec) := by rw [← pow_add, two_mul]
  have hpow2L_le : 2 ^ (2 * sc.L_prec) ≤ 2 ^ (2 * sc.L_prec + k_cut + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpowL_le : 2 ^ sc.L_prec ≤ 2 ^ (2 * sc.L_prec + k_cut + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hPu_ge1 : 1 ≤ P_u := by
    have hM2 : 2 ≤ sc.M_nat := le_max_left _ _
    dsimp only [P_u]; omega
  have h1_2LK : 1 ≤ 2 ^ (2 * sc.L_prec + k_cut + 1) := Nat.one_le_two_pow
  have hre1 : res.1.natAbs ≤ sc.M_nat * 2 ^ sc.L_prec := hns.2.2.2.1
  have hre2 : res.2.natAbs ≤ 4 * D_max * D_max * sc.M_nat * 2 ^ (2 * sc.L_prec) := by
    have h0 := hns.2.2.2.2.2
    have hdd : 2 ^ segsNumQubits job.p job.segs * 2 ^ segsNumQubits job.p job.segs ≤ D_max * D_max :=
      Nat.mul_le_mul hd_le hd_le
    calc res.2.natAbs
        ≤ D_max * D_max * (2 * 2 ^ sc.L_prec) * (2 * sc.M_nat * 2 ^ sc.L_prec) :=
          le_trans h0 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdd))
      _ = 4 * D_max * D_max * sc.M_nat * (2 ^ sc.L_prec * 2 ^ sc.L_prec) := by ring
      _ = 4 * D_max * D_max * sc.M_nat * 2 ^ (2 * sc.L_prec) := by rw [hpow2L]
  have h4e1 : 4 * 2 ^ sc.L_prec * res.1.natAbs ≤ 4 * sc.M_nat * 2 ^ (2 * sc.L_prec) := by
    calc 4 * 2 ^ sc.L_prec * res.1.natAbs
        ≤ 4 * 2 ^ sc.L_prec * (sc.M_nat * 2 ^ sc.L_prec) := Nat.mul_le_mul_left _ hre1
      _ = 4 * sc.M_nat * (2 ^ sc.L_prec * 2 ^ sc.L_prec) := by ring
      _ = 4 * sc.M_nat * 2 ^ (2 * sc.L_prec) := by rw [hpow2L]
  have hsum_e : res.2.natAbs + 4 * 2 ^ sc.L_prec * res.1.natAbs ≤ P_u * 2 ^ (2 * sc.L_prec) := by
    have h1 : 4 * D_max * D_max * sc.M_nat + 4 * sc.M_nat ≤ P_u := by dsimp only [P_u]; omega
    have h2 : 4 * D_max * D_max * sc.M_nat * 2 ^ (2 * sc.L_prec) + 4 * sc.M_nat * 2 ^ (2 * sc.L_prec) =
        (4 * D_max * D_max * sc.M_nat + 4 * sc.M_nat) * 2 ^ (2 * sc.L_prec) := by ring
    have h3 := Nat.mul_le_mul_right (2 ^ (2 * sc.L_prec)) h1
    omega
  have hdiff_na : diff.natAbs ≤ P_u * 2 ^ (2 * sc.L_prec) := by
    have hsub := Int.natAbs_sub_le res.2 (4 * (2 : ℤ) ^ sc.L_prec * res.1)
    have hm : (4 * (2 : ℤ) ^ sc.L_prec * res.1).natAbs = 4 * 2 ^ sc.L_prec * res.1.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]; rfl
    omega
  have hMv_le : segsTotalDiamonds job.segs ≤ dwMaxQubits L h k_cut := by
    have := hval.2.2.2.2.2.2.1; unfold segsNumQubits at this; omega
  have hPu2LK_le : P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) ≤
      (k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := by
    have h1 : 1 ≤ (k_idx + 2) * (bJobs + 2) := Nat.mul_pos (by omega) (by omega)
    calc P_u * 2 ^ (2 * sc.L_prec + k_cut + 1)
        = 1 * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := by ring
      _ ≤ (k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  have h8L_le : 8 * 2 ^ sc.L_prec ≤ 2 * (k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := by
    have h1 : 8 ≤ 2 * (k_idx + 2) * (bJobs + 2) := by
      have ha : 2 * 2 ≤ (k_idx + 2) * (bJobs + 2) := Nat.mul_le_mul (by omega) (by omega)
      have hb : 2 * (k_idx + 2) * (bJobs + 2) = 2 * ((k_idx + 2) * (bJobs + 2)) := by ring
      omega
    calc 8 * 2 ^ sc.L_prec
        ≤ 2 * (k_idx + 2) * (bJobs + 2) * 2 ^ (2 * sc.L_prec + k_cut + 1) := Nat.mul_le_mul h1 hpowL_le
      _ = 2 * (k_idx + 2) * (bJobs + 2) * 1 * 2 ^ (2 * sc.L_prec + k_cut + 1) := by ring
      _ ≤ 2 * (k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPu_ge1)
  have hcB : ∀ c ≤ 4, (bitsOfNat c).length ≤ B := fun c hc => bitsLen_of_lt (by
    have : 2 ^ 8 ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB; omega)
  have h1B : (bitsOfNat 1).length ≤ B := hcB 1 (by decide)
  have h0B : (bitsOfNat 0).length ≤ B := hcB 0 (by decide)
  -- Helper to lift `s.setReg T3 c |>.setReg T4 v` preserves all non-T3/T4 regs & mem:
  have hupd_bd : ∀ (u : RAMState 80) (c v : ℕ), u.Bounded B M → c ≤ 4 → v ≤ 1 →
      ((u.setReg rDR_T3 c).setReg rDR_T4 v).Bounded B M := fun u c v hub hc hv =>
    (hub.setReg (hcB c hc)).setReg (hcB v (by omega))
  -- Dispatch cleanly by tag value `0, 1, 2, 3, 4, 5`:
  by_cases ht0 : job.tag = 0
  · let u := (s.setReg rDR_T3 0).setReg rDR_T4 1
    have hB0 : bp + 48 + 8 * 2 ^ sc.L_prec + 2 * job.aux +
        2 * (res.2.natAbs + 4 * 2 ^ sc.L_prec * res.1.natAbs + acc.1.natAbs + job.aux * diff.natAbs) + 1 < 2 ^ B := by
      have haux_le : job.aux ≤ bJobs := hval.2.1
      have hprod : job.aux * diff.natAbs ≤ bJobs * P_u * 2 ^ (2 * sc.L_prec) := by
        calc job.aux * diff.natAbs ≤ bJobs * (P_u * 2 ^ (2 * sc.L_prec)) := Nat.mul_le_mul haux_le hdiff_na
          _ = bJobs * P_u * 2 ^ (2 * sc.L_prec) := by ring
      have hsum3 : (res.2.natAbs + 4 * 2 ^ sc.L_prec * res.1.natAbs) + acc.1.natAbs + job.aux * diff.natAbs ≤
          (k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := by
        have h3 : (1 + k_idx * bJobs + bJobs) * P_u * 2 ^ (2 * sc.L_prec) =
            P_u * 2 ^ (2 * sc.L_prec) + k_idx * bJobs * P_u * 2 ^ (2 * sc.L_prec) + bJobs * P_u * 2 ^ (2 * sc.L_prec) := by ring
        have hcoef : 1 + k_idx * bJobs + bJobs ≤ (k_idx + 2) * (bJobs + 2) := by
          have : (k_idx + 2) * (bJobs + 2) = k_idx * bJobs + 2 * k_idx + 2 * bJobs + 4 := by ring
          omega
        have h4 : (1 + k_idx * bJobs + bJobs) * P_u * 2 ^ (2 * sc.L_prec) ≤
            (k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right P_u hcoef) hpow2L_le
        omega
      have hring4 : 4 * (k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) =
          2 * (k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) +
          2 * ((k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1)) := by ring
      omega
    obtain ⟨s', hs', bs', hacc', hmag', hro', hi', ho'⟩ :=
      progDR_stepJobAcc_t0_execIn (hupd_bd s 0 1 hs_bd (by decide) (by decide)) (by omega)
        (by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), hPar]) hPowL hAcc
        (by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), hAux])
        (by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), hE0])
        (by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), hTr]) hM_val hB0
    refine ⟨s', (execIn_tagBranch 0 hs_bd (hcB 0 (by decide)) (by omega)
        (by rw [hTag, ht0]; simpa using hs')).mono (by omega) le_rfl le_rfl, bs',
      by unfold stepJobAcc; simp only [ht0, ↓reduceIte]; exact hacc',
      fun addr ha => hmag' addr (by dsimp only [pAccF]; omega),
      fun r hr h1 h2 h3 h4 => by
        rw [hro' r hr h1 h2 h3 h4]
        simp [RAMState.setReg, Function.update_of_ne h4, Function.update_of_ne h3],
      hi', ho'⟩
  · let u0 := (s.setReg rDR_T3 0).setReg rDR_T4 0
    have bu0 : u0.Bounded B M := hupd_bd s 0 0 hs_bd (by decide) (by decide)
    by_cases ht1 : job.tag = 1
    · let u1 := (u0.setReg rDR_T3 1).setReg rDR_T4 1
      have hB1 : 8 * 2 ^ sc.L_prec + 2 * (res.2.natAbs + 4 * 2 ^ sc.L_prec * res.1.natAbs) + 1 < 2 ^ B := by
        have h1 : res.2.natAbs + 4 * 2 ^ sc.L_prec * res.1.natAbs ≤
            (k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) :=
          le_trans hsum_e (le_trans (Nat.mul_le_mul_left P_u hpow2L_le) hPu2LK_le)
        have hring4 : 4 * (k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) =
            2 * (k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) +
            2 * ((k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1)) := by ring
        omega
      obtain ⟨p1, hp1, bp1, h1d, h1o, h1m, h1i, h1ou⟩ :=
        progDR_pairDiff_execIn (hupd_bd u0 1 1 bu0 (by decide) (by decide)) (by omega)
          (by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide), hPar]) hPowL
          (by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide), hE0])
          (by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide), hTr]) (by omega) hB1
      obtain ⟨p2, hp2, bp2, h2mJ, h2mag, h2o, h2i, h2ou⟩ :=
        progDR_storePar_execIn (bp := bp) pAccJ rDR_T2 (by decide) bp1
          (by rw [h1o rDR_Par (by decide) (by decide) (by decide) (by decide) (by decide),
                  setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide), hPar])
          (by dsimp only [pAccJ]; omega) (by dsimp only [pAccJ]; omega)
      have hbr1 : progDR_stepJobAcc_t1.ExecIn u1 p2 60 B M := (hp1.seq hp2).mono (by omega) le_rfl le_rfl
      refine ⟨p2, (execIn_tagBranch 0 hs_bd (hcB 0 (by decide)) (by omega)
        (by rw [hTag, ite_eq_right_iff.mpr (fun h => absurd h ht0)]
            exact execIn_tagBranch 1 bu0 (hcB 1 (by decide)) (by omega)
              (by have hT0 : u0.regs rDR_Tag = job.tag := by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), hTag]
                  rw [hT0, ht1]; simpa using hbr1))).mono (by omega) le_rfl le_rfl, bp2,
        by unfold stepJobAcc; simp only [ht1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
           exact ⟨by rw [h2mag (bp + pAccF) (add_ne_add_left_dr (by decide)), h1m]; exact hAcc.1,
                  by rw [h2mJ, h1d],
                  by rw [h2mag (bp + pAccW) (add_ne_add_left_dr (by decide)), h1m]; exact hAcc.2.2.1,
                  by rw [h2mag (bp + pAccZ0) (add_ne_add_left_dr (by decide)), h1m]; exact hAcc.2.2.2⟩,
        fun addr ha => by rw [h2mag addr (by dsimp only [pAccJ]; omega), h1m]; rfl,
        fun r hr h1 h2 h3 h4 => by
          rw [h2o r h4, h1o r (by omega) h1 h2 h3 h4]
          simp [u0, RAMState.setReg, Function.update_of_ne h4, Function.update_of_ne h3],
        h2i.trans h1i, h2ou.trans h1ou⟩
    · let u1 := (u0.setReg rDR_T3 1).setReg rDR_T4 0
      have bu1 : u1.Bounded B M := hupd_bd u0 1 0 bu0 (by decide) (by decide)
      by_cases ht2 : job.tag = 2
      · let u2 := (u1.setReg rDR_T3 2).setReg rDR_T4 1
        have hB2 : 8 * 2 ^ sc.L_prec + 2 * (res.2.natAbs + 4 * 2 ^ sc.L_prec * res.1.natAbs) + 1 < 2 ^ B := by
          have h1 : res.2.natAbs + 4 * 2 ^ sc.L_prec * res.1.natAbs ≤
              (k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) :=
            le_trans hsum_e (le_trans (Nat.mul_le_mul_left P_u hpow2L_le) hPu2LK_le)
          have hring4 : 4 * (k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) =
              2 * (k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) +
              2 * ((k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1)) := by ring
          omega
        obtain ⟨p1, hp1, bp1, h1d, h1o, h1m, h1i, h1ou⟩ :=
          progDR_pairDiff_execIn (hupd_bd u1 2 1 bu1 (by decide) (by decide)) (by omega)
            (by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                    setReg_T34_regs _ _ _ _ (by decide) (by decide), hPar]) hPowL
            (by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                    setReg_T34_regs _ _ _ _ (by decide) (by decide), hE0])
            (by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                    setReg_T34_regs _ _ _ _ (by decide) (by decide), hTr]) (by omega) hB2
        obtain ⟨p2, hp2, bp2, h2mW, h2mag, h2o, h2i, h2ou⟩ :=
          progDR_storePar_execIn (bp := bp) pAccW rDR_T2 (by decide) bp1
            (by rw [h1o rDR_Par (by decide) (by decide) (by decide) (by decide) (by decide),
                    setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                    setReg_T34_regs _ _ _ _ (by decide) (by decide), hPar])
            (by dsimp only [pAccW]; omega) (by dsimp only [pAccW]; omega)
        have hbr2 : progDR_stepJobAcc_t2.ExecIn u2 p2 60 B M := (hp1.seq hp2).mono (by omega) le_rfl le_rfl
        refine ⟨p2, (execIn_tagBranch 0 hs_bd (hcB 0 (by decide)) (by omega)
          (by rw [hTag, ite_eq_right_iff.mpr (fun h => absurd h ht0)]
              exact execIn_tagBranch 1 bu0 (hcB 1 (by decide)) (by omega)
                (by have hT0 : u0.regs rDR_Tag = job.tag := by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), hTag]
                    rw [hT0, ite_eq_right_iff.mpr (fun h => absurd h ht1)]
                    exact execIn_tagBranch 2 bu1 (hcB 2 (by decide)) (by omega)
                      (by have hT1 : u1.regs rDR_Tag = job.tag := by
                            rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide), hTag]
                          rw [hT1, ht2]; simpa using hbr2)))).mono (by omega) le_rfl le_rfl, bp2,
          by unfold stepJobAcc; simp only [ht2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
             exact ⟨by rw [h2mag (bp + pAccF) (add_ne_add_left_dr (by decide)), h1m]; exact hAcc.1,
                    by rw [h2mag (bp + pAccJ) (add_ne_add_left_dr (by decide)), h1m]; exact hAcc.2.1,
                    by rw [h2mW, h1d],
                    by rw [h2mag (bp + pAccZ0) (add_ne_add_left_dr (by decide)), h1m]; exact hAcc.2.2.2⟩,
          fun addr ha => by rw [h2mag addr (by dsimp only [pAccW]; omega), h1m]; rfl,
          fun r hr h1 h2 h3 h4 => by
            rw [h2o r h4, h1o r (by omega) h1 h2 h3 h4]
            simp [u1, u0, RAMState.setReg, Function.update_of_ne h4, Function.update_of_ne h3],
          h2i.trans h1i, h2ou.trans h1ou⟩
      · let u2 := (u1.setReg rDR_T3 2).setReg rDR_T4 0
        have bu2 : u2.Bounded B M := hupd_bd u1 2 0 bu1 (by decide) (by decide)
        by_cases ht3 : job.tag = 3
        · let u3 := (u2.setReg rDR_T3 3).setReg rDR_T4 1
          have hB3 :
              let t1 := res.2 * (2 : ℤ) ^ k_cut
              let t2 : ℤ := 100 * (segsTotalDiamonds job.segs : ℤ) * (2 : ℤ) ^ (2 * sc.L_prec + k_cut + 1)
              bp + 48 + 2 * 2 ^ k_cut + 200 * segsTotalDiamonds job.segs +
                2 * (t1.natAbs + t2.natAbs + acc.2.2.2.natAbs) + 256 < 2 ^ B := by
            have ht1_le : (res.2 * (2 : ℤ) ^ k_cut).natAbs ≤ 4 * D_max * D_max * sc.M_nat * 2 ^ (2 * sc.L_prec + k_cut + 1) := by
              rw [Int.natAbs_mul, Int.natAbs_pow]
              have hpw : 2 ^ (2 * sc.L_prec) * 2 ^ k_cut ≤ 2 ^ (2 * sc.L_prec + k_cut + 1) := by
                rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
              calc res.2.natAbs * 2 ^ k_cut
                  ≤ (4 * D_max * D_max * sc.M_nat * 2 ^ (2 * sc.L_prec)) * 2 ^ k_cut := Nat.mul_le_mul_right _ hre2
                _ = 4 * D_max * D_max * sc.M_nat * (2 ^ (2 * sc.L_prec) * 2 ^ k_cut) := by ring
                _ ≤ 4 * D_max * D_max * sc.M_nat * 2 ^ (2 * sc.L_prec + k_cut + 1) := Nat.mul_le_mul_left _ hpw
            have ht2_le : (100 * (segsTotalDiamonds job.segs : ℤ) * (2 : ℤ) ^ (2 * sc.L_prec + k_cut + 1)).natAbs ≤
                200 * dwMaxQubits L h k_cut * 2 ^ (2 * sc.L_prec + k_cut + 1) := by
              rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
              change 100 * segsTotalDiamonds job.segs * 2 ^ (2 * sc.L_prec + k_cut + 1) ≤ _
              exact Nat.mul_le_mul_right _ (by omega)
            have ht12_le : (res.2 * (2 : ℤ) ^ k_cut).natAbs +
                (100 * (segsTotalDiamonds job.segs : ℤ) * (2 : ℤ) ^ (2 * sc.L_prec + k_cut + 1)).natAbs ≤
                P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := by
              have h1 : 4 * D_max * D_max * sc.M_nat + 200 * dwMaxQubits L h k_cut ≤ P_u := by dsimp only [P_u]; omega
              have h2 := Nat.mul_le_mul_right (2 ^ (2 * sc.L_prec + k_cut + 1)) h1
              have h3 : (4 * D_max * D_max * sc.M_nat + 200 * dwMaxQubits L h k_cut) * 2 ^ (2 * sc.L_prec + k_cut + 1) =
                  4 * D_max * D_max * sc.M_nat * 2 ^ (2 * sc.L_prec + k_cut + 1) +
                  200 * dwMaxQubits L h k_cut * 2 ^ (2 * sc.L_prec + k_cut + 1) := by ring
              omega
            have hMv200 : 200 * segsTotalDiamonds job.segs ≤ P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := by
              have : 200 * segsTotalDiamonds job.segs ≤ P_u := by dsimp only [P_u]; omega
              exact le_trans this (Nat.le_mul_of_pos_right _ h1_2LK)
            have hcoef : 2 * (k_idx + 1) + 1 ≤ 4 * (k_idx + 2) * (bJobs + 2) := by
              have : 4 * (k_idx + 2) * 2 ≤ 4 * (k_idx + 2) * (bJobs + 2) := Nat.mul_le_mul_left _ (by omega)
              omega
            have hmul := Nat.mul_le_mul_right (P_u * 2 ^ (2 * sc.L_prec + k_cut + 1)) hcoef
            have hring : (2 * (k_idx + 1) + 1) * (P_u * 2 ^ (2 * sc.L_prec + k_cut + 1)) =
                2 * (P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) + k_idx * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1)) +
                P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := by ring
            have hring2 : 4 * (k_idx + 2) * (bJobs + 2) * (P_u * 2 ^ (2 * sc.L_prec + k_cut + 1)) =
                4 * (k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := by ring
            omega
          obtain ⟨s', hs', bs', hacc', hmag', hro', hi', ho'⟩ :=
            progDR_stepJobAcc_t3_execIn (hupd_bd u2 3 1 bu2 (by decide) (by decide)) hB
              (by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                      setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide), hPar]) hPowK hPow2LK1 hAcc
              (by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                      setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide), hMv])
              (by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                      setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide), hTr]) hM_val hB3
          refine ⟨s', (execIn_tagBranch 0 hs_bd (hcB 0 (by decide)) (by omega)
            (by rw [hTag, ite_eq_right_iff.mpr (fun h => absurd h ht0)]
                exact execIn_tagBranch 1 bu0 (hcB 1 (by decide)) (by omega)
                  (by have hT0 : u0.regs rDR_Tag = job.tag := by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), hTag]
                      rw [hT0, ite_eq_right_iff.mpr (fun h => absurd h ht1)]
                      exact execIn_tagBranch 2 bu1 (hcB 2 (by decide)) (by omega)
                        (by have hT1 : u1.regs rDR_Tag = job.tag := by
                              rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide), hTag]
                            rw [hT1, ite_eq_right_iff.mpr (fun h => absurd h ht2)]
                            exact execIn_tagBranch 3 bu2 (hcB 3 (by decide)) (by omega)
                              (by have hT2 : u2.regs rDR_Tag = job.tag := by
                                    rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                                        setReg_T34_regs _ _ _ _ (by decide) (by decide), hTag]
                                  rw [hT2, ht3]; simpa using hs'))))).mono (by omega) le_rfl le_rfl, bs',
            by unfold stepJobAcc; simp only [ht3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
              show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; exact hacc',
            fun addr ha => hmag' addr (by dsimp only [pAccZ0]; omega),
            fun r hr h1 h2 h3 h4 => by
              rw [hro' r hr h1 h2 h3 h4]
              simp [u2, u1, u0, RAMState.setReg, Function.update_of_ne h4, Function.update_of_ne h3],
            hi', ho'⟩
        · let u3 := (u2.setReg rDR_T3 3).setReg rDR_T4 0
          have bu3 : u3.Bounded B M := hupd_bd u2 3 0 bu2 (by decide) (by decide)
          have h45 : job.tag = 4 ∨ job.tag = 5 := by have := hval.1; omega
          have haux_k : job.aux ≤ k_cut := hval.2.2.1 h45
          have h2aux_le : 2 ^ job.aux ≤ 2 ^ k_cut := Nat.pow_le_pow_right (by decide) haux_k
          have hB45 : bp + 48 + 2 * 2 ^ job.aux + 2 * (acc.2.2.2.natAbs + res.2.natAbs * 2 ^ job.aux) + 1 < 2 ^ B := by
            have hr2a : res.2.natAbs * 2 ^ job.aux ≤ P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := by
              have hpw : 2 ^ (2 * sc.L_prec) * 2 ^ job.aux ≤ 2 ^ (2 * sc.L_prec + k_cut + 1) := by
                rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
              calc res.2.natAbs * 2 ^ job.aux
                  ≤ (4 * D_max * D_max * sc.M_nat * 2 ^ (2 * sc.L_prec)) * 2 ^ job.aux := Nat.mul_le_mul_right _ hre2
                _ = 4 * D_max * D_max * sc.M_nat * (2 ^ (2 * sc.L_prec) * 2 ^ job.aux) := by ring
                _ ≤ P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := Nat.mul_le_mul (by dsimp only [P_u]; omega) hpw
            have hcoef : 2 * (k_idx + 1) ≤ 4 * (k_idx + 2) * (bJobs + 2) := by
              have : 4 * (k_idx + 2) * 2 ≤ 4 * (k_idx + 2) * (bJobs + 2) := Nat.mul_le_mul_left _ (by omega)
              omega
            have hmul := Nat.mul_le_mul_right (P_u * 2 ^ (2 * sc.L_prec + k_cut + 1)) hcoef
            have hring : 2 * (k_idx + 1) * (P_u * 2 ^ (2 * sc.L_prec + k_cut + 1)) =
                2 * (k_idx * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) + P_u * 2 ^ (2 * sc.L_prec + k_cut + 1)) := by ring
            have hring2 : 4 * (k_idx + 2) * (bJobs + 2) * (P_u * 2 ^ (2 * sc.L_prec + k_cut + 1)) =
                4 * (k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := by ring
            omega
          by_cases ht4 : job.tag = 4
          · let u4 := (u3.setReg rDR_T3 4).setReg rDR_T4 1
            obtain ⟨s', hs', bs', hacc', hmag', hro', hi', ho'⟩ :=
              progDR_stepJobAcc_t45_execIn false (hupd_bd u3 4 1 bu3 (by decide) (by decide)) (by omega)
                (by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                        setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                        setReg_T34_regs _ _ _ _ (by decide) (by decide), hPar]) hAcc
                (by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                        setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                        setReg_T34_regs _ _ _ _ (by decide) (by decide), hAux])
                (by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                        setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                        setReg_T34_regs _ _ _ _ (by decide) (by decide), hTr]) hM_val hB45
            simp only [Bool.false_eq_true, ↓reduceIte] at hs' hacc'
            refine ⟨s', (execIn_tagBranch 0 hs_bd (hcB 0 (by decide)) (by omega)
              (by rw [hTag, ite_eq_right_iff.mpr (fun h => absurd h ht0)]
                  exact execIn_tagBranch 1 bu0 (hcB 1 (by decide)) (by omega)
                    (by have hT0 : u0.regs rDR_Tag = job.tag := by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), hTag]
                        rw [hT0, ite_eq_right_iff.mpr (fun h => absurd h ht1)]
                        exact execIn_tagBranch 2 bu1 (hcB 2 (by decide)) (by omega)
                          (by have hT1 : u1.regs rDR_Tag = job.tag := by
                                rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide), hTag]
                              rw [hT1, ite_eq_right_iff.mpr (fun h => absurd h ht2)]
                              exact execIn_tagBranch 3 bu2 (hcB 3 (by decide)) (by omega)
                                (by have hT2 : u2.regs rDR_Tag = job.tag := by
                                      rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                                          setReg_T34_regs _ _ _ _ (by decide) (by decide), hTag]
                                    rw [hT2, ite_eq_right_iff.mpr (fun h => absurd h ht3)]
                                    exact execIn_tagBranch 4 bu3 (hcB 4 (by decide)) (by omega)
                                      (by have hT3 : u3.regs rDR_Tag = job.tag := by
                                            rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                                                setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide), hTag]
                                          rw [hT3, ht4]; simpa using hs')))))).mono (by omega) le_rfl le_rfl, bs',
              by unfold stepJobAcc; simp only [ht4, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
                show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]; exact hacc',
              fun addr ha => hmag' addr (by dsimp only [pAccZ0]; omega),
              fun r hr h1 h2 h3 h4 => by
                rw [hro' r hr h1 h2 h3 h4]
                simp [u3, u2, u1, u0, RAMState.setReg, Function.update_of_ne h4, Function.update_of_ne h3],
              hi', ho'⟩
          · let u4 := (u3.setReg rDR_T3 4).setReg rDR_T4 0
            obtain ⟨s', hs', bs', hacc', hmag', hro', hi', ho'⟩ :=
              progDR_stepJobAcc_t45_execIn true (hupd_bd u3 4 0 bu3 (by decide) (by decide)) (by omega)
                (by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                        setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                        setReg_T34_regs _ _ _ _ (by decide) (by decide), hPar]) hAcc
                (by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                        setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                        setReg_T34_regs _ _ _ _ (by decide) (by decide), hAux])
                (by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                        setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                        setReg_T34_regs _ _ _ _ (by decide) (by decide), hTr]) hM_val hB45
            simp only [↓reduceIte] at hs' hacc'
            refine ⟨s', (execIn_tagBranch 0 hs_bd (hcB 0 (by decide)) (by omega)
              (by rw [hTag, ite_eq_right_iff.mpr (fun h => absurd h ht0)]
                  exact execIn_tagBranch 1 bu0 (hcB 1 (by decide)) (by omega)
                    (by have hT0 : u0.regs rDR_Tag = job.tag := by rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), hTag]
                        rw [hT0, ite_eq_right_iff.mpr (fun h => absurd h ht1)]
                        exact execIn_tagBranch 2 bu1 (hcB 2 (by decide)) (by omega)
                          (by have hT1 : u1.regs rDR_Tag = job.tag := by
                                rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide), hTag]
                              rw [hT1, ite_eq_right_iff.mpr (fun h => absurd h ht2)]
                              exact execIn_tagBranch 3 bu2 (hcB 3 (by decide)) (by omega)
                                (by have hT2 : u2.regs rDR_Tag = job.tag := by
                                      rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                                          setReg_T34_regs _ _ _ _ (by decide) (by decide), hTag]
                                    rw [hT2, ite_eq_right_iff.mpr (fun h => absurd h ht3)]
                                    exact execIn_tagBranch 4 bu3 (hcB 4 (by decide)) (by omega)
                                      (by have hT3 : u3.regs rDR_Tag = job.tag := by
                                            rw [setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide),
                                                setReg_T34_regs _ _ _ _ (by decide) (by decide), setReg_T34_regs _ _ _ _ (by decide) (by decide), hTag]
                                          rw [hT3, ite_eq_right_iff.mpr (fun h => absurd h ht4)]; simpa using hs')))))).mono (by omega) le_rfl le_rfl, bs',
              by unfold stepJobAcc; simp only [ht0, ht1, ht2, ht3, ht4, ↓reduceIte]; exact hacc',
              fun addr ha => hmag' addr (by dsimp only [pAccZ0]; omega),
              fun r hr h1 h2 h3 h4 => by
                rw [hro' r hr h1 h2 h3 h4]
                simp [u3, u2, u1, u0, RAMState.setReg, Function.update_of_ne h4, Function.update_of_ne h3],
              hi', ho'⟩

/-- Subprogram 2.4: Load 4-word job header `(tag, aux, p, numSegs)`, advance `rDR_Cur += 4`,
    and copy `(p, numSegs, baseSegs)` into `emb66_80_dr` (15 steps, memory untouched). -/
def progDR_runOneJob_hdr : RAMProg 80 :=
  seqList [
    .setConst rDR_T4 1,
    .loadArr rDR_Cur rDR_Tag, .add rDR_Cur rDR_T4 rDR_Cur,
    .loadArr rDR_Cur rDR_Aux, .add rDR_Cur rDR_T4 rDR_Cur,
    .loadArr rDR_Cur rDR_P,   .add rDR_Cur rDR_T4 rDR_Cur,
    .loadArr rDR_Cur rDR_NumSegs, .add rDR_Cur rDR_T4 rDR_Cur,
    .copy rDR_P (emb66_80_dr rES_P),
    .copy rDR_NumSegs (emb66_80_dr rES_NumSegs),
    .copy rDR_Cur (emb66_80_dr rES_BaseSegs)
  ]

private theorem progDR_runOneJob_hdr_execIn {cur B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B)
    (hCur : s.regs rDR_Cur = cur) (hcur4B : cur + 4 < 2 ^ B) :
    ∃ s' : RAMState 80,
      progDR_runOneJob_hdr.ExecIn s s' 12 B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Tag = memRead s.mem cur ∧
      s'.regs rDR_Aux = memRead s.mem (cur + 1) ∧
      s'.regs rDR_P = memRead s.mem (cur + 2) ∧
      s'.regs rDR_NumSegs = memRead s.mem (cur + 3) ∧
      s'.regs rDR_Cur = cur + 4 ∧
      s'.regs (emb66_80_dr rES_P) = memRead s.mem (cur + 2) ∧
      s'.regs (emb66_80_dr rES_NumSegs) = memRead s.mem (cur + 3) ∧
      s'.regs (emb66_80_dr rES_BaseSegs) = cur + 4 ∧
      (∀ r : Fin 80, r = rDR_Par ∨ r = rDR_Idx ∨ r = rDR_Lim ∨ r = rDR_Cond → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by
    have : 2 ^ 2 ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB; omega)
  let s1 := s.setReg rDR_T4 1
  have hs1 : (RAMProg.setConst rDR_T4 1).ExecIn s s1 1 B M := execIn_setConst hs_bd h1B
  have bs1 : s1.Bounded B M := hs_bd.setReg h1B
  let s2 := s1.setReg rDR_Tag (memRead s.mem cur)
  have hs2 : (RAMProg.loadArr rDR_Cur rDR_Tag).ExecIn s1 s2 1 B M := by
    have h := execIn_loadArr (addr := rDR_Cur) (dst := rDR_Tag) bs1
    have h1c : s1.regs rDR_Cur = cur := by simp [s1, RAMState.setReg, Fin.ext_iff, hCur]
    rw [h1c] at h; exact h
  have bs2 : s2.Bounded B M := (hs2.choose_spec.2.invariants).2.1
  let s3 := s2.setReg rDR_Cur (cur + 1)
  have hs3 : (RAMProg.add rDR_Cur rDR_T4 rDR_Cur).ExecIn s2 s3 1 B M := by
    have hc : s2.regs rDR_Cur = cur := by simp [s2, s1, RAMState.setReg, Fin.ext_iff, hCur]
    have h4 : s2.regs rDR_T4 = 1 := by simp [s2, s1, RAMState.setReg, Fin.ext_iff]
    simpa [s3, hc, h4] using execIn_add (a := rDR_Cur) (b := rDR_T4) (dst := rDR_Cur) bs2
      (by rw [hc, h4]; exact bitsLen_of_lt (by omega))
  have bs3 : s3.Bounded B M := (hs3.choose_spec.2.invariants).2.1
  let s4 := s3.setReg rDR_Aux (memRead s.mem (cur + 1))
  have hs4 : (RAMProg.loadArr rDR_Cur rDR_Aux).ExecIn s3 s4 1 B M := by
    have h := execIn_loadArr (addr := rDR_Cur) (dst := rDR_Aux) bs3
    have hc : s3.regs rDR_Cur = cur + 1 := by simp [s3, RAMState.setReg]
    rw [hc] at h; exact h
  have bs4 : s4.Bounded B M := (hs4.choose_spec.2.invariants).2.1
  let s5 := s4.setReg rDR_Cur (cur + 2)
  have hs5 : (RAMProg.add rDR_Cur rDR_T4 rDR_Cur).ExecIn s4 s5 1 B M := by
    have hc : s4.regs rDR_Cur = cur + 1 := by simp [s4, s3, RAMState.setReg, Fin.ext_iff]
    have h4 : s4.regs rDR_T4 = 1 := by simp [s4, s3, s2, s1, RAMState.setReg, Fin.ext_iff]
    simpa [s5, hc, h4] using execIn_add (a := rDR_Cur) (b := rDR_T4) (dst := rDR_Cur) bs4
      (by rw [hc, h4]; exact bitsLen_of_lt (by omega))
  have bs5 : s5.Bounded B M := (hs5.choose_spec.2.invariants).2.1
  let s6 := s5.setReg rDR_P (memRead s.mem (cur + 2))
  have hs6 : (RAMProg.loadArr rDR_Cur rDR_P).ExecIn s5 s6 1 B M := by
    have h := execIn_loadArr (addr := rDR_Cur) (dst := rDR_P) bs5
    have hc : s5.regs rDR_Cur = cur + 2 := by simp [s5, RAMState.setReg]
    rw [hc] at h; exact h
  have bs6 : s6.Bounded B M := (hs6.choose_spec.2.invariants).2.1
  let s7 := s6.setReg rDR_Cur (cur + 3)
  have hs7 : (RAMProg.add rDR_Cur rDR_T4 rDR_Cur).ExecIn s6 s7 1 B M := by
    have hc : s6.regs rDR_Cur = cur + 2 := by simp [s6, s5, RAMState.setReg, Fin.ext_iff]
    have h4 : s6.regs rDR_T4 = 1 := by simp [s6, s5, s4, s3, s2, s1, RAMState.setReg, Fin.ext_iff]
    simpa [s7, hc, h4] using execIn_add (a := rDR_Cur) (b := rDR_T4) (dst := rDR_Cur) bs6
      (by rw [hc, h4]; exact bitsLen_of_lt (by omega))
  have bs7 : s7.Bounded B M := (hs7.choose_spec.2.invariants).2.1
  let s8 := s7.setReg rDR_NumSegs (memRead s.mem (cur + 3))
  have hs8 : (RAMProg.loadArr rDR_Cur rDR_NumSegs).ExecIn s7 s8 1 B M := by
    have h := execIn_loadArr (addr := rDR_Cur) (dst := rDR_NumSegs) bs7
    have hc : s7.regs rDR_Cur = cur + 3 := by simp [s7, RAMState.setReg]
    rw [hc] at h; exact h
  have bs8 : s8.Bounded B M := (hs8.choose_spec.2.invariants).2.1
  let s9 := s8.setReg rDR_Cur (cur + 4)
  have hs9 : (RAMProg.add rDR_Cur rDR_T4 rDR_Cur).ExecIn s8 s9 1 B M := by
    have hc : s8.regs rDR_Cur = cur + 3 := by simp [s8, s7, RAMState.setReg, Fin.ext_iff]
    have h4 : s8.regs rDR_T4 = 1 := by simp [s8, s7, s6, s5, s4, s3, s2, s1, RAMState.setReg, Fin.ext_iff]
    simpa [s9, hc, h4] using execIn_add (a := rDR_Cur) (b := rDR_T4) (dst := rDR_Cur) bs8
      (by rw [hc, h4]; exact bitsLen_of_lt (by omega))
  have bs9 : s9.Bounded B M := (hs9.choose_spec.2.invariants).2.1
  let s10 := s9.setReg (emb66_80_dr rES_P) (memRead s.mem (cur + 2))
  have hs10 : (RAMProg.copy rDR_P (emb66_80_dr rES_P)).ExecIn s9 s10 1 B M := by
    have h9P : s9.regs rDR_P = memRead s.mem (cur + 2) := by
      simp [s9, s8, s7, s6, RAMState.setReg, Fin.ext_iff]
    simpa [s10, h9P] using execIn_copy (src := rDR_P) (dst := emb66_80_dr rES_P) bs9
  have bs10 : s10.Bounded B M := (hs10.choose_spec.2.invariants).2.1
  let s11 := s10.setReg (emb66_80_dr rES_NumSegs) (memRead s.mem (cur + 3))
  have hs11 : (RAMProg.copy rDR_NumSegs (emb66_80_dr rES_NumSegs)).ExecIn s10 s11 1 B M := by
    have h10NS : s10.regs rDR_NumSegs = memRead s.mem (cur + 3) := by
      simp [s10, s9, s8, RAMState.setReg, Fin.ext_iff]
    simpa [s11, h10NS] using execIn_copy (src := rDR_NumSegs) (dst := emb66_80_dr rES_NumSegs) bs10
  have bs11 : s11.Bounded B M := (hs11.choose_spec.2.invariants).2.1
  let s12 := s11.setReg (emb66_80_dr rES_BaseSegs) (cur + 4)
  have hs12 : (RAMProg.copy rDR_Cur (emb66_80_dr rES_BaseSegs)).ExecIn s11 s12 1 B M := by
    have h11C : s11.regs rDR_Cur = cur + 4 := by simp [s11, s10, s9, RAMState.setReg, Fin.ext_iff]
    simpa [s12, h11C] using execIn_copy (src := rDR_Cur) (dst := emb66_80_dr rES_BaseSegs) bs11
  have bs12 : s12.Bounded B M := (hs12.choose_spec.2.invariants).2.1
  refine ⟨s12, (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hs7.seq (hs8.seq (hs9.seq (hs10.seq (hs11.seq hs12))))))))))).mono (by omega) le_rfl le_rfl,
    bs12,
    by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, RAMState.setReg, Fin.ext_iff],
    by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, RAMState.setReg, Fin.ext_iff],
    by simp [s12, s11, s10, s9, s8, s7, s6, RAMState.setReg, Fin.ext_iff],
    by simp [s12, s11, s10, s9, s8, RAMState.setReg, Fin.ext_iff],
    by simp [s12, s11, s10, s9, RAMState.setReg, Fin.ext_iff],
    by simp [s12, s11, s10, RAMState.setReg, Fin.ext_iff],
    by simp [s12, s11, RAMState.setReg, Fin.ext_iff],
    by simp [s12, RAMState.setReg],
    fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl <;>
        simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, RAMState.setReg, Fin.ext_iff],
    rfl, rfl, rfl⟩

/-- Subprogram 2.5A: Load job header + schedule and evaluate component via `progEvalSegs`. -/
def progDR_runOneJob_eval : RAMProg 80 :=
  seqList [
    progDR_runOneJob_hdr,
    progDR_loadSchedToEval_A,
    progDR_loadSchedToEval_B,
    mapRegs emb66_80_dr progEvalSegs
  ]

/-- Subprogram 2.5B: Accumulate evaluated job result and advance `rDR_Cur` past its segments. -/
def progDR_runOneJob_post : RAMProg 80 :=
  seqList [
    progDR_stepJobAcc,
    .setConst rDR_T4 4,
    .mul rDR_T4 rDR_NumSegs rDR_T4,
    .add rDR_Cur rDR_T4 rDR_Cur
  ]

/-- Subprogram 2.5: Execute ONE validated job at `rDR_Cur`, accumulate into `par[pAccF..pAccZ0]`,
    and advance `rDR_Cur` to the start of the next job. -/
def progDR_runOneJob : RAMProg 80 :=
  seqList [progDR_runOneJob_eval, progDR_runOneJob_post]

/-- Uniform per-job `progEvalSegs` step upper bound (`+ 80` for header & schedule loads). -/
def drEvalJobSteps (L_in maxQ maxWt D_max scT S_b S_p : ℕ) : ℕ :=
  let sb := (3 + (L_in * 10 + 3) + (2 + (maxQ * 5 + 3)) + 2 + (maxQ * 5 + 3)) +
    (3 + (maxQ * 38 + 3)) + (2 + (L_in * (10 * maxQ + 16 * maxQ + 54) + 3) + 3)
  let bm := (D_max * (D_max * 9 + 7) + 3) + 1 + (maxWt * ((D_max * 84 + 9) + 4) + 3)
  let ns := 2 * (D_max * (D_max * (D_max * 42 + 20) + 7) + 3) + D_max * (D_max * 105 + 28) + 40
  let bis := 30 +
    ((D_max * (D_max * 11 + 7) + 3) + (D_max * (D_max * 38 + 7) + 3) + (D_max * (D_max * 20 + 7) + 3) +
      ((D_max * (D_max * 12 + 7) + 3) + (S_b * (ns + 4) + 3)) + 16) +
    (D_max * 26 + 115)
  let ec := (6 + (scT * (bis + 4) + 3) + 30) +
    ((D_max * (D_max * 12 + 7) + 3) + (S_p * (ns + 4) + 3) +
      2 * (D_max * (D_max * 11 + 7) + 3) + 2 * (D_max * (D_max * 38 + 7) + 3) +
      2 * (D_max * (D_max * 20 + 7) + 3) + 28) +
    (D_max * (D_max * 42 + 7) + 4) + 45
  sb + bm + ec + 90

/-- Uniform per-job total step upper bound (eval + accumulate + advance). -/
def drOneJobSteps (L_in maxQ maxWt k_cut D_max scT S_b S_p : ℕ) : ℕ :=
  drEvalJobSteps L_in maxQ maxWt D_max scT S_b S_p + 5 * k_cut + 160

private lemma progEvalSegs_steps_le_drEvalJobSteps
    {L_in p L h k_cut B_acc g_inv : ℕ} {segs : List WireSeg}
    (hsegL : segs.length ≤ L_in)
    (hq : segsNumQubits p segs ≤ dwMaxQubits L h k_cut)
    (hwt : bondsAbsWeight (segsCompBonds p segs) ≤ dwMaxBondsWt L h k_cut) :
    let sc := dwSchedule L h k_cut B_acc g_inv
    let S_b := 4 * sc.k_gap_b + sc.S₂_b
    let S_p := 4 * sc.k_gap_p + sc.S₂_p
    let maxQ := dwMaxQubits L h k_cut
    let maxWt := dwMaxBondsWt L h k_cut
    let D_max := 2 ^ maxQ
    let M_d := segsTotalDiamonds segs
    let n := segsNumQubits p segs
    let d := 2 ^ n
    let nb := (segsCompBonds p segs).length
    let sbSteps := (3 + (segs.length * 10 + 3) + (2 + (p * 5 + 3)) + 2 + (M_d * 5 + 3)) +
      (3 + (M_d * 38 + 3)) + (2 + (segs.length * (10 * p + 16 * M_d + 54) + 3) + 3)
    let bmSteps := (d * (d * 9 + 7) + 3) + 1 + (nb * ((d * 84 + 9) + 4) + 3)
    let nsStepCost := 2 * (d * (d * (d * 42 + 20) + 7) + 3) + d * (d * 105 + 28) + 40
    let bisStepCost := 30 +
      ((d * (d * 11 + 7) + 3) + (d * (d * 38 + 7) + 3) + (d * (d * 20 + 7) + 3) +
        ((d * (d * 12 + 7) + 3) + (S_b * (nsStepCost + 4) + 3)) + 16) +
      (d * 26 + 115)
    let bisSteps := 6 + (sc.T * (bisStepCost + 4) + 3) + 30
    let spSteps := (d * (d * 12 + 7) + 3) + (S_p * (nsStepCost + 4) + 3) +
      2 * (d * (d * 11 + 7) + 3) + 2 * (d * (d * 38 + 7) + 3) + 2 * (d * (d * 20 + 7) + 3) + 28
    let ecSteps := bisSteps + spSteps + (d * (d * 42 + 7) + 4) + 45
    12 + (24 + (24 + (sbSteps + bmSteps + ecSteps + 20))) ≤
      drEvalJobSteps L_in maxQ maxWt D_max sc.T S_b S_p := by
  intro sc S_b S_p maxQ maxWt D_max M_d n d nb sbSteps bmSteps nsStepCost bisStepCost bisSteps spSteps ecSteps
  have hp_le : p ≤ maxQ := by dsimp only [maxQ]; unfold segsNumQubits at hq; omega
  have hMd_le : M_d ≤ maxQ := by dsimp only [maxQ, M_d]; unfold segsNumQubits at hq; omega
  have hd_le : d ≤ D_max := Nat.pow_le_pow_right (by decide) hq
  have hnb_le : nb ≤ maxWt := le_trans (segsCompBonds_length_le_bondsAbsWeight p segs) hwt
  have hmul : ∀ {a b c d : ℕ}, a ≤ b → c ≤ d → a * c ≤ b * d := Nat.mul_le_mul
  have hsb : sbSteps ≤ (3 + (L_in * 10 + 3) + (2 + (maxQ * 5 + 3)) + 2 + (maxQ * 5 + 3)) +
      (3 + (maxQ * 38 + 3)) + (2 + (L_in * (10 * maxQ + 16 * maxQ + 54) + 3) + 3) := by
    have h1 : segs.length * (10 * p + 16 * M_d + 54) ≤ L_in * (10 * maxQ + 16 * maxQ + 54) :=
      hmul hsegL (by omega)
    dsimp only [sbSteps]; omega
  have hbm : bmSteps ≤ (D_max * (D_max * 9 + 7) + 3) + 1 + (maxWt * ((D_max * 84 + 9) + 4) + 3) := by
    have h1 := hmul hd_le (show d * 9 + 7 ≤ D_max * 9 + 7 by omega)
    have h2 := hmul hnb_le (show (d * 84 + 9) + 4 ≤ (D_max * 84 + 9) + 4 by omega)
    dsimp only [bmSteps]; omega
  have hns : nsStepCost ≤ 2 * (D_max * (D_max * (D_max * 42 + 20) + 7) + 3) + D_max * (D_max * 105 + 28) + 40 := by
    have h1 := hmul hd_le (hmul hd_le (show d * 42 + 20 ≤ D_max * 42 + 20 by omega))
    have h2 := hmul hd_le (show d * (d * 42 + 20) + 7 ≤ D_max * (D_max * 42 + 20) + 7 by
      have := hmul hd_le (show d * 42 + 20 ≤ D_max * 42 + 20 by omega); omega)
    have h3 := hmul hd_le (show d * 105 + 28 ≤ D_max * 105 + 28 by omega)
    dsimp only [nsStepCost]; omega
  have hbis : bisStepCost ≤ 30 +
      ((D_max * (D_max * 11 + 7) + 3) + (D_max * (D_max * 38 + 7) + 3) + (D_max * (D_max * 20 + 7) + 3) +
        ((D_max * (D_max * 12 + 7) + 3) + (S_b * ((2 * (D_max * (D_max * (D_max * 42 + 20) + 7) + 3) + D_max * (D_max * 105 + 28) + 40) + 4) + 3)) + 16) +
      (D_max * 26 + 115) := by
    have h11 := hmul hd_le (show d * 11 + 7 ≤ D_max * 11 + 7 by omega)
    have h38 := hmul hd_le (show d * 38 + 7 ≤ D_max * 38 + 7 by omega)
    have h20 := hmul hd_le (show d * 20 + 7 ≤ D_max * 20 + 7 by omega)
    have h12 := hmul hd_le (show d * 12 + 7 ≤ D_max * 12 + 7 by omega)
    have hSb := Nat.mul_le_mul_left S_b (Nat.add_le_add_right hns 4)
    dsimp only [bisStepCost]; omega
  have hec : ecSteps ≤ (6 + (sc.T * ((30 +
      ((D_max * (D_max * 11 + 7) + 3) + (D_max * (D_max * 38 + 7) + 3) + (D_max * (D_max * 20 + 7) + 3) +
        ((D_max * (D_max * 12 + 7) + 3) + (S_b * ((2 * (D_max * (D_max * (D_max * 42 + 20) + 7) + 3) + D_max * (D_max * 105 + 28) + 40) + 4) + 3)) + 16) +
      (D_max * 26 + 115)) + 4) + 3) + 30) +
    ((D_max * (D_max * 12 + 7) + 3) + (S_p * ((2 * (D_max * (D_max * (D_max * 42 + 20) + 7) + 3) + D_max * (D_max * 105 + 28) + 40) + 4) + 3) +
      2 * (D_max * (D_max * 11 + 7) + 3) + 2 * (D_max * (D_max * 38 + 7) + 3) +
      2 * (D_max * (D_max * 20 + 7) + 3) + 28) +
    (D_max * (D_max * 42 + 7) + 4) + 45 := by
    have hT := Nat.mul_le_mul_left sc.T (Nat.add_le_add_right hbis 4)
    have hSp := Nat.mul_le_mul_left S_p (Nat.add_le_add_right hns 4)
    have h11 := hmul hd_le (show d * 11 + 7 ≤ D_max * 11 + 7 by omega)
    have h38 := hmul hd_le (show d * 38 + 7 ≤ D_max * 38 + 7 by omega)
    have h20 := hmul hd_le (show d * 20 + 7 ≤ D_max * 20 + 7 by omega)
    have h12 := hmul hd_le (show d * 12 + 7 ≤ D_max * 12 + 7 by omega)
    have h42 := hmul hd_le (show d * 42 + 7 ≤ D_max * 42 + 7 by omega)
    dsimp only [ecSteps, bisSteps, spSteps]; omega
  dsimp only [drEvalJobSteps]; omega

private theorem progDR_runOneJob_eval_execIn (k_cut c_B c_B0 c_den c_den0 g_inv : ℕ)
    {L_in bJobs jobsLen numPts t h aZ bZ N pos pos1 B M : ℕ}
    {xs : List ℕ} {job : DWJob} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 8 ≤ B)
    (hlen_eq : xs.length = 11 + jobsLen + 2 * numPts) (hlen_L : xs.length ≤ L_in)
    (hMemIn : ∀ j (hj : j < xs.length), memRead s.mem j = xs[j])
    (hPar : s.regs rDR_Par = xs.length)
    (hCur : s.regs rDR_Cur = 11 + pos)
    (hSched : DRSchedAt k_cut c_B c_B0 c_den c_den0 g_inv s.mem xs.length t h aZ bZ N numPts)
    (hval : ValidJob (8 * t + 2) h k_cut bJobs job)
    (hpos_eq : pos + 4 + 4 * job.segs.length = pos1) (hpos1_le : pos1 ≤ jobsLen)
    (hTag_m : job.tag = ((xs.drop 11).take jobsLen).getD pos 0)
    (hAux_m : job.aux = ((xs.drop 11).take jobsLen).getD (pos + 1) 0)
    (hP_m : job.p = ((xs.drop 11).take jobsLen).getD (pos + 2) 0)
    (hNS_m : job.segs.length = ((xs.drop 11).take jobsLen).getD (pos + 3) 0)
    (hDecS : decodeSegsAux ((xs.drop 11).take jobsLen) job.segs.length (pos + 4) = some (job.segs, pos1))
    (hM_val : drTotalMem xs.length numPts (dwMaxQubits (8 * t + 2) h k_cut) (dwMaxBondsWt (8 * t + 2) h k_cut) ≤ M)
    (hB_val :
      let L := 8 * t + 2
      let maxQ := dwMaxQubits L h k_cut
      let maxWt := dwMaxBondsWt L h k_cut
      let sc := dwSchedule L h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv
      let D_max := 2 ^ maxQ
      let V := 2 * sc.M_nat * 2 ^ sc.L_prec + sc.δ_int + 2 * 2 ^ sc.L_prec
      drTotalMem xs.length numPts maxQ maxWt +
        4 * (D_max * ((3 * V + D_max * V * V) * (3 * V + D_max * V * V))) + 256 < 2 ^ B) :
    let L := 8 * t + 2
    let maxQ := dwMaxQubits L h k_cut
    let maxWt := dwMaxBondsWt L h k_cut
    let sc := dwSchedule L h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv
    let S_b := 4 * sc.k_gap_b + sc.S₂_b
    let S_p := 4 * sc.k_gap_p + sc.S₂_p
    let res := evalSegsWith sc job.p job.segs
    ∃ s4 : RAMState 80,
      progDR_runOneJob_eval.ExecIn s s4 (drEvalJobSteps L_in maxQ maxWt (2 ^ maxQ) sc.T S_b S_p) B M ∧
      s4.Bounded B M ∧
      s4.regs rDR_Par = xs.length ∧
      s4.regs rDR_Cur = 11 + pos + 4 ∧
      s4.regs rDR_Tag = job.tag ∧
      s4.regs rDR_Aux = job.aux ∧
      s4.regs rDR_NumSegs = job.segs.length ∧
      s4.regs rDR_Idx = s.regs rDR_Idx ∧
      s4.regs rDR_Lim = s.regs rDR_Lim ∧
      s4.regs rDR_Cond = s.regs rDR_Cond ∧
      s4.regs rDR_OutMv = segsTotalDiamonds job.segs ∧
      s4.regs rDR_OutE0 = encInt res.1 ∧
      s4.regs rDR_OutTr = encInt res.2 ∧
      (∀ addr < xs.length + 48, memRead s4.mem addr = memRead s.mem addr) ∧
      s4.inp = s.inp ∧ s4.out = s.out := by
  intro L maxQ maxWt sc S_b S_p res
  set bp := xs.length
  set outBase := bp + 48
  set baseBonds := outBase + 6 + 2 * numPts
  set maxD2 := 2 ^ maxQ * 2 ^ maxQ
  set baseH := baseBonds + 3 * maxWt
  set baseW := baseH + maxD2
  set baseOut := baseW + maxD2
  set baseT1 := baseOut + maxD2
  set baseT2 := baseT1 + maxD2
  set D_max := 2 ^ maxQ
  set d := 2 ^ segsNumQubits job.p job.segs
  set nb := (segsCompBonds job.p job.segs).length
  set V := 2 * sc.M_nat * 2 ^ sc.L_prec + sc.δ_int + 2 * 2 ^ sc.L_prec
  change ValidJob L h k_cut bJobs job at hval
  change drTotalMem bp numPts maxQ maxWt ≤ M at hM_val
  change drTotalMem bp numPts maxQ maxWt +
    4 * (D_max * ((3 * V + D_max * V * V) * (3 * V + D_max * V * V))) + 256 < 2 ^ B at hB_val
  have htot_eq : baseT2 + maxD2 = drTotalMem bp numPts maxQ maxWt := by
    dsimp only [baseT2, baseT1, baseOut, baseW, baseH, baseBonds, outBase, maxD2, drTotalMem]; ring
  have hd_le : d ≤ D_max := Nat.pow_le_pow_right (by decide) hval.2.2.2.2.2.2.1
  have hd2_le : d * d ≤ maxD2 := Nat.mul_le_mul hd_le hd_le
  have hnb_le : nb ≤ maxWt := le_trans (segsCompBonds_length_le_bondsAbsWeight job.p job.segs) hval.2.2.2.2.2.2.2
  have hbp48_lt : bp + 48 < 2 ^ B := by
    have : bp + 48 ≤ drTotalMem bp numPts maxQ maxWt := by dsimp only [drTotalMem]; omega
    omega
  have hcur4_lt : 11 + pos + 4 < 2 ^ B := by omega
  have hdisj_SB : 11 + pos + 4 + 4 * job.segs.length ≤ baseBonds := by
    dsimp only [baseBonds, outBase, bp]; omega
  have hdisj_HB : baseBonds + 3 * nb ≤ baseH := by dsimp only [baseH]; omega
  have hdisj_HW : baseH + d * d ≤ baseW := by dsimp only [baseW]; omega
  have hdisj_HO : baseH + d * d ≤ baseOut := by dsimp only [baseOut, baseW]; omega
  have hdisj_HT1 : baseH + d * d ≤ baseT1 := by dsimp only [baseT1, baseOut, baseW]; omega
  have hdisj_HT2 : baseH + d * d ≤ baseT2 := by dsimp only [baseT2, baseT1, baseOut, baseW]; omega
  have hdisj_WO : baseW + d * d ≤ baseOut := by dsimp only [baseOut]; omega
  have hdisj_WT1 : baseW + d * d ≤ baseT1 := by dsimp only [baseT1, baseOut]; omega
  have hdisj_WT2 : baseW + d * d ≤ baseT2 := by dsimp only [baseT2, baseT1, baseOut]; omega
  have hdisj_OT1 : baseOut + d * d ≤ baseT1 := by dsimp only [baseT1]; omega
  have hdisj_OT2 : baseOut + d * d ≤ baseT2 := by dsimp only [baseT2, baseT1]; omega
  have hdisj_T12 : baseT1 + d * d ≤ baseT2 := by dsimp only [baseT2]; omega
  have hT2_lt_B : baseT2 + d * d < 2 ^ B := by omega
  have hT2_le_M : baseT2 + d * d ≤ M := by omega
  have hBB_lt_B : baseBonds + 3 * nb < 2 ^ B := by omega
  have hBB_le_M : baseBonds + 3 * nb ≤ M := by omega
  have hBH_lt_B : baseH + d * d < 2 ^ B := by omega
  have hBH_le_M : baseH + d * d ≤ M := by omega
  have hBW_lt_B : baseW + d * d < 2 ^ B := by omega
  have hBW_le_M : baseW + d * d ≤ M := by omega
  have hBO_lt_B : baseOut + d * d < 2 ^ B := by omega
  have hBO_le_M : baseOut + d * d ≤ M := by omega
  have hBT1_lt_B : baseT1 + d * d < 2 ^ B := by omega
  have hBT1_le_M : baseT1 + d * d ≤ M := by omega
  have hlt48_BB : bp + 48 ≤ baseBonds := by dsimp only [baseBonds, outBase]; omega
  have hlt48_BH : bp + 48 ≤ baseH := by dsimp only [baseH]; omega
  have hlt48_BW : bp + 48 ≤ baseW := by dsimp only [baseW]; omega
  have hlt48_BO : bp + 48 ≤ baseOut := by dsimp only [baseOut]; omega
  have hlt48_BT1 : bp + 48 ≤ baseT1 := by dsimp only [baseT1]; omega
  have hlt48_BT2 : bp + 48 ≤ baseT2 := by dsimp only [baseT2]; omega
  have hsegL_in : job.segs.length ≤ L_in := by omega
  have hSegsB : 11 + pos + 4 + 4 * job.segs.length < 2 ^ B := by omega
  obtain ⟨s1, hs1, bs1, h1Tag, h1Aux, h1P, h1NS, h1Cur, h1esP, h1esNS, h1esBS, h1pres, h1m, h1i, h1ou⟩ :=
    progDR_runOneJob_hdr_execIn hs_bd (by omega) hCur hcur4_lt
  have h1Tag' : s1.regs rDR_Tag = job.tag := by
    rw [h1Tag, arr_getD_eq_memRead hlen_eq hMemIn (by omega), ← hTag_m]
  have h1Aux' : s1.regs rDR_Aux = job.aux := by
    rw [h1Aux, show 11 + pos + 1 = 11 + (pos + 1) by omega, arr_getD_eq_memRead hlen_eq hMemIn (by omega), ← hAux_m]
  have h1NS' : s1.regs rDR_NumSegs = job.segs.length := by
    rw [h1NS, show 11 + pos + 3 = 11 + (pos + 3) by omega, arr_getD_eq_memRead hlen_eq hMemIn (by omega), ← hNS_m]
  have h1esP' : s1.regs (emb66_80_dr rES_P) = job.p := by
    rw [h1esP, show 11 + pos + 2 = 11 + (pos + 2) by omega, arr_getD_eq_memRead hlen_eq hMemIn (by omega), ← hP_m]
  have h1esNS' : s1.regs (emb66_80_dr rES_NumSegs) = job.segs.length := by
    rw [h1esNS, show 11 + pos + 3 = 11 + (pos + 3) by omega, arr_getD_eq_memRead hlen_eq hMemIn (by omega), ← hNS_m]
  obtain ⟨s2, hs2, bs2, h2CN, h2CP, h2PL, h2PP, h2Sb, h2T, h2Sp, h2Tau, h2o, h2m, h2i, h2ou⟩ :=
    progDR_loadSchedToEval_A_execIn k_cut c_B c_B0 c_den c_den0 g_inv bs1
      (by rw [h1pres rDR_Par (Or.inl rfl), hPar]) (h1m ▸ hSched) hbp48_lt
  obtain ⟨s3, hs3, bs3, h3BB, h3M, h3Del, h3BH, h3BW, h3BO, h3BT1, h3BT2, h3o, h3m, h3i, h3ou⟩ :=
    progDR_loadSchedToEval_B_execIn k_cut c_B c_B0 c_den c_den0 g_inv bs2
      (by rw [h2o rDR_Par (Or.inl (by decide)) (by decide), h1pres rDR_Par (Or.inl rfl), hPar])
      (h2m ▸ h1m ▸ hSched) hbp48_lt
  have hSegs3 : SegsAt (projCast le_66_80_dr s3).mem (11 + pos + 4) job.segs := by
    change SegsAt s3.mem (11 + pos + 4) job.segs
    rw [h3m, h2m, h1m, show 11 + pos + 4 = 11 + (pos + 4) by omega]
    exact decodeSegsAux_segsAt
      (fun i hi => by
        have hi' : i < jobsLen := by simp at hi; omega
        exact arr_getD_eq_memRead hlen_eq hMemIn hi') hDecS
  have hV_mono : 4 * (d * ((3 * V + d * V * V) * (3 * V + d * V * V))) + 1 < 2 ^ B := by
    have h1 : 3 * V + d * V * V ≤ 3 * V + D_max * V * V := by
      have := Nat.mul_le_mul_right V (Nat.mul_le_mul_right V hd_le); omega
    have h2 : d * ((3 * V + d * V * V) * (3 * V + d * V * V)) ≤
        D_max * ((3 * V + D_max * V * V) * (3 * V + D_max * V * V)) :=
      Nat.mul_le_mul hd_le (Nat.mul_le_mul h1 h1)
    omega
  obtain ⟨m4, hm4, bm4, hm4_M, _, hm4_E0, hm4_Tr, _, hm4_ag, hm4_i, hm4_o⟩ :=
    progEvalSegs_execIn (L := L) (B_acc := dwParamBAcc c_B c_B0 N aZ bZ) (g_inv := g_inv)
      (baseBonds := baseBonds) (baseH := baseH) (baseW := baseW) (baseOut := baseOut)
      (baseT1 := baseT1) (baseT2 := baseT2)
      hval.2.2.2.2.2.1 hval.2.2.2.2.2.2.1 hval.2.2.2.2.2.2.2
      (projCast_bounded le_66_80_dr bs3) (by omega)
      (by change s3.regs (emb66_80_dr rES_P) = job.p
          rw [h3o _ (by decide) (by decide) (by decide), h2o _ (Or.inr (Or.inl rfl)) (by decide), h1esP'])
      (by change s3.regs (emb66_80_dr rES_NumSegs) = job.segs.length
          rw [h3o _ (by decide) (by decide) (by decide), h2o _ (Or.inr (Or.inr (Or.inl rfl))) (by decide), h1esNS'])
      (by change s3.regs (emb66_80_dr rES_BaseSegs) = 11 + pos + 4
          rw [h3o _ (by decide) (by decide) (by decide), h2o _ (Or.inr (Or.inr (Or.inr rfl))) (by decide), h1esBS])
      h3BB
      (by change s3.regs (emb66_80_dr rES_CNeg99) = _; rw [h3o _ (by decide) (by decide) (by decide)]; exact h2CN)
      (by change s3.regs (emb66_80_dr rES_CPos1) = _; rw [h3o _ (by decide) (by decide) (by decide)]; exact h2CP)
      (by change s3.regs (emb66_80_dr rES_PowL) = _; rw [h3o _ (by decide) (by decide) (by decide)]; exact h2PL)
      (by change s3.regs (emb66_80_dr rES_PowP) = _; rw [h3o _ (by decide) (by decide) (by decide)]; exact h2PP)
      (by change s3.regs (emb66_80_dr rES_Sb) = _; rw [h3o _ (by decide) (by decide) (by decide)]; exact h2Sb)
      (by change s3.regs (emb66_80_dr rES_T) = _; rw [h3o _ (by decide) (by decide) (by decide)]; exact h2T)
      h3M h3Del h3BH h3BW h3BO h3BT1 h3BT2
      (by change s3.regs (emb66_80_dr (emb53_66_es rEC_Sp)) = _; rw [h3o _ (by decide) (by decide) (by decide)]; exact h2Sp)
      (by change s3.regs (emb66_80_dr (emb53_66_es rEC_TauOff)) = _; rw [h3o _ (by decide) (by decide) (by decide)]; exact h2Tau)
      hSegs3
      (Or.inl hdisj_SB) (Or.inr hdisj_HB) (Or.inl hdisj_HW) (Or.inl hdisj_HO)
      (Or.inl hdisj_HT1) (Or.inl hdisj_HT2) (Or.inl hdisj_WO) (Or.inl hdisj_WT1)
      (Or.inl hdisj_WT2) (Or.inl hdisj_OT1) (Or.inl hdisj_OT2) (Or.inl hdisj_T12)
      hSegsB hBB_lt_B hBB_le_M hBH_lt_B hBW_lt_B hBO_lt_B hBT1_lt_B hT2_lt_B
      hBH_le_M hBW_le_M hBO_le_M hBT1_le_M hT2_le_M hV_mono
  obtain ⟨s4, hs4, bs4, h4lo, h4hi, h4m, h4i, h4ou⟩ :=
    mapRegs_execIn_cast_ex le_66_80_dr bs3 bm4 hm4
  have h4hi_s1 : ∀ r : Fin 80, 66 ≤ r.val → r ≠ rDR_T4 → s4.regs r = s1.regs r := fun r hr hne4 => by
    rw [h4hi r hr, h3o r (le_trans (by decide : 48 ≤ 66) hr) (ne_baseBonds_of_ge66 hr) hne4,
        h2o r (Or.inl hr) hne4]
  have hsteps := progEvalSegs_steps_le_drEvalJobSteps (L_in := L_in) (L := L) (h := h) (k_cut := k_cut)
    (B_acc := dwParamBAcc c_B c_B0 N aZ bZ) (g_inv := g_inv) hsegL_in
    hval.2.2.2.2.2.2.1 hval.2.2.2.2.2.2.2
  refine ⟨s4, (hs1.seq (hs2.seq (hs3.seq hs4))).mono hsteps le_rfl le_rfl, bs4,
    by rw [h4hi_s1 rDR_Par (by decide) (by decide), h1pres rDR_Par (Or.inl rfl), hPar],
    by rw [h4hi_s1 rDR_Cur (by decide) (by decide), h1Cur],
    by rw [h4hi_s1 rDR_Tag (by decide) (by decide), h1Tag'],
    by rw [h4hi_s1 rDR_Aux (by decide) (by decide), h1Aux'],
    by rw [h4hi_s1 rDR_NumSegs (by decide) (by decide), h1NS'],
    by rw [h4hi_s1 rDR_Idx (by decide) (by decide), h1pres rDR_Idx (Or.inr (Or.inl rfl))],
    by rw [h4hi_s1 rDR_Lim (by decide) (by decide), h1pres rDR_Lim (Or.inr (Or.inr (Or.inl rfl)))],
    by rw [h4hi_s1 rDR_Cond (by decide) (by decide), h1pres rDR_Cond (Or.inr (Or.inr (Or.inr rfl)))],
    by rw [h4lo rES_OutM]; exact hm4_M,
    by rw [h4lo (emb53_66_es rEC_OutE0)]; exact hm4_E0,
    by rw [h4lo (emb53_66_es rEC_OutTrHP)]; exact hm4_Tr,
    fun addr hlt => by
      rw [h4m, hm4_ag addr (Or.inl (lt_of_lt_of_le hlt hlt48_BB))
        (Or.inl (lt_of_lt_of_le hlt hlt48_BH))
        (Or.inl (lt_of_lt_of_le hlt hlt48_BO))
        (Or.inl (lt_of_lt_of_le hlt hlt48_BW))
        (Or.inl (lt_of_lt_of_le hlt hlt48_BT1))
        (Or.inl (lt_of_lt_of_le hlt hlt48_BT2))]
      change memRead s3.mem addr = memRead s.mem addr
      rw [h3m, h2m, h1m],
    by rw [h4i, hm4_i]; change s3.inp = s.inp; rw [h3i, h2i, h1i],
    by rw [h4ou, hm4_o]; change s3.out = s.out; rw [h3ou, h2ou, h1ou]⟩

private theorem progDR_runOneJob_post_execIn {bp L h k_cut B_acc g_inv bJobs pos pos1 k_idx B M : ℕ}
    {job : DWJob} {acc : ℤ × ℤ × ℤ × ℤ} {s4 : RAMState 80}
    (hs_bd : s4.Bounded B M) (hB : 8 ≤ B)
    (hval : ValidJob L h k_cut bJobs job)
    (hPar : s4.regs rDR_Par = bp) (hCur : s4.regs rDR_Cur = 11 + pos + 4)
    (hTag : s4.regs rDR_Tag = job.tag) (hAux : s4.regs rDR_Aux = job.aux)
    (hNS : s4.regs rDR_NumSegs = job.segs.length)
    (hMv : s4.regs rDR_OutMv = segsTotalDiamonds job.segs)
    (hE0 : s4.regs rDR_OutE0 = encInt (evalSegsWith (dwSchedule L h k_cut B_acc g_inv) job.p job.segs).1)
    (hTr : s4.regs rDR_OutTr = encInt (evalSegsWith (dwSchedule L h k_cut B_acc g_inv) job.p job.segs).2)
    (hPowL : memRead s4.mem (bp + pPowL) = 2 ^ (dwSchedule L h k_cut B_acc g_inv).L_prec)
    (hPowK : memRead s4.mem (bp + pPowK) = 2 ^ k_cut)
    (hPow2LK1 : memRead s4.mem (bp + pPow2LK1) = 2 ^ (2 * (dwSchedule L h k_cut B_acc g_inv).L_prec + k_cut + 1))
    (hAcc : DRAccAt s4.mem bp acc)
    (hpos_eq : pos + 4 + 4 * job.segs.length = pos1) (hpos1_lt : 11 + pos1 < 2 ^ B)
    (hM_val : bp + 48 ≤ M)
    (hAccF_bd :
      let sc := dwSchedule L h k_cut B_acc g_inv
      let D_max := 2 ^ dwMaxQubits L h k_cut
      let P_u := 4 * D_max * D_max * sc.M_nat + 200 * dwMaxQubits L h k_cut + 4 * sc.M_nat
      acc.1.natAbs ≤ k_idx * bJobs * P_u * 2 ^ (2 * sc.L_prec))
    (hAccZ_bd :
      let sc := dwSchedule L h k_cut B_acc g_inv
      let D_max := 2 ^ dwMaxQubits L h k_cut
      let P_u := 4 * D_max * D_max * sc.M_nat + 200 * dwMaxQubits L h k_cut + 4 * sc.M_nat
      acc.2.2.2.natAbs ≤ k_idx * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1))
    (hB_val :
      let sc := dwSchedule L h k_cut B_acc g_inv
      let D_max := 2 ^ dwMaxQubits L h k_cut
      let P_u := 4 * D_max * D_max * sc.M_nat + 200 * dwMaxQubits L h k_cut + 4 * sc.M_nat
      bp + 48 + 4 * (k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) +
        2 * 2 ^ k_cut + 2 * bJobs + 256 < 2 ^ B) :
    let sc := dwSchedule L h k_cut B_acc g_inv
    ∃ s8 : RAMState 80,
      progDR_runOneJob_post.ExecIn s4 s8 (5 * k_cut + 153) B M ∧
      s8.Bounded B M ∧
      s8.regs rDR_Par = bp ∧
      s8.regs rDR_Cur = 11 + pos1 ∧
      s8.regs rDR_Idx = s4.regs rDR_Idx ∧
      s8.regs rDR_Lim = s4.regs rDR_Lim ∧
      s8.regs rDR_Cond = s4.regs rDR_Cond ∧
      DRAccAt s8.mem bp (stepJobAcc sc k_cut acc job) ∧
      (∀ addr < bp + 41, memRead s8.mem addr = memRead s4.mem addr) ∧
      s8.inp = s4.inp ∧ s8.out = s4.out := by
  intro sc
  have h4B : (bitsOfNat 4).length ≤ B := bitsLen_of_lt (by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hB; omega)
  have h4nsB : (bitsOfNat (4 * job.segs.length)).length ≤ B := bitsLen_of_lt (by omega)
  have hpos1B : (bitsOfNat (11 + pos1)).length ≤ B := bitsLen_of_lt hpos1_lt
  obtain ⟨s5, hs5, bs5, h5Acc, h5mag, h5o, h5i, h5ou⟩ :=
    progDR_stepJobAcc_execIn hs_bd hB hval hPar hPowL hPowK hPow2LK1 hAcc hTag hAux hMv hE0 hTr
      hM_val hAccF_bd hAccZ_bd hB_val
  let s6 := s5.setReg rDR_T4 4
  have hs6 : (RAMProg.setConst rDR_T4 4).ExecIn s5 s6 1 B M := execIn_setConst bs5 h4B
  have bs6 : s6.Bounded B M := bs5.setReg h4B
  have h5_NS : s5.regs rDR_NumSegs = job.segs.length := by
    rw [h5o rDR_NumSegs (by decide) (by decide) (by decide) (by decide) (by decide), hNS]
  have h5_Cur : s5.regs rDR_Cur = 11 + pos + 4 := by
    rw [h5o rDR_Cur (by decide) (by decide) (by decide) (by decide) (by decide), hCur]
  let s7 := s6.setReg rDR_T4 (4 * job.segs.length)
  have hs7 : (RAMProg.mul rDR_T4 rDR_NumSegs rDR_T4).ExecIn s6 s7 1 B M := by
    have h6NS : s6.regs rDR_NumSegs = job.segs.length := by
      simp [s6, RAMState.setReg, Function.update_of_ne (by decide : rDR_NumSegs ≠ rDR_T4), h5_NS]
    have h64 : s6.regs rDR_T4 = 4 := by simp [s6, RAMState.setReg]
    simpa [s7, h6NS, h64] using execIn_mul (a := rDR_T4) (b := rDR_NumSegs) (dst := rDR_T4) bs6
      (by rw [h64, h6NS]; exact h4nsB)
  have bs7 : s7.Bounded B M := bs6.setReg h4nsB
  let s8 := s7.setReg rDR_Cur (11 + pos1)
  have hs8 : (RAMProg.add rDR_Cur rDR_T4 rDR_Cur).ExecIn s7 s8 1 B M := by
    have h7C : s7.regs rDR_Cur = 11 + pos + 4 := by
      simp [s7, s6, RAMState.setReg, Function.update_of_ne (by decide : rDR_Cur ≠ rDR_T4), h5_Cur]
    have h74 : s7.regs rDR_T4 = 4 * job.segs.length := by simp [s7, RAMState.setReg]
    have heq : 11 + pos + 4 + 4 * job.segs.length = 11 + pos1 := by omega
    simpa [s8, h7C, h74, heq] using execIn_add (a := rDR_Cur) (b := rDR_T4) (dst := rDR_Cur) bs7
      (by rw [h7C, h74, heq]; exact hpos1B)
  have bs8 : s8.Bounded B M := bs7.setReg hpos1B
  refine ⟨s8, (hs5.seq (hs6.seq (hs7.seq hs8))).mono (by omega) le_rfl le_rfl, bs8,
    by simp only [s8, s7, s6, RAMState.setReg, Function.update_of_ne (by decide : rDR_Par ≠ rDR_Cur),
         Function.update_of_ne (by decide : rDR_Par ≠ rDR_T4)]
       rw [h5o rDR_Par (by decide) (by decide) (by decide) (by decide) (by decide), hPar],
    by simp [s8, RAMState.setReg],
    by simp only [s8, s7, s6, RAMState.setReg, Function.update_of_ne (by decide : rDR_Idx ≠ rDR_Cur),
         Function.update_of_ne (by decide : rDR_Idx ≠ rDR_T4)]
       exact h5o rDR_Idx (by decide) (by decide) (by decide) (by decide) (by decide),
    by simp only [s8, s7, s6, RAMState.setReg, Function.update_of_ne (by decide : rDR_Lim ≠ rDR_Cur),
         Function.update_of_ne (by decide : rDR_Lim ≠ rDR_T4)]
       exact h5o rDR_Lim (by decide) (by decide) (by decide) (by decide) (by decide),
    by simp only [s8, s7, s6, RAMState.setReg, Function.update_of_ne (by decide : rDR_Cond ≠ rDR_Cur),
         Function.update_of_ne (by decide : rDR_Cond ≠ rDR_T4)]
       exact h5o rDR_Cond (by decide) (by decide) (by decide) (by decide) (by decide),
    h5Acc, fun addr hlt => h5mag addr (Or.inl hlt), h5i, h5ou⟩

private theorem progDR_runOneJob_execIn (k_cut c_B c_B0 c_den c_den0 g_inv : ℕ)
    {L_in bJobs jobsLen numPts t h aZ bZ N pos pos1 k_idx B M : ℕ}
    {xs : List ℕ} {job : DWJob} {acc : ℤ × ℤ × ℤ × ℤ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 8 ≤ B)
    (hlen_eq : xs.length = 11 + jobsLen + 2 * numPts) (hlen_L : xs.length ≤ L_in)
    (hMemIn : ∀ j (hj : j < xs.length), memRead s.mem j = xs[j])
    (hPar : s.regs rDR_Par = xs.length)
    (hCur : s.regs rDR_Cur = 11 + pos)
    (hSched : DRSchedAt k_cut c_B c_B0 c_den c_den0 g_inv s.mem xs.length t h aZ bZ N numPts)
    (hAcc : DRAccAt s.mem xs.length acc)
    (hval : ValidJob (8 * t + 2) h k_cut bJobs job)
    (hpos_eq : pos + 4 + 4 * job.segs.length = pos1) (hpos1_le : pos1 ≤ jobsLen)
    (hTag_m : job.tag = ((xs.drop 11).take jobsLen).getD pos 0)
    (hAux_m : job.aux = ((xs.drop 11).take jobsLen).getD (pos + 1) 0)
    (hP_m : job.p = ((xs.drop 11).take jobsLen).getD (pos + 2) 0)
    (hNS_m : job.segs.length = ((xs.drop 11).take jobsLen).getD (pos + 3) 0)
    (hDecS : decodeSegsAux ((xs.drop 11).take jobsLen) job.segs.length (pos + 4) = some (job.segs, pos1))
    (hM_val : drTotalMem xs.length numPts (dwMaxQubits (8 * t + 2) h k_cut) (dwMaxBondsWt (8 * t + 2) h k_cut) ≤ M)
    (hAccF_bd :
      let L := 8 * t + 2
      let sc := dwSchedule L h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv
      let D_max := 2 ^ dwMaxQubits L h k_cut
      let P_u := 4 * D_max * D_max * sc.M_nat + 200 * dwMaxQubits L h k_cut + 4 * sc.M_nat
      acc.1.natAbs ≤ k_idx * bJobs * P_u * 2 ^ (2 * sc.L_prec))
    (hAccZ_bd :
      let L := 8 * t + 2
      let sc := dwSchedule L h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv
      let D_max := 2 ^ dwMaxQubits L h k_cut
      let P_u := 4 * D_max * D_max * sc.M_nat + 200 * dwMaxQubits L h k_cut + 4 * sc.M_nat
      acc.2.2.2.natAbs ≤ k_idx * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1))
    (hB_val :
      let L := 8 * t + 2
      let maxQ := dwMaxQubits L h k_cut
      let maxWt := dwMaxBondsWt L h k_cut
      let sc := dwSchedule L h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv
      let D_max := 2 ^ maxQ
      let V := 2 * sc.M_nat * 2 ^ sc.L_prec + sc.δ_int + 2 * 2 ^ sc.L_prec
      let P_u := 4 * D_max * D_max * sc.M_nat + 200 * maxQ + 4 * sc.M_nat
      drTotalMem xs.length numPts maxQ maxWt +
        4 * (D_max * ((3 * V + D_max * V * V) * (3 * V + D_max * V * V))) +
        4 * (k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) +
        2 * 2 ^ k_cut + 2 * bJobs + 256 < 2 ^ B) :
    let L := 8 * t + 2
    let maxQ := dwMaxQubits L h k_cut
    let maxWt := dwMaxBondsWt L h k_cut
    let sc := dwSchedule L h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv
    let S_b := 4 * sc.k_gap_b + sc.S₂_b
    let S_p := 4 * sc.k_gap_p + sc.S₂_p
    ∃ s' : RAMState 80,
      progDR_runOneJob.ExecIn s s' (drOneJobSteps L_in maxQ maxWt k_cut (2 ^ maxQ) sc.T S_b S_p) B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Par = xs.length ∧
      s'.regs rDR_Cur = 11 + pos1 ∧
      s'.regs rDR_Idx = s.regs rDR_Idx ∧
      s'.regs rDR_Lim = s.regs rDR_Lim ∧
      s'.regs rDR_Cond = s.regs rDR_Cond ∧
      DRAccAt s'.mem xs.length (stepJobAcc sc k_cut acc job) ∧
      (∀ addr, addr < xs.length + 41 → memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro L maxQ maxWt sc S_b S_p
  set bp := xs.length
  set D_max := 2 ^ maxQ
  set V := 2 * sc.M_nat * 2 ^ sc.L_prec + sc.δ_int + 2 * 2 ^ sc.L_prec
  set P_u := 4 * D_max * D_max * sc.M_nat + 200 * maxQ + 4 * sc.M_nat
  change drTotalMem bp numPts maxQ maxWt ≤ M at hM_val
  change drTotalMem bp numPts maxQ maxWt +
    4 * (D_max * ((3 * V + D_max * V * V) * (3 * V + D_max * V * V))) +
    4 * (k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) +
    2 * 2 ^ k_cut + 2 * bJobs + 256 < 2 ^ B at hB_val
  have hbp48_le : bp + 48 ≤ drTotalMem bp numPts maxQ maxWt := by dsimp only [drTotalMem]; omega
  obtain ⟨s4, hs4, bs4, h4par, h4cur, h4tag, h4aux, h4ns, h4idx, h4lim, h4cond, h4mv, h4e0, h4tr, h4mag, h4i, h4ou⟩ :=
    progDR_runOneJob_eval_execIn k_cut c_B c_B0 c_den c_den0 g_inv hs_bd hB hlen_eq hlen_L hMemIn
      hPar hCur hSched hval hpos_eq hpos1_le hTag_m hAux_m hP_m hNS_m hDecS hM_val
      (by show drTotalMem bp numPts maxQ maxWt +
            4 * (D_max * ((3 * V + D_max * V * V) * (3 * V + D_max * V * V))) + 256 < 2 ^ B; omega)
  have h4Acc : DRAccAt s4.mem bp acc :=
    ⟨by rw [h4mag (bp + pAccF) (add_lt_add_left_dr (by decide))]; exact hAcc.1,
     by rw [h4mag (bp + pAccJ) (add_lt_add_left_dr (by decide))]; exact hAcc.2.1,
     by rw [h4mag (bp + pAccW) (add_lt_add_left_dr (by decide))]; exact hAcc.2.2.1,
     by rw [h4mag (bp + pAccZ0) (add_lt_add_left_dr (by decide))]; exact hAcc.2.2.2⟩
  obtain ⟨s8, hs8, bs8, h8par, h8cur, h8idx, h8lim, h8cond, h8acc, h8mag, h8i, h8ou⟩ :=
    progDR_runOneJob_post_execIn bs4 hB hval h4par h4cur h4tag h4aux h4ns h4mv h4e0 h4tr
      (by rw [h4mag (bp + pPowL) (add_lt_add_left_dr (by decide))]; exact hSched.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [h4mag (bp + pPowK) (add_lt_add_left_dr (by decide))]; exact hSched.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [h4mag (bp + pPow2LK1) (add_lt_add_left_dr (by decide))]; exact hSched.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      h4Acc hpos_eq (by omega) (by omega) hAccF_bd hAccZ_bd
      (by show bp + 48 + 4 * (k_idx + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) +
            2 * 2 ^ k_cut + 2 * bJobs + 256 < 2 ^ B; omega)
  exact ⟨s8, (hs4.seq hs8).mono
    (by change drEvalJobSteps L_in maxQ maxWt (2 ^ maxQ) sc.T S_b S_p + (5 * k_cut + 153) ≤
          drEvalJobSteps L_in maxQ maxWt (2 ^ maxQ) sc.T S_b S_p + 5 * k_cut + 160; omega) le_rfl le_rfl, bs8,
    h8par, h8cur, h8idx.trans h4idx, h8lim.trans h4lim, h8cond.trans h4cond, h8acc,
    fun addr hlt => by rw [h8mag addr hlt, h4mag addr (lt_trans hlt (add_lt_add_left_dr (by decide)))],
    h8i.trans h4i, h8ou.trans h4ou⟩

/-- Subprogram 2.6: Zero `par[pAccF..pAccZ0]`, load `numJobs`, and fold `progDR_runOneJob` over all jobs! -/
def progDR_runAllJobs : RAMProg 80 :=
  seqList [
    .setConst rDR_T1 0,
    progDR_storePar pAccF rDR_T1,
    progDR_storePar pAccJ rDR_T1,
    progDR_storePar pAccW rDR_T1,
    progDR_storePar pAccZ0 rDR_T1,
    progDR_loadPar pNumJobs rDR_Lim,
    .setConst rDR_Cur 11,
    forLoop rDR_Idx rDR_Lim rDR_Cond progDR_runOneJob
  ]

theorem progDR_runAllJobs_execIn (k_cut c_B c_B0 c_den c_den0 g_inv : ℕ)
    {L_in bJobs bIn nS q t h aZ bZ N numPts numJobs jobsLen B M : ℕ}
    {xs : List ℕ} {jobs : List DWJob} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 8 ≤ B)
    (hlen_eq : xs.length = 11 + jobsLen + 2 * numPts) (hlen_L : xs.length ≤ L_in)
    (hMemIn : ∀ j (hj : j < xs.length), memRead s.mem j = xs[j])
    (hPar : s.regs rDR_Par = xs.length)
    (hHdr : DRHeaderAt s.mem xs.length bJobs xs.length bIn nS q t h aZ bZ N numPts numJobs jobsLen)
    (hSched : DRSchedAt k_cut c_B c_B0 c_den c_den0 g_inv s.mem xs.length t h aZ bZ N numPts)
    (hDecE : decodeJobsExact ((xs.drop 11).take jobsLen) numJobs = some jobs)
    (hValid : ∀ jb ∈ jobs, ValidJob (8 * t + 2) h k_cut bJobs jb)
    (hM_val : drTotalMem xs.length numPts (dwMaxQubits (8 * t + 2) h k_cut) (dwMaxBondsWt (8 * t + 2) h k_cut) ≤ M)
    (hB_val :
      let L := 8 * t + 2
      let maxQ := dwMaxQubits L h k_cut
      let maxWt := dwMaxBondsWt L h k_cut
      let sc := dwSchedule L h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv
      let D_max := 2 ^ maxQ
      let V := 2 * sc.M_nat * 2 ^ sc.L_prec + sc.δ_int + 2 * 2 ^ sc.L_prec
      let P_u := 4 * D_max * D_max * sc.M_nat + 200 * maxQ + 4 * sc.M_nat
      drTotalMem xs.length numPts maxQ maxWt +
        4 * (D_max * ((3 * V + D_max * V * V) * (3 * V + D_max * V * V))) +
        4 * (L_in + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) +
        2 * 2 ^ k_cut + 2 * bJobs + 256 < 2 ^ B) :
    let L := 8 * t + 2
    let maxQ := dwMaxQubits L h k_cut
    let maxWt := dwMaxBondsWt L h k_cut
    let sc := dwSchedule L h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv
    let S_b := 4 * sc.k_gap_b + sc.S₂_b
    let S_p := 4 * sc.k_gap_p + sc.S₂_p
    let step1 := drOneJobSteps L_in maxQ maxWt k_cut (2 ^ maxQ) sc.T S_b S_p
    ∃ s' : RAMState 80,
      progDR_runAllJobs.ExecIn s s' (L_in * (step1 + 4) + 30) B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Par = xs.length ∧
      DRAccAt s'.mem xs.length (evalJobsFold sc k_cut jobs) ∧
      (∀ addr, addr < xs.length + 41 → memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro L maxQ maxWt sc S_b S_p step1
  set bp := xs.length
  set arr := (xs.drop 11).take jobsLen
  have harr_len : arr.length = jobsLen := by dsimp only [arr]; simp; omega
  have hdec0 : decodeJobsAux arr numJobs 0 = some (jobs, jobsLen) := by
    unfold decodeJobsExact at hDecE
    change (match decodeJobsAux arr numJobs 0 with
      | none => none | some (js, p) => if p = arr.length then some js else none) = some jobs at hDecE
    cases hd : decodeJobsAux arr numJobs 0 with
    | none => simp only [hd] at hDecE; exact absurd hDecE.symm (Option.some_ne_none _)
    | some jp =>
      rcases jp with ⟨js, p⟩
      simp only [hd] at hDecE
      split_ifs at hDecE with hpeq
      · simp only [Option.some.injEq] at hDecE; subst hDecE; rw [harr_len] at hpeq; subst hpeq; rfl
  obtain ⟨h4nj, _, hjobs_len⟩ := decodeJobsAux_pos_ge (Nat.zero_le _) hdec0
  have hnj_L : numJobs ≤ L_in := by omega
  have hpowB : 256 ≤ 2 ^ B := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hB; omega
  change drTotalMem bp numPts maxQ maxWt ≤ M at hM_val
  set D_max := 2 ^ maxQ
  set V := 2 * sc.M_nat * 2 ^ sc.L_prec + sc.δ_int + 2 * 2 ^ sc.L_prec
  set P_u := 4 * D_max * D_max * sc.M_nat + 200 * maxQ + 4 * sc.M_nat
  change drTotalMem bp numPts maxQ maxWt +
    4 * (D_max * ((3 * V + D_max * V * V) * (3 * V + D_max * V * V))) +
    4 * (L_in + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) +
    2 * 2 ^ k_cut + 2 * bJobs + 256 < 2 ^ B at hB_val
  have hbp48_lt : bp + 48 < 2 ^ B := by
    have : bp + 48 ≤ drTotalMem bp numPts maxQ maxWt := by dsimp only [drTotalMem]; omega
    omega
  have hbp48_M : bp + 48 ≤ M := by
    have : bp + 48 ≤ drTotalMem bp numPts maxQ maxWt := by dsimp only [drTotalMem]; omega
    omega
  have h0B : (bitsOfNat 0).length ≤ B := by simp [bitsOfNat]
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by omega)
  have h11B : (bitsOfNat 11).length ≤ B := bitsLen_of_lt (by omega)
  -- Prologue: zero `par[pAccF..pAccZ0]`, load `numJobs` into `rDR_Lim`, set `rDR_Cur := 11`.
  let s0 := s.setReg rDR_T1 0
  have hs0 : (RAMProg.setConst rDR_T1 0).ExecIn s s0 1 B M := execIn_setConst hs_bd h0B
  have bs0 : s0.Bounded B M := hs_bd.setReg h0B
  have hs0_par : s0.regs rDR_Par = bp := by
    simp only [s0, RAMState.setReg, Function.update_of_ne (by decide : rDR_Par ≠ rDR_T1)]; exact hPar
  obtain ⟨s1, hs1, bs1, h1mF, h1mag, h1o, h1i, h1ou⟩ :=
    progDR_storePar_execIn (bp := bp) pAccF rDR_T1 (by decide) bs0
      hs0_par (by dsimp only [pAccF]; omega) (by dsimp only [pAccF]; omega)
  obtain ⟨s2, hs2, bs2, h2mJ, h2mag, h2o, h2i, h2ou⟩ :=
    progDR_storePar_execIn (bp := bp) pAccJ rDR_T1 (by decide) bs1
      (by rw [h1o rDR_Par (by decide), hs0_par])
      (by dsimp only [pAccJ]; omega) (by dsimp only [pAccJ]; omega)
  obtain ⟨s3, hs3, bs3, h3mW, h3mag, h3o, h3i, h3ou⟩ :=
    progDR_storePar_execIn (bp := bp) pAccW rDR_T1 (by decide) bs2
      (by rw [h2o rDR_Par (by decide), h1o rDR_Par (by decide), hs0_par])
      (by dsimp only [pAccW]; omega) (by dsimp only [pAccW]; omega)
  obtain ⟨s4, hs4, bs4, h4mZ, h4mag, h4o, h4i, h4ou⟩ :=
    progDR_storePar_execIn (bp := bp) pAccZ0 rDR_T1 (by decide) bs3
      (by rw [h3o rDR_Par (by decide), h2o rDR_Par (by decide), h1o rDR_Par (by decide), hs0_par])
      (by dsimp only [pAccZ0]; omega) (by dsimp only [pAccZ0]; omega)
  have h4_par : s4.regs rDR_Par = bp := by
    rw [h4o rDR_Par (by decide), h3o rDR_Par (by decide), h2o rDR_Par (by decide), h1o rDR_Par (by decide), hs0_par]
  have h4_lt41 : ∀ addr < bp + 41, memRead s4.mem addr = memRead s.mem addr := fun addr hlt => by
    rw [h4mag addr (by dsimp only [pAccZ0]; omega), h3mag addr (by dsimp only [pAccW]; omega),
        h2mag addr (by dsimp only [pAccJ]; omega), h1mag addr (by dsimp only [pAccF]; omega)]; rfl
  have h4_acc0 : DRAccAt s4.mem bp (0, 0, 0, 0) :=
    ⟨by rw [h4mag _ (add_ne_add_left_dr (by decide)), h3mag _ (add_ne_add_left_dr (by decide)),
            h2mag _ (add_ne_add_left_dr (by decide)), h1mF]; simp [s0, RAMState.setReg],
     by rw [h4mag _ (add_ne_add_left_dr (by decide)), h3mag _ (add_ne_add_left_dr (by decide)), h2mJ,
            h1o rDR_T1 (by decide)]; simp [s0, RAMState.setReg],
     by rw [h4mag _ (add_ne_add_left_dr (by decide)), h3mW, h2o rDR_T1 (by decide),
            h1o rDR_T1 (by decide)]; simp [s0, RAMState.setReg],
     by rw [h4mZ, h3o rDR_T1 (by decide), h2o rDR_T1 (by decide),
            h1o rDR_T1 (by decide)]; simp [s0, RAMState.setReg]⟩
  obtain ⟨s5, hs5, bs5, h5lim, h5o, h5m, h5i, h5ou⟩ :=
    progDR_loadPar_execIn pNumJobs rDR_Lim (by decide) bs4 h4_par (by dsimp only [pNumJobs]; omega)
  have h5lim' : s5.regs rDR_Lim = numJobs := by
    rw [h5lim, h4_lt41 (bp + pNumJobs) (by dsimp only [pNumJobs]; omega)]; exact hHdr.2.2.2.2.2.2.2.2.2.2.2.1
  let s6 := s5.setReg rDR_Cur 11
  have hs6 : (RAMProg.setConst rDR_Cur 11).ExecIn s5 s6 1 B M := execIn_setConst bs5 h11B
  have bs6 : s6.Bounded B M := bs5.setReg h11B
  -- Helper to preserve `DRSchedAt` when memory `< bp + 41` agrees with `s.mem`
  have hSched_of_ag : ∀ (mem : List ℕ), (∀ addr < bp + 41, memRead mem addr = memRead s.mem addr) →
      DRSchedAt k_cut c_B c_B0 c_den c_den0 g_inv mem bp t h aZ bZ N numPts := fun mem hag => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
            h21, h22, h23, h24, h25, h26, h27, h28⟩ := hSched
    exact ⟨by rw [hag _ (by dsimp only [pL]; omega)]; exact h1,
           by rw [hag _ (by dsimp only [pMaxDiam]; omega)]; exact h2,
           by rw [hag _ (by dsimp only [pMaxQ]; omega)]; exact h3,
           by rw [hag _ (by dsimp only [pMaxWt]; omega)]; exact h4,
           by rw [hag _ (by dsimp only [pBAcc]; omega)]; exact h5,
           by rw [hag _ (by dsimp only [pBDenom]; omega)]; exact h6,
           by rw [hag _ (by dsimp only [pDenom]; omega)]; exact h7,
           by rw [hag _ (by dsimp only [pScL]; omega)]; exact h8,
           by rw [hag _ (by dsimp only [pScP]; omega)]; exact h9,
           by rw [hag _ (by dsimp only [pScSb]; omega)]; exact h10,
           by rw [hag _ (by dsimp only [pScSp]; omega)]; exact h11,
           by rw [hag _ (by dsimp only [pScT]; omega)]; exact h12,
           by rw [hag _ (by dsimp only [pScM]; omega)]; exact h13,
           by rw [hag _ (by dsimp only [pScDelta]; omega)]; exact h14,
           by rw [hag _ (by dsimp only [pScTauOff]; omega)]; exact h15,
           by rw [hag _ (by dsimp only [pPowL]; omega)]; exact h16,
           by rw [hag _ (by dsimp only [pPowP]; omega)]; exact h17,
           by rw [hag _ (by dsimp only [pCNeg99]; omega)]; exact h18,
           by rw [hag _ (by dsimp only [pCPos1]; omega)]; exact h19,
           by rw [hag _ (by dsimp only [pPowK]; omega)]; exact h20,
           by rw [hag _ (by dsimp only [pPow2LK1]; omega)]; exact h21,
           by rw [hag _ (by dsimp only [pOutBase]; omega)]; exact h22,
           by rw [hag _ (by dsimp only [pBaseBonds]; omega)]; exact h23,
           by rw [hag _ (by dsimp only [pBaseH]; omega)]; exact h24,
           by rw [hag _ (by dsimp only [pBaseW]; omega)]; exact h25,
           by rw [hag _ (by dsimp only [pBaseOut]; omega)]; exact h26,
           by rw [hag _ (by dsimp only [pBaseT1]; omega)]; exact h27,
           by rw [hag _ (by dsimp only [pBaseT2]; omega)]; exact h28⟩
  -- `forLoop` over `j = 0 .. numJobs - 1`:
  let Inv : ℕ → RAMState 80 → Prop := fun j u =>
    u.Bounded B M ∧
    u.regs rDR_Idx = j ∧ u.regs rDR_Lim = numJobs ∧
    u.regs rDR_Cond = (if j < numJobs then 1 else 0) ∧
    u.regs rDR_Par = bp ∧
    (∃ pos, decodeJobsAux arr j 0 = some (jobs.take j, pos) ∧ u.regs rDR_Cur = 11 + pos) ∧
    DRAccAt u.mem bp (evalJobsFold sc k_cut (jobs.take j)) ∧
    (∀ addr < bp + 41, memRead u.mem addr = memRead s.mem addr) ∧
    u.inp = s.inp ∧ u.out = s.out
  have hloop := forLoop_execIn rDR_Idx rDR_Lim rDR_Cond (by decide) (by decide) (by decide)
    progDR_runOneJob numJobs step1 B M (by omega) (bitsLen_of_lt (by omega)) Inv
    (fun j hj u hu => by
      obtain ⟨ubd, uI, uL, uC, uPar, ⟨pos, hdec_j, uCur⟩, uAcc, uAg, uIn, uOu⟩ := hu
      refine ⟨ubd, uI, uL, by simp [uC, hj], ?_⟩
      have hj_len : j < jobs.length := by omega
      obtain ⟨pos', pos1, hdec_j', hdec_1, hpos1_eq, hpos1_le, hTag, hAux, hP, hNS, hDecS⟩ :=
        decodeJobsAux_split_at hdec0 hj_len
      have hpos_eq : pos = pos' := by
        rw [hdec_j] at hdec_j'; simp only [Option.some.injEq, Prod.mk.injEq] at hdec_j'; exact hdec_j'.2
      subst hpos_eq
      set jb := jobs[j]'hj_len
      have hjb_val : ValidJob L h k_cut bJobs jb := hValid jb (List.getElem_mem hj_len)
      have hacc_bds := evalJobsFold_prefix_natAbs_bounds (B_acc := dwParamBAcc c_B c_B0 N aZ bZ)
        (g_inv := g_inv) hValid j (by omega)
      have hstepB :
          drTotalMem bp numPts maxQ maxWt +
            4 * (D_max * ((3 * V + D_max * V * V) * (3 * V + D_max * V * V))) +
            4 * (j + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) +
            2 * 2 ^ k_cut + 2 * bJobs + 256 < 2 ^ B := by
        have hjl : 4 * (j + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) ≤
            4 * (L_in + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
        omega
      obtain ⟨u', hu', bu', h'par, h'cur, h'idx, h'lim, _, h'acc, h'ag, h'in, h'ou⟩ :=
        progDR_runOneJob_execIn k_cut c_B c_B0 c_den c_den0 g_inv (L_in := L_in) (bJobs := bJobs)
          (k_idx := j) ubd hB hlen_eq hlen_L
          (fun idx hidx => by rw [uAg idx (by omega)]; exact hMemIn idx hidx)
          uPar uCur (hSched_of_ag u.mem uAg) uAcc hjb_val hpos1_eq (by rw [harr_len] at hpos1_le; exact hpos1_le)
          hTag hAux hP hNS hDecS hM_val hacc_bds.1 hacc_bds.2.2.2 hstepB
      have htake_succ : jobs.take (j + 1) = jobs.take j ++ [jb] := List.take_succ_eq_append_getElem hj_len
      have hdec_next : decodeJobsAux arr (j + 1) 0 = some (jobs.take (j + 1), pos1) := by
        rw [decodeJobsAux_add arr j 1 0, hdec_j, htake_succ]; simp [hdec_1]
      have hfold_next : evalJobsFold sc k_cut (jobs.take (j + 1)) =
          stepJobAcc sc k_cut (evalJobsFold sc k_cut (jobs.take j)) jb := by
        unfold evalJobsFold; rw [htake_succ, List.foldl_append]; rfl
      have hj1B : (bitsOfNat (j + 1)).length ≤ B := bitsLen_of_lt (by omega)
      have hiteJ : (bitsOfNat (if j + 1 < numJobs then 1 else 0)).length ≤ B := by
        split_ifs <;> exact bitsLen_of_lt (by omega)
      refine ⟨u', hu', bu', by rw [h'idx, uI], by rw [h'lim, uL],
        ((bu'.setReg h1B).setReg hj1B).setReg hiteJ,
        by simp [RAMState.setReg, Fin.ext_iff],
        by simp [RAMState.setReg, Fin.ext_iff, h'lim, uL],
        by simp [RAMState.setReg],
        by simp only [RAMState.setReg,
             Function.update_of_ne (by decide : rDR_Par ≠ rDR_Cond),
             Function.update_of_ne (by decide : rDR_Par ≠ rDR_Idx)]; exact h'par,
        ⟨pos1, hdec_next, by simp [RAMState.setReg, Fin.ext_iff, h'cur]⟩,
        by rw [hfold_next]; exact h'acc,
        fun addr hlt => by change memRead u'.mem addr = _; rw [h'ag addr hlt, uAg addr hlt],
        h'in.trans uIn, h'ou.trans uOu⟩)
    (fun u hu => ⟨hu.1, by simp [hu.2.2.2.1]⟩)
    bs6 (by simp [s6, RAMState.setReg, Fin.ext_iff, h5lim'])
    (by
      have hite0 : (bitsOfNat (if 0 < numJobs then 1 else 0)).length ≤ B := by
        split_ifs <;> exact bitsLen_of_lt (by omega)
      refine ⟨(bs6.setReg h0B).setReg hite0,
        by simp [RAMState.setReg, Fin.ext_iff],
        by simp [s6, RAMState.setReg, Fin.ext_iff, h5lim'],
        by simp [RAMState.setReg],
        by simp [s6, RAMState.setReg, Fin.ext_iff, h5o rDR_Par (by decide) (by decide), h4_par],
        ⟨0, by simp [decodeJobsAux], by simp [s6, RAMState.setReg, Fin.ext_iff]⟩,
        by change DRAccAt s5.mem bp (0, 0, 0, 0); rw [h5m]; exact h4_acc0,
        fun addr hlt => by change memRead s5.mem addr = memRead s.mem addr; rw [h5m, h4_lt41 addr hlt],
        by change s5.inp = s.inp; rw [h5i, h4i, h3i, h2i, h1i]; rfl,
        by change s5.out = s.out; rw [h5ou, h4ou, h3ou, h2ou, h1ou]; rfl⟩)
  obtain ⟨uEnd, ⟨buEnd, _, _, _, hEpar, _, hEacc, hEag, hEin, hEou⟩, huEnd⟩ := hloop
  rw [← hjobs_len, List.take_length] at hEacc
  have hsteps : 1 + (3 + (3 + (3 + (3 + (3 + (1 + (numJobs * (step1 + 4) + 3))))))) ≤ L_in * (step1 + 4) + 30 := by
    have : numJobs * (step1 + 4) ≤ L_in * (step1 + 4) := Nat.mul_le_mul_right _ hnj_L
    omega
  exact ⟨uEnd, (hs0.seq (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq huEnd))))))).mono hsteps le_rfl le_rfl,
    buEnd, hEpar, hEacc, hEag, hEin, hEou⟩

/-! ## Section 3: Final Threshold Arithmetic, Rounding & Payload Serialization (`progDR_finalizeOutput`) -/

-- Dedicated registers in `30..52` (all `≥ 28`, `< 66`, pairwise distinct, disjoint from `rDR_Par..rDR_T4`).
abbrev rF_S       : Fin 80 := 30
abbrev rF_Sp2     : Fin 80 := 31
abbrev rF_S2      : Fin 80 := 32
abbrev rF_PowK2   : Fin 80 := 33
abbrev rF_Dtot    : Fin 80 := 34
abbrev rF_Nz0     : Fin 80 := 35
abbrev rF_NF      : Fin 80 := 36
abbrev rF_NJ      : Fin 80 := 37
abbrev rF_NLam    : Fin 80 := 38
abbrev rF_Nzp     : Fin 80 := 39
abbrev rF_Na      : Fin 80 := 40
abbrev rF_Nb      : Fin 80 := 41
abbrev rF_ASign   : Fin 80 := 42
abbrev rF_ANum    : Fin 80 := 43
abbrev rF_BSign   : Fin 80 := 44
abbrev rF_BNum    : Fin 80 := 45
abbrev rF_Denom   : Fin 80 := 46
abbrev rF_BFinal  : Fin 80 := 47
abbrev rF_OutBase : Fin 80 := 48
abbrev rF_NumPts  : Fin 80 := 49
abbrev rF_PtsSrc  : Fin 80 := 50
abbrev rF_PtsDst  : Fin 80 := 51
abbrev rF_BIn     : Fin 80 := 52

/-- Canonicalize `r` from `n` to `encInt (zDec n) = if n = 1 then 0 else n` (5 steps, memory untouched). -/
def progDR_canonZ (r : Fin 80) : RAMProg 80 :=
  seqList [.setConst rDR_T3 1, .eq r rDR_T3 rDR_T4, .ifNz rDR_T4 (.setConst r 0) .skip]

private theorem progDR_canonZ_execIn (r : Fin 80) (hr3 : r ≠ rDR_T3) (hr4 : r ≠ rDR_T4)
    {n B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B) (hr : s.regs r = n) :
    ∃ s' : RAMState 80,
      (progDR_canonZ r).ExecIn s s' 5 B M ∧
      s'.Bounded B M ∧
      s'.regs r = encInt (zDec n) ∧
      (∀ x : Fin 80, x ≠ r → x ≠ rDR_T3 → x ≠ rDR_T4 → s'.regs x = s.regs x) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hB; omega)
  have h0B : (bitsOfNat 0).length ≤ B := by simp [bitsOfNat]
  let s1 := s.setReg rDR_T3 1
  have hs1 : (RAMProg.setConst rDR_T3 1).ExecIn s s1 1 B M := execIn_setConst hs_bd h1B
  have bs1 : s1.Bounded B M := hs_bd.setReg h1B
  by_cases hn1 : n = 1
  · let s2 := s1.setReg rDR_T4 1
    have hs2 : (RAMProg.eq r rDR_T3 rDR_T4).ExecIn s1 s2 1 B M := by
      have h1r : s1.regs r = 1 := by simp [s1, RAMState.setReg, Function.update_of_ne hr3, hr, hn1]
      have h13 : s1.regs rDR_T3 = 1 := by simp [s1, RAMState.setReg]
      simpa [s2, h1r, h13] using execIn_eq (a := r) (b := rDR_T3) (dst := rDR_T4) bs1 (by omega)
    have bs2 : s2.Bounded B M := bs1.setReg h1B
    let s3 := s2.setReg r 0
    have hs3 : (RAMProg.setConst r 0).ExecIn s2 s3 1 B M := execIn_setConst bs2 h0B
    have hif := execIn_ifNz_true (cond := rDR_T4) (els := .skip) (by simp [s2, RAMState.setReg]) hs3
    refine ⟨s3, (hs1.seq (hs2.seq hif)).mono (by omega) le_rfl le_rfl, bs2.setReg h0B,
      by simp [s3, RAMState.setReg, encInt_zDec, hn1],
      fun x hx1 hx2 hx3 => by
        simp [s3, s2, s1, RAMState.setReg, Function.update_of_ne hx1, Function.update_of_ne hx3, Function.update_of_ne hx2],
      rfl, rfl, rfl⟩
  · let s2 := s1.setReg rDR_T4 0
    have hs2 : (RAMProg.eq r rDR_T3 rDR_T4).ExecIn s1 s2 1 B M := by
      have h1r : s1.regs r = n := by simp [s1, RAMState.setReg, Function.update_of_ne hr3, hr]
      have h13 : s1.regs rDR_T3 = 1 := by simp [s1, RAMState.setReg]
      simpa [s2, h1r, h13, hn1] using execIn_eq (a := r) (b := rDR_T3) (dst := rDR_T4) bs1 (by omega)
    have bs2 : s2.Bounded B M := bs1.setReg h0B
    have hif := execIn_ifNz_false (cond := rDR_T4) (thn := .setConst r 0) (by simp [s2, RAMState.setReg]) (execIn_skip bs2)
    refine ⟨s2, (hs1.seq (hs2.seq hif)).mono (by omega) le_rfl le_rfl, bs2,
      by simp [s2, s1, RAMState.setReg, Function.update_of_ne hr4, Function.update_of_ne hr3, hr, encInt_zDec, hn1],
      fun x _ hx2 hx3 => by simp [s2, s1, RAMState.setReg, Function.update_of_ne hx3, Function.update_of_ne hx2],
      rfl, rfl, rfl⟩

/-- Pure magnitude bounds for all intermediate numerators of `dwRunStageRaw`. -/
private lemma fin_numerators_bounds {nS q L h k_cut B_acc g_inv bJobs aZ bZ : ℕ}
    {jobs : List DWJob} (hq : 1 ≤ q) (hvalid : ∀ j ∈ jobs, ValidJob L h k_cut bJobs j) :
    let sc := dwSchedule L h k_cut B_acc g_inv
    let acc := evalJobsFold sc k_cut jobs
    let s := 6 * q - 5
    let D_tot : ℕ := 108 * s * s * 2 ^ (2 * sc.L_prec + k_cut + 2)
    let N_z0 : ℤ := 216 * (s : ℤ) * (s : ℤ) * acc.2.2.2
    let N_F : ℤ := 27 * (s : ℤ) * (s : ℤ) * (2 : ℤ) ^ (k_cut + 2) * acc.1
    let N_J : ℤ := 9 * (s : ℤ) * ((s : ℤ) + 2) * (nS : ℤ) * (2 : ℤ) ^ (k_cut + 2) * acc.2.1
    let N_Lam : ℤ := ((s : ℤ) + 2) * ((s : ℤ) + 2) * (2 : ℤ) ^ (k_cut + 2) * acc.2.2.1
    let D_max := 2 ^ dwMaxQubits L h k_cut
    let P_u := 4 * D_max * D_max * sc.M_nat + 200 * dwMaxQubits L h k_cut + 4 * sc.M_nat
    let K_pol := P_u * (jobs.length * (1 + bJobs) + nS + max aZ bZ + 2)
    1 ≤ D_tot ∧ 1 ≤ K_pol ∧
    N_z0.natAbs ≤ D_tot * K_pol ∧ N_F.natAbs ≤ D_tot * K_pol ∧
    N_J.natAbs ≤ D_tot * K_pol ∧ N_Lam.natAbs ≤ D_tot * K_pol ∧
    (N_z0 - N_F).natAbs ≤ D_tot * K_pol ∧ (N_z0 - N_F - N_J).natAbs ≤ D_tot * K_pol ∧
    (N_Lam * (zDec aZ + 1)).natAbs ≤ D_tot * K_pol ∧
    (N_Lam * (zDec bZ - 1)).natAbs ≤ D_tot * K_pol ∧
    (N_z0 - N_F - N_J + N_Lam * (zDec aZ + 1)).natAbs ≤ D_tot * K_pol ∧
    (N_z0 - N_F - N_J + N_Lam * (zDec bZ - 1)).natAbs ≤ D_tot * K_pol ∧
    432 * s * s ≤ 4 * D_tot ∧
    54 * s * s * 2 ^ (k_cut + 2) ≤ D_tot ∧
    18 * s * (s + 2) * nS * 2 ^ (k_cut + 2) ≤ D_tot * K_pol ∧
    2 * (s + 2) * (s + 2) * 2 ^ (k_cut + 2) ≤ D_tot := by
  intro sc acc s D_tot N_z0 N_F N_J N_Lam D_max P_u K_pol
  have hs1 : 1 ≤ s := by dsimp only [s]; omega
  have hs2 : s + 2 ≤ 3 * s := by omega
  have hacc := evalJobsFold_prefix_natAbs_bounds (B_acc := B_acc) (g_inv := g_inv) hvalid jobs.length le_rfl
  rw [List.take_length] at hacc
  set U := 2 ^ (2 * sc.L_prec + k_cut + 2)
  have hU1 : 1 ≤ U := Nat.one_le_two_pow
  have hD_eq : D_tot = 108 * (s * s) * U := by dsimp only [D_tot, U]; ring
  have hD1 : 1 ≤ D_tot := by
    rw [hD_eq]; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos hs1 hs1)) hU1
  have hPu1 : 1 ≤ P_u := by
    have : 2 ≤ sc.M_nat := le_max_left _ _; dsimp only [P_u]; omega
  have hK1 : 1 ≤ K_pol := by
    have : 1 ≤ jobs.length * (1 + bJobs) + nS + max aZ bZ + 2 := by omega
    exact Nat.mul_pos hPu1 this
  have hpow_half : 2 * 2 ^ (2 * sc.L_prec + k_cut + 1) = U := by
    dsimp only [U]; rw [pow_succ]; ring
  have hpow_split : 2 ^ (k_cut + 2) * 2 ^ (2 * sc.L_prec) = U := by
    dsimp only [U]; rw [← pow_add]; congr 1; omega
  have hpowK_le_U : 2 ^ (k_cut + 2) ≤ U := Nat.pow_le_pow_right (by decide) (by omega)
  have hNz0 : N_z0.natAbs ≤ D_tot * (jobs.length * P_u) := by
    dsimp only [N_z0]; rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, hD_eq]
    change 216 * s * s * acc.2.2.2.natAbs ≤ _
    calc 216 * s * s * acc.2.2.2.natAbs
        ≤ 216 * s * s * (jobs.length * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1)) := Nat.mul_le_mul_left _ hacc.2.2.2
      _ = 108 * (s * s) * (2 * 2 ^ (2 * sc.L_prec + k_cut + 1)) * (jobs.length * P_u) := by ring
      _ = 108 * (s * s) * U * (jobs.length * P_u) := by rw [hpow_half]
  have hNF : N_F.natAbs ≤ D_tot * (jobs.length * bJobs * P_u) := by
    dsimp only [N_F]
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow, hD_eq]
    change 27 * s * s * 2 ^ (k_cut + 2) * acc.1.natAbs ≤ _
    calc 27 * s * s * 2 ^ (k_cut + 2) * acc.1.natAbs
        ≤ 27 * s * s * 2 ^ (k_cut + 2) * (jobs.length * bJobs * P_u * 2 ^ (2 * sc.L_prec)) := Nat.mul_le_mul_left _ hacc.1
      _ = 27 * (s * s) * (2 ^ (k_cut + 2) * 2 ^ (2 * sc.L_prec)) * (jobs.length * bJobs * P_u) := by ring
      _ = 27 * (s * s) * U * (jobs.length * bJobs * P_u) := by rw [hpow_split]
      _ ≤ 108 * (s * s) * U * (jobs.length * bJobs * P_u) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have hssJ : 9 * s * (s + 2) ≤ 108 * (s * s) := by
    have h1 : s * (s + 2) ≤ 3 * (s * s) := by
      calc s * (s + 2) ≤ s * (3 * s) := Nat.mul_le_mul_left s hs2
        _ = 3 * (s * s) := by ring
    calc 9 * s * (s + 2) = 9 * (s * (s + 2)) := by ring
      _ ≤ 9 * (3 * (s * s)) := Nat.mul_le_mul_left 9 h1
      _ ≤ 108 * (s * s) := by omega
  have hNJ : N_J.natAbs ≤ D_tot * (nS * P_u) := by
    dsimp only [N_J]
    have hsp2 : ((s : ℤ) + 2).natAbs = s + 2 := by exact_mod_cast Int.natAbs_natCast (s + 2)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
        Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_pow, hsp2, hD_eq]
    change 9 * s * (s + 2) * nS * 2 ^ (k_cut + 2) * acc.2.1.natAbs ≤ _
    calc 9 * s * (s + 2) * nS * 2 ^ (k_cut + 2) * acc.2.1.natAbs
        ≤ 108 * (s * s) * nS * 2 ^ (k_cut + 2) * (P_u * 2 ^ (2 * sc.L_prec)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hssJ)) hacc.2.1
      _ = 108 * (s * s) * (2 ^ (k_cut + 2) * 2 ^ (2 * sc.L_prec)) * (nS * P_u) := by ring
      _ = 108 * (s * s) * U * (nS * P_u) := by rw [hpow_split]
  have hssL : (s + 2) * (s + 2) ≤ 54 * (s * s) := by
    have : (s + 2) * (s + 2) ≤ (3 * s) * (3 * s) := Nat.mul_le_mul hs2 hs2
    have : (3 * s) * (3 * s) = 9 * (s * s) := by ring
    omega
  have hNLam : N_Lam.natAbs ≤ D_tot * P_u := by
    dsimp only [N_Lam]
    have hsp2 : ((s : ℤ) + 2).natAbs = s + 2 := by exact_mod_cast Int.natAbs_natCast (s + 2)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, hsp2, hD_eq]
    change (s + 2) * (s + 2) * 2 ^ (k_cut + 2) * acc.2.2.1.natAbs ≤ _
    calc (s + 2) * (s + 2) * 2 ^ (k_cut + 2) * acc.2.2.1.natAbs
        ≤ 108 * (s * s) * 2 ^ (k_cut + 2) * (P_u * 2 ^ (2 * sc.L_prec)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hacc.2.2.1
      _ = 108 * (s * s) * (2 ^ (k_cut + 2) * 2 ^ (2 * sc.L_prec)) * P_u := by ring
      _ = 108 * (s * s) * U * P_u := by rw [hpow_split]
  have hz_le : ∀ z : ℕ, (zDec z).natAbs ≤ z := fun z => by unfold zDec; split_ifs <;> simp <;> omega
  have hα1 : (zDec aZ + 1).natAbs ≤ max aZ bZ + 2 := by have := Int.natAbs_add_le (zDec aZ) 1; have := hz_le aZ; omega
  have hβ1 : (zDec bZ - 1).natAbs ≤ max aZ bZ + 2 := by have := Int.natAbs_sub_le (zDec bZ) 1; have := hz_le bZ; omega
  have hNa1 : (N_Lam * (zDec aZ + 1)).natAbs ≤ D_tot * (P_u * (max aZ bZ + 2)) := by
    rw [Int.natAbs_mul]; calc N_Lam.natAbs * (zDec aZ + 1).natAbs ≤ (D_tot * P_u) * (max aZ bZ + 2) := Nat.mul_le_mul hNLam hα1
      _ = D_tot * (P_u * (max aZ bZ + 2)) := by ring
  have hNb1 : (N_Lam * (zDec bZ - 1)).natAbs ≤ D_tot * (P_u * (max aZ bZ + 2)) := by
    rw [Int.natAbs_mul]; calc N_Lam.natAbs * (zDec bZ - 1).natAbs ≤ (D_tot * P_u) * (max aZ bZ + 2) := Nat.mul_le_mul hNLam hβ1
      _ = D_tot * (P_u * (max aZ bZ + 2)) := by ring
  have hK_split : K_pol = jobs.length * P_u + jobs.length * bJobs * P_u + nS * P_u + P_u * (max aZ bZ + 2) := by
    dsimp only [K_pol]; ring
  have hDK_split : D_tot * K_pol = D_tot * (jobs.length * P_u) + D_tot * (jobs.length * bJobs * P_u) +
      D_tot * (nS * P_u) + D_tot * (P_u * (max aZ bZ + 2)) := by rw [hK_split]; ring
  have hPu_le_K : P_u ≤ K_pol := by rw [hK_split]; have : P_u ≤ P_u * (max aZ bZ + 2) := Nat.le_mul_of_pos_right _ (by omega); omega
  have hsub1 := Int.natAbs_sub_le N_z0 N_F
  have hsub2 := Int.natAbs_sub_le (N_z0 - N_F) N_J
  have haddA := Int.natAbs_add_le (N_z0 - N_F - N_J) (N_Lam * (zDec aZ + 1))
  have haddB := Int.natAbs_add_le (N_z0 - N_F - N_J) (N_Lam * (zDec bZ - 1))
  have hc1 : 432 * s * s ≤ 4 * D_tot := by
    rw [hD_eq]; calc 432 * s * s = 4 * (108 * (s * s)) * 1 := by ring
      _ ≤ 4 * (108 * (s * s)) * U := Nat.mul_le_mul_left _ hU1
      _ = 4 * (108 * (s * s) * U) := by ring
  have hc2 : 54 * s * s * 2 ^ (k_cut + 2) ≤ D_tot := by
    have h54 : 54 * s * s ≤ 108 * (s * s) := by
      have h54eq : 54 * s * s = 54 * (s * s) := by ring
      omega
    rw [hD_eq]
    exact Nat.mul_le_mul h54 hpowK_le_U
  have hc3 : 18 * s * (s + 2) * nS * 2 ^ (k_cut + 2) ≤ D_tot * K_pol := by
    have h1 : 18 * s * (s + 2) ≤ 108 * (s * s) := by
      have h1a : s * (s + 2) ≤ 3 * (s * s) := by
        calc s * (s + 2) ≤ s * (3 * s) := Nat.mul_le_mul_left s hs2
          _ = 3 * (s * s) := by ring
      calc 18 * s * (s + 2) = 18 * (s * (s + 2)) := by ring
        _ ≤ 18 * (3 * (s * s)) := Nat.mul_le_mul_left 18 h1a
        _ ≤ 108 * (s * s) := by omega
    have h2 : nS ≤ K_pol := by
      rw [hK_split]; have : nS ≤ nS * P_u := Nat.le_mul_of_pos_right _ hPu1; omega
    rw [hD_eq]
    calc 18 * s * (s + 2) * nS * 2 ^ (k_cut + 2)
        = (18 * s * (s + 2) * 2 ^ (k_cut + 2)) * nS := by ring
      _ ≤ (108 * (s * s) * U) * K_pol := Nat.mul_le_mul (Nat.mul_le_mul h1 hpowK_le_U) h2
  have hc4 : 2 * (s + 2) * (s + 2) * 2 ^ (k_cut + 2) ≤ D_tot := by
    rw [hD_eq]
    have h1 : 2 * (s + 2) * (s + 2) ≤ 108 * (s * s) := by
      have : 2 * (s + 2) * (s + 2) = 2 * ((s + 2) * (s + 2)) := by ring
      omega
    exact Nat.mul_le_mul h1 hpowK_le_U
  exact ⟨hD1, hK1, by omega, by omega, by omega, le_trans hNLam (Nat.mul_le_mul_left D_tot hPu_le_K),
    by omega, by omega, by omega, by omega, by omega, by omega, hc1, hc2, hc3, hc4⟩

private lemma encInt_ofNat (k : ℕ) : encInt (k : ℤ) = 2 * k := by simp [encInt]

/-- Subprogram 3.1: Compute `s, s+2, s², 2^{k+2}, D_tot, encInt N_z0, encInt N_F` (memory untouched). -/
def progDR_finPart1 : RAMProg 80 :=
  seqList [
    seqList [
      progDR_loadPar pQ rF_S,
      .setConst rDR_T1 6, .mul rDR_T1 rF_S rF_S,
      .setConst rDR_T1 5, .sub rF_S rDR_T1 rF_S,
      .setConst rDR_T1 2, .add rF_S rDR_T1 rF_Sp2,
      .mul rF_S rF_S rF_S2,
      progDR_loadPar pPowK rF_PowK2,
      .setConst rDR_T1 4, .mul rDR_T1 rF_PowK2 rF_PowK2,
      progDR_loadPar pPow2LK1 rDR_T1,
      .setConst rDR_T2 216, .mul rDR_T2 rF_S2 rF_Dtot, .mul rF_Dtot rDR_T1 rF_Dtot
    ],
    seqList [
      .setConst rDR_T1 432, .mul rDR_T1 rF_S2 rDR_T1,
      progDR_loadPar pAccZ0 rDR_T2,
      progDR_zMul rDR_T1 rDR_T2 rF_Nz0,
      .setConst rDR_T1 54, .mul rDR_T1 rF_S2 rDR_T1, .mul rDR_T1 rF_PowK2 rDR_T1,
      progDR_loadPar pAccF rDR_T2,
      progDR_zMul rDR_T1 rDR_T2 rF_NF
    ]
  ]

private theorem progDR_finPart1_execIn {bp q L_prec k_cut B M : ℕ}
    {acc : ℤ × ℤ × ℤ × ℤ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 10 ≤ B) (hq : 1 ≤ q)
    (hPar : s.regs rDR_Par = bp)
    (hQ : memRead s.mem (bp + pQ) = q)
    (hPowK : memRead s.mem (bp + pPowK) = 2 ^ k_cut)
    (hPow2LK1 : memRead s.mem (bp + pPow2LK1) = 2 ^ (2 * L_prec + k_cut + 1))
    (hAcc : DRAccAt s.mem bp acc)
    (hB_val :
      let sv := 6 * q - 5
      let D_tot := 108 * sv * sv * 2 ^ (2 * L_prec + k_cut + 2)
      let N_z0 : ℤ := 216 * (sv : ℤ) * (sv : ℤ) * acc.2.2.2
      let N_F : ℤ := 27 * (sv : ℤ) * (sv : ℤ) * (2 : ℤ) ^ (k_cut + 2) * acc.1
      bp + 48 + 4 * D_tot + 2 * N_z0.natAbs + 2 * N_F.natAbs + 1024 < 2 ^ B) :
    let sv := 6 * q - 5
    let D_tot := 108 * sv * sv * 2 ^ (2 * L_prec + k_cut + 2)
    let N_z0 : ℤ := 216 * (sv : ℤ) * (sv : ℤ) * acc.2.2.2
    let N_F : ℤ := 27 * (sv : ℤ) * (sv : ℤ) * (2 : ℤ) ^ (k_cut + 2) * acc.1
    ∃ s' : RAMState 80,
      progDR_finPart1.ExecIn s s' 90 B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Par = bp ∧
      s'.regs rF_S = sv ∧ s'.regs rF_Sp2 = sv + 2 ∧ s'.regs rF_S2 = sv * sv ∧
      s'.regs rF_PowK2 = 2 ^ (k_cut + 2) ∧ s'.regs rF_Dtot = D_tot ∧
      s'.regs rF_Nz0 = encInt N_z0 ∧ s'.regs rF_NF = encInt N_F ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  intro sv D_tot N_z0 N_F
  change bp + 48 + 4 * D_tot + 2 * N_z0.natAbs + 2 * N_F.natAbs + 1024 < 2 ^ B at hB_val
  have h1024 : 1024 ≤ 2 ^ B := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hB; omega
  have hsv1 : 1 ≤ sv := by dsimp only [sv]; omega
  have h2U_pos : 1 ≤ 2 ^ (2 * L_prec + k_cut + 2) := Nat.one_le_two_pow
  have hD_ge_s2 : 108 * (sv * sv) ≤ D_tot := by
    dsimp only [D_tot]
    calc 108 * (sv * sv) = 108 * sv * sv * 1 := by ring
      _ ≤ 108 * sv * sv * 2 ^ (2 * L_prec + k_cut + 2) := Nat.mul_le_mul_left _ h2U_pos
  have hsv_le_s2 : sv ≤ sv * sv := Nat.le_mul_of_pos_right sv hsv1
  have h6q_lt : 6 * q < 2 ^ B := by
    have : 6 * q = sv + 5 := by dsimp only [sv]; omega
    omega
  have hpowK2_le : 2 ^ (k_cut + 2) ≤ D_tot := by
    have h1 : 2 ^ (k_cut + 2) ≤ 2 ^ (2 * L_prec + k_cut + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 1 ≤ 108 * sv * sv := Nat.mul_pos (Nat.mul_pos (by decide) hsv1) hsv1
    dsimp only [D_tot]
    exact le_trans h1 (Nat.le_mul_of_pos_left _ h2)
  have h54_le : 54 * (sv * sv) * 2 ^ (k_cut + 2) ≤ D_tot := by
    have h1 : 2 ^ (k_cut + 2) ≤ 2 ^ (2 * L_prec + k_cut + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [D_tot]
    calc 54 * (sv * sv) * 2 ^ (k_cut + 2) ≤ 108 * (sv * sv) * 2 ^ (2 * L_prec + k_cut + 2) :=
          Nat.mul_le_mul (by omega) h1
      _ = 108 * sv * sv * 2 ^ (2 * L_prec + k_cut + 2) := by ring
  have hD_eq2 : 216 * (sv * sv) * 2 ^ (2 * L_prec + k_cut + 1) = D_tot := by
    dsimp only [D_tot]; rw [show 2 * L_prec + k_cut + 2 = (2 * L_prec + k_cut + 1) + 1 by omega, pow_succ]; ring
  have h4k_eq : 4 * 2 ^ k_cut = 2 ^ (k_cut + 2) := by rw [pow_add]; ring
  -- Part 1A: `s, s+2, s^2, powK2, D_tot`
  obtain ⟨a1, ha1, ba1, h1S, h1o, h1m, h1i, h1ou⟩ :=
    progDR_loadPar_execIn pQ rF_S (by decide) hs_bd hPar (by dsimp only [pQ]; omega)
  rw [hQ] at h1S
  have hcB : ∀ c ≤ 500, (bitsOfNat c).length ≤ B := fun c hc => bitsLen_of_lt (by omega)
  let a2 := a1.setReg rDR_T1 6
  have ha2 : (RAMProg.setConst rDR_T1 6).ExecIn a1 a2 1 B M := execIn_setConst ba1 (hcB 6 (by decide))
  have ba2 : a2.Bounded B M := ba1.setReg (hcB 6 (by decide))
  let a3 := a2.setReg rF_S (6 * q)
  have ha3 : (RAMProg.mul rDR_T1 rF_S rF_S).ExecIn a2 a3 1 B M := by
    have h2S : a2.regs rF_S = q := by simp [a2, RAMState.setReg, Function.update_of_ne (by decide : rF_S ≠ rDR_T1), h1S]
    have h21 : a2.regs rDR_T1 = 6 := by simp [a2, RAMState.setReg]
    simpa [a3, h2S, h21] using execIn_mul (a := rDR_T1) (b := rF_S) (dst := rF_S) ba2 (by rw [h21, h2S]; exact bitsLen_of_lt h6q_lt)
  have ba3 : a3.Bounded B M := ba2.setReg (bitsLen_of_lt h6q_lt)
  let a4 := a3.setReg rDR_T1 5
  have ha4 : (RAMProg.setConst rDR_T1 5).ExecIn a3 a4 1 B M := execIn_setConst ba3 (hcB 5 (by decide))
  have ba4 : a4.Bounded B M := ba3.setReg (hcB 5 (by decide))
  let a5 := a4.setReg rF_S sv
  have ha5 : (RAMProg.sub rF_S rDR_T1 rF_S).ExecIn a4 a5 1 B M := by
    have h4S : a4.regs rF_S = 6 * q := by simp [a4, a3, RAMState.setReg, Function.update_of_ne (by decide : rF_S ≠ rDR_T1)]
    have h41 : a4.regs rDR_T1 = 5 := by simp [a4, RAMState.setReg]
    simpa [a5, sv, h4S, h41] using execIn_sub (a := rF_S) (b := rDR_T1) (dst := rF_S) ba4
  have ba5 : a5.Bounded B M := ba4.setReg (bitsLen_of_lt (by omega))
  let a6 := a5.setReg rDR_T1 2
  have ha6 : (RAMProg.setConst rDR_T1 2).ExecIn a5 a6 1 B M := execIn_setConst ba5 (hcB 2 (by decide))
  have ba6 : a6.Bounded B M := ba5.setReg (hcB 2 (by decide))
  let a7 := a6.setReg rF_Sp2 (sv + 2)
  have ha7 : (RAMProg.add rF_S rDR_T1 rF_Sp2).ExecIn a6 a7 1 B M := by
    have h6S : a6.regs rF_S = sv := by simp [a6, a5, RAMState.setReg, Function.update_of_ne (by decide : rF_S ≠ rDR_T1)]
    have h61 : a6.regs rDR_T1 = 2 := by simp [a6, RAMState.setReg]
    simpa [a7, h6S, h61] using execIn_add (a := rF_S) (b := rDR_T1) (dst := rF_Sp2) ba6 (by rw [h6S, h61]; exact bitsLen_of_lt (by omega))
  have ba7 : a7.Bounded B M := ba6.setReg (bitsLen_of_lt (by omega))
  let a8 := a7.setReg rF_S2 (sv * sv)
  have ha8 : (RAMProg.mul rF_S rF_S rF_S2).ExecIn a7 a8 1 B M := by
    have h7S : a7.regs rF_S = sv := by
      simp [a7, a6, a5, RAMState.setReg, Function.update_of_ne (by decide : rF_S ≠ rF_Sp2),
            Function.update_of_ne (by decide : rF_S ≠ rDR_T1)]
    simpa [a8, h7S] using execIn_mul (a := rF_S) (b := rF_S) (dst := rF_S2) ba7 (by rw [h7S]; exact bitsLen_of_lt (by omega))
  have ba8 : a8.Bounded B M := ba7.setReg (bitsLen_of_lt (by omega))
  have ha8_par : a8.regs rDR_Par = bp := by
    simp only [a8, a7, a6, a5, a4, a3, a2, RAMState.setReg,
      Function.update_of_ne (by decide : rDR_Par ≠ rF_S2), Function.update_of_ne (by decide : rDR_Par ≠ rF_Sp2),
      Function.update_of_ne (by decide : rDR_Par ≠ rDR_T1), Function.update_of_ne (by decide : rDR_Par ≠ rF_S)]
    rw [h1o rDR_Par (by decide) (by decide), hPar]
  obtain ⟨a9, ha9, ba9, h9v, h9o, h9m, h9i, h9ou⟩ :=
    progDR_loadPar_execIn pPowK rF_PowK2 (by decide) ba8 ha8_par (by dsimp only [pPowK]; omega)
  have h9v' : a9.regs rF_PowK2 = 2 ^ k_cut := by rw [h9v]; change memRead a1.mem _ = _; rw [h1m, hPowK]
  let a10 := a9.setReg rDR_T1 4
  have ha10 : (RAMProg.setConst rDR_T1 4).ExecIn a9 a10 1 B M := execIn_setConst ba9 (hcB 4 (by decide))
  have ba10 : a10.Bounded B M := ba9.setReg (hcB 4 (by decide))
  let a11 := a10.setReg rF_PowK2 (2 ^ (k_cut + 2))
  have ha11 : (RAMProg.mul rDR_T1 rF_PowK2 rF_PowK2).ExecIn a10 a11 1 B M := by
    have h10k : a10.regs rF_PowK2 = 2 ^ k_cut := by
      simp [a10, RAMState.setReg, Function.update_of_ne (by decide : rF_PowK2 ≠ rDR_T1), h9v']
    have h101 : a10.regs rDR_T1 = 4 := by simp [a10, RAMState.setReg]
    simpa [a11, h10k, h101, h4k_eq] using execIn_mul (a := rDR_T1) (b := rF_PowK2) (dst := rF_PowK2) ba10
      (by rw [h101, h10k, h4k_eq]; exact bitsLen_of_lt (by omega))
  have ba11 : a11.Bounded B M := ba10.setReg (bitsLen_of_lt (by omega))
  have ha11_par : a11.regs rDR_Par = bp := by
    simp only [a11, a10, RAMState.setReg, Function.update_of_ne (by decide : rDR_Par ≠ rF_PowK2),
      Function.update_of_ne (by decide : rDR_Par ≠ rDR_T1)]
    rw [h9o rDR_Par (by decide) (by decide), ha8_par]
  have ha11_S2 : a11.regs rF_S2 = sv * sv := by
    simp only [a11, a10, RAMState.setReg, Function.update_of_ne (by decide : rF_S2 ≠ rF_PowK2),
      Function.update_of_ne (by decide : rF_S2 ≠ rDR_T1)]
    rw [h9o rF_S2 (by decide) (by decide)]; simp [a8, RAMState.setReg]
  obtain ⟨a12, ha12, ba12, h12v, h12o, h12m, h12i, h12ou⟩ :=
    progDR_loadPar_execIn pPow2LK1 rDR_T1 (by decide) ba11 ha11_par (by dsimp only [pPow2LK1]; omega)
  have h12v' : a12.regs rDR_T1 = 2 ^ (2 * L_prec + k_cut + 1) := by
    rw [h12v]; change memRead a9.mem _ = _; rw [h9m]; change memRead a1.mem _ = _; rw [h1m, hPow2LK1]
  let a13 := a12.setReg rDR_T2 216
  have ha13 : (RAMProg.setConst rDR_T2 216).ExecIn a12 a13 1 B M := execIn_setConst ba12 (hcB 216 (by decide))
  have ba13 : a13.Bounded B M := ba12.setReg (hcB 216 (by decide))
  let a14 := a13.setReg rF_Dtot (216 * (sv * sv))
  have ha14 : (RAMProg.mul rDR_T2 rF_S2 rF_Dtot).ExecIn a13 a14 1 B M := by
    have h13S2 : a13.regs rF_S2 = sv * sv := by
      simp only [a13, RAMState.setReg, Function.update_of_ne (by decide : rF_S2 ≠ rDR_T2)]
      rw [h12o rF_S2 (by decide) (by decide), ha11_S2]
    have h132 : a13.regs rDR_T2 = 216 := by simp [a13, RAMState.setReg]
    simpa [a14, h13S2, h132] using execIn_mul (a := rDR_T2) (b := rF_S2) (dst := rF_Dtot) ba13
      (by rw [h132, h13S2]; exact bitsLen_of_lt (by omega))
  have ba14 : a14.Bounded B M := ba13.setReg (bitsLen_of_lt (by omega))
  let a15 := a14.setReg rF_Dtot D_tot
  have ha15 : (RAMProg.mul rF_Dtot rDR_T1 rF_Dtot).ExecIn a14 a15 1 B M := by
    have h14D : a14.regs rF_Dtot = 216 * (sv * sv) := by simp [a14, RAMState.setReg]
    have h141 : a14.regs rDR_T1 = 2 ^ (2 * L_prec + k_cut + 1) := by
      simp only [a14, a13, RAMState.setReg, Function.update_of_ne (by decide : rDR_T1 ≠ rF_Dtot),
        Function.update_of_ne (by decide : rDR_T1 ≠ rDR_T2)]
      exact h12v'
    simpa [a15, h14D, h141, hD_eq2] using execIn_mul (a := rF_Dtot) (b := rDR_T1) (dst := rF_Dtot) ba14
      (by rw [h14D, h141, hD_eq2]; exact bitsLen_of_lt (by omega))
  have ba15 : a15.Bounded B M := ba14.setReg (bitsLen_of_lt (by omega))
  -- Part 1B: `N_z0`
  have ha15_S2 : a15.regs rF_S2 = sv * sv := by
    simp only [a15, a14, a13, RAMState.setReg, Function.update_of_ne (by decide : rF_S2 ≠ rF_Dtot),
      Function.update_of_ne (by decide : rF_S2 ≠ rDR_T2)]
    rw [h12o rF_S2 (by decide) (by decide), ha11_S2]
  have ha15_par : a15.regs rDR_Par = bp := by
    simp only [a15, a14, a13, RAMState.setReg, Function.update_of_ne (by decide : rDR_Par ≠ rF_Dtot),
      Function.update_of_ne (by decide : rDR_Par ≠ rDR_T2)]
    rw [h12o rDR_Par (by decide) (by decide), ha11_par]
  have ha15_m : a15.mem = s.mem := by
    change a12.mem = s.mem; rw [h12m]; change a9.mem = s.mem; rw [h9m]; exact h1m
  let b1 := a15.setReg rDR_T1 432
  have hb1 : (RAMProg.setConst rDR_T1 432).ExecIn a15 b1 1 B M := execIn_setConst ba15 (hcB 432 (by decide))
  have bb1 : b1.Bounded B M := ba15.setReg (hcB 432 (by decide))
  let b2 := b1.setReg rDR_T1 (432 * (sv * sv))
  have hb2 : (RAMProg.mul rDR_T1 rF_S2 rDR_T1).ExecIn b1 b2 1 B M := by
    have h1S2 : b1.regs rF_S2 = sv * sv := by simp [b1, RAMState.setReg, Function.update_of_ne (by decide : rF_S2 ≠ rDR_T1), ha15_S2]
    have h11 : b1.regs rDR_T1 = 432 := by simp [b1, RAMState.setReg]
    simpa [b2, h1S2, h11] using execIn_mul (a := rDR_T1) (b := rF_S2) (dst := rDR_T1) bb1
      (by rw [h11, h1S2]; exact bitsLen_of_lt (by omega))
  have bb2 : b2.Bounded B M := bb1.setReg (bitsLen_of_lt (by omega))
  have hb2_par : b2.regs rDR_Par = bp := by
    simp [b2, b1, RAMState.setReg, Function.update_of_ne (by decide : rDR_Par ≠ rDR_T1), ha15_par]
  obtain ⟨b3, hb3, bb3, h3v, h3o, h3m, h3i, h3ou⟩ :=
    progDR_loadPar_execIn pAccZ0 rDR_T2 (by decide) bb2 hb2_par (by dsimp only [pAccZ0]; omega)
  have h3_T1 : b3.regs rDR_T1 = encInt ((216 * sv * sv : ℕ) : ℤ) := by
    rw [h3o rDR_T1 (by decide) (by decide), encInt_ofNat]
    simp only [b2, RAMState.setReg, Function.update_self]; ring
  have h3_T2 : b3.regs rDR_T2 = encInt acc.2.2.2 := by rw [h3v]; change memRead a15.mem _ = _; rw [ha15_m]; exact hAcc.2.2.2
  have hNz0_eq : ((216 * sv * sv : ℕ) : ℤ) * acc.2.2.2 = N_z0 := by dsimp only [N_z0]; push_cast; ring
  have hNz0_na : ((216 * sv * sv : ℕ) : ℤ).natAbs * acc.2.2.2.natAbs = N_z0.natAbs := by
    rw [← Int.natAbs_mul, hNz0_eq]
  obtain ⟨b4, hb4, bb4, h4v, h4o, h4m, h4i, h4ou⟩ :=
    progDR_zMul_execIn rDR_T1 rDR_T2 rF_Nz0 (by decide) bb3 (by omega) h3_T1 h3_T2 (by rw [hNz0_na]; omega)
  rw [hNz0_eq] at h4v
  -- Part 1C: `N_F`
  have hb4_S2 : b4.regs rF_S2 = sv * sv := by
    rw [h4o rF_S2 (by decide) (by decide), h3o rF_S2 (by decide) (by decide)]
    simp [b2, b1, RAMState.setReg, Function.update_of_ne (by decide : rF_S2 ≠ rDR_T1), ha15_S2]
  have hb4_K2 : b4.regs rF_PowK2 = 2 ^ (k_cut + 2) := by
    rw [h4o rF_PowK2 (by decide) (by decide), h3o rF_PowK2 (by decide) (by decide)]
    simp only [b2, b1, a15, a14, a13, RAMState.setReg,
      Function.update_of_ne (by decide : rF_PowK2 ≠ rDR_T1), Function.update_of_ne (by decide : rF_PowK2 ≠ rF_Dtot),
      Function.update_of_ne (by decide : rF_PowK2 ≠ rDR_T2)]
    rw [h12o rF_PowK2 (by decide) (by decide)]; simp [a11, RAMState.setReg]
  have hb4_par : b4.regs rDR_Par = bp := by
    rw [h4o rDR_Par (by decide) (by decide), h3o rDR_Par (by decide) (by decide), hb2_par]
  have hb4_m : b4.mem = s.mem := by rw [h4m, h3m]; exact ha15_m
  let c1 := b4.setReg rDR_T1 54
  have hc1 : (RAMProg.setConst rDR_T1 54).ExecIn b4 c1 1 B M := execIn_setConst bb4 (hcB 54 (by decide))
  have bc1 : c1.Bounded B M := bb4.setReg (hcB 54 (by decide))
  let c2 := c1.setReg rDR_T1 (54 * (sv * sv))
  have hc2 : (RAMProg.mul rDR_T1 rF_S2 rDR_T1).ExecIn c1 c2 1 B M := by
    have h1S2 : c1.regs rF_S2 = sv * sv := by simp [c1, RAMState.setReg, Function.update_of_ne (by decide : rF_S2 ≠ rDR_T1), hb4_S2]
    have h11 : c1.regs rDR_T1 = 54 := by simp [c1, RAMState.setReg]
    simpa [c2, h1S2, h11] using execIn_mul (a := rDR_T1) (b := rF_S2) (dst := rDR_T1) bc1
      (by rw [h11, h1S2]; exact bitsLen_of_lt (by omega))
  have bc2 : c2.Bounded B M := bc1.setReg (bitsLen_of_lt (by omega))
  let c3 := c2.setReg rDR_T1 (54 * (sv * sv) * 2 ^ (k_cut + 2))
  have hc3 : (RAMProg.mul rDR_T1 rF_PowK2 rDR_T1).ExecIn c2 c3 1 B M := by
    have h2K : c2.regs rF_PowK2 = 2 ^ (k_cut + 2) := by
      simp [c2, c1, RAMState.setReg, Function.update_of_ne (by decide : rF_PowK2 ≠ rDR_T1), hb4_K2]
    have h21 : c2.regs rDR_T1 = 54 * (sv * sv) := by simp [c2, RAMState.setReg]
    simpa [c3, h2K, h21] using execIn_mul (a := rDR_T1) (b := rF_PowK2) (dst := rDR_T1) bc2
      (by rw [h21, h2K]; exact bitsLen_of_lt (by omega))
  have bc3 : c3.Bounded B M := bc2.setReg (bitsLen_of_lt (by omega))
  have hc3_par : c3.regs rDR_Par = bp := by
    simp [c3, c2, c1, RAMState.setReg, Function.update_of_ne (by decide : rDR_Par ≠ rDR_T1), hb4_par]
  obtain ⟨c4, hc4, bc4, h4Fv, h4Fo, h4Fm, h4Fi, h4Fou⟩ :=
    progDR_loadPar_execIn pAccF rDR_T2 (by decide) bc3 hc3_par (by dsimp only [pAccF]; omega)
  have h4F_T1 : c4.regs rDR_T1 = encInt ((27 * sv * sv * 2 ^ (k_cut + 2) : ℕ) : ℤ) := by
    rw [h4Fo rDR_T1 (by decide) (by decide), encInt_ofNat]
    simp only [c3, RAMState.setReg, Function.update_self]; ring
  have h4F_T2 : c4.regs rDR_T2 = encInt acc.1 := by rw [h4Fv]; change memRead b4.mem _ = _; rw [hb4_m]; exact hAcc.1
  have hNF_eq : ((27 * sv * sv * 2 ^ (k_cut + 2) : ℕ) : ℤ) * acc.1 = N_F := by dsimp only [N_F]; push_cast; ring
  have hNF_na : ((27 * sv * sv * 2 ^ (k_cut + 2) : ℕ) : ℤ).natAbs * acc.1.natAbs = N_F.natAbs := by
    rw [← Int.natAbs_mul, hNF_eq]
  obtain ⟨c5, hc5, bc5, h5Fv, h5Fo, h5Fm, h5Fi, h5Fou⟩ :=
    progDR_zMul_execIn rDR_T1 rDR_T2 rF_NF (by decide) bc4 (by omega) h4F_T1 h4F_T2 (by rw [hNF_na]; omega)
  rw [hNF_eq] at h5Fv
  have hA_ex := ha1.seq (ha2.seq (ha3.seq (ha4.seq (ha5.seq (ha6.seq (ha7.seq (ha8.seq
    (ha9.seq (ha10.seq (ha11.seq (ha12.seq (ha13.seq (ha14.seq ha15)))))))))))))
  have hB_ex := hb1.seq (hb2.seq (hb3.seq (hb4.seq (hc1.seq (hc2.seq (hc3.seq (hc4.seq hc5)))))))
  have hpres : ∀ r : Fin 80, r = rDR_Par ∨ r = rF_S ∨ r = rF_Sp2 ∨ r = rF_S2 ∨ r = rF_PowK2 ∨ r = rF_Dtot →
      c5.regs r = a15.regs r := fun r hr => by
    have hneq : 28 ≤ (r : ℕ) ∧ r ≠ rF_NF ∧ r ≠ rDR_T2 ∧ r ≠ rDR_T4 ∧ r ≠ rDR_T1 ∧ r ≠ rF_Nz0 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [h5Fo r hneq.1 hneq.2.1, h4Fo r hneq.2.2.1 hneq.2.2.2.1]
    simp only [c3, c2, c1, RAMState.setReg, Function.update_of_ne hneq.2.2.2.2.1]
    rw [h4o r hneq.1 hneq.2.2.2.2.2, h3o r hneq.2.2.1 hneq.2.2.2.1]
    simp only [b2, b1, RAMState.setReg, Function.update_of_ne hneq.2.2.2.2.1]
  refine ⟨c5, (hA_ex.seq hB_ex).mono (by omega) le_rfl le_rfl, bc5,
    by rw [hpres rDR_Par (Or.inl rfl), ha15_par],
    by rw [hpres rF_S (Or.inr (Or.inl rfl))]
       simp only [a15, a14, a13, RAMState.setReg, Function.update_of_ne (by decide : rF_S ≠ rF_Dtot),
         Function.update_of_ne (by decide : rF_S ≠ rDR_T2)]
       rw [h12o rF_S (by decide) (by decide)]
       simp only [a11, a10, RAMState.setReg, Function.update_of_ne (by decide : rF_S ≠ rF_PowK2),
         Function.update_of_ne (by decide : rF_S ≠ rDR_T1)]
       rw [h9o rF_S (by decide) (by decide)]
       simp [a8, a7, a6, a5, RAMState.setReg, Fin.ext_iff],
    by rw [hpres rF_Sp2 (Or.inr (Or.inr (Or.inl rfl)))]
       simp only [a15, a14, a13, RAMState.setReg, Function.update_of_ne (by decide : rF_Sp2 ≠ rF_Dtot),
         Function.update_of_ne (by decide : rF_Sp2 ≠ rDR_T2)]
       rw [h12o rF_Sp2 (by decide) (by decide)]
       simp only [a11, a10, RAMState.setReg, Function.update_of_ne (by decide : rF_Sp2 ≠ rF_PowK2),
         Function.update_of_ne (by decide : rF_Sp2 ≠ rDR_T1)]
       rw [h9o rF_Sp2 (by decide) (by decide)]
       simp [a8, a7, RAMState.setReg, Fin.ext_iff],
    by rw [hpres rF_S2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ha15_S2],
    by rw [hpres rF_PowK2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]
       simp only [a15, a14, a13, RAMState.setReg, Function.update_of_ne (by decide : rF_PowK2 ≠ rF_Dtot),
         Function.update_of_ne (by decide : rF_PowK2 ≠ rDR_T2)]
       rw [h12o rF_PowK2 (by decide) (by decide)]; simp [a11, RAMState.setReg],
    by rw [hpres rF_Dtot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]; simp [a15, RAMState.setReg],
    by rw [h5Fo rF_Nz0 (by decide) (by decide), h4Fo rF_Nz0 (by decide) (by decide)]
       simp only [c3, c2, c1, RAMState.setReg, Function.update_of_ne (by decide : rF_Nz0 ≠ rDR_T1)]; exact h4v,
    h5Fv,
    by rw [h5Fm, h4Fm]; exact hb4_m,
    by rw [h5Fi, h4Fi]; change b4.inp = s.inp; rw [h4i, h3i]; change a12.inp = s.inp; rw [h12i]; change a9.inp = s.inp; rw [h9i]; exact h1i,
    by rw [h5Fou, h4Fou]; change b4.out = s.out; rw [h4ou, h3ou]; change a12.out = s.out; rw [h12ou]; change a9.out = s.out; rw [h9ou]; exact h1ou⟩

/-- Subprogram 3.2: Compute `encInt N_J, encInt N_Lam, encInt N_z'` (memory untouched). -/
def progDR_finPart2 : RAMProg 80 :=
  seqList [
    seqList [
      progDR_loadPar pNS rDR_T1,
      .setConst rDR_T2 18,
      .mul rDR_T1 rDR_T2 rDR_T1,
      .mul rDR_T1 rF_S rDR_T1,
      .mul rDR_T1 rF_Sp2 rDR_T1,
      .mul rDR_T1 rF_PowK2 rDR_T1,
      progDR_loadPar pAccJ rDR_T2,
      progDR_zMul rDR_T1 rDR_T2 rF_NJ
    ],
    seqList [
      .setConst rDR_T1 2,
      .mul rDR_T1 rF_Sp2 rDR_T1,
      .mul rDR_T1 rF_Sp2 rDR_T1,
      .mul rDR_T1 rF_PowK2 rDR_T1,
      progDR_loadPar pAccW rDR_T2,
      progDR_zMul rDR_T1 rDR_T2 rF_NLam,
      progDR_zSub rF_Nz0 rF_NF rF_Nzp,
      progDR_zSub rF_Nzp rF_NJ rF_Nzp
    ]
  ]

private theorem progDR_finPart2_execIn {bp nS sv k_cut B M : ℕ}
    {N_z0 N_F : ℤ} {acc : ℤ × ℤ × ℤ × ℤ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 8 ≤ B) (hPar : s.regs rDR_Par = bp)
    (hNS : memRead s.mem (bp + pNS) = nS)
    (hAcc : DRAccAt s.mem bp acc)
    (hS : s.regs rF_S = sv) (hSp2 : s.regs rF_Sp2 = sv + 2)
    (hPK2 : s.regs rF_PowK2 = 2 ^ (k_cut + 2))
    (hNz0 : s.regs rF_Nz0 = encInt N_z0) (hNF : s.regs rF_NF = encInt N_F)
    (h1 : 1 ≤ sv)
    (hB_val :
      let N_J : ℤ := 9 * (sv : ℤ) * ((sv : ℤ) + 2) * (nS : ℤ) * (2 : ℤ) ^ (k_cut + 2) * acc.2.1
      let N_Lam : ℤ := ((sv : ℤ) + 2) * ((sv : ℤ) + 2) * (2 : ℤ) ^ (k_cut + 2) * acc.2.2.1
      bp + 48 + 18 * sv * (sv + 2) * nS * 2 ^ (k_cut + 2) + 2 * (sv + 2) * (sv + 2) * 2 ^ (k_cut + 2) +
        18 * nS * sv * (sv + 2) +
        2 * (N_z0.natAbs + N_F.natAbs + N_J.natAbs + N_Lam.natAbs + (N_z0 - N_F).natAbs) + 256 < 2 ^ B) :
    let N_J : ℤ := 9 * (sv : ℤ) * ((sv : ℤ) + 2) * (nS : ℤ) * (2 : ℤ) ^ (k_cut + 2) * acc.2.1
    let N_Lam : ℤ := ((sv : ℤ) + 2) * ((sv : ℤ) + 2) * (2 : ℤ) ^ (k_cut + 2) * acc.2.2.1
    let N_z' : ℤ := N_z0 - N_F - N_J
    ∃ s' : RAMState 80,
      progDR_finPart2.ExecIn s s' 125 B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Par = bp ∧
      s'.regs rF_Dtot = s.regs rF_Dtot ∧
      s'.regs rF_NLam = encInt N_Lam ∧
      s'.regs rF_Nzp = encInt N_z' ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  intro N_J N_Lam N_z'
  change bp + 48 + 18 * sv * (sv + 2) * nS * 2 ^ (k_cut + 2) + 2 * (sv + 2) * (sv + 2) * 2 ^ (k_cut + 2) +
    18 * nS * sv * (sv + 2) +
    2 * (N_z0.natAbs + N_F.natAbs + N_J.natAbs + N_Lam.natAbs + (N_z0 - N_F).natAbs) + 256 < 2 ^ B at hB_val
  have h256 : 256 ≤ 2 ^ B := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hB; omega
  have h2k_pos : 1 ≤ 2 ^ (k_cut + 2) := Nat.one_le_two_pow
  have hsp2_pos : 1 ≤ sv + 2 := by omega
  have h18_1 : nS * 18 ≤ 18 * nS * sv * (sv + 2) := by
    have : 1 ≤ sv * (sv + 2) := Nat.mul_pos h1 hsp2_pos
    calc nS * 18 = 18 * nS * 1 := by ring
      _ ≤ 18 * nS * (sv * (sv + 2)) := Nat.mul_le_mul_left _ this
      _ = 18 * nS * sv * (sv + 2) := by ring
  have h18_2 : nS * 18 * sv ≤ 18 * nS * sv * (sv + 2) := by
    calc nS * 18 * sv = 18 * nS * sv * 1 := by ring
      _ ≤ 18 * nS * sv * (sv + 2) := Nat.mul_le_mul_left _ hsp2_pos
  have h18_3 : nS * 18 * sv * (sv + 2) * 2 ^ (k_cut + 2) = 18 * sv * (sv + 2) * nS * 2 ^ (k_cut + 2) := by ring
  have h2sp_1 : 2 * (sv + 2) ≤ 2 * (sv + 2) * (sv + 2) * 2 ^ (k_cut + 2) := by
    have : 1 ≤ (sv + 2) * 2 ^ (k_cut + 2) := Nat.mul_pos hsp2_pos h2k_pos
    calc 2 * (sv + 2) = 2 * (sv + 2) * 1 := by ring
      _ ≤ 2 * (sv + 2) * ((sv + 2) * 2 ^ (k_cut + 2)) := Nat.mul_le_mul_left _ this
      _ = 2 * (sv + 2) * (sv + 2) * 2 ^ (k_cut + 2) := by ring
  have h2sp_2 : 2 * (sv + 2) * (sv + 2) ≤ 2 * (sv + 2) * (sv + 2) * 2 ^ (k_cut + 2) :=
    Nat.le_mul_of_pos_right _ h2k_pos
  -- Part 2A: `N_J`
  obtain ⟨a1, ha1, ba1, h1NS, h1o, h1m, h1i, h1ou⟩ :=
    progDR_loadPar_execIn pNS rDR_T1 (by decide) hs_bd hPar (by dsimp only [pNS]; omega)
  rw [hNS] at h1NS
  let a2 := a1.setReg rDR_T2 18
  have ha2 : (RAMProg.setConst rDR_T2 18).ExecIn a1 a2 1 B M := execIn_setConst ba1 (bitsLen_of_lt (by omega))
  have ba2 : a2.Bounded B M := ba1.setReg (bitsLen_of_lt (by omega))
  let a3 := a2.setReg rDR_T1 (nS * 18)
  have ha3 : (RAMProg.mul rDR_T1 rDR_T2 rDR_T1).ExecIn a2 a3 1 B M := by
    have h21 : a2.regs rDR_T1 = nS := by simp [a2, RAMState.setReg, Function.update_of_ne (by decide : rDR_T1 ≠ rDR_T2), h1NS]
    have h22 : a2.regs rDR_T2 = 18 := by simp [a2, RAMState.setReg]
    simpa [a3, h21, h22] using execIn_mul (a := rDR_T1) (b := rDR_T2) (dst := rDR_T1) ba2 (by rw [h21, h22]; exact bitsLen_of_lt (by omega))
  have ba3 : a3.Bounded B M := ba2.setReg (bitsLen_of_lt (by omega))
  let a4 := a3.setReg rDR_T1 (nS * 18 * sv)
  have ha4 : (RAMProg.mul rDR_T1 rF_S rDR_T1).ExecIn a3 a4 1 B M := by
    have h3S : a3.regs rF_S = sv := by
      simp only [a3, a2, RAMState.setReg, Function.update_of_ne (by decide : rF_S ≠ rDR_T1),
        Function.update_of_ne (by decide : rF_S ≠ rDR_T2)]
      rw [h1o rF_S (by decide) (by decide), hS]
    have h31 : a3.regs rDR_T1 = nS * 18 := by simp [a3, RAMState.setReg]
    simpa [a4, h3S, h31] using execIn_mul (a := rDR_T1) (b := rF_S) (dst := rDR_T1) ba3 (by rw [h31, h3S]; exact bitsLen_of_lt (by omega))
  have ba4 : a4.Bounded B M := ba3.setReg (bitsLen_of_lt (by omega))
  let a5 := a4.setReg rDR_T1 (nS * 18 * sv * (sv + 2))
  have ha5 : (RAMProg.mul rDR_T1 rF_Sp2 rDR_T1).ExecIn a4 a5 1 B M := by
    have h4Sp : a4.regs rF_Sp2 = sv + 2 := by
      simp only [a4, a3, a2, RAMState.setReg, Function.update_of_ne (by decide : rF_Sp2 ≠ rDR_T1),
        Function.update_of_ne (by decide : rF_Sp2 ≠ rDR_T2)]
      rw [h1o rF_Sp2 (by decide) (by decide), hSp2]
    have h41 : a4.regs rDR_T1 = nS * 18 * sv := by simp [a4, RAMState.setReg]
    simpa [a5, h4Sp, h41] using execIn_mul (a := rDR_T1) (b := rF_Sp2) (dst := rDR_T1) ba4
      (by rw [h41, h4Sp]; exact bitsLen_of_lt (by have hmul : nS * 18 * sv * (sv + 2) = 18 * nS * sv * (sv + 2) := (by ring); omega))
  have ba5 : a5.Bounded B M := ba4.setReg (bitsLen_of_lt (by have hmul : nS * 18 * sv * (sv + 2) = 18 * nS * sv * (sv + 2) := (by ring); omega))
  let a6 := a5.setReg rDR_T1 (18 * sv * (sv + 2) * nS * 2 ^ (k_cut + 2))
  have ha6 : (RAMProg.mul rDR_T1 rF_PowK2 rDR_T1).ExecIn a5 a6 1 B M := by
    have h5K : a5.regs rF_PowK2 = 2 ^ (k_cut + 2) := by
      simp only [a5, a4, a3, a2, RAMState.setReg, Function.update_of_ne (by decide : rF_PowK2 ≠ rDR_T1),
        Function.update_of_ne (by decide : rF_PowK2 ≠ rDR_T2)]
      rw [h1o rF_PowK2 (by decide) (by decide), hPK2]
    have h51 : a5.regs rDR_T1 = nS * 18 * sv * (sv + 2) := by simp [a5, RAMState.setReg]
    simpa [a6, h5K, h51, h18_3] using execIn_mul (a := rDR_T1) (b := rF_PowK2) (dst := rDR_T1) ba5
      (by rw [h51, h5K, h18_3]; exact bitsLen_of_lt (by omega))
  have ba6 : a6.Bounded B M := ba5.setReg (bitsLen_of_lt (by omega))
  have ha6_par : a6.regs rDR_Par = bp := by
    simp only [a6, a5, a4, a3, a2, RAMState.setReg, Function.update_of_ne (by decide : rDR_Par ≠ rDR_T1),
      Function.update_of_ne (by decide : rDR_Par ≠ rDR_T2)]
    rw [h1o rDR_Par (by decide) (by decide), hPar]
  obtain ⟨a7, ha7, ba7, h7v, h7o, h7m, h7i, h7ou⟩ :=
    progDR_loadPar_execIn pAccJ rDR_T2 (by decide) ba6 ha6_par (by dsimp only [pAccJ]; omega)
  have h7_T1 : a7.regs rDR_T1 = encInt ((9 * sv * (sv + 2) * nS * 2 ^ (k_cut + 2) : ℕ) : ℤ) := by
    rw [h7o rDR_T1 (by decide) (by decide), encInt_ofNat]
    simp only [a6, RAMState.setReg, Function.update_self]; ring
  have h7_T2 : a7.regs rDR_T2 = encInt acc.2.1 := by rw [h7v]; change memRead a1.mem _ = _; rw [h1m]; exact hAcc.2.1
  have hNJ_eq : ((9 * sv * (sv + 2) * nS * 2 ^ (k_cut + 2) : ℕ) : ℤ) * acc.2.1 = N_J := by dsimp only [N_J]; push_cast; ring
  have hNJ_na : ((9 * sv * (sv + 2) * nS * 2 ^ (k_cut + 2) : ℕ) : ℤ).natAbs * acc.2.1.natAbs = N_J.natAbs := by
    rw [← Int.natAbs_mul, hNJ_eq]
  obtain ⟨a8, ha8, ba8, h8v, h8o, h8m, h8i, h8ou⟩ :=
    progDR_zMul_execIn rDR_T1 rDR_T2 rF_NJ (by decide) ba7 (by omega) h7_T1 h7_T2 (by rw [hNJ_na]; omega)
  rw [hNJ_eq] at h8v
  have ha8_m : a8.mem = s.mem := by rw [h8m, h7m]; exact h1m
  have ha8_pres : ∀ r : Fin 80, r = rDR_Par ∨ r = rF_Sp2 ∨ r = rF_PowK2 ∨ r = rF_Dtot ∨ r = rF_Nz0 ∨ r = rF_NF →
      a8.regs r = s.regs r := fun r hr => by
    have hneq : 28 ≤ (r : ℕ) ∧ r ≠ rF_NJ ∧ r ≠ rDR_T2 ∧ r ≠ rDR_T4 ∧ r ≠ rDR_T1 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [h8o r hneq.1 hneq.2.1, h7o r hneq.2.2.1 hneq.2.2.2.1]
    simp only [a6, a5, a4, a3, a2, RAMState.setReg,
      Function.update_of_ne hneq.2.2.2.2, Function.update_of_ne hneq.2.2.1]
    exact h1o r hneq.2.2.2.2 hneq.2.2.2.1
  -- Part 2B: `N_Lam`
  let b1 := a8.setReg rDR_T1 2
  have hb1 : (RAMProg.setConst rDR_T1 2).ExecIn a8 b1 1 B M := execIn_setConst ba8 (bitsLen_of_lt (by omega))
  have bb1 : b1.Bounded B M := ba8.setReg (bitsLen_of_lt (by omega))
  let b2 := b1.setReg rDR_T1 (2 * (sv + 2))
  have hb2 : (RAMProg.mul rDR_T1 rF_Sp2 rDR_T1).ExecIn b1 b2 1 B M := by
    have h1Sp : b1.regs rF_Sp2 = sv + 2 := by
      simp [b1, RAMState.setReg, Function.update_of_ne (by decide : rF_Sp2 ≠ rDR_T1),
            ha8_pres rF_Sp2 (Or.inr (Or.inl rfl)), hSp2]
    have h11 : b1.regs rDR_T1 = 2 := by simp [b1, RAMState.setReg]
    simpa [b2, h1Sp, h11] using execIn_mul (a := rDR_T1) (b := rF_Sp2) (dst := rDR_T1) bb1 (by rw [h11, h1Sp]; exact bitsLen_of_lt (by omega))
  have bb2 : b2.Bounded B M := bb1.setReg (bitsLen_of_lt (by omega))
  let b3 := b2.setReg rDR_T1 (2 * (sv + 2) * (sv + 2))
  have hb3 : (RAMProg.mul rDR_T1 rF_Sp2 rDR_T1).ExecIn b2 b3 1 B M := by
    have h2Sp : b2.regs rF_Sp2 = sv + 2 := by
      simp [b2, b1, RAMState.setReg, Function.update_of_ne (by decide : rF_Sp2 ≠ rDR_T1),
            ha8_pres rF_Sp2 (Or.inr (Or.inl rfl)), hSp2]
    have h21 : b2.regs rDR_T1 = 2 * (sv + 2) := by simp [b2, RAMState.setReg]
    simpa [b3, h2Sp, h21] using execIn_mul (a := rDR_T1) (b := rF_Sp2) (dst := rDR_T1) bb2 (by rw [h21, h2Sp]; exact bitsLen_of_lt (by omega))
  have bb3 : b3.Bounded B M := bb2.setReg (bitsLen_of_lt (by omega))
  let b4 := b3.setReg rDR_T1 (2 * (sv + 2) * (sv + 2) * 2 ^ (k_cut + 2))
  have hb4 : (RAMProg.mul rDR_T1 rF_PowK2 rDR_T1).ExecIn b3 b4 1 B M := by
    have h3K : b3.regs rF_PowK2 = 2 ^ (k_cut + 2) := by
      simp [b3, b2, b1, RAMState.setReg, Function.update_of_ne (by decide : rF_PowK2 ≠ rDR_T1),
            ha8_pres rF_PowK2 (Or.inr (Or.inr (Or.inl rfl))), hPK2]
    have h31 : b3.regs rDR_T1 = 2 * (sv + 2) * (sv + 2) := by simp [b3, RAMState.setReg]
    simpa [b4, h3K, h31] using execIn_mul (a := rDR_T1) (b := rF_PowK2) (dst := rDR_T1) bb3 (by rw [h31, h3K]; exact bitsLen_of_lt (by omega))
  have bb4 : b4.Bounded B M := bb3.setReg (bitsLen_of_lt (by omega))
  have hb4_par : b4.regs rDR_Par = bp := by
    simp [b4, b3, b2, b1, RAMState.setReg, Function.update_of_ne (by decide : rDR_Par ≠ rDR_T1),
          ha8_pres rDR_Par (Or.inl rfl), hPar]
  obtain ⟨b5, hb5, bb5, h5v, h5o, h5m, h5i, h5ou⟩ :=
    progDR_loadPar_execIn pAccW rDR_T2 (by decide) bb4 hb4_par (by dsimp only [pAccW]; omega)
  have h5_T1 : b5.regs rDR_T1 = encInt (((sv + 2) * (sv + 2) * 2 ^ (k_cut + 2) : ℕ) : ℤ) := by
    rw [h5o rDR_T1 (by decide) (by decide), encInt_ofNat]
    simp only [b4, RAMState.setReg, Function.update_self]; ring
  have h5_T2 : b5.regs rDR_T2 = encInt acc.2.2.1 := by rw [h5v]; change memRead a8.mem _ = _; rw [ha8_m]; exact hAcc.2.2.1
  have hNL_eq : (((sv + 2) * (sv + 2) * 2 ^ (k_cut + 2) : ℕ) : ℤ) * acc.2.2.1 = N_Lam := by dsimp only [N_Lam]; push_cast; ring
  have hNL_na : (((sv + 2) * (sv + 2) * 2 ^ (k_cut + 2) : ℕ) : ℤ).natAbs * acc.2.2.1.natAbs = N_Lam.natAbs := by
    rw [← Int.natAbs_mul, hNL_eq]
  obtain ⟨b6, hb6, bb6, h6v, h6o, h6m, h6i, h6ou⟩ :=
    progDR_zMul_execIn rDR_T1 rDR_T2 rF_NLam (by decide) bb5 (by omega) h5_T1 h5_T2 (by rw [hNL_na]; omega)
  rw [hNL_eq] at h6v
  -- Part 2C: `N_z' = N_z0 - N_F - N_J`
  have hb6_Nz0 : b6.regs rF_Nz0 = encInt N_z0 := by
    rw [h6o rF_Nz0 (by decide) (by decide), h5o rF_Nz0 (by decide) (by decide)]
    simp [b4, b3, b2, b1, RAMState.setReg, Function.update_of_ne (by decide : rF_Nz0 ≠ rDR_T1),
          ha8_pres rF_Nz0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hNz0]
  have hb6_NF : b6.regs rF_NF = encInt N_F := by
    rw [h6o rF_NF (by decide) (by decide), h5o rF_NF (by decide) (by decide)]
    simp [b4, b3, b2, b1, RAMState.setReg, Function.update_of_ne (by decide : rF_NF ≠ rDR_T1),
          ha8_pres rF_NF (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), hNF]
  have hb6_NJ : b6.regs rF_NJ = encInt N_J := by
    rw [h6o rF_NJ (by decide) (by decide), h5o rF_NJ (by decide) (by decide)]
    simp [b4, b3, b2, b1, RAMState.setReg, Function.update_of_ne (by decide : rF_NJ ≠ rDR_T1), h8v]
  obtain ⟨c1, hc1, bc1, h1zp, h1zo, h1zm, h1zi, h1zou⟩ :=
    progDR_zSub_execIn rF_Nz0 rF_NF rF_Nzp (by decide) bb6 (by omega) hb6_Nz0 hb6_NF (by omega)
  have hc1_NJ : c1.regs rF_NJ = encInt N_J := by rw [h1zo rF_NJ (by decide) (by decide), hb6_NJ]
  obtain ⟨c2, hc2, bc2, h2zp, h2zo, h2zm, h2zi, h2zou⟩ :=
    progDR_zSub_execIn rF_Nzp rF_NJ rF_Nzp (by decide) bc1 (by omega) h1zp hc1_NJ (by omega)
  have hEx1 := ha1.seq (ha2.seq (ha3.seq (ha4.seq (ha5.seq (ha6.seq (ha7.seq ha8))))))
  have hEx2 := hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq (hb6.seq (hc1.seq hc2))))))
  refine ⟨c2, (hEx1.seq hEx2).mono (by omega) le_rfl le_rfl, bc2,
    by rw [h2zo rDR_Par (by decide) (by decide), h1zo rDR_Par (by decide) (by decide),
           h6o rDR_Par (by decide) (by decide), h5o rDR_Par (by decide) (by decide), hb4_par],
    by rw [h2zo rF_Dtot (by decide) (by decide), h1zo rF_Dtot (by decide) (by decide),
           h6o rF_Dtot (by decide) (by decide), h5o rF_Dtot (by decide) (by decide)]
       simp [b4, b3, b2, b1, RAMState.setReg, Function.update_of_ne (by decide : rF_Dtot ≠ rDR_T1),
             ha8_pres rF_Dtot (Or.inr (Or.inr (Or.inr (Or.inl rfl))))],
    by rw [h2zo rF_NLam (by decide) (by decide), h1zo rF_NLam (by decide) (by decide), h6v],
    h2zp,
    by rw [h2zm, h1zm, h6m, h5m]; exact ha8_m,
    by rw [h2zi, h1zi, h6i, h5i]; change a8.inp = s.inp; rw [h8i, h7i]; exact h1i,
    by rw [h2zou, h1zou, h6ou, h5ou]; change a8.out = s.out; rw [h8ou, h7ou]; exact h1ou⟩

/-- Subprogram 3.3A: Compute `N_a`, `N_b`, `N_a * denom`, `N_b * denom`, and `rF_Denom` (memory untouched). -/
def progDR_finPart3A : RAMProg 80 :=
  seqList [
    seqList [
      progDR_loadPar pAZ rDR_T1,
      progDR_canonZ rDR_T1,
      .setConst rDR_T2 2,
      progDR_zAdd rDR_T1 rDR_T2 rDR_T1,
      progDR_zMul rF_NLam rDR_T1 rDR_T1,
      progDR_zAdd rF_Nzp rDR_T1 rF_Na
    ],
    seqList [
      progDR_loadPar pBZ rDR_T1,
      progDR_canonZ rDR_T1,
      .setConst rDR_T2 2,
      progDR_zSub rDR_T1 rDR_T2 rDR_T1,
      progDR_zMul rF_NLam rDR_T1 rDR_T1,
      progDR_zAdd rF_Nzp rDR_T1 rF_Nb
    ],
    seqList [
      progDR_loadPar pDenom rF_Denom,
      .setConst rDR_T2 2,
      .mul rDR_T2 rF_Denom rDR_T1,
      progDR_zMul rF_Na rDR_T1 rF_Na,
      progDR_zMul rF_Nb rDR_T1 rF_Nb
    ]
  ]

private theorem progDR_finPart3A_execIn {bp aZ bZ denom B M : ℕ}
    {N_z' N_Lam : ℤ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 8 ≤ B) (hPar : s.regs rDR_Par = bp)
    (hAZ : memRead s.mem (bp + pAZ) = aZ) (hBZ : memRead s.mem (bp + pBZ) = bZ)
    (hDen : memRead s.mem (bp + pDenom) = denom)
    (hNLam : s.regs rF_NLam = encInt N_Lam) (hNzp : s.regs rF_Nzp = encInt N_z')
    (hB_val :
      let α := zDec aZ; let β := zDec bZ
      let N_a := N_z' + N_Lam * (α + 1); let N_b := N_z' + N_Lam * (β - 1)
      bp + 48 + 2 * denom + 2 * (α.natAbs + β.natAbs + 2) +
        2 * (N_z'.natAbs + (N_Lam * (α + 1)).natAbs + (N_Lam * (β - 1)).natAbs +
          N_a.natAbs * denom + N_b.natAbs * denom) + 256 < 2 ^ B) :
    let α := zDec aZ; let β := zDec bZ
    let N_a := N_z' + N_Lam * (α + 1); let N_b := N_z' + N_Lam * (β - 1)
    ∃ s' : RAMState 80,
      progDR_finPart3A.ExecIn s s' 220 B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Par = bp ∧
      s'.regs rF_Dtot = s.regs rF_Dtot ∧
      s'.regs rF_Denom = denom ∧
      s'.regs rF_Na = encInt (N_a * (denom : ℤ)) ∧
      s'.regs rF_Nb = encInt (N_b * (denom : ℤ)) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  intro α β N_a N_b
  change bp + 48 + 2 * denom + 2 * (α.natAbs + β.natAbs + 2) +
    2 * (N_z'.natAbs + (N_Lam * (α + 1)).natAbs + (N_Lam * (β - 1)).natAbs +
      N_a.natAbs * denom + N_b.natAbs * denom) + 256 < 2 ^ B at hB_val
  have h256 : 256 ≤ 2 ^ B := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hB; omega
  have h2B : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by omega)
  have henc1 : (2 : ℕ) = encInt (1 : ℤ) := by decide
  -- Compute `N_a`
  obtain ⟨a1, ha1, ba1, h1v, h1o, h1m, h1i, h1ou⟩ :=
    progDR_loadPar_execIn pAZ rDR_T1 (by decide) hs_bd hPar (by dsimp only [pAZ]; omega)
  rw [hAZ] at h1v
  obtain ⟨a2, ha2, ba2, h2v, h2o, h2m, h2i, h2ou⟩ :=
    progDR_canonZ_execIn rDR_T1 (by decide) (by decide) ba1 (by omega) h1v
  let a3 := a2.setReg rDR_T2 2
  have ha3 : (RAMProg.setConst rDR_T2 2).ExecIn a2 a3 1 B M := execIn_setConst ba2 h2B
  have ba3 : a3.Bounded B M := ba2.setReg h2B
  have ha3_T1 : a3.regs rDR_T1 = encInt α := by
    simp only [a3, RAMState.setReg, Function.update_of_ne (by decide : rDR_T1 ≠ rDR_T2), h2v]; rfl
  have ha3_T2 : a3.regs rDR_T2 = encInt 1 := by simp [a3, RAMState.setReg, henc1]
  obtain ⟨a4, ha4, ba4, h4v, h4o, h4m, h4i, h4ou⟩ :=
    progDR_zAdd_execIn rDR_T1 rDR_T2 rDR_T1 (by decide) ba3 (by omega) ha3_T1 ha3_T2
      (by change 2 * (α.natAbs + 1) + 1 < 2 ^ B; omega)
  have ha4_pres : ∀ r : Fin 80, r = rDR_Par ∨ r = rF_Dtot ∨ r = rF_NLam ∨ r = rF_Nzp →
      a4.regs r = s.regs r := fun r hr => by
    have hneq : 28 ≤ (r : ℕ) ∧ r ≠ rDR_T1 ∧ r ≠ rDR_T2 ∧ r ≠ rDR_T3 ∧ r ≠ rDR_T4 := by
      rcases hr with rfl | rfl | rfl | rfl <;> decide
    rw [h4o r hneq.1 hneq.2.1]
    simp only [a3, RAMState.setReg, Function.update_of_ne hneq.2.2.1]
    rw [h2o r hneq.2.1 hneq.2.2.2.1 hneq.2.2.2.2, h1o r hneq.2.1 hneq.2.2.2.2]
  have ha4_NLam : a4.regs rF_NLam = encInt N_Lam := by
    rw [ha4_pres rF_NLam (Or.inr (Or.inr (Or.inl rfl))), hNLam]
  obtain ⟨a5, ha5, ba5, h5v, h5o, h5m, h5i, h5ou⟩ :=
    progDR_zMul_execIn rF_NLam rDR_T1 rDR_T1 (by decide) ba4 (by omega) ha4_NLam h4v
      (by rw [← Int.natAbs_mul]; omega)
  have ha5_Nzp : a5.regs rF_Nzp = encInt N_z' := by
    rw [h5o rF_Nzp (by decide) (by decide), ha4_pres rF_Nzp (Or.inr (Or.inr (Or.inr rfl))), hNzp]
  obtain ⟨a6, ha6, ba6, h6v, h6o, h6m, h6i, h6ou⟩ :=
    progDR_zAdd_execIn rF_Nzp rDR_T1 rF_Na (by decide) ba5 (by omega) ha5_Nzp h5v (by omega)
  have ha6_m : a6.mem = s.mem := by rw [h6m, h5m, h4m]; change a2.mem = s.mem; rw [h2m, h1m]
  have ha6_pres : ∀ r : Fin 80, r = rDR_Par ∨ r = rF_Dtot ∨ r = rF_NLam ∨ r = rF_Nzp →
      a6.regs r = s.regs r := fun r hr => by
    have hneq : 28 ≤ (r : ℕ) ∧ r ≠ rF_Na ∧ r ≠ rDR_T1 := by
      rcases hr with rfl | rfl | rfl | rfl <;> decide
    rw [h6o r hneq.1 hneq.2.1, h5o r hneq.1 hneq.2.2, ha4_pres r hr]
  -- Compute `N_b`
  obtain ⟨b1, hb1, bb1, hb1v, hb1o, hb1m, hb1i, hb1ou⟩ :=
    progDR_loadPar_execIn pBZ rDR_T1 (by decide) ba6 (by rw [ha6_pres rDR_Par (Or.inl rfl), hPar]) (by dsimp only [pBZ]; omega)
  rw [ha6_m, hBZ] at hb1v
  obtain ⟨b2, hb2, bb2, hb2v, hb2o, hb2m, hb2i, hb2ou⟩ :=
    progDR_canonZ_execIn rDR_T1 (by decide) (by decide) bb1 (by omega) hb1v
  let b3 := b2.setReg rDR_T2 2
  have hb3 : (RAMProg.setConst rDR_T2 2).ExecIn b2 b3 1 B M := execIn_setConst bb2 h2B
  have bb3 : b3.Bounded B M := bb2.setReg h2B
  have hb3_T1 : b3.regs rDR_T1 = encInt β := by
    simp only [b3, RAMState.setReg, Function.update_of_ne (by decide : rDR_T1 ≠ rDR_T2), hb2v]; rfl
  have hb3_T2 : b3.regs rDR_T2 = encInt 1 := by simp [b3, RAMState.setReg, henc1]
  obtain ⟨b4, hb4, bb4, hb4v, hb4o, hb4m, hb4i, hb4ou⟩ :=
    progDR_zSub_execIn rDR_T1 rDR_T2 rDR_T1 (by decide) bb3 (by omega) hb3_T1 hb3_T2
      (by change 2 * (β.natAbs + 1) + 1 < 2 ^ B; omega)
  have hb4_pres : ∀ r : Fin 80, r = rDR_Par ∨ r = rF_Dtot ∨ r = rF_NLam ∨ r = rF_Nzp ∨ r = rF_Na →
      b4.regs r = a6.regs r := fun r hr => by
    have hneq : 28 ≤ (r : ℕ) ∧ r ≠ rDR_T1 ∧ r ≠ rDR_T2 ∧ r ≠ rDR_T3 ∧ r ≠ rDR_T4 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hb4o r hneq.1 hneq.2.1]
    simp only [b3, RAMState.setReg, Function.update_of_ne hneq.2.2.1]
    rw [hb2o r hneq.2.1 hneq.2.2.2.1 hneq.2.2.2.2, hb1o r hneq.2.1 hneq.2.2.2.2]
  have hb4_NLam : b4.regs rF_NLam = encInt N_Lam := by
    rw [hb4_pres rF_NLam (Or.inr (Or.inr (Or.inl rfl))), ha6_pres rF_NLam (Or.inr (Or.inr (Or.inl rfl))), hNLam]
  obtain ⟨b5, hb5, bb5, hb5v, hb5o, hb5m, hb5i, hb5ou⟩ :=
    progDR_zMul_execIn rF_NLam rDR_T1 rDR_T1 (by decide) bb4 (by omega) hb4_NLam hb4v
      (by rw [← Int.natAbs_mul]; omega)
  have hb5_Nzp : b5.regs rF_Nzp = encInt N_z' := by
    rw [hb5o rF_Nzp (by decide) (by decide), hb4_pres rF_Nzp (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        ha6_pres rF_Nzp (Or.inr (Or.inr (Or.inr rfl))), hNzp]
  obtain ⟨b6, hb6, bb6, hb6v, hb6o, hb6m, hb6i, hb6ou⟩ :=
    progDR_zAdd_execIn rF_Nzp rDR_T1 rF_Nb (by decide) bb5 (by omega) hb5_Nzp hb5v (by omega)
  have hb6_m : b6.mem = s.mem := by rw [hb6m, hb5m, hb4m]; change b2.mem = s.mem; rw [hb2m, hb1m, ha6_m]
  have hb6_par : b6.regs rDR_Par = bp := by
    rw [hb6o rDR_Par (by decide) (by decide), hb5o rDR_Par (by decide) (by decide),
        hb4_pres rDR_Par (Or.inl rfl), ha6_pres rDR_Par (Or.inl rfl), hPar]
  -- Multiply by `denom`
  obtain ⟨c1, hc1, bc1, hc1v, hc1o, hc1m, hc1i, hc1ou⟩ :=
    progDR_loadPar_execIn pDenom rF_Denom (by decide) bb6 hb6_par (by dsimp only [pDenom]; omega)
  rw [hb6_m, hDen] at hc1v
  let c2 := c1.setReg rDR_T2 2
  have hc2 : (RAMProg.setConst rDR_T2 2).ExecIn c1 c2 1 B M := execIn_setConst bc1 h2B
  have bc2 : c2.Bounded B M := bc1.setReg h2B
  let c3 := c2.setReg rDR_T1 (2 * denom)
  have hc3 : (RAMProg.mul rDR_T2 rF_Denom rDR_T1).ExecIn c2 c3 1 B M := by
    have h2D : c2.regs rF_Denom = denom := by simp [c2, RAMState.setReg, Function.update_of_ne (by decide : rF_Denom ≠ rDR_T2), hc1v]
    have h22 : c2.regs rDR_T2 = 2 := by simp [c2, RAMState.setReg]
    simpa [c3, h2D, h22] using execIn_mul (a := rDR_T2) (b := rF_Denom) (dst := rDR_T1) bc2 (by rw [h22, h2D]; exact bitsLen_of_lt (by omega))
  have bc3 : c3.Bounded B M := bc2.setReg (bitsLen_of_lt (by omega))
  have hc3_T1 : c3.regs rDR_T1 = encInt (denom : ℤ) := by
    rw [encInt_ofNat]; simp [c3, RAMState.setReg]
  have hc3_Na : c3.regs rF_Na = encInt N_a := by
    simp only [c3, c2, RAMState.setReg, Function.update_of_ne (by decide : rF_Na ≠ rDR_T1),
      Function.update_of_ne (by decide : rF_Na ≠ rDR_T2)]
    rw [hc1o rF_Na (by decide) (by decide), hb6o rF_Na (by decide) (by decide),
        hb5o rF_Na (by decide) (by decide), hb4_pres rF_Na (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), h6v]
  have hc3_Nb : c3.regs rF_Nb = encInt N_b := by
    simp only [c3, c2, RAMState.setReg, Function.update_of_ne (by decide : rF_Nb ≠ rDR_T1),
      Function.update_of_ne (by decide : rF_Nb ≠ rDR_T2)]
    rw [hc1o rF_Nb (by decide) (by decide), hb6v]
  obtain ⟨c4, hc4, bc4, hc4v, hc4o, hc4m, hc4i, hc4ou⟩ :=
    progDR_zMul_execIn rF_Na rDR_T1 rF_Na (by decide) bc3 (by omega) hc3_Na hc3_T1
      (by rw [Int.natAbs_natCast]; omega)
  have hc4_Nb : c4.regs rF_Nb = encInt N_b := by rw [hc4o rF_Nb (by decide) (by decide), hc3_Nb]
  have hc4_T1 : c4.regs rDR_T1 = encInt (denom : ℤ) := by rw [hc4o rDR_T1 (by decide) (by decide), hc3_T1]
  obtain ⟨c5, hc5, bc5, hc5v, hc5o, hc5m, hc5i, hc5ou⟩ :=
    progDR_zMul_execIn rF_Nb rDR_T1 rF_Nb (by decide) bc4 (by omega) hc4_Nb hc4_T1
      (by rw [Int.natAbs_natCast]; omega)
  have hExA := ha1.seq (ha2.seq (ha3.seq (ha4.seq (ha5.seq ha6))))
  have hExB := hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq hb6))))
  have hExC := hc1.seq (hc2.seq (hc3.seq (hc4.seq hc5)))
  refine ⟨c5, (hExA.seq (hExB.seq hExC)).mono (by omega) le_rfl le_rfl, bc5,
    by rw [hc5o rDR_Par (by decide) (by decide), hc4o rDR_Par (by decide) (by decide)]
       simp only [c3, c2, RAMState.setReg, Function.update_of_ne (by decide : rDR_Par ≠ rDR_T1),
         Function.update_of_ne (by decide : rDR_Par ≠ rDR_T2)]
       rw [hc1o rDR_Par (by decide) (by decide), hb6_par],
    by rw [hc5o rF_Dtot (by decide) (by decide), hc4o rF_Dtot (by decide) (by decide)]
       simp only [c3, c2, RAMState.setReg, Function.update_of_ne (by decide : rF_Dtot ≠ rDR_T1),
         Function.update_of_ne (by decide : rF_Dtot ≠ rDR_T2)]
       rw [hc1o rF_Dtot (by decide) (by decide), hb6o rF_Dtot (by decide) (by decide),
           hb5o rF_Dtot (by decide) (by decide), hb4_pres rF_Dtot (Or.inr (Or.inl rfl)),
           ha6_pres rF_Dtot (Or.inr (Or.inl rfl))],
    by rw [hc5o rF_Denom (by decide) (by decide), hc4o rF_Denom (by decide) (by decide)]
       simp only [c3, c2, RAMState.setReg, Function.update_of_ne (by decide : rF_Denom ≠ rDR_T1),
         Function.update_of_ne (by decide : rF_Denom ≠ rDR_T2)]; exact hc1v,
    by rw [hc5o rF_Na (by decide) (by decide), hc4v],
    hc5v,
    by rw [hc5m, hc4m]; change c1.mem = s.mem; rw [hc1m, hb6_m],
    by rw [hc5i, hc4i]; change c1.inp = s.inp; rw [hc1i, hb6i, hb5i, hb4i]; change b2.inp = s.inp; rw [hb2i, hb1i, h6i, h5i, h4i]; change a2.inp = s.inp; rw [h2i, h1i],
    by rw [hc5ou, hc4ou]; change c1.out = s.out; rw [hc1ou, hb6ou, hb5ou, hb4ou]; change b2.out = s.out; rw [hb2ou, hb1ou, h6ou, h5ou, h4ou]; change a2.out = s.out; rw [h2ou, h1ou]⟩

/-- Subprogram 3.3B: Divide via `progDR_ztdiv` twice and compute `bFinal` (memory untouched). -/
def progDR_finPart3B : RAMProg 80 :=
  seqList [
    progDR_ztdiv rF_Na rF_Dtot rF_ASign rF_ANum,
    progDR_ztdiv rF_Nb rF_Dtot rF_BSign rF_BNum,
    progDR_loadPar pBIn rF_BIn,
    progDR_loadPar pNumPts rF_NumPts,
    .setConst rDR_T1 1,
    .add rF_NumPts rDR_T1 rDR_T1,
    progDR_max rF_BNum rDR_T1 rF_BFinal,
    progDR_max rF_ANum rF_BFinal rF_BFinal,
    progDR_max rF_Denom rF_BFinal rF_BFinal,
    progDR_max rF_BIn rF_BFinal rF_BFinal
  ]

private theorem progDR_finPart3B_execIn {bp D_tot denom bIn numPts B M : ℕ}
    {numA numB : ℤ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 4 ≤ B) (hPar : s.regs rDR_Par = bp)
    (hBIn : memRead s.mem (bp + pBIn) = bIn) (hNumPts : memRead s.mem (bp + pNumPts) = numPts)
    (hDtot : s.regs rF_Dtot = D_tot) (hDen : s.regs rF_Denom = denom)
    (hNa : s.regs rF_Na = encInt numA) (hNb : s.regs rF_Nb = encInt numB)
    (hbpB : bp + 48 < 2 ^ B) (hptsB : numPts + 1 < 2 ^ B) :
    let aSM := intToSignMag (Int.tdiv numA (D_tot : ℤ))
    let bSM := intToSignMag (Int.tdiv numB (D_tot : ℤ))
    let bFinal := max bIn (max denom (max aSM.2 (max bSM.2 (numPts + 1))))
    ∃ s' : RAMState 80,
      progDR_finPart3B.ExecIn s s' 40 B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Par = bp ∧
      s'.regs rF_ASign = (if aSM.1 then 1 else 0) ∧ s'.regs rF_ANum = aSM.2 ∧
      s'.regs rF_BSign = (if bSM.1 then 1 else 0) ∧ s'.regs rF_BNum = bSM.2 ∧
      s'.regs rF_Denom = denom ∧ s'.regs rF_NumPts = numPts ∧ s'.regs rF_BFinal = bFinal ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  intro aSM bSM bFinal
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hB; omega)
  obtain ⟨a1, ha1, ba1, h1as, h1an, h1o, h1m, h1i, h1ou⟩ :=
    progDR_ztdiv_execIn rF_Na rF_Dtot rF_ASign rF_ANum
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hs_bd (by omega) hNa hDtot
  obtain ⟨a2, ha2, ba2, h2bs, h2bn, h2o, h2m, h2i, h2ou⟩ :=
    progDR_ztdiv_execIn rF_Nb rF_Dtot rF_BSign rF_BNum
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ba1 (by omega)
      (by rw [h1o rF_Nb (by decide) (by decide) (by decide) (by decide), hNb])
      (by rw [h1o rF_Dtot (by decide) (by decide) (by decide) (by decide), hDtot])
  have ha2_par : a2.regs rDR_Par = bp := by
    rw [h2o rDR_Par (by decide) (by decide) (by decide) (by decide),
        h1o rDR_Par (by decide) (by decide) (by decide) (by decide), hPar]
  obtain ⟨a3, ha3, ba3, h3bi, h3o, h3m, h3i, h3ou⟩ :=
    progDR_loadPar_execIn pBIn rF_BIn (by decide) ba2 ha2_par (by dsimp only [pBIn]; omega)
  rw [h2m, h1m, hBIn] at h3bi
  obtain ⟨a4, ha4, ba4, h4np, h4o, h4m, h4i, h4ou⟩ :=
    progDR_loadPar_execIn pNumPts rF_NumPts (by decide) ba3
      (by rw [h3o rDR_Par (by decide) (by decide), ha2_par]) (by dsimp only [pNumPts]; omega)
  rw [h3m, h2m, h1m, hNumPts] at h4np
  let a5 := a4.setReg rDR_T1 1
  have ha5 : (RAMProg.setConst rDR_T1 1).ExecIn a4 a5 1 B M := execIn_setConst ba4 h1B
  have ba5 : a5.Bounded B M := ba4.setReg h1B
  let a6 := a5.setReg rDR_T1 (numPts + 1)
  have ha6 : (RAMProg.add rF_NumPts rDR_T1 rDR_T1).ExecIn a5 a6 1 B M := by
    have h5np : a5.regs rF_NumPts = numPts := by simp [a5, RAMState.setReg, Function.update_of_ne (by decide : rF_NumPts ≠ rDR_T1), h4np]
    have h51 : a5.regs rDR_T1 = 1 := by simp [a5, RAMState.setReg]
    simpa [a6, h5np, h51] using execIn_add (a := rF_NumPts) (b := rDR_T1) (dst := rDR_T1) ba5 (by rw [h5np, h51]; exact bitsLen_of_lt hptsB)
  have ba6 : a6.Bounded B M := ba5.setReg (bitsLen_of_lt hptsB)
  obtain ⟨a7, ha7, ba7, h7m, h7o, h7mem, h7i, h7ou⟩ :=
    progDR_max_execIn rF_BNum rDR_T1 rF_BFinal (by decide) (by decide) ba6 (by omega)
  obtain ⟨a8, ha8, ba8, h8m, h8o, h8mem, h8i, h8ou⟩ :=
    progDR_max_execIn rF_ANum rF_BFinal rF_BFinal (by decide) (by decide) ba7 (by omega)
  obtain ⟨a9, ha9, ba9, h9m, h9o, h9mem, h9i, h9ou⟩ :=
    progDR_max_execIn rF_Denom rF_BFinal rF_BFinal (by decide) (by decide) ba8 (by omega)
  obtain ⟨a10, ha10, ba10, h10m, h10o, h10mem, h10i, h10ou⟩ :=
    progDR_max_execIn rF_BIn rF_BFinal rF_BFinal (by decide) (by decide) ba9 (by omega)
  have hpres6 : ∀ r : Fin 80, r = rDR_Par ∨ r = rF_ASign ∨ r = rF_ANum ∨ r = rF_BSign ∨ r = rF_BNum ∨
      r = rF_Denom ∨ r = rF_BIn ∨ r = rF_NumPts → a10.regs r = a6.regs r := fun r hr => by
    have hneq : r ≠ rF_BFinal ∧ r ≠ rDR_T4 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [h10o r hneq.1 hneq.2, h9o r hneq.1 hneq.2, h8o r hneq.1 hneq.2, h7o r hneq.1 hneq.2]
  have ha6_as : a6.regs rF_ASign = if aSM.1 then 1 else 0 := by
    simp only [a6, a5, RAMState.setReg, Function.update_of_ne (by decide : rF_ASign ≠ rDR_T1)]
    rw [h4o rF_ASign (by decide) (by decide), h3o rF_ASign (by decide) (by decide),
        h2o rF_ASign (by decide) (by decide) (by decide) (by decide), h1as]
  have ha6_an : a6.regs rF_ANum = aSM.2 := by
    simp only [a6, a5, RAMState.setReg, Function.update_of_ne (by decide : rF_ANum ≠ rDR_T1)]
    rw [h4o rF_ANum (by decide) (by decide), h3o rF_ANum (by decide) (by decide),
        h2o rF_ANum (by decide) (by decide) (by decide) (by decide), h1an]
  have ha6_bs : a6.regs rF_BSign = if bSM.1 then 1 else 0 := by
    simp only [a6, a5, RAMState.setReg, Function.update_of_ne (by decide : rF_BSign ≠ rDR_T1)]
    rw [h4o rF_BSign (by decide) (by decide), h3o rF_BSign (by decide) (by decide), h2bs]
  have ha6_bn : a6.regs rF_BNum = bSM.2 := by
    simp only [a6, a5, RAMState.setReg, Function.update_of_ne (by decide : rF_BNum ≠ rDR_T1)]
    rw [h4o rF_BNum (by decide) (by decide), h3o rF_BNum (by decide) (by decide), h2bn]
  have ha6_den : a6.regs rF_Denom = denom := by
    simp only [a6, a5, RAMState.setReg, Function.update_of_ne (by decide : rF_Denom ≠ rDR_T1)]
    rw [h4o rF_Denom (by decide) (by decide), h3o rF_Denom (by decide) (by decide),
        h2o rF_Denom (by decide) (by decide) (by decide) (by decide),
        h1o rF_Denom (by decide) (by decide) (by decide) (by decide), hDen]
  have ha6_bi : a6.regs rF_BIn = bIn := by
    simp only [a6, a5, RAMState.setReg, Function.update_of_ne (by decide : rF_BIn ≠ rDR_T1)]
    rw [h4o rF_BIn (by decide) (by decide), h3bi]
  have ha6_np : a6.regs rF_NumPts = numPts := by
    simp only [a6, a5, RAMState.setReg, Function.update_of_ne (by decide : rF_NumPts ≠ rDR_T1)]; exact h4np
  have ha6_par : a6.regs rDR_Par = bp := by
    simp only [a6, a5, RAMState.setReg, Function.update_of_ne (by decide : rDR_Par ≠ rDR_T1)]
    rw [h4o rDR_Par (by decide) (by decide), h3o rDR_Par (by decide) (by decide), ha2_par]
  have h10bf : a10.regs rF_BFinal = bFinal := by
    rw [h10m, h9o rF_BIn (by decide) (by decide), h8o rF_BIn (by decide) (by decide), h7o rF_BIn (by decide) (by decide),
        ha6_bi, h9m, h8o rF_Denom (by decide) (by decide), h7o rF_Denom (by decide) (by decide), ha6_den,
        h8m, h7o rF_ANum (by decide) (by decide), ha6_an, h7m, ha6_bn]
    simp [a6, RAMState.setReg, bFinal]
  refine ⟨a10, (ha1.seq (ha2.seq (ha3.seq (ha4.seq (ha5.seq (ha6.seq (ha7.seq (ha8.seq (ha9.seq ha10))))))))).mono (by omega) le_rfl le_rfl,
    ba10,
    by rw [hpres6 rDR_Par (Or.inl rfl), ha6_par],
    by rw [hpres6 rF_ASign (Or.inr (Or.inl rfl)), ha6_as],
    by rw [hpres6 rF_ANum (Or.inr (Or.inr (Or.inl rfl))), ha6_an],
    by rw [hpres6 rF_BSign (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ha6_bs],
    by rw [hpres6 rF_BNum (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), ha6_bn],
    by rw [hpres6 rF_Denom (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), ha6_den],
    by rw [hpres6 rF_NumPts (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))), ha6_np],
    h10bf,
    by rw [h10mem, h9mem, h8mem, h7mem]; change a4.mem = s.mem; rw [h4m, h3m, h2m, h1m],
    by rw [h10i, h9i, h8i, h7i]; change a4.inp = s.inp; rw [h4i, h3i, h2i, h1i],
    by rw [h10ou, h9ou, h8ou, h7ou]; change a4.out = s.out; rw [h4ou, h3ou, h2ou, h1ou]⟩

/-- Subprogram 3.4A: Write the 6 output header words at `mem[outBase .. outBase + 5]`
    and prepare `rF_PtsSrc, rF_PtsDst, rDR_Lim, rF_OutBase, rF_BFinal`. -/
def progDR_finPart4A : RAMProg 80 :=
  seqList [
    progDR_loadPar pOutBase rF_OutBase,
    progDR_loadPar pJobsLen rF_PtsSrc,
    .setConst rDR_T1 11, .add rDR_T1 rF_PtsSrc rF_PtsSrc,
    .copy rF_OutBase rDR_Cur, .setConst rDR_T4 1,
    seqList [
      seqList [.storeArr rDR_Cur rF_ASign, .add rDR_Cur rDR_T4 rDR_Cur],
      seqList [.storeArr rDR_Cur rF_ANum,  .add rDR_Cur rDR_T4 rDR_Cur],
      seqList [.storeArr rDR_Cur rF_BSign, .add rDR_Cur rDR_T4 rDR_Cur],
      seqList [.storeArr rDR_Cur rF_BNum,  .add rDR_Cur rDR_T4 rDR_Cur],
      seqList [.storeArr rDR_Cur rF_Denom, .add rDR_Cur rDR_T4 rDR_Cur],
      seqList [.storeArr rDR_Cur rF_NumPts, .add rDR_Cur rDR_T4 rDR_Cur]
    ],
    .copy rDR_Cur rF_PtsDst,
    .setConst rDR_T1 2, .mul rDR_T1 rF_NumPts rDR_Lim
  ]

/-- Subprogram 3.4B: Copy `2 * numPts` point words to `mem[outBase + 6 ..]` and write `uReg 18, 19, 20`. -/
def progDR_finPart4B : RAMProg 80 :=
  seqList [
    forLoop rDR_Idx rDR_Lim rDR_Cond (seqList [
      .add rF_PtsSrc rDR_Idx rDR_T1,
      .loadArr rDR_T1 rDR_T2,
      .add rF_PtsDst rDR_Idx rDR_T1,
      .storeArr rDR_T1 rDR_T2
    ]),
    .copy rF_BFinal (emb32_80_dr (uReg 18)),
    .copy rF_OutBase (emb32_80_dr (uReg 19)),
    .setConst rDR_T1 6, .add rDR_T1 rDR_Lim (emb32_80_dr (uReg 20))
  ]

/-- Subprogram 3.4: Write `[aSign, aNum, bSign, bNum, denom, numPts] ++ ptsFlat` to `mem[outBase ..]`
    and populate stage output registers `uReg 18, 19, 20` (`bFinal, outBase, 6 + 2 * numPts`). -/
def progDR_finPart4 : RAMProg 80 :=
  seqList [progDR_finPart4A, progDR_finPart4B]

private lemma ne_add_pos_dr {a b : ℕ} (hb : 0 < b) : a ≠ a + b := by omega
private lemma lt_imp_ne_add_dr {a b c : ℕ} (h : a < b) : a ≠ b + c := by omega

private lemma progDR_emitOne_execIn (rVal : Fin 80) (_hneC : rVal ≠ rDR_Cur) (_hne4 : rVal ≠ rDR_T4)
    {pos B M : ℕ} {u : RAMState 80}
    (ubd : u.Bounded B M) (uC : u.regs rDR_Cur = pos) (u4 : u.regs rDR_T4 = 1)
    (hpB : pos + 1 < 2 ^ B) (hpM : pos < M) :
    ∃ u' : RAMState 80,
      (seqList [.storeArr rDR_Cur rVal, .add rDR_Cur rDR_T4 rDR_Cur]).ExecIn u u' 2 B M ∧
      u'.Bounded B M ∧ u'.regs rDR_Cur = pos + 1 ∧
      memRead u'.mem pos = u.regs rVal ∧
      (∀ addr, addr ≠ pos → memRead u'.mem addr = memRead u.mem addr) ∧
      (∀ r : Fin 80, r ≠ rDR_Cur → u'.regs r = u.regs r) ∧
      u'.inp = u.inp ∧ u'.out = u.out := by
  let u1 : RAMState 80 := { u with mem := memWrite u.mem pos (u.regs rVal) }
  have hu1 : (RAMProg.storeArr rDR_Cur rVal).ExecIn u u1 1 B M := by
    simpa [u1, uC] using execIn_storeArr (addr := rDR_Cur) (val := rVal) ubd (by rw [uC]; exact hpM)
  have bu1 : u1.Bounded B M := (hu1.choose_spec.2.invariants).2.1
  let u2 := u1.setReg rDR_Cur (pos + 1)
  have hu2 : (RAMProg.add rDR_Cur rDR_T4 rDR_Cur).ExecIn u1 u2 1 B M := by
    simpa [u2, u1, uC, u4] using execIn_add (a := rDR_Cur) (b := rDR_T4) (dst := rDR_Cur) bu1
      (by change (bitsOfNat (u.regs rDR_Cur + u.regs rDR_T4)).length ≤ B; rw [uC, u4]; exact bitsLen_of_lt hpB)
  exact ⟨u2, (hu1.seq hu2).mono (by omega) le_rfl le_rfl, (hu2.choose_spec.2.invariants).2.1,
    by simp only [u2, RAMState.setReg, Function.update_self],
    by change memRead (memWrite u.mem pos (u.regs rVal)) pos = _; simp [memRead_memWrite],
    fun addr hne => by change memRead (memWrite u.mem pos (u.regs rVal)) addr = _; simp [memRead_memWrite, hne],
    fun r hr => by simp only [u2, u1, RAMState.setReg, Function.update_of_ne hr], rfl, rfl⟩

private theorem progDR_finPart4A_execIn {bp jobsLen numPts aS aN bS bN denom bFinal B M : ℕ}
    {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 8 ≤ B)
    (hlen_eq : bp = 11 + jobsLen + 2 * numPts)
    (hPar : s.regs rDR_Par = bp)
    (hOutB : memRead s.mem (bp + pOutBase) = bp + 48)
    (hJL : memRead s.mem (bp + pJobsLen) = jobsLen)
    (hAS : s.regs rF_ASign = aS) (hAN : s.regs rF_ANum = aN)
    (hBS : s.regs rF_BSign = bS) (hBN : s.regs rF_BNum = bN)
    (hDen : s.regs rF_Denom = denom) (hNP : s.regs rF_NumPts = numPts)
    (hBF : s.regs rF_BFinal = bFinal)
    (hB_val : bp + 48 + 6 + 2 * numPts < 2 ^ B)
    (hM_val : bp + 48 + 6 + 2 * numPts ≤ M) :
    let outBase := bp + 48
    ∃ s' : RAMState 80,
      progDR_finPart4A.ExecIn s s' 26 B M ∧
      s'.Bounded B M ∧
      s'.regs rF_PtsSrc = 11 + jobsLen ∧ s'.regs rF_PtsDst = outBase + 6 ∧
      s'.regs rDR_Lim = 2 * numPts ∧ s'.regs rF_OutBase = outBase ∧ s'.regs rF_BFinal = bFinal ∧
      memRead s'.mem outBase = aS ∧ memRead s'.mem (outBase + 1) = aN ∧
      memRead s'.mem (outBase + 2) = bS ∧ memRead s'.mem (outBase + 3) = bN ∧
      memRead s'.mem (outBase + 4) = denom ∧ memRead s'.mem (outBase + 5) = numPts ∧
      (∀ addr < bp, memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro outBase
  have h256 : 256 ≤ 2 ^ B := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hB; omega
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by omega)
  have h2B : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by omega)
  have h11B : (bitsOfNat 11).length ≤ B := bitsLen_of_lt (by omega)
  have hjlB : (bitsOfNat (11 + jobsLen)).length ≤ B := bitsLen_of_lt (by omega)
  have hobB : (bitsOfNat outBase).length ≤ B := bitsLen_of_lt (by omega)
  have hob6B : (bitsOfNat (outBase + 6)).length ≤ B := bitsLen_of_lt (by omega)
  have h2npB : (bitsOfNat (2 * numPts)).length ≤ B := bitsLen_of_lt (by omega)
  have hB_off : ∀ k ≤ 6, outBase + k < 2 ^ B := fun k hk => by omega
  have hM_off : ∀ k < 6, outBase + k < M := fun k hk => by omega
  have hParOB : bp + pOutBase < 2 ^ B := by dsimp only [pOutBase]; omega
  have hParJL : bp + pJobsLen < 2 ^ B := by dsimp only [pJobsLen]; omega
  obtain ⟨a1, ha1, ba1, h1ob, h1o, h1m, h1i, h1ou⟩ :=
    progDR_loadPar_execIn pOutBase rF_OutBase (by decide) hs_bd hPar hParOB
  rw [hOutB] at h1ob
  obtain ⟨a2, ha2, ba2, h2jl, h2o, h2m, h2i, h2ou⟩ :=
    progDR_loadPar_execIn pJobsLen rF_PtsSrc (by decide) ba1
      (by rw [h1o rDR_Par (by decide) (by decide), hPar]) hParJL
  rw [h1m, hJL] at h2jl
  let a3 := a2.setReg rDR_T1 11
  have ha3 : (RAMProg.setConst rDR_T1 11).ExecIn a2 a3 1 B M := execIn_setConst ba2 h11B
  have ba3 : a3.Bounded B M := ba2.setReg h11B
  let a4 := a3.setReg rF_PtsSrc (11 + jobsLen)
  have ha4 : (RAMProg.add rDR_T1 rF_PtsSrc rF_PtsSrc).ExecIn a3 a4 1 B M := by
    have h3jl : a3.regs rF_PtsSrc = jobsLen := by
      simp only [a3, RAMState.setReg, Function.update_of_ne (by decide : rF_PtsSrc ≠ rDR_T1), h2jl]
    have h31 : a3.regs rDR_T1 = 11 := by simp only [a3, RAMState.setReg, Function.update_self]
    simpa [a4, h3jl, h31] using execIn_add (a := rDR_T1) (b := rF_PtsSrc) (dst := rF_PtsSrc) ba3 (by rw [h31, h3jl]; exact hjlB)
  have ba4 : a4.Bounded B M := ba3.setReg hjlB
  let a5 := a4.setReg rDR_Cur outBase
  have ha5 : (RAMProg.copy rF_OutBase rDR_Cur).ExecIn a4 a5 1 B M := by
    have h4ob : a4.regs rF_OutBase = outBase := by
      simp only [a4, a3, RAMState.setReg, Function.update_of_ne (by decide : rF_OutBase ≠ rF_PtsSrc),
        Function.update_of_ne (by decide : rF_OutBase ≠ rDR_T1)]
      rw [h2o rF_OutBase (by decide) (by decide), h1ob]
    simpa [a5, h4ob] using execIn_copy (src := rF_OutBase) (dst := rDR_Cur) ba4
  have ba5 : a5.Bounded B M := ba4.setReg hobB
  let a6 := a5.setReg rDR_T4 1
  have ha6 : (RAMProg.setConst rDR_T4 1).ExecIn a5 a6 1 B M := execIn_setConst ba5 h1B
  have ba6 : a6.Bounded B M := ba5.setReg h1B
  have ha6_r : ∀ r : Fin 80, r = rF_ASign ∨ r = rF_ANum ∨ r = rF_BSign ∨ r = rF_BNum ∨
      r = rF_Denom ∨ r = rF_NumPts ∨ r = rF_BFinal → a6.regs r = s.regs r := fun r hr => by
    have hneq : r ≠ rDR_T4 ∧ r ≠ rDR_Cur ∧ r ≠ rF_PtsSrc ∧ r ≠ rDR_T1 ∧ r ≠ rF_OutBase := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [a6, a5, a4, a3, RAMState.setReg, Function.update_of_ne hneq.1,
      Function.update_of_ne hneq.2.1, Function.update_of_ne hneq.2.2.1, Function.update_of_ne hneq.2.2.2.1]
    rw [h2o r hneq.2.2.1 hneq.1, h1o r hneq.2.2.2.2 hneq.1]
  have ha6_C : a6.regs rDR_Cur = outBase := by
    simp only [a6, a5, RAMState.setReg, Function.update_of_ne (by decide : rDR_Cur ≠ rDR_T4), Function.update_self]
  have ha6_T4 : a6.regs rDR_T4 = 1 := by simp only [a6, RAMState.setReg, Function.update_self]
  obtain ⟨w1, hw1, bw1, h1C, h1w, h1ag, h1ro, h1wi, h1wo⟩ :=
    progDR_emitOne_execIn rF_ASign (by decide) (by decide) ba6 ha6_C ha6_T4 (hB_off 1 (by decide)) (hM_off 0 (by decide))
  have hw1_T4 : w1.regs rDR_T4 = 1 := by rw [h1ro rDR_T4 (by decide), ha6_T4]
  obtain ⟨w2, hw2, bw2, h2C, h2w, h2ag, h2ro, h2wi, h2wo⟩ :=
    progDR_emitOne_execIn rF_ANum (by decide) (by decide) bw1 h1C hw1_T4 (hB_off 2 (by decide)) (hM_off 1 (by decide))
  have h2C' : w2.regs rDR_Cur = outBase + 2 := by rw [h2C, add_assoc]
  have hw2_T4 : w2.regs rDR_T4 = 1 := by rw [h2ro rDR_T4 (by decide), hw1_T4]
  obtain ⟨w3, hw3, bw3, h3C, h3w, h3ag, h3ro, h3wi, h3wo⟩ :=
    progDR_emitOne_execIn rF_BSign (by decide) (by decide) bw2 h2C' hw2_T4 (hB_off 3 (by decide)) (hM_off 2 (by decide))
  have h3C' : w3.regs rDR_Cur = outBase + 3 := by rw [h3C, add_assoc]
  have hw3_T4 : w3.regs rDR_T4 = 1 := by rw [h3ro rDR_T4 (by decide), hw2_T4]
  obtain ⟨w4, hw4, bw4, h4C, h4w, h4ag, h4ro, h4wi, h4wo⟩ :=
    progDR_emitOne_execIn rF_BNum (by decide) (by decide) bw3 h3C' hw3_T4 (hB_off 4 (by decide)) (hM_off 3 (by decide))
  have h4C' : w4.regs rDR_Cur = outBase + 4 := by rw [h4C, add_assoc]
  have hw4_T4 : w4.regs rDR_T4 = 1 := by rw [h4ro rDR_T4 (by decide), hw3_T4]
  obtain ⟨w5, hw5, bw5, h5C, h5w, h5ag, h5ro, h5wi, h5wo⟩ :=
    progDR_emitOne_execIn rF_Denom (by decide) (by decide) bw4 h4C' hw4_T4 (hB_off 5 (by decide)) (hM_off 4 (by decide))
  have h5C' : w5.regs rDR_Cur = outBase + 5 := by rw [h5C, add_assoc]
  have hw5_T4 : w5.regs rDR_T4 = 1 := by rw [h5ro rDR_T4 (by decide), hw4_T4]
  obtain ⟨w6, hw6, bw6, h6C, h6w, h6ag, h6ro, h6wi, h6wo⟩ :=
    progDR_emitOne_execIn rF_NumPts (by decide) (by decide) bw5 h5C' hw5_T4 (hB_off 6 (by decide)) (hM_off 5 (by decide))
  have h6C' : w6.regs rDR_Cur = outBase + 6 := by rw [h6C, add_assoc]
  have hw6_ro : ∀ r : Fin 80, r ≠ rDR_Cur → w6.regs r = a6.regs r := fun r hr => by
    rw [h6ro r hr, h5ro r hr, h4ro r hr, h3ro r hr, h2ro r hr, h1ro r hr]
  let p1 := w6.setReg rF_PtsDst (outBase + 6)
  have hp1 : (RAMProg.copy rDR_Cur rF_PtsDst).ExecIn w6 p1 1 B M := by
    simpa [p1, h6C'] using execIn_copy (src := rDR_Cur) (dst := rF_PtsDst) bw6
  have bp1 : p1.Bounded B M := bw6.setReg hob6B
  let p2 := p1.setReg rDR_T1 2
  have hp2 : (RAMProg.setConst rDR_T1 2).ExecIn p1 p2 1 B M := execIn_setConst bp1 h2B
  have bp2 : p2.Bounded B M := bp1.setReg h2B
  let p3 := p2.setReg rDR_Lim (2 * numPts)
  have hp3 : (RAMProg.mul rDR_T1 rF_NumPts rDR_Lim).ExecIn p2 p3 1 B M := by
    have h2np : p2.regs rF_NumPts = numPts := by
      simp only [p2, p1, RAMState.setReg, Function.update_of_ne (by decide : rF_NumPts ≠ rDR_T1),
        Function.update_of_ne (by decide : rF_NumPts ≠ rF_PtsDst)]
      rw [hw6_ro rF_NumPts (by decide), ha6_r rF_NumPts (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), hNP]
    have h21 : p2.regs rDR_T1 = 2 := by simp only [p2, RAMState.setReg, Function.update_self]
    simpa [p3, h2np, h21] using execIn_mul (a := rDR_T1) (b := rF_NumPts) (dst := rDR_Lim) bp2 (by rw [h21, h2np]; exact h2npB)
  have bp3 : p3.Bounded B M := bp2.setReg h2npB
  have hW_ex : (seqList [
      seqList [.storeArr rDR_Cur rF_ASign, .add rDR_Cur rDR_T4 rDR_Cur],
      seqList [.storeArr rDR_Cur rF_ANum,  .add rDR_Cur rDR_T4 rDR_Cur],
      seqList [.storeArr rDR_Cur rF_BSign, .add rDR_Cur rDR_T4 rDR_Cur],
      seqList [.storeArr rDR_Cur rF_BNum,  .add rDR_Cur rDR_T4 rDR_Cur],
      seqList [.storeArr rDR_Cur rF_Denom, .add rDR_Cur rDR_T4 rDR_Cur],
      seqList [.storeArr rDR_Cur rF_NumPts, .add rDR_Cur rDR_T4 rDR_Cur]]).ExecIn a6 w6 12 B M :=
    (hw1.seq (hw2.seq (hw3.seq (hw4.seq (hw5.seq hw6))))).mono (by decide) le_rfl le_rfl
  refine ⟨p3, (ha1.seq (ha2.seq (ha3.seq (ha4.seq (ha5.seq (ha6.seq (hW_ex.seq (hp1.seq (hp2.seq hp3))))))))).mono (by decide) le_rfl le_rfl,
    bp3,
    by simp only [p3, p2, p1, RAMState.setReg, Function.update_of_ne (by decide : rF_PtsSrc ≠ rDR_Lim),
         Function.update_of_ne (by decide : rF_PtsSrc ≠ rDR_T1), Function.update_of_ne (by decide : rF_PtsSrc ≠ rF_PtsDst)]
       rw [hw6_ro rF_PtsSrc (by decide)]
       simp only [a6, a5, a4, RAMState.setReg, Function.update_of_ne (by decide : rF_PtsSrc ≠ rDR_T4),
         Function.update_of_ne (by decide : rF_PtsSrc ≠ rDR_Cur), Function.update_self],
    by simp only [p3, p2, p1, RAMState.setReg, Function.update_of_ne (by decide : rF_PtsDst ≠ rDR_Lim),
         Function.update_of_ne (by decide : rF_PtsDst ≠ rDR_T1), Function.update_self],
    by simp only [p3, RAMState.setReg, Function.update_self],
    by simp only [p3, p2, p1, RAMState.setReg, Function.update_of_ne (by decide : rF_OutBase ≠ rDR_Lim),
         Function.update_of_ne (by decide : rF_OutBase ≠ rDR_T1), Function.update_of_ne (by decide : rF_OutBase ≠ rF_PtsDst)]
       rw [hw6_ro rF_OutBase (by decide)]
       simp only [a6, a5, a4, a3, RAMState.setReg, Function.update_of_ne (by decide : rF_OutBase ≠ rDR_T4),
         Function.update_of_ne (by decide : rF_OutBase ≠ rDR_Cur), Function.update_of_ne (by decide : rF_OutBase ≠ rF_PtsSrc),
         Function.update_of_ne (by decide : rF_OutBase ≠ rDR_T1)]
       rw [h2o rF_OutBase (by decide) (by decide), h1ob],
    by simp only [p3, p2, p1, RAMState.setReg, Function.update_of_ne (by decide : rF_BFinal ≠ rDR_Lim),
         Function.update_of_ne (by decide : rF_BFinal ≠ rDR_T1), Function.update_of_ne (by decide : rF_BFinal ≠ rF_PtsDst)]
       rw [hw6_ro rF_BFinal (by decide), ha6_r rF_BFinal (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), hBF],
    by change memRead w6.mem outBase = _; rw [h6ag _ (ne_add_pos_dr (by decide)), h5ag _ (ne_add_pos_dr (by decide)), h4ag _ (ne_add_pos_dr (by decide)), h3ag _ (ne_add_pos_dr (by decide)), h2ag _ (ne_add_pos_dr (by decide)), h1w, ha6_r rF_ASign (Or.inl rfl), hAS],
    by change memRead w6.mem (outBase + 1) = _; rw [h6ag _ (add_ne_add_left_dr (by decide)), h5ag _ (add_ne_add_left_dr (by decide)), h4ag _ (add_ne_add_left_dr (by decide)), h3ag _ (add_ne_add_left_dr (by decide)), h2w, h1ro rF_ANum (by decide), ha6_r rF_ANum (Or.inr (Or.inl rfl)), hAN],
    by change memRead w6.mem (outBase + 2) = _; rw [h6ag _ (add_ne_add_left_dr (by decide)), h5ag _ (add_ne_add_left_dr (by decide)), h4ag _ (add_ne_add_left_dr (by decide)), h3w, h2ro rF_BSign (by decide), h1ro rF_BSign (by decide), ha6_r rF_BSign (Or.inr (Or.inr (Or.inl rfl))), hBS],
    by change memRead w6.mem (outBase + 3) = _; rw [h6ag _ (add_ne_add_left_dr (by decide)), h5ag _ (add_ne_add_left_dr (by decide)), h4w, h3ro rF_BNum (by decide), h2ro rF_BNum (by decide), h1ro rF_BNum (by decide), ha6_r rF_BNum (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hBN],
    by change memRead w6.mem (outBase + 4) = _; rw [h6ag _ (add_ne_add_left_dr (by decide)), h5w, h4ro rF_Denom (by decide), h3ro rF_Denom (by decide), h2ro rF_Denom (by decide), h1ro rF_Denom (by decide), ha6_r rF_Denom (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hDen],
    by change memRead w6.mem (outBase + 5) = _; rw [h6w, h5ro rF_NumPts (by decide), h4ro rF_NumPts (by decide), h3ro rF_NumPts (by decide), h2ro rF_NumPts (by decide), h1ro rF_NumPts (by decide), ha6_r rF_NumPts (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), hNP],
    fun addr hlt => by
      have hltO : addr < outBase := Nat.lt_trans hlt (Nat.lt_add_of_pos_right (by decide))
      change memRead w6.mem addr = _
      rw [h6ag addr (lt_imp_ne_add_dr hltO), h5ag addr (lt_imp_ne_add_dr hltO),
          h4ag addr (lt_imp_ne_add_dr hltO), h3ag addr (lt_imp_ne_add_dr hltO),
          h2ag addr (lt_imp_ne_add_dr hltO), h1ag addr (Nat.ne_of_lt hltO)]
      change memRead a2.mem addr = memRead s.mem addr; rw [h2m, h1m],
    by change w6.inp = s.inp; rw [h6wi, h5wi, h4wi, h3wi, h2wi, h1wi]; change a2.inp = s.inp; rw [h2i, h1i],
    by change w6.out = s.out; rw [h6wo, h5wo, h4wo, h3wo, h2wo, h1wo]; change a2.out = s.out; rw [h2ou, h1ou]⟩

private theorem progDR_finPart4B_execIn {L_in jobsLen numPts aS aN bS bN denom bFinal B M : ℕ}
    {xs : List ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 8 ≤ B)
    (hlen_eq : xs.length = 11 + jobsLen + 2 * numPts) (hlen_L : xs.length ≤ L_in)
    (hMemIn : ∀ j (hj : j < xs.length), memRead s.mem j = xs[j])
    (hSrc : s.regs rF_PtsSrc = 11 + jobsLen) (hDst : s.regs rF_PtsDst = xs.length + 48 + 6)
    (hLim : s.regs rDR_Lim = 2 * numPts) (hOB : s.regs rF_OutBase = xs.length + 48)
    (hBF : s.regs rF_BFinal = bFinal)
    (hH0 : memRead s.mem (xs.length + 48) = aS) (hH1 : memRead s.mem (xs.length + 48 + 1) = aN)
    (hH2 : memRead s.mem (xs.length + 48 + 2) = bS) (hH3 : memRead s.mem (xs.length + 48 + 3) = bN)
    (hH4 : memRead s.mem (xs.length + 48 + 4) = denom) (hH5 : memRead s.mem (xs.length + 48 + 5) = numPts)
    (hB_val : xs.length + 48 + 6 + 2 * numPts < 2 ^ B)
    (hM_val : xs.length + 48 + 6 + 2 * numPts ≤ M) :
    let outPayload := [aS, aN, bS, bN, denom, numPts] ++ xs.drop (11 + jobsLen)
    ∃ s' : RAMState 80,
      progDR_finPart4B.ExecIn s s' (16 * L_in + 16) B M ∧
      s'.Bounded B M ∧
      s'.regs (emb32_80_dr (uReg 18)) = bFinal ∧
      s'.regs (emb32_80_dr (uReg 19)) = xs.length + 48 ∧
      s'.regs (emb32_80_dr (uReg 20)) = outPayload.length ∧
      (∀ j (hj : j < outPayload.length), memRead s'.mem (xs.length + 48 + j) = outPayload[j]) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro outPayload
  set bp := xs.length
  set outBase := bp + 48
  have hdrop_len : (xs.drop (11 + jobsLen)).length = 2 * numPts := by simp; omega
  have hout_len : outPayload.length = 6 + 2 * numPts := by dsimp only [outPayload]; simp [hdrop_len]; omega
  have h256 : 256 ≤ 2 ^ B := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hB; omega
  have h0B : (bitsOfNat 0).length ≤ B := by simp [bitsOfNat]
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by omega)
  have h6B : (bitsOfNat 6).length ≤ B := bitsLen_of_lt (by omega)
  let InvP : ℕ → RAMState 80 → Prop := fun j u =>
    u.Bounded B M ∧
    u.regs rDR_Idx = j ∧ u.regs rDR_Lim = 2 * numPts ∧
    u.regs rDR_Cond = (if j < 2 * numPts then 1 else 0) ∧
    u.regs rF_PtsSrc = 11 + jobsLen ∧ u.regs rF_PtsDst = outBase + 6 ∧
    u.regs rF_OutBase = outBase ∧ u.regs rF_BFinal = bFinal ∧
    (∀ addr < outBase + 6, memRead u.mem addr = memRead s.mem addr) ∧
    (∀ i, i < j → ∀ hi : i < 2 * numPts, memRead u.mem (outBase + 6 + i) = xs[11 + jobsLen + i]'(by omega)) ∧
    u.inp = s.inp ∧ u.out = s.out
  have hloop := forLoop_execIn rDR_Idx rDR_Lim rDR_Cond (by decide) (by decide) (by decide)
    (seqList [.add rF_PtsSrc rDR_Idx rDR_T1, .loadArr rDR_T1 rDR_T2, .add rF_PtsDst rDR_Idx rDR_T1, .storeArr rDR_T1 rDR_T2])
    (2 * numPts) 4 B M (by omega) (bitsLen_of_lt (by omega)) InvP
    (fun j hj u hu => by
      obtain ⟨ubd, uI, uL, uC, uSrc, uDst, uOB, uBF, uPre, uCopied, uIn, uOu⟩ := hu
      refine ⟨ubd, uI, uL, by simp [uC, hj], ?_⟩
      let v1 := u.setReg rDR_T1 (11 + jobsLen + j)
      have hv1 : (RAMProg.add rF_PtsSrc rDR_Idx rDR_T1).ExecIn u v1 1 B M := by
        simpa [v1, uSrc, uI] using execIn_add (a := rF_PtsSrc) (b := rDR_Idx) (dst := rDR_T1) ubd (by rw [uSrc, uI]; exact bitsLen_of_lt (by omega))
      have bv1 : v1.Bounded B M := ubd.setReg (bitsLen_of_lt (by omega))
      let val := xs[11 + jobsLen + j]'(by omega)
      have hread : memRead u.mem (11 + jobsLen + j) = val := by
        rw [uPre (11 + jobsLen + j) (by omega), hMemIn _ (by omega)]
      let v2 := v1.setReg rDR_T2 val
      have hv2 : (RAMProg.loadArr rDR_T1 rDR_T2).ExecIn v1 v2 1 B M := by
        have h := execIn_loadArr (addr := rDR_T1) (dst := rDR_T2) bv1
        have h1 : v1.regs rDR_T1 = 11 + jobsLen + j := by simp only [v1, RAMState.setReg, Function.update_self]
        rw [h1] at h; change (RAMProg.loadArr rDR_T1 rDR_T2).ExecIn v1 (v1.setReg rDR_T2 (memRead u.mem (11 + jobsLen + j))) 1 B M at h
        rw [hread] at h; exact h
      have bv2 : v2.Bounded B M := (hv2.choose_spec.2.invariants).2.1
      let v3 := v2.setReg rDR_T1 (outBase + 6 + j)
      have hv3 : (RAMProg.add rF_PtsDst rDR_Idx rDR_T1).ExecIn v2 v3 1 B M := by
        have h2D : v2.regs rF_PtsDst = outBase + 6 := by
          simp only [v2, v1, RAMState.setReg, Function.update_of_ne (by decide : rF_PtsDst ≠ rDR_T2),
            Function.update_of_ne (by decide : rF_PtsDst ≠ rDR_T1), uDst]
        have h2I : v2.regs rDR_Idx = j := by
          simp only [v2, v1, RAMState.setReg, Function.update_of_ne (by decide : rDR_Idx ≠ rDR_T2),
            Function.update_of_ne (by decide : rDR_Idx ≠ rDR_T1), uI]
        simpa [v3, h2D, h2I] using execIn_add (a := rF_PtsDst) (b := rDR_Idx) (dst := rDR_T1) bv2 (by rw [h2D, h2I]; exact bitsLen_of_lt (by omega))
      have bv3 : v3.Bounded B M := bv2.setReg (bitsLen_of_lt (by omega))
      let v4 : RAMState 80 := { v3 with mem := memWrite u.mem (outBase + 6 + j) val }
      have hv4 : (RAMProg.storeArr rDR_T1 rDR_T2).ExecIn v3 v4 1 B M := by
        have h31 : v3.regs rDR_T1 = outBase + 6 + j := by simp only [v3, RAMState.setReg, Function.update_self]
        have h32 : v3.regs rDR_T2 = val := by
          simp only [v3, v2, RAMState.setReg, Function.update_of_ne (by decide : rDR_T2 ≠ rDR_T1), Function.update_self]
        have h := execIn_storeArr (addr := rDR_T1) (val := rDR_T2) bv3 (by rw [h31]; omega)
        rw [h31, h32] at h; exact h
      have bv4 : v4.Bounded B M := (hv4.choose_spec.2.invariants).2.1
      have hj1B : (bitsOfNat (j + 1)).length ≤ B := bitsLen_of_lt (by omega)
      have hv4_r : ∀ r : Fin 80, r ≠ rDR_T1 → r ≠ rDR_T2 → v4.regs r = u.regs r := fun r h1 h2 => by
        simp only [v4, v3, v2, v1, RAMState.setReg, Function.update_of_ne h1, Function.update_of_ne h2]
      have hiteJ : (bitsOfNat (if j + 1 < 2 * numPts then 1 else 0)).length ≤ B := by
        split_ifs <;> exact bitsLen_of_lt (by omega)
      refine ⟨v4, (hv1.seq (hv2.seq (hv3.seq hv4))).mono (by omega) le_rfl le_rfl, bv4,
        by rw [hv4_r rDR_Idx (by decide) (by decide), uI],
        by rw [hv4_r rDR_Lim (by decide) (by decide), uL],
        ((bv4.setReg h1B).setReg hj1B).setReg hiteJ,
        by simp only [RAMState.setReg, Function.update_of_ne (by decide : rDR_Idx ≠ rDR_Cond), Function.update_self],
        by simp only [RAMState.setReg, Function.update_of_ne (by decide : rDR_Lim ≠ rDR_Cond),
             Function.update_of_ne (by decide : rDR_Lim ≠ rDR_Idx)]
           rw [hv4_r rDR_Lim (by decide) (by decide), uL],
        by simp only [RAMState.setReg, Function.update_self],
        by simp only [RAMState.setReg, Function.update_of_ne (by decide : rF_PtsSrc ≠ rDR_Cond),
             Function.update_of_ne (by decide : rF_PtsSrc ≠ rDR_Idx)]
           rw [hv4_r rF_PtsSrc (by decide) (by decide), uSrc],
        by simp only [RAMState.setReg, Function.update_of_ne (by decide : rF_PtsDst ≠ rDR_Cond),
             Function.update_of_ne (by decide : rF_PtsDst ≠ rDR_Idx)]
           rw [hv4_r rF_PtsDst (by decide) (by decide), uDst],
        by simp only [RAMState.setReg, Function.update_of_ne (by decide : rF_OutBase ≠ rDR_Cond),
             Function.update_of_ne (by decide : rF_OutBase ≠ rDR_Idx)]
           rw [hv4_r rF_OutBase (by decide) (by decide), uOB],
        by simp only [RAMState.setReg, Function.update_of_ne (by decide : rF_BFinal ≠ rDR_Cond),
             Function.update_of_ne (by decide : rF_BFinal ≠ rDR_Idx)]
           rw [hv4_r rF_BFinal (by decide) (by decide), uBF],
        fun addr hlt => by
          change memRead (memWrite u.mem (outBase + 6 + j) val) addr = _
          rw [memRead_memWrite, ite_eq_right_iff.mpr (fun h => by omega), uPre addr hlt],
        fun i hi _ => by
          change memRead (memWrite u.mem (outBase + 6 + j) val) (outBase + 6 + i) = _
          by_cases hij : i = j
          · subst hij; simp [memRead_memWrite, val]
          · rw [memRead_memWrite, ite_eq_right_iff.mpr (fun h => by omega)]; exact uCopied i (by omega) (by omega),
        uIn, uOu⟩)
    (fun u hu => ⟨hu.1, by simp [hu.2.2.2.1]⟩)
    hs_bd hLim
    (by
      have hite0 : (bitsOfNat (if 0 < 2 * numPts then 1 else 0)).length ≤ B := by
        split_ifs <;> exact bitsLen_of_lt (by omega)
      refine ⟨(hs_bd.setReg h0B).setReg hite0,
        by simp only [RAMState.setReg, Function.update_of_ne (by decide : rDR_Idx ≠ rDR_Cond), Function.update_self],
        by simp only [RAMState.setReg, Function.update_of_ne (by decide : rDR_Lim ≠ rDR_Cond),
             Function.update_of_ne (by decide : rDR_Lim ≠ rDR_Idx), hLim],
        by simp only [RAMState.setReg, Function.update_self],
        by simp only [RAMState.setReg, Function.update_of_ne (by decide : rF_PtsSrc ≠ rDR_Cond),
             Function.update_of_ne (by decide : rF_PtsSrc ≠ rDR_Idx), hSrc],
        by simp only [RAMState.setReg, Function.update_of_ne (by decide : rF_PtsDst ≠ rDR_Cond),
             Function.update_of_ne (by decide : rF_PtsDst ≠ rDR_Idx), hDst],
        by simp only [RAMState.setReg, Function.update_of_ne (by decide : rF_OutBase ≠ rDR_Cond),
             Function.update_of_ne (by decide : rF_OutBase ≠ rDR_Idx), hOB],
        by simp only [RAMState.setReg, Function.update_of_ne (by decide : rF_BFinal ≠ rDR_Cond),
             Function.update_of_ne (by decide : rF_BFinal ≠ rDR_Idx), hBF],
        fun _ _ => rfl, fun i hi _ => by omega, rfl, rfl⟩)
  obtain ⟨q0, ⟨bq0, _, hq0L, _, _, _, hq0OB, hq0BF, hq0Pre, hq0Cop, hq0In, hq0Ou⟩, hq0_ex⟩ := hloop
  let q1 := q0.setReg (emb32_80_dr (uReg 18)) bFinal
  have hq1 : (RAMProg.copy rF_BFinal (emb32_80_dr (uReg 18))).ExecIn q0 q1 1 B M := by
    simpa [q1, hq0BF] using execIn_copy (src := rF_BFinal) (dst := emb32_80_dr (uReg 18)) bq0
  have bq1 : q1.Bounded B M := (hq1.choose_spec.2.invariants).2.1
  let q2 := q1.setReg (emb32_80_dr (uReg 19)) outBase
  have hq2 : (RAMProg.copy rF_OutBase (emb32_80_dr (uReg 19))).ExecIn q1 q2 1 B M := by
    have h1ob' : q1.regs rF_OutBase = outBase := by
      simp only [q1, RAMState.setReg, Function.update_of_ne (by decide : rF_OutBase ≠ emb32_80_dr (uReg 18)), hq0OB]
    simpa [q2, h1ob'] using execIn_copy (src := rF_OutBase) (dst := emb32_80_dr (uReg 19)) bq1
  have bq2 : q2.Bounded B M := (hq2.choose_spec.2.invariants).2.1
  let q3 := q2.setReg rDR_T1 6
  have hq3 : (RAMProg.setConst rDR_T1 6).ExecIn q2 q3 1 B M := execIn_setConst bq2 h6B
  have bq3 : q3.Bounded B M := bq2.setReg h6B
  let q4 := q3.setReg (emb32_80_dr (uReg 20)) (6 + 2 * numPts)
  have hq4 : (RAMProg.add rDR_T1 rDR_Lim (emb32_80_dr (uReg 20))).ExecIn q3 q4 1 B M := by
    have h3L : q3.regs rDR_Lim = 2 * numPts := by
      simp only [q3, q2, q1, RAMState.setReg, Function.update_of_ne (by decide : rDR_Lim ≠ rDR_T1),
        Function.update_of_ne (by decide : rDR_Lim ≠ emb32_80_dr (uReg 19)),
        Function.update_of_ne (by decide : rDR_Lim ≠ emb32_80_dr (uReg 18)), hq0L]
    have h31 : q3.regs rDR_T1 = 6 := by simp only [q3, RAMState.setReg, Function.update_self]
    simpa [q4, h3L, h31] using execIn_add (a := rDR_T1) (b := rDR_Lim) (dst := emb32_80_dr (uReg 20)) bq3
      (by rw [h31, h3L]; exact bitsLen_of_lt (by omega))
  have bq4 : q4.Bounded B M := bq3.setReg (bitsLen_of_lt (by omega))
  refine ⟨q4, (hq0_ex.seq (hq1.seq (hq2.seq (hq3.seq hq4)))).mono (by omega) le_rfl le_rfl,
    bq4,
    by simp only [q4, q3, q2, q1, RAMState.setReg,
         Function.update_of_ne (by decide : emb32_80_dr (uReg 18) ≠ emb32_80_dr (uReg 20)),
         Function.update_of_ne (by decide : emb32_80_dr (uReg 18) ≠ rDR_T1),
         Function.update_of_ne (by decide : emb32_80_dr (uReg 18) ≠ emb32_80_dr (uReg 19)),
         Function.update_self],
    by simp only [q4, q3, q2, RAMState.setReg,
         Function.update_of_ne (by decide : emb32_80_dr (uReg 19) ≠ emb32_80_dr (uReg 20)),
         Function.update_of_ne (by decide : emb32_80_dr (uReg 19) ≠ rDR_T1),
         Function.update_self],
    by simp only [q4, RAMState.setReg, Function.update_self, hout_len],
    fun j hj => by
      change memRead q0.mem (outBase + j) = outPayload[j]
      by_cases hj6 : j < 6
      · rw [hq0Pre (outBase + j) (by omega)]
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
        · simpa [outPayload] using hH0
        · simpa [outPayload] using hH1
        · simpa [outPayload] using hH2
        · simpa [outPayload] using hH3
        · simpa [outPayload] using hH4
        · simpa [outPayload] using hH5
      · have hj' : j - 6 < 2 * numPts := by omega
        have heq_idx : outBase + j = outBase + 6 + (j - 6) := by omega
        rw [heq_idx, hq0Cop (j - 6) hj' hj']
        dsimp only [outPayload]
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_cons, List.length_nil, List.getElem_drop],
    hq0In, hq0Ou⟩

private theorem progDR_finPart4_execIn {L_in jobsLen numPts aS aN bS bN denom bFinal B M : ℕ}
    {xs : List ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 8 ≤ B)
    (hlen_eq : xs.length = 11 + jobsLen + 2 * numPts) (hlen_L : xs.length ≤ L_in)
    (hMemIn : ∀ j (hj : j < xs.length), memRead s.mem j = xs[j])
    (hPar : s.regs rDR_Par = xs.length)
    (hOutB : memRead s.mem (xs.length + pOutBase) = xs.length + 48)
    (hJL : memRead s.mem (xs.length + pJobsLen) = jobsLen)
    (hAS : s.regs rF_ASign = aS) (hAN : s.regs rF_ANum = aN)
    (hBS : s.regs rF_BSign = bS) (hBN : s.regs rF_BNum = bN)
    (hDen : s.regs rF_Denom = denom) (hNP : s.regs rF_NumPts = numPts)
    (hBF : s.regs rF_BFinal = bFinal)
    (hB_val : xs.length + 48 + 6 + 2 * numPts < 2 ^ B)
    (hM_val : xs.length + 48 + 6 + 2 * numPts ≤ M) :
    let outPayload := [aS, aN, bS, bN, denom, numPts] ++ xs.drop (11 + jobsLen)
    ∃ s' : RAMState 80,
      progDR_finPart4.ExecIn s s' (16 * L_in + 45) B M ∧
      s'.Bounded B M ∧
      s'.regs (emb32_80_dr (uReg 18)) = bFinal ∧
      s'.regs (emb32_80_dr (uReg 19)) = xs.length + 48 ∧
      s'.regs (emb32_80_dr (uReg 20)) = outPayload.length ∧
      (∀ j (hj : j < outPayload.length), memRead s'.mem (xs.length + 48 + j) = outPayload[j]) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro outPayload
  obtain ⟨s1, hs1, bs1, h1src, h1dst, h1lim, h1ob, h1bf, h1h0, h1h1, h1h2, h1h3, h1h4, h1h5, h1in, h1i, h1ou⟩ :=
    progDR_finPart4A_execIn hs_bd hB hlen_eq hPar hOutB hJL hAS hAN hBS hBN hDen hNP hBF hB_val hM_val
  obtain ⟨s2, hs2, bs2, h2r18, h2r19, h2r20, h2mem, h2i, h2ou⟩ :=
    progDR_finPart4B_execIn bs1 hB hlen_eq hlen_L (fun j hj => by rw [h1in j hj]; exact hMemIn j hj)
      h1src h1dst h1lim h1ob h1bf h1h0 h1h1 h1h2 h1h3 h1h4 h1h5 hB_val hM_val
  exact ⟨s2, (hs1.seq hs2).mono (by omega) le_rfl le_rfl, bs2, h2r18, h2r19, h2r20, h2mem,
    h2i.trans h1i, h2ou.trans h1ou⟩

/-- Complete Stage 2B finalizer (`progDR_finalizeOutput`). -/
def progDR_finalizeOutput : RAMProg 80 :=
  seqList [progDR_finPart1, progDR_finPart2, progDR_finPart3A, progDR_finPart3B, progDR_finPart4]

theorem progDR_finalizeOutput_execIn (k_cut c_B c_B0 c_den c_den0 g_inv : ℕ)
    {L_in bJobs bIn nS q t h aZ bZ N numPts numJobs jobsLen B M : ℕ}
    {xs : List ℕ} {jobs : List DWJob} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 10 ≤ B)
    (hq : 1 ≤ q) (hlen_eq : xs.length = 11 + jobsLen + 2 * numPts) (hlen_L : xs.length ≤ L_in)
    (hMemIn : ∀ j (hj : j < xs.length), memRead s.mem j = xs[j])
    (hPar : s.regs rDR_Par = xs.length)
    (hHdr : DRHeaderAt s.mem xs.length bJobs xs.length bIn nS q t h aZ bZ N numPts numJobs jobsLen)
    (hSched : DRSchedAt k_cut c_B c_B0 c_den c_den0 g_inv s.mem xs.length t h aZ bZ N numPts)
    (hValid : ∀ jb ∈ jobs, ValidJob (8 * t + 2) h k_cut bJobs jb)
    (hAcc : DRAccAt s.mem xs.length (evalJobsFold (dwSchedule (8 * t + 2) h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv) k_cut jobs))
    (hM_val : xs.length + 48 + 6 + 2 * numPts ≤ M)
    (hB_val :
      let L := 8 * t + 2
      let sc := dwSchedule L h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv
      let sv := 6 * q - 5
      let D_tot := 108 * sv * sv * 2 ^ (2 * sc.L_prec + k_cut + 2)
      let D_max := 2 ^ dwMaxQubits L h k_cut
      let P_u := 4 * D_max * D_max * sc.M_nat + 200 * dwMaxQubits L h k_cut + 4 * sc.M_nat
      let K_pol := P_u * (jobs.length * (1 + bJobs) + nS + max aZ bZ + 2)
      let denom := 2 ^ dwParamBDenom c_den c_den0 N
      xs.length + 48 + 6 + 2 * numPts + 16 * D_tot * K_pol * denom +
        18 * nS * sv * (sv + 2) + 2 * (aZ + bZ + 2) + 2 * bIn + 1024 < 2 ^ B) :
    let L := 8 * t + 2
    let sc := dwSchedule L h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv
    let acc := evalJobsFold sc k_cut jobs
    let sv := 6 * q - 5
    let D_tot : ℕ := 108 * sv * sv * 2 ^ (2 * sc.L_prec + k_cut + 2)
    let N_z0 : ℤ := 216 * (sv : ℤ) * (sv : ℤ) * acc.2.2.2
    let N_F : ℤ := 27 * (sv : ℤ) * (sv : ℤ) * (2 : ℤ) ^ (k_cut + 2) * acc.1
    let N_J : ℤ := 9 * (sv : ℤ) * ((sv : ℤ) + 2) * (nS : ℤ) * (2 : ℤ) ^ (k_cut + 2) * acc.2.1
    let N_Lam : ℤ := ((sv : ℤ) + 2) * ((sv : ℤ) + 2) * (2 : ℤ) ^ (k_cut + 2) * acc.2.2.1
    let N_z' : ℤ := N_z0 - N_F - N_J
    let N_a : ℤ := N_z' + N_Lam * (zDec aZ + 1)
    let N_b : ℤ := N_z' + N_Lam * (zDec bZ - 1)
    let denom : ℕ := 2 ^ dwParamBDenom c_den c_den0 N
    let aSM := intToSignMag (Int.tdiv (N_a * (denom : ℤ)) (D_tot : ℤ))
    let bSM := intToSignMag (Int.tdiv (N_b * (denom : ℤ)) (D_tot : ℤ))
    let bFinal := max bIn (max denom (max aSM.2 (max bSM.2 (numPts + 1))))
    let outPayload := [if aSM.1 then 1 else 0, aSM.2, if bSM.1 then 1 else 0, bSM.2, denom, numPts] ++
      xs.drop (11 + jobsLen)
    ∃ s' : RAMState 80,
      progDR_finalizeOutput.ExecIn s s' (16 * L_in + 520) B M ∧
      s'.Bounded B M ∧
      s'.regs (emb32_80_dr (uReg 18)) = bFinal ∧
      s'.regs (emb32_80_dr (uReg 19)) = xs.length + 48 ∧
      s'.regs (emb32_80_dr (uReg 20)) = outPayload.length ∧
      (∀ j (hj : j < outPayload.length), memRead s'.mem (xs.length + 48 + j) = outPayload[j]) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro L sc acc sv D_tot N_z0 N_F N_J N_Lam N_z' N_a N_b denom aSM bSM bFinal outPayload
  set D_max := 2 ^ dwMaxQubits L h k_cut
  set P_u := 4 * D_max * D_max * sc.M_nat + 200 * dwMaxQubits L h k_cut + 4 * sc.M_nat
  set K_pol := P_u * (jobs.length * (1 + bJobs) + nS + max aZ bZ + 2)
  change xs.length + 48 + 6 + 2 * numPts + 16 * D_tot * K_pol * denom +
    18 * nS * sv * (sv + 2) + 2 * (aZ + bZ + 2) + 2 * bIn + 1024 < 2 ^ B at hB_val
  have h16 : 16 * D_tot * K_pol * denom = 16 * (D_tot * K_pol * denom) := by ring
  rw [h16] at hB_val
  have hden1 : 1 ≤ denom := Nat.one_le_two_pow
  have hfin := fin_numerators_bounds (nS := nS) (B_acc := dwParamBAcc c_B c_B0 N aZ bZ) (g_inv := g_inv)
    (aZ := aZ) (bZ := bZ) hq hValid
  change 1 ≤ D_tot ∧ 1 ≤ K_pol ∧
    N_z0.natAbs ≤ D_tot * K_pol ∧ N_F.natAbs ≤ D_tot * K_pol ∧
    N_J.natAbs ≤ D_tot * K_pol ∧ N_Lam.natAbs ≤ D_tot * K_pol ∧
    (N_z0 - N_F).natAbs ≤ D_tot * K_pol ∧ N_z'.natAbs ≤ D_tot * K_pol ∧
    (N_Lam * (zDec aZ + 1)).natAbs ≤ D_tot * K_pol ∧
    (N_Lam * (zDec bZ - 1)).natAbs ≤ D_tot * K_pol ∧
    N_a.natAbs ≤ D_tot * K_pol ∧ N_b.natAbs ≤ D_tot * K_pol ∧
    432 * sv * sv ≤ 4 * D_tot ∧
    54 * sv * sv * 2 ^ (k_cut + 2) ≤ D_tot ∧
    18 * sv * (sv + 2) * nS * 2 ^ (k_cut + 2) ≤ D_tot * K_pol ∧
    2 * (sv + 2) * (sv + 2) * 2 ^ (k_cut + 2) ≤ D_tot at hfin
  obtain ⟨hD1, hK1, hNz0_b, hNF_b, hNJ_b, hNL_b, hNzF_b, hNzp_b, hLa_b, hLb_b, hNa_b, hNb_b,
          _, _, h18_b, h2s_b⟩ := hfin
  have hDK_le : D_tot * K_pol ≤ D_tot * K_pol * denom := Nat.le_mul_of_pos_right _ hden1
  have hD_le : D_tot ≤ D_tot * K_pol * denom := le_trans (Nat.le_mul_of_pos_right _ hK1) hDK_le
  have hden_le : denom ≤ D_tot * K_pol * denom := Nat.le_mul_of_pos_left _ (Nat.mul_pos hD1 hK1)
  have hNaD : N_a.natAbs * denom ≤ D_tot * K_pol * denom := Nat.mul_le_mul_right denom hNa_b
  have hNbD : N_b.natAbs * denom ≤ D_tot * K_pol * denom := Nat.mul_le_mul_right denom hNb_b
  have hα_le : (zDec aZ).natAbs ≤ aZ := by unfold zDec; split_ifs <;> simp <;> omega
  have hβ_le : (zDec bZ).natAbs ≤ bZ := by unfold zDec; split_ifs <;> simp <;> omega
  obtain ⟨s1, hs1, bs1, h1par, h1S, h1Sp2, _, h1PK2, h1Dtot, h1Nz0, h1NF, h1m, h1i, h1ou⟩ :=
    progDR_finPart1_execIn (bp := xs.length) (q := q) (L_prec := sc.L_prec) (k_cut := k_cut) (acc := acc)
      hs_bd hB hq hPar hHdr.2.2.2.2.1
      hSched.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSched.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hAcc
      (by show xs.length + 48 + 4 * D_tot + 2 * N_z0.natAbs + 2 * N_F.natAbs + 1024 < 2 ^ B; omega)
  obtain ⟨s2, hs2, bs2, h2par, h2Dtot, h2NLam, h2Nzp, h2m, h2i, h2ou⟩ :=
    progDR_finPart2_execIn (bp := xs.length) (nS := nS) (sv := sv) (k_cut := k_cut) (N_z0 := N_z0) (N_F := N_F) (acc := acc)
      bs1 (by omega) h1par (by rw [h1m]; exact hHdr.2.2.2.1) (h1m ▸ hAcc)
      h1S h1Sp2 h1PK2 h1Nz0 h1NF (by dsimp only [sv]; omega)
      (by show xs.length + 48 + 18 * sv * (sv + 2) * nS * 2 ^ (k_cut + 2) +
            2 * (sv + 2) * (sv + 2) * 2 ^ (k_cut + 2) + 18 * nS * sv * (sv + 2) +
            2 * (N_z0.natAbs + N_F.natAbs + N_J.natAbs + N_Lam.natAbs + (N_z0 - N_F).natAbs) + 256 < 2 ^ B; omega)
  rw [h1Dtot] at h2Dtot
  obtain ⟨s3, hs3, bs3, h3par, h3Dtot, h3Den, h3Na, h3Nb, h3m, h3i, h3ou⟩ :=
    progDR_finPart3A_execIn (bp := xs.length) (aZ := aZ) (bZ := bZ) (denom := denom) (N_z' := N_z') (N_Lam := N_Lam)
      bs2 (by omega) h2par (by rw [h2m, h1m]; exact hHdr.2.2.2.2.2.2.2.1)
      (by rw [h2m, h1m]; exact hHdr.2.2.2.2.2.2.2.2.1) (by rw [h2m, h1m]; exact hSched.2.2.2.2.2.2.1)
      h2NLam h2Nzp
      (by show xs.length + 48 + 2 * denom + 2 * ((zDec aZ).natAbs + (zDec bZ).natAbs + 2) +
            2 * (N_z'.natAbs + (N_Lam * (zDec aZ + 1)).natAbs + (N_Lam * (zDec bZ - 1)).natAbs +
              N_a.natAbs * denom + N_b.natAbs * denom) + 256 < 2 ^ B; omega)
  rw [h2Dtot] at h3Dtot
  obtain ⟨s4, hs4, bs4, h4par, h4as, h4an, h4bs, h4bn, h4den, h4np, h4bf, h4m, h4i, h4ou⟩ :=
    progDR_finPart3B_execIn (bp := xs.length) (D_tot := D_tot) (denom := denom) (bIn := bIn) (numPts := numPts)
      (numA := N_a * (denom : ℤ)) (numB := N_b * (denom : ℤ))
      bs3 (by omega) h3par
      (by rw [h3m, h2m, h1m]; exact hHdr.2.2.1)
      (by rw [h3m, h2m, h1m]; exact hHdr.2.2.2.2.2.2.2.2.2.2.1)
      h3Dtot h3Den h3Na h3Nb (by omega) (by omega)
  have hm4 : s4.mem = s.mem := by rw [h4m, h3m, h2m, h1m]
  obtain ⟨s5, hs5, bs5, h5r18, h5r19, h5r20, h5mem, h5i, h5ou⟩ :=
    progDR_finPart4_execIn (L_in := L_in) (jobsLen := jobsLen) (numPts := numPts)
      (aS := if aSM.1 then 1 else 0) (aN := aSM.2) (bS := if bSM.1 then 1 else 0) (bN := bSM.2)
      (denom := denom) (bFinal := bFinal)
      bs4 (by omega) hlen_eq hlen_L
      (fun j hj => by rw [hm4]; exact hMemIn j hj) h4par
      (by rw [hm4]; exact hSched.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hm4]; exact hHdr.2.2.2.2.2.2.2.2.2.2.2.2)
      h4as h4an h4bs h4bn h4den h4np h4bf (by omega) hM_val
  exact ⟨s5, (hs1.seq (hs2.seq (hs3.seq (hs4.seq hs5)))).mono (by omega) le_rfl le_rfl,
    bs5, h5r18, h5r19, h5r20, h5mem, h5i.trans (h4i.trans (h3i.trans (h2i.trans h1i))),
    h5ou.trans (h4ou.trans (h3ou.trans (h2ou.trans h1ou)))⟩

/-! ## Section 4: Master Stage 2B Program & `dwRunStageFn_polyTimeComputable` -/

/-- Explicit polynomial memory bound for Stage 2B (`drMemPoly`). -/
noncomputable def drMemPoly (c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv : ℕ) : Polynomial ℕ :=
  C 2 * X + C 60 + C 3 * drLinPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv +
    C 5 * drDMaxPoly c_t_g c_t0_g k_cut * drDMaxPoly c_t_g c_t0_g k_cut

/-- Explicit linear bit-width polynomial for Stage 2B (`drBitsPoly = 24 * drLinPoly`). -/
noncomputable def drBitsPoly (c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv : ℕ) : Polynomial ℕ :=
  C 24 * drLinPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv

/-- Explicit polynomial step / output-budget bound for Stage 2B (`drStepsPoly`). -/
noncomputable def drStepsPoly (c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv : ℕ) : Polynomial ℕ :=
  C 50000 * (X + C 2) ^ 2 * (drLinPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv) ^ 2 *
    (drDMaxPoly c_t_g c_t0_g k_cut) ^ 3 * drDenomPoly c_den c_den0

private lemma drHeaderAt_of_agree {mem1 mem2 : List ℕ} {bp bJobs len bIn nS q t h aZ bZ N numPts numJobs jobsLen : ℕ}
    (hH : DRHeaderAt mem1 bp bJobs len bIn nS q t h aZ bZ N numPts numJobs jobsLen)
    (hag : ∀ addr < bp + 13, memRead mem2 addr = memRead mem1 addr) :
    DRHeaderAt mem2 bp bJobs len bIn nS q t h aZ bZ N numPts numJobs jobsLen := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hH
  exact ⟨by rw [hag _ (by dsimp only [pBJobs]; omega)]; exact h1,
         by rw [hag _ (by dsimp only [pLen]; omega)]; exact h2,
         by rw [hag _ (by dsimp only [pBIn]; omega)]; exact h3,
         by rw [hag _ (by dsimp only [pNS]; omega)]; exact h4,
         by rw [hag _ (by dsimp only [pQ]; omega)]; exact h5,
         by rw [hag _ (by dsimp only [pT]; omega)]; exact h6,
         by rw [hag _ (by dsimp only [pH]; omega)]; exact h7,
         by rw [hag _ (by dsimp only [pAZ]; omega)]; exact h8,
         by rw [hag _ (by dsimp only [pBZ]; omega)]; exact h9,
         by rw [hag _ (by dsimp only [pN]; omega)]; exact h10,
         by rw [hag _ (by dsimp only [pNumPts]; omega)]; exact h11,
         by rw [hag _ (by dsimp only [pNumJobs]; omega)]; exact h12,
         by rw [hag _ (by dsimp only [pJobsLen]; omega)]; exact h13⟩

private lemma drSchedAt_of_agree {k_cut c_B c_B0 c_den c_den0 g_inv bp t h aZ bZ N numPts : ℕ}
    {mem1 mem2 : List ℕ}
    (hS : DRSchedAt k_cut c_B c_B0 c_den c_den0 g_inv mem1 bp t h aZ bZ N numPts)
    (hag : ∀ addr < bp + 41, memRead mem2 addr = memRead mem1 addr) :
    DRSchedAt k_cut c_B c_B0 c_den c_den0 g_inv mem2 bp t h aZ bZ N numPts := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
          h21, h22, h23, h24, h25, h26, h27, h28⟩ := hS
  exact ⟨by rw [hag _ (by dsimp only [pL]; omega)]; exact h1,
         by rw [hag _ (by dsimp only [pMaxDiam]; omega)]; exact h2,
         by rw [hag _ (by dsimp only [pMaxQ]; omega)]; exact h3,
         by rw [hag _ (by dsimp only [pMaxWt]; omega)]; exact h4,
         by rw [hag _ (by dsimp only [pBAcc]; omega)]; exact h5,
         by rw [hag _ (by dsimp only [pBDenom]; omega)]; exact h6,
         by rw [hag _ (by dsimp only [pDenom]; omega)]; exact h7,
         by rw [hag _ (by dsimp only [pScL]; omega)]; exact h8,
         by rw [hag _ (by dsimp only [pScP]; omega)]; exact h9,
         by rw [hag _ (by dsimp only [pScSb]; omega)]; exact h10,
         by rw [hag _ (by dsimp only [pScSp]; omega)]; exact h11,
         by rw [hag _ (by dsimp only [pScT]; omega)]; exact h12,
         by rw [hag _ (by dsimp only [pScM]; omega)]; exact h13,
         by rw [hag _ (by dsimp only [pScDelta]; omega)]; exact h14,
         by rw [hag _ (by dsimp only [pScTauOff]; omega)]; exact h15,
         by rw [hag _ (by dsimp only [pPowL]; omega)]; exact h16,
         by rw [hag _ (by dsimp only [pPowP]; omega)]; exact h17,
         by rw [hag _ (by dsimp only [pCNeg99]; omega)]; exact h18,
         by rw [hag _ (by dsimp only [pCPos1]; omega)]; exact h19,
         by rw [hag _ (by dsimp only [pPowK]; omega)]; exact h20,
         by rw [hag _ (by dsimp only [pPow2LK1]; omega)]; exact h21,
         by rw [hag _ (by dsimp only [pOutBase]; omega)]; exact h22,
         by rw [hag _ (by dsimp only [pBaseBonds]; omega)]; exact h23,
         by rw [hag _ (by dsimp only [pBaseH]; omega)]; exact h24,
         by rw [hag _ (by dsimp only [pBaseW]; omega)]; exact h25,
         by rw [hag _ (by dsimp only [pBaseOut]; omega)]; exact h26,
         by rw [hag _ (by dsimp only [pBaseT1]; omega)]; exact h27,
         by rw [hag _ (by dsimp only [pBaseT2]; omega)]; exact h28⟩

private lemma drLinPoly_lower (c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv L_in : ℕ) :
    let lin := (drLinPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in
    5000 ≤ lin ∧ 200 * L_in ≤ lin ∧ k_cut + 1 ≤ lin ∧
    c_t_g * (L_in + 3) + c_t0_g ≤ lin ∧
    c_B + c_B0 + c_den + c_den0 + 16 * g_inv + 256 ≤ lin := by
  intro lin
  have heq : lin = drLinCoeff c_t_g k_cut c_B c_den * L_in +
      drLinConst c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv := by
    simp only [lin, drLinPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hc : 200 + c_t_g ≤ drLinCoeff c_t_g k_cut c_B c_den := by
    unfold drLinCoeff
    have : c_t_g ≤ 60000 * (k_cut + 1) * c_t_g := by
      calc c_t_g = 1 * c_t_g := (one_mul _).symm
        _ ≤ 60000 * (k_cut + 1) * c_t_g := Nat.mul_le_mul_right _ (by omega)
    omega
  have hmul : (200 + c_t_g) * L_in ≤ drLinCoeff c_t_g k_cut c_B c_den * L_in :=
    Nat.mul_le_mul_right L_in hc
  have hmul_eq : (200 + c_t_g) * L_in = 200 * L_in + c_t_g * L_in := by ring
  have hk1 : 3 * c_t_g + c_t0_g + (k_cut + 1) ≤ 120000 * (k_cut + 1) * (c_t_g + c_t0_g + 1) := by
    have h1 : 3 * (c_t_g + c_t0_g + 1) ≤ 3 * ((k_cut + 1) * (c_t_g + c_t0_g + 1)) :=
      Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_left _ (by omega))
    have h2 : k_cut + 1 ≤ (k_cut + 1) * (c_t_g + c_t0_g + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : 4 * ((k_cut + 1) * (c_t_g + c_t0_g + 1)) ≤ 120000 * (k_cut + 1) * (c_t_g + c_t0_g + 1) := by
      have : 4 * ((k_cut + 1) * (c_t_g + c_t0_g + 1)) = 4 * (k_cut + 1) * (c_t_g + c_t0_g + 1) := by ring
      rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    omega
  have hct_eq : c_t_g * (L_in + 3) + c_t0_g = c_t_g * L_in + 3 * c_t_g + c_t0_g := by ring
  unfold drLinConst at heq
  omega

private lemma drPow_E_helpers {lin B : ℕ} (h5000 : 5000 ≤ lin) (hB : B = 24 * lin) :
    let E := 2 ^ lin
    100000 ≤ E ∧ 1000 * lin ≤ E ∧ lin < E ∧ E ^ 24 = 2 ^ B ∧
    (∀ k ≤ 24, E ^ k ≤ 2 ^ B) ∧
    (∀ a b c d, a ≤ E ^ c → b ≤ E ^ d → a * b ≤ E ^ (c + d)) := by
  intro E
  have hE1 : 1 ≤ E := Nat.one_le_two_pow
  have h100k : 100000 ≤ E := by
    have h1 : 100000 ≤ 2 ^ 17 := by decide
    exact le_trans h1 (Nat.pow_le_pow_right (by decide) (by omega))
  have h1000lin : 1000 * lin ≤ E := by
    have hsplit : E = 2048 * 2 ^ (lin - 11) := by
      dsimp only [E]
      rw [show lin = 11 + (lin - 11) by omega, pow_add]; norm_num
    have hlt : lin - 11 < 2 ^ (lin - 11) := Nat.lt_two_pow_self
    omega
  have hE24 : E ^ 24 = 2 ^ B := by
    dsimp only [E]; rw [← pow_mul, hB, mul_comm]
  refine ⟨h100k, h1000lin, Nat.lt_two_pow_self, hE24,
    fun k hk => by rw [← hE24]; exact Nat.pow_le_pow_right hE1 hk,
    fun a b c d ha hb => by rw [pow_add]; exact Nat.mul_le_mul ha hb⟩

private lemma drBits_phase1_bound (c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv L_in : ℕ) :
    let B := (drBitsPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in
    4 * (L_in + 1) ^ 3 + 3 * (2 ^ (L_in / 2)) + c_t_g * (L_in + 3) + c_t0_g + g_inv + 64 < 2 ^ B := by
  intro B
  set lin := (drLinPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in
  have hB_eq : B = 24 * lin := by
    simp only [B, drBitsPoly, lin, Polynomial.eval_mul, Polynomial.eval_C]
  have hlow := drLinPoly_lower c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv L_in
  change 5000 ≤ lin ∧ 200 * L_in ≤ lin ∧ k_cut + 1 ≤ lin ∧
    c_t_g * (L_in + 3) + c_t0_g ≤ lin ∧
    c_B + c_B0 + c_den + c_den0 + 16 * g_inv + 256 ≤ lin at hlow
  obtain ⟨h5000, hL, _, hct, hcb⟩ := hlow
  set E := 2 ^ lin
  have hEp := drPow_E_helpers h5000 hB_eq
  change 100000 ≤ E ∧ 1000 * lin ≤ E ∧ lin < E ∧ E ^ 24 = 2 ^ B ∧
    (∀ k ≤ 24, E ^ k ≤ 2 ^ B) ∧
    (∀ a b c d, a ≤ E ^ c → b ≤ E ^ d → a * b ≤ E ^ (c + d)) at hEp
  obtain ⟨h100k, _, hlinE, _, hEk, hEmul⟩ := hEp
  have hL1_le : L_in + 1 ≤ E := by omega
  have hL3 : (L_in + 1) ^ 3 ≤ E ^ 3 := Nat.pow_le_pow_left hL1_le 3
  have hhalf : 2 ^ (L_in / 2) ≤ E := Nat.pow_le_pow_right (by decide) (by omega)
  have hE1 : E ≤ E ^ 3 := le_self_pow₀ (by omega) (by decide)
  have hsum : 4 * (L_in + 1) ^ 3 + 3 * (2 ^ (L_in / 2)) + c_t_g * (L_in + 3) + c_t0_g + g_inv + 64 ≤ 10 * E ^ 3 := by
    omega
  have h10 : 10 * E ^ 3 < E ^ 4 := by
    have : 10 * E ^ 3 < E * E ^ 3 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    rwa [← pow_succ'] at this
  exact lt_of_le_of_lt hsum (lt_of_lt_of_le h10 (hEk 4 (by decide)))

private lemma drOneJobSteps_poly_bound
    {L_in maxQ maxWt k_cut D_max scT S_b S_p lin D_p : ℕ}
    (h5000 : 5000 ≤ lin) (hk1 : k_cut + 1 ≤ lin)
    (hmaxQ : maxQ ≤ lin) (hmaxWt : maxWt ≤ lin)
    (hT : scT ≤ lin) (hSb : S_b ≤ lin) (hSp : S_p ≤ lin)
    (hDp1 : 1 ≤ D_p) (hDmax_p : D_max ≤ D_p) :
    drOneJobSteps L_in maxQ maxWt k_cut D_max scT S_b S_p + 4 ≤
      5000 * (L_in + 2) * lin ^ 2 * D_p ^ 3 := by
  have h1_Dp3 : 1 ≤ D_p ^ 3 := Nat.pow_pos hDp1
  have hD_le_D2 : D_p ≤ D_p ^ 2 := le_self_pow₀ hDp1 (by decide)
  have hD2_le_D3 : D_p ^ 2 ≤ D_p ^ 3 := Nat.pow_le_pow_right hDp1 (by decide)
  have hD_le_D3 : D_p ≤ D_p ^ 3 := le_trans hD_le_D2 hD2_le_D3
  have hlin_le_lin2 : lin ≤ lin ^ 2 := le_self_pow₀ (by omega) (by decide)
  unfold drOneJobSteps drEvalJobSteps
  dsimp only
  have hsb : (3 + (L_in * 10 + 3) + (2 + (maxQ * 5 + 3)) + 2 + (maxQ * 5 + 3)) +
      (3 + (maxQ * 38 + 3)) + (2 + (L_in * (10 * maxQ + 16 * maxQ + 54) + 3) + 3) ≤
      100 * (L_in + 2) * lin := by
    have h1 : L_in * (10 * maxQ + 16 * maxQ + 54) ≤ (L_in + 2) * (27 * lin) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (L_in + 2) * (27 * lin) = 27 * ((L_in + 2) * lin) := by ring
    have h3 : lin ≤ (L_in + 2) * lin := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : 100 * (L_in + 2) * lin = 100 * ((L_in + 2) * lin) := by ring
    have h5 : L_in ≤ (L_in + 2) * lin := le_trans (by omega) (Nat.le_mul_of_pos_right (L_in + 2) (by omega))
    omega
  have hbm : (D_max * (D_max * 9 + 7) + 3) + 1 + (maxWt * ((D_max * 84 + 9) + 4) + 3) ≤
      150 * lin * D_p ^ 2 := by
    have h1 : D_max * (D_max * 9 + 7) ≤ 16 * D_p ^ 2 := by
      have : D_max * (D_max * 9 + 7) ≤ D_p * (D_p * 9 + 7 * D_p) :=
        Nat.mul_le_mul hDmax_p (by omega)
      have hring : D_p * (D_p * 9 + 7 * D_p) = 16 * D_p ^ 2 := by ring
      omega
    have h2 : maxWt * (D_max * 84 + 9 + 4) ≤ 97 * (lin * D_p ^ 2) := by
      have : maxWt * (D_max * 84 + 9 + 4) ≤ lin * (97 * D_p) :=
        Nat.mul_le_mul hmaxWt (by omega)
      have : lin * (97 * D_p) ≤ lin * (97 * D_p ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 97 hD_le_D2)
      have hring : lin * (97 * D_p ^ 2) = 97 * (lin * D_p ^ 2) := by ring
      omega
    have h3 : D_p ^ 2 ≤ lin * D_p ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : 150 * lin * D_p ^ 2 = 150 * (lin * D_p ^ 2) := by ring
    omega
  have hns : 2 * (D_max * (D_max * (D_max * 42 + 20) + 7) + 3) + D_max * (D_max * 105 + 28) + 40 ≤
      400 * D_p ^ 3 := by
    have h1 : D_max * (D_max * (D_max * 42 + 20) + 7) ≤ 69 * D_p ^ 3 := by
      have : D_max * (D_max * (D_max * 42 + 20) + 7) ≤ D_p * (D_p * (D_p * 42 + 20 * D_p) + 7 * D_p ^ 2) :=
        Nat.mul_le_mul hDmax_p (Nat.add_le_add (Nat.mul_le_mul hDmax_p (by omega)) (by omega))
      have hring : D_p * (D_p * (D_p * 42 + 20 * D_p) + 7 * D_p ^ 2) = 69 * D_p ^ 3 := by ring
      omega
    have h2 : D_max * (D_max * 105 + 28) ≤ 133 * D_p ^ 2 := by
      have : D_max * (D_max * 105 + 28) ≤ D_p * (D_p * 105 + 28 * D_p) := Nat.mul_le_mul hDmax_p (by omega)
      have hring : D_p * (D_p * 105 + 28 * D_p) = 133 * D_p ^ 2 := by ring
      omega
    omega
  have hquad : ∀ c1 c2 : ℕ, D_max * (D_max * c1 + c2) ≤ (c1 + c2) * D_p ^ 2 := fun c1 c2 => by
    have h1 : D_max * (D_max * c1 + c2) ≤ D_p * (D_p * c1 + c2 * D_p) :=
      Nat.mul_le_mul hDmax_p (Nat.add_le_add (Nat.mul_le_mul_right c1 hDmax_p) (Nat.le_mul_of_pos_right c2 hDp1))
    have h2 : D_p * (D_p * c1 + c2 * D_p) = (c1 + c2) * D_p ^ 2 := by ring
    omega
  have hq11 := hquad 11 7; have hq38 := hquad 38 7; have hq20 := hquad 20 7
  have hq12 := hquad 12 7; have hq42 := hquad 42 7
  set ns := 2 * (D_max * (D_max * (D_max * 42 + 20) + 7) + 3) + D_max * (D_max * 105 + 28) + 40
  have hSb_ns : S_b * (ns + 4) ≤ 404 * (lin * D_p ^ 3) := by
    have h1 : S_b * (ns + 4) ≤ lin * (404 * D_p ^ 3) := Nat.mul_le_mul hSb (by omega)
    have h2 : lin * (404 * D_p ^ 3) = 404 * (lin * D_p ^ 3) := by ring
    omega
  have hSp_ns : S_p * (ns + 4) ≤ 404 * (lin * D_p ^ 3) := by
    have h1 : S_p * (ns + 4) ≤ lin * (404 * D_p ^ 3) := Nat.mul_le_mul hSp (by omega)
    have h2 : lin * (404 * D_p ^ 3) = 404 * (lin * D_p ^ 3) := by ring
    omega
  set bis := 30 + ((D_max * (D_max * 11 + 7) + 3) + (D_max * (D_max * 38 + 7) + 3) +
    (D_max * (D_max * 20 + 7) + 3) + ((D_max * (D_max * 12 + 7) + 3) + (S_b * (ns + 4) + 3)) + 16) +
    (D_max * 26 + 115)
  have hbis : bis ≤ 800 * (lin * D_p ^ 3) := by
    have hD3_le : D_p ^ 3 ≤ lin * D_p ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [bis]; omega
  have hT_bis : scT * (bis + 4) ≤ 804 * (lin ^ 2 * D_p ^ 3) := by
    have hD3_le : D_p ^ 3 ≤ lin * D_p ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
    have h1 : scT * (bis + 4) ≤ lin * (804 * (lin * D_p ^ 3)) := Nat.mul_le_mul hT (by omega)
    have h2 : lin * (804 * (lin * D_p ^ 3)) = 804 * (lin ^ 2 * D_p ^ 3) := by ring
    omega
  have hB1 : (L_in + 2) * lin ≤ (L_in + 2) * lin ^ 2 * D_p ^ 3 := by
    calc (L_in + 2) * lin ≤ (L_in + 2) * lin ^ 2 := Nat.mul_le_mul_left _ hlin_le_lin2
      _ ≤ (L_in + 2) * lin ^ 2 * D_p ^ 3 := Nat.le_mul_of_pos_right _ h1_Dp3
  have hB2' : lin * D_p ^ 2 ≤ (L_in + 2) * lin ^ 2 * D_p ^ 3 := by
    calc lin * D_p ^ 2 ≤ lin ^ 2 * D_p ^ 3 := Nat.mul_le_mul hlin_le_lin2 hD2_le_D3
      _ ≤ (L_in + 2) * (lin ^ 2 * D_p ^ 3) := Nat.le_mul_of_pos_left _ (by omega)
      _ = (L_in + 2) * lin ^ 2 * D_p ^ 3 := by ring
  have hB3' : lin * D_p ^ 3 ≤ (L_in + 2) * lin ^ 2 * D_p ^ 3 := by
    calc lin * D_p ^ 3 ≤ lin ^ 2 * D_p ^ 3 := Nat.mul_le_mul_right _ hlin_le_lin2
      _ ≤ (L_in + 2) * (lin ^ 2 * D_p ^ 3) := Nat.le_mul_of_pos_left _ (by omega)
      _ = (L_in + 2) * lin ^ 2 * D_p ^ 3 := by ring
  have hB4' : lin ^ 2 * D_p ^ 3 ≤ (L_in + 2) * lin ^ 2 * D_p ^ 3 := by
    have h1 : lin ^ 2 * D_p ^ 3 ≤ (L_in + 2) * (lin ^ 2 * D_p ^ 3) := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : (L_in + 2) * (lin ^ 2 * D_p ^ 3) = (L_in + 2) * lin ^ 2 * D_p ^ 3 := by ring
    omega
  have hB5' : D_p ^ 2 ≤ (L_in + 2) * lin ^ 2 * D_p ^ 3 := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hB2'
  have hB6' : lin ≤ (L_in + 2) * lin ^ 2 * D_p ^ 3 := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hB1
  have hRing5k : 5000 * (L_in + 2) * lin ^ 2 * D_p ^ 3 = 5000 * ((L_in + 2) * lin ^ 2 * D_p ^ 3) := by ring
  have hRing100 : 100 * (L_in + 2) * lin = 100 * ((L_in + 2) * lin) := by ring
  have hRing150 : 150 * lin * D_p ^ 2 = 150 * (lin * D_p ^ 2) := by ring
  omega

private lemma drBounds_all_valid
    (c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv : ℕ)
    {L_in bJobs len bIn nS q t h aZ bZ N numPts jobsLen : ℕ}
    (hbJ : bJobs ≤ L_in) (hlen_L : len ≤ L_in) (hlen_eq : len = 11 + jobsLen + 2 * numPts)
    (hbIn : bIn ≤ bJobs) (hnS : 1 ≤ nS) (hq : 1 ≤ q) (hN_eq : N = nS * tileSize q)
    (hN : N ≤ bIn) (hP : numPts ≤ bIn) (haZ : aZ ≤ bIn) (hbZ : bZ ≤ bIn)
    (hh : 3 * h ≤ t) (ht : t ≤ dwGuardT c_t_g c_t0_g bIn) :
    let L := 8 * t + 2
    let maxQ := dwMaxQubits L h k_cut
    let maxWt := dwMaxBondsWt L h k_cut
    let B_acc := dwParamBAcc c_B c_B0 N aZ bZ
    let B_denom := dwParamBDenom c_den c_den0 N
    let sc := dwSchedule L h k_cut B_acc g_inv
    let D_max := 2 ^ maxQ
    let V := 2 * sc.M_nat * 2 ^ sc.L_prec + sc.δ_int + 2 * 2 ^ sc.L_prec
    let P_u := 4 * D_max * D_max * sc.M_nat + 200 * maxQ + 4 * sc.M_nat
    let sv := 6 * q - 5
    let D_tot := 108 * sv * sv * 2 ^ (2 * sc.L_prec + k_cut + 2)
    let K_pol := P_u * (L_in * (1 + bJobs) + nS + max aZ bZ + 2)
    let denom := 2 ^ B_denom
    let B := (drBitsPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in
    let M := (drMemPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in
    let S := (drStepsPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in
    -- Memory:
    drTotalMem len numPts maxQ maxWt ≤ M ∧
    -- Bit bounds for Phases 2, 3, 4, 5 + output address:
    (drTotalMem len numPts maxQ maxWt + (N + aZ + bZ + 2) + B_acc + denom +
      4 * sc.M_nat + 200 * 2 ^ sc.L_prec + 2 ^ (2 * sc.L_prec + k_cut + 1) +
      c_B + c_B0 + c_den + c_den0 + 16 * g_inv + 2 ^ (k_cut + 1) + 256 < 2 ^ B) ∧
    (len + 48 + 110 * L_in * maxQ + 10 * L_in + max 2 (k_cut + 1) + 64 < 2 ^ B) ∧
    (drTotalMem len numPts maxQ maxWt +
      4 * (D_max * ((3 * V + D_max * V * V) * (3 * V + D_max * V * V))) +
      4 * (L_in + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) +
      2 * 2 ^ k_cut + 2 * bJobs + 256 < 2 ^ B) ∧
    (len + 48 + 6 + 2 * numPts + 16 * D_tot * K_pol * denom +
      18 * nS * sv * (sv + 2) + 2 * (aZ + bZ + 2) + 2 * bIn + 1024 < 2 ^ B) ∧
    -- Steps & output budget bounds:
    (1 + (25 * L_in + 380) + 1 +
      (4 * (N + aZ + bZ) + 4 * N + 5 * B_denom + 16 * sc.M_nat + 17 * maxQ +
        12 * sc.B_proj + 15 * sc.L_prec + 505) + 1 +
      (50 * L_in * L_in + 100 * L_in + 50) + 1 +
      (L_in * (drOneJobSteps L_in maxQ maxWt k_cut D_max sc.T (4 * sc.k_gap_b + sc.S₂_b) (4 * sc.k_gap_p + sc.S₂_p) + 4) + 30) +
      (16 * L_in + 520) + 1 + 1 ≤ S) ∧
    (max bIn (max denom (max (K_pol * denom) (numPts + 1))) ≤ S) ∧
    (6 + 2 * numPts ≤ S) := by
  intro L maxQ maxWt B_acc B_denom sc D_max V P_u sv D_tot K_pol denom B M S
  set lin := (drLinPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in
  set D_p := (drDMaxPoly c_t_g c_t0_g k_cut).eval L_in
  set Den_p := (drDenomPoly c_den c_den0).eval L_in
  have hB_eq : B = 24 * lin := by simp only [B, drBitsPoly, lin, Polynomial.eval_mul, Polynomial.eval_C]
  have hM_eq : M = 2 * L_in + 60 + 3 * lin + 5 * D_p * D_p := by
    simp only [M, drMemPoly, lin, D_p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hS_eq : S = 50000 * (L_in + 2) ^ 2 * lin ^ 2 * D_p ^ 3 * Den_p := by
    simp only [S, drStepsPoly, lin, D_p, Den_p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
  have hlow := drLinPoly_lower c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv L_in
  change 5000 ≤ lin ∧ 200 * L_in ≤ lin ∧ k_cut + 1 ≤ lin ∧
    c_t_g * (L_in + 3) + c_t0_g ≤ lin ∧
    c_B + c_B0 + c_den + c_den0 + 16 * g_inv + 256 ≤ lin at hlow
  obtain ⟨h5000, hL200, hk1, hct, hcb⟩ := hlow
  obtain ⟨hmaxQ, hmaxWt, hBacc, hBden, hMnat, hp, hT, hSb, hSp, hBproj, hLprec, hDmax_p, hDenom_p⟩ :=
    dw_schedule_poly_bounds c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv (L_in := L_in) (by omega) hN haZ hbZ hh ht
  change maxQ ≤ lin at hmaxQ; change maxWt ≤ lin at hmaxWt; change B_acc ≤ lin at hBacc
  change B_denom ≤ lin at hBden; change sc.M_nat ≤ lin at hMnat; change sc.p ≤ lin at hp
  change sc.T ≤ lin at hT; change sc.B_proj ≤ lin at hBproj; change sc.L_prec ≤ lin at hLprec
  change D_max ≤ D_p at hDmax_p; change denom ≤ Den_p at hDenom_p
  have hDmax1 : 1 ≤ D_max := Nat.one_le_two_pow
  have hDp1 : 1 ≤ D_p := le_trans hDmax1 hDmax_p
  have hDen1 : 1 ≤ denom := Nat.one_le_two_pow
  have hDenp1 : 1 ≤ Den_p := le_trans hDen1 hDenom_p
  -- Geometric bounds on `nS, q, sv`:
  have htile_ge_q : q ≤ tileSize q := by unfold tileSize; omega
  have hq_le_N : q ≤ N := by
    rw [hN_eq]; exact le_trans htile_ge_q (Nat.le_mul_of_pos_left _ hnS)
  have hnS_le_N : nS ≤ N := by
    rw [hN_eq]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hsv_le : sv ≤ 6 * L_in := by dsimp only [sv]; omega
  -- 1. Memory bound:
  have hMem : drTotalMem len numPts maxQ maxWt ≤ M := by
    change len + 48 + 6 + 2 * numPts + 3 * maxWt + 5 * (D_max * D_max) ≤ M
    have hD2 : D_max * D_max ≤ D_p * D_p := Nat.mul_le_mul hDmax_p hDmax_p
    have h5D : 5 * (D_max * D_max) ≤ 5 * D_p * D_p := by
      have : 5 * (D_p * D_p) = 5 * D_p * D_p := by ring
      rw [← this]; exact Nat.mul_le_mul_left 5 hD2
    rw [hM_eq]; omega
  -- 2. Bit bounds via powers of `E = 2 ^ lin`:
  set E := 2 ^ lin
  have hEp := drPow_E_helpers h5000 hB_eq
  change 100000 ≤ E ∧ 1000 * lin ≤ E ∧ lin < E ∧ E ^ 24 = 2 ^ B ∧
    (∀ k ≤ 24, E ^ k ≤ 2 ^ B) ∧
    (∀ a b c d, a ≤ E ^ c → b ≤ E ^ d → a * b ≤ E ^ (c + d)) at hEp
  obtain ⟨h100k, h1000linE, hlinE, _, hEk, hEmul⟩ := hEp
  have hE1 : 1 ≤ E := by omega
  have hE_pow_mono : ∀ {a b : ℕ}, a ≤ b → E ^ a ≤ E ^ b := fun h => Nat.pow_le_pow_right hE1 h
  have hDmax_E : D_max ≤ E := Nat.pow_le_pow_right (by decide) hmaxQ
  have hPowL_E : 2 ^ sc.L_prec ≤ E := Nat.pow_le_pow_right (by decide) hLprec
  have hPowK_E : 2 ^ k_cut ≤ E := Nat.pow_le_pow_right (by decide) (by omega)
  have hDen_E : denom ≤ E := Nat.pow_le_pow_right (by decide) hBden
  have hPowK1_E : 2 ^ (k_cut + 1) ≤ 2 * E := by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left 2 hPowK_E
  have hPow2LK1_E : 2 ^ (2 * sc.L_prec + k_cut + 1) ≤ 2 * E ^ 3 := by
    rw [show 2 * sc.L_prec + k_cut + 1 = (sc.L_prec + sc.L_prec) + k_cut + 1 by omega, pow_succ, pow_add, pow_add]
    have h1 : 2 ^ sc.L_prec * 2 ^ sc.L_prec * 2 ^ k_cut ≤ E * E * E :=
      Nat.mul_le_mul (Nat.mul_le_mul hPowL_E hPowL_E) hPowK_E
    have h2 : E * E * E = E ^ 3 := by ring
    omega
  have hPow2LK2_E : 2 ^ (2 * sc.L_prec + k_cut + 2) ≤ 4 * E ^ 3 := by
    rw [show 2 * sc.L_prec + k_cut + 2 = (2 * sc.L_prec + k_cut + 1) + 1 by omega, pow_succ]
    omega
  have hδ_E2 : sc.δ_int ≤ E ^ 2 := by
    have hδ_def : sc.δ_int = 2 ^ (sc.L_prec + sc.p - sc.k_gap_b) := rfl
    rw [hδ_def]
    have h1 : 2 ^ (sc.L_prec + sc.p - sc.k_gap_b) ≤ 2 ^ (2 * lin) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (2 * lin) = E ^ 2 := by dsimp only [E]; rw [← pow_mul, mul_comm]
    omega
  have hTotM_E3 : drTotalMem len numPts maxQ maxWt ≤ E ^ 3 := by
    unfold drTotalMem
    have hD2 : D_max * D_max ≤ E ^ 2 := by rw [sq]; exact Nat.mul_le_mul hDmax_E hDmax_E
    have h1 : len + 48 + 6 + 2 * numPts + 3 * maxWt + 5 * (D_max * D_max) ≤ 10 * E ^ 2 := by
      have : E ≤ E ^ 2 := le_self_pow₀ hE1 (by decide)
      omega
    have h2 : 10 * E ^ 2 ≤ E * E ^ 2 := Nat.mul_le_mul_right _ (by omega)
    rw [← pow_succ'] at h2; exact le_trans h1 h2
  have hB2 : drTotalMem len numPts maxQ maxWt + (N + aZ + bZ + 2) + B_acc + denom +
      4 * sc.M_nat + 200 * 2 ^ sc.L_prec + 2 ^ (2 * sc.L_prec + k_cut + 1) +
      c_B + c_B0 + c_den + c_den0 + 16 * g_inv + 2 ^ (k_cut + 1) + 256 < 2 ^ B := by
    have h1 : E ≤ E ^ 3 := le_self_pow₀ hE1 (by decide)
    have hsum : drTotalMem len numPts maxQ maxWt + (N + aZ + bZ + 2) + B_acc + denom +
        4 * sc.M_nat + 200 * 2 ^ sc.L_prec + 2 ^ (2 * sc.L_prec + k_cut + 1) +
        c_B + c_B0 + c_den + c_den0 + 16 * g_inv + 2 ^ (k_cut + 1) + 256 ≤ 300 * E ^ 3 := by omega
    have hlt : 300 * E ^ 3 < E ^ 4 := by
      have := Nat.mul_lt_mul_of_pos_right (show 300 < E by omega) (Nat.pow_pos (by omega : 0 < E) (n := 3))
      rwa [← pow_succ'] at this
    exact lt_of_le_of_lt hsum (lt_of_lt_of_le hlt (hEk 4 (by decide)))
  have hB3 : len + 48 + 110 * L_in * maxQ + 10 * L_in + max 2 (k_cut + 1) + 64 < 2 ^ B := by
    have hlm : L_in * maxQ ≤ E ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h1 : 110 * L_in * maxQ ≤ 110 * E ^ 2 := by
      have : 110 * L_in * maxQ = 110 * (L_in * maxQ) := by ring
      rw [this]; exact Nat.mul_le_mul_left 110 hlm
    have hE12 : E ≤ E ^ 2 := le_self_pow₀ hE1 (by decide)
    have hsum : len + 48 + 110 * L_in * maxQ + 10 * L_in + max 2 (k_cut + 1) + 64 ≤ 200 * E ^ 2 := by omega
    have hlt : 200 * E ^ 2 < E ^ 3 := by
      have := Nat.mul_lt_mul_of_pos_right (show 200 < E by omega) (Nat.pow_pos (by omega : 0 < E) (n := 2))
      rwa [← pow_succ'] at this
    exact lt_of_le_of_lt hsum (lt_of_lt_of_le hlt (hEk 3 (by decide)))
  have hV_E3 : V ≤ E ^ 3 := by
    have h1 : 2 * sc.M_nat * 2 ^ sc.L_prec ≤ 2 * E ^ 2 := by
      have hmul : sc.M_nat * 2 ^ sc.L_prec ≤ E ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) hPowL_E
      have hring : 2 * sc.M_nat * 2 ^ sc.L_prec = 2 * (sc.M_nat * 2 ^ sc.L_prec) := by ring
      omega
    have h2 : E ≤ E ^ 2 := le_self_pow₀ hE1 (by decide)
    have h3 : V ≤ 5 * E ^ 2 := by dsimp only [V]; omega
    have h4 : 5 * E ^ 2 ≤ E * E ^ 2 := Nat.mul_le_mul_right _ (by omega)
    rw [← pow_succ'] at h4; exact le_trans h3 h4
  have hPu_E4 : P_u ≤ E ^ 4 := by
    have h1 : 4 * D_max * D_max * sc.M_nat ≤ 4 * E ^ 3 := by
      have hmul : D_max * D_max * sc.M_nat ≤ E ^ 3 := by
        have : E ^ 3 = E * E * E := by ring
        rw [this]; exact Nat.mul_le_mul (Nat.mul_le_mul hDmax_E hDmax_E) (by omega)
      have hring : 4 * D_max * D_max * sc.M_nat = 4 * (D_max * D_max * sc.M_nat) := by ring
      omega
    have h2 : E ≤ E ^ 3 := le_self_pow₀ hE1 (by decide)
    have h3 : P_u ≤ 210 * E ^ 3 := by dsimp only [P_u]; omega
    have h4 : 210 * E ^ 3 ≤ E * E ^ 3 := Nat.mul_le_mul_right _ (by omega)
    rw [← pow_succ'] at h4; exact le_trans h3 h4
  have hB4 : drTotalMem len numPts maxQ maxWt +
      4 * (D_max * ((3 * V + D_max * V * V) * (3 * V + D_max * V * V))) +
      4 * (L_in + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) +
      2 * 2 ^ k_cut + 2 * bJobs + 256 < 2 ^ B := by
    have hDV2 : D_max * V * V ≤ E ^ 7 := by
      have h1 : D_max * V ≤ E ^ 4 := by
        simpa [pow_one] using hEmul D_max V 1 3 (by simpa using hDmax_E) hV_E3
      exact hEmul (D_max * V) V 4 3 h1 hV_E3
    have hInner : 3 * V + D_max * V * V ≤ E ^ 8 := by
      have hV7 : V ≤ E ^ 7 := le_trans hV_E3 (hE_pow_mono (by decide))
      have h4 : 3 * V + D_max * V * V ≤ 4 * E ^ 7 := by omega
      have h5 : 4 * E ^ 7 ≤ E * E ^ 7 := Nat.mul_le_mul_right _ (by omega)
      rw [← pow_succ'] at h5; exact le_trans h4 h5
    have hTerm1 : D_max * ((3 * V + D_max * V * V) * (3 * V + D_max * V * V)) ≤ E ^ 17 := by
      have hsq : (3 * V + D_max * V * V) * (3 * V + D_max * V * V) ≤ E ^ 16 := hEmul _ _ 8 8 hInner hInner
      simpa [pow_one] using hEmul D_max _ 1 16 (by simpa using hDmax_E) hsq
    have hTerm2 : 4 * (L_in + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) ≤ E ^ 11 := by
      have ha : 4 * (L_in + 2) ≤ E := by omega
      have hb : bJobs + 2 ≤ E := by omega
      have h1 : 4 * (L_in + 2) * (bJobs + 2) ≤ E ^ 2 := by rw [sq]; exact Nat.mul_le_mul ha hb
      have h2 : 4 * (L_in + 2) * (bJobs + 2) * P_u ≤ E ^ 6 := hEmul _ _ 2 4 h1 hPu_E4
      have h3 : 2 ^ (2 * sc.L_prec + k_cut + 1) ≤ E ^ 4 := by
        have : 2 * E ^ 3 ≤ E * E ^ 3 := Nat.mul_le_mul_right _ (by omega)
        rw [← pow_succ'] at this; exact le_trans hPow2LK1_E this
      have h4 := hEmul _ _ 6 4 h2 h3
      exact le_trans h4 (hE_pow_mono (by decide))
    have hE3 : E ^ 3 ≤ E ^ 17 := hE_pow_mono (by decide)
    have hE11 : E ^ 11 ≤ E ^ 17 := hE_pow_mono (by decide)
    have hE1_17 : E ≤ E ^ 17 := le_self_pow₀ hE1 (by decide)
    have hsum : drTotalMem len numPts maxQ maxWt +
        4 * (D_max * ((3 * V + D_max * V * V) * (3 * V + D_max * V * V))) +
        4 * (L_in + 2) * (bJobs + 2) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) +
        2 * 2 ^ k_cut + 2 * bJobs + 256 ≤ 12 * E ^ 17 := by omega
    have hlt : 12 * E ^ 17 < E ^ 18 := by
      have := Nat.mul_lt_mul_of_pos_right (show 12 < E by omega) (Nat.pow_pos (by omega : 0 < E) (n := 17))
      rwa [← pow_succ'] at this
    exact lt_of_le_of_lt hsum (lt_of_lt_of_le hlt (hEk 18 (by decide)))
  have hB5 : len + 48 + 6 + 2 * numPts + 16 * D_tot * K_pol * denom +
      18 * nS * sv * (sv + 2) + 2 * (aZ + bZ + 2) + 2 * bIn + 1024 < 2 ^ B := by
    have hDtot_E7 : D_tot ≤ E ^ 7 := by
      have h1 : 108 * sv ≤ E := by omega
      have h2 : sv ≤ E := by omega
      have h3 : 108 * sv * sv ≤ E ^ 2 := by rw [sq]; exact Nat.mul_le_mul h1 h2
      have h4 : 2 ^ (2 * sc.L_prec + k_cut + 2) ≤ E ^ 4 := by
        have : 4 * E ^ 3 ≤ E * E ^ 3 := Nat.mul_le_mul_right _ (by omega)
        rw [← pow_succ'] at this; exact le_trans hPow2LK2_E this
      exact le_trans (hEmul _ _ 2 4 h3 h4) (hE_pow_mono (by decide))
    have hKpol_E7 : K_pol ≤ E ^ 7 := by
      have h1 : L_in * (1 + bJobs) ≤ E ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have h2 : E ≤ E ^ 2 := le_self_pow₀ hE1 (by decide)
      have h3 : L_in * (1 + bJobs) + nS + max aZ bZ + 2 ≤ 5 * E ^ 2 := by omega
      have h4 : 5 * E ^ 2 ≤ E ^ 3 := by
        have := Nat.mul_le_mul_right (E ^ 2) (show 5 ≤ E by omega)
        rwa [← pow_succ'] at this
      exact hEmul P_u _ 4 3 hPu_E4 (le_trans h3 h4)
    have hProd : D_tot * K_pol * denom ≤ E ^ 15 := by
      have h1 := hEmul D_tot K_pol 7 7 hDtot_E7 hKpol_E7
      simpa [pow_one] using hEmul (D_tot * K_pol) denom 14 1 h1 (by simpa using hDen_E)
    have h16P : 16 * D_tot * K_pol * denom ≤ 16 * E ^ 15 := by
      have : 16 * D_tot * K_pol * denom = 16 * (D_tot * K_pol * denom) := by ring
      rw [this]; exact Nat.mul_le_mul_left 16 hProd
    have h18_E3 : 18 * nS * sv * (sv + 2) ≤ E ^ 3 := by
      have ha : 18 * nS ≤ E := by omega
      have hb : sv ≤ E := by omega
      have hc : sv + 2 ≤ E := by omega
      have h1 : 18 * nS * sv ≤ E ^ 2 := by rw [sq]; exact Nat.mul_le_mul ha hb
      simpa [pow_one] using hEmul (18 * nS * sv) (sv + 2) 2 1 h1 (by simpa using hc)
    have hE3 : E ^ 3 ≤ E ^ 15 := hE_pow_mono (by decide)
    have hE1_15 : E ≤ E ^ 15 := le_self_pow₀ hE1 (by decide)
    have hsum : len + 48 + 6 + 2 * numPts + 16 * D_tot * K_pol * denom +
        18 * nS * sv * (sv + 2) + 2 * (aZ + bZ + 2) + 2 * bIn + 1024 ≤ 25 * E ^ 15 := by omega
    have hlt : 25 * E ^ 15 < E ^ 16 := by
      have := Nat.mul_lt_mul_of_pos_right (show 25 < E by omega) (Nat.pow_pos (by omega : 0 < E) (n := 15))
      rwa [← pow_succ'] at this
    exact lt_of_le_of_lt hsum (lt_of_lt_of_le hlt (hEk 16 (by decide)))
  -- 3. Step & output-budget bounds via `S = 50000 * (L_in + 2)^2 * lin^2 * D_p^3 * Den_p`:
  have hBase : (L_in + 2) ^ 2 * lin ^ 2 * D_p ^ 3 ≤ (L_in + 2) ^ 2 * lin ^ 2 * D_p ^ 3 * Den_p :=
    Nat.le_mul_of_pos_right _ hDenp1
  have h1_L2 : 1 ≤ (L_in + 2) ^ 2 := Nat.pow_pos (by omega)
  have h1_lin2 : 1 ≤ lin ^ 2 := Nat.pow_pos (by omega)
  have h1_Dp3 : 1 ≤ D_p ^ 3 := Nat.pow_pos (by omega)
  have hD_le_D2 : D_p ≤ D_p ^ 2 := le_self_pow₀ hDp1 (by decide)
  have hD2_le_D3 : D_p ^ 2 ≤ D_p ^ 3 := Nat.pow_le_pow_right hDp1 (by decide)
  have hD_le_D3 : D_p ≤ D_p ^ 3 := le_trans hD_le_D2 hD2_le_D3
  have hlin_le_lin2 : lin ≤ lin ^ 2 := le_self_pow₀ (by omega) (by decide)
  have hL2_le_L2sq : L_in + 2 ≤ (L_in + 2) ^ 2 := le_self_pow₀ (by omega) (by decide)
  have hOneJob : drOneJobSteps L_in maxQ maxWt k_cut D_max sc.T (4 * sc.k_gap_b + sc.S₂_b) (4 * sc.k_gap_p + sc.S₂_p) + 4 ≤
      5000 * (L_in + 2) * lin ^ 2 * D_p ^ 3 :=
    drOneJobSteps_poly_bound h5000 hk1 hmaxQ hmaxWt hT hSb hSp hDp1 hDmax_p
  have hLoopSteps : L_in * (drOneJobSteps L_in maxQ maxWt k_cut D_max sc.T (4 * sc.k_gap_b + sc.S₂_b) (4 * sc.k_gap_p + sc.S₂_p) + 4) ≤
      5000 * ((L_in + 2) ^ 2 * lin ^ 2 * D_p ^ 3) := by
    have h1 := Nat.mul_le_mul (show L_in ≤ L_in + 2 by omega) hOneJob
    have h2 : (L_in + 2) * (5000 * (L_in + 2) * lin ^ 2 * D_p ^ 3) =
        5000 * ((L_in + 2) ^ 2 * lin ^ 2 * D_p ^ 3) := by ring
    omega
  have hL2_le_Base : (L_in + 2) ^ 2 ≤ (L_in + 2) ^ 2 * lin ^ 2 * D_p ^ 3 := by
    calc (L_in + 2) ^ 2 ≤ (L_in + 2) ^ 2 * lin ^ 2 := Nat.le_mul_of_pos_right _ h1_lin2
      _ ≤ (L_in + 2) ^ 2 * lin ^ 2 * D_p ^ 3 := Nat.le_mul_of_pos_right _ h1_Dp3
  have hlin_le_Base : lin ≤ (L_in + 2) ^ 2 * lin ^ 2 * D_p ^ 3 := by
    calc lin ≤ lin ^ 2 := hlin_le_lin2
      _ ≤ (L_in + 2) ^ 2 * lin ^ 2 := Nat.le_mul_of_pos_left _ h1_L2
      _ ≤ (L_in + 2) ^ 2 * lin ^ 2 * D_p ^ 3 := Nat.le_mul_of_pos_right _ h1_Dp3
  have hLsq : L_in * L_in ≤ (L_in + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hSteps : 1 + (25 * L_in + 380) + 1 +
      (4 * (N + aZ + bZ) + 4 * N + 5 * B_denom + 16 * sc.M_nat + 17 * maxQ +
        12 * sc.B_proj + 15 * sc.L_prec + 505) + 1 +
      (50 * L_in * L_in + 100 * L_in + 50) + 1 +
      (L_in * (drOneJobSteps L_in maxQ maxWt k_cut D_max sc.T (4 * sc.k_gap_b + sc.S₂_b) (4 * sc.k_gap_p + sc.S₂_p) + 4) + 30) +
      (16 * L_in + 520) + 1 + 1 ≤ S := by
    have h50 : 50 * L_in * L_in = 50 * (L_in * L_in) := by ring
    have hBase50k : 50000 * ((L_in + 2) ^ 2 * lin ^ 2 * D_p ^ 3) ≤ S := by
      rw [hS_eq]
      have hSring : 50000 * (L_in + 2) ^ 2 * lin ^ 2 * D_p ^ 3 * Den_p =
          50000 * ((L_in + 2) ^ 2 * lin ^ 2 * D_p ^ 3 * Den_p) := by ring
      rw [hSring]; exact Nat.mul_le_mul_left 50000 hBase
    have hL_le_Base : L_in ≤ (L_in + 2) ^ 2 * lin ^ 2 * D_p ^ 3 := le_trans (by omega) hlin_le_Base
    have h1_le_Base : 1 ≤ (L_in + 2) ^ 2 * lin ^ 2 * D_p ^ 3 := le_trans (by omega) hlin_le_Base
    have hsum : 1 + (25 * L_in + 380) + 1 +
        (4 * (N + aZ + bZ) + 4 * N + 5 * B_denom + 16 * sc.M_nat + 17 * maxQ +
          12 * sc.B_proj + 15 * sc.L_prec + 505) + 1 +
        (50 * L_in * L_in + 100 * L_in + 50) + 1 +
        (L_in * (drOneJobSteps L_in maxQ maxWt k_cut D_max sc.T (4 * sc.k_gap_b + sc.S₂_b) (4 * sc.k_gap_p + sc.S₂_p) + 4) + 30) +
        (16 * L_in + 520) + 1 + 1 ≤ 50000 * ((L_in + 2) ^ 2 * lin ^ 2 * D_p ^ 3) := by
      linarith only [h50, hLsq, hL2_le_Base, hlin_le_Base, hL_le_Base, h1_le_Base, hLoopSteps,
        hN, haZ, hbZ, hbIn, hbJ, hBden, hMnat, hmaxQ, hBproj, hLprec, hL200, h5000]
    exact le_trans hsum hBase50k
  have hKden_le_S : K_pol * denom ≤ S := by
    have hPu_le : P_u ≤ 208 * (lin * D_p ^ 2) := by
      dsimp only [P_u]
      have h1 : 4 * D_max * D_max * sc.M_nat ≤ 4 * (lin * D_p ^ 2) := by
        have ha : D_max * D_max ≤ D_p ^ 2 := by rw [sq]; exact Nat.mul_le_mul hDmax_p hDmax_p
        have hb := Nat.mul_le_mul ha hMnat
        have hc : D_p ^ 2 * lin = lin * D_p ^ 2 := mul_comm _ _
        have hd : 4 * D_max * D_max * sc.M_nat = 4 * (D_max * D_max * sc.M_nat) := by ring
        omega
      have h2 : lin ≤ lin * D_p ^ 2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hDp1)
      omega
    have hFac : L_in * (1 + bJobs) + nS + max aZ bZ + 2 ≤ 2 * (L_in + 2) ^ 2 := by
      have h1 : L_in * (1 + bJobs) ≤ (L_in + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have h2 : nS + max aZ bZ + 2 ≤ (L_in + 2) ^ 2 := by
        have hsq : (L_in + 2) ^ 2 = L_in * L_in + 4 * L_in + 4 := by ring
        omega
      omega
    have hKp : K_pol ≤ 416 * ((L_in + 2) ^ 2 * lin * D_p ^ 2) := by
      dsimp only [K_pol]
      have h1 := Nat.mul_le_mul hPu_le hFac
      have h2 : 208 * (lin * D_p ^ 2) * (2 * (L_in + 2) ^ 2) = 416 * ((L_in + 2) ^ 2 * lin * D_p ^ 2) := by ring
      omega
    have hKp_D : K_pol * denom ≤ 416 * ((L_in + 2) ^ 2 * lin ^ 2 * D_p ^ 3 * Den_p) := by
      have h1 : (L_in + 2) ^ 2 * lin * D_p ^ 2 ≤ (L_in + 2) ^ 2 * lin ^ 2 * D_p ^ 3 := by
        have ha : (L_in + 2) ^ 2 * lin ≤ (L_in + 2) ^ 2 * lin ^ 2 := Nat.mul_le_mul_left _ hlin_le_lin2
        exact Nat.mul_le_mul ha hD2_le_D3
      have h2 := Nat.mul_le_mul (le_trans hKp (Nat.mul_le_mul_left 416 h1)) hDenom_p
      have h3 : 416 * ((L_in + 2) ^ 2 * lin ^ 2 * D_p ^ 3) * Den_p =
          416 * ((L_in + 2) ^ 2 * lin ^ 2 * D_p ^ 3 * Den_p) := by ring
      omega
    rw [hS_eq]
    have hSring : 50000 * (L_in + 2) ^ 2 * lin ^ 2 * D_p ^ 3 * Den_p =
        50000 * ((L_in + 2) ^ 2 * lin ^ 2 * D_p ^ 3 * Den_p) := by ring
    rw [hSring]; omega
  have hMax_le_S : max bIn (max denom (max (K_pol * denom) (numPts + 1))) ≤ S := by
    have hDen_le_S : denom ≤ S := by
      rw [hS_eq]
      have : 1 ≤ 50000 * (L_in + 2) ^ 2 * lin ^ 2 * D_p ^ 3 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) h1_L2) h1_lin2) h1_Dp3
      exact le_trans hDenom_p (Nat.le_mul_of_pos_left _ this)
    have hbIn_le_S : bIn ≤ S := by omega
    have hnp_le_S : numPts + 1 ≤ S := by omega
    omega
  exact ⟨hMem, hB2, hB3, hB4, hB5, hSteps, hMax_le_S, by omega⟩

/-- Master Stage 2B RAM program (`RAMProg 80`) plugged into `rBudgetListStage_polyTimeComputable_R`. -/
def progDR_body (c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv : ℕ) : RAMProg 80 :=
  seqList [
    .copy (emb32_80_dr (uReg 1)) rDR_Par,
    progDR_validateHeaderAndPts c_t_g c_t0_g g_inv,
    .ifNz rDR_Ok (seqList [
      progDR_computeSchedule k_cut c_B c_B0 c_den c_den0 g_inv,
      .setConst rDR_Ok 1,
      progDR_validateAllJobs k_cut,
      .ifNz rDR_Ok (seqList [
        progDR_runAllJobs,
        progDR_finalizeOutput,
        .setConst rDR_Ok 1
      ]) .skip
    ]) .skip,
    .copy rDR_Ok (emb32_80_dr (uReg 2))
  ]

private lemma tdiv_natAbs_le_of_mul {a : ℤ} {d k : ℕ} (_hd : 0 < d) (ha : a.natAbs ≤ d * k) :
    (Int.tdiv a (d : ℤ)).natAbs ≤ k := by
  rw [Int.natAbs_tdiv, Int.natAbs_natCast]
  exact Nat.div_le_of_le_mul ha

private lemma dwRunStageRaw_eq_none_of_not_okHdr
    (c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv bJobs : ℕ) (xs : List ℕ)
    (hnot : ¬ (11 ≤ xs.length ∧
      let bIn := xs.getD 0 0; let nS := xs.getD 1 0; let q := xs.getD 2 0
      let t := xs.getD 3 0; let h := xs.getD 4 0; let aZ := xs.getD 5 0
      let bZ := xs.getD 6 0; let N := xs.getD 7 0; let numPts := xs.getD 8 0
      let jobsLen := xs.getD 10 0
      xs.length = 11 + jobsLen + 2 * numPts ∧
      1 ≤ g_inv ∧ bIn ≤ bJobs ∧ 1 ≤ nS ∧ 1 ≤ q ∧ 12 ≤ t ∧ 3 * h ≤ t ∧
      N = nS * tileSize q ∧ N ≤ bIn ∧ numPts ≤ bIn ∧ aZ ≤ bIn ∧ bZ ≤ bIn ∧
      t ≤ dwGuardT c_t_g c_t0_g bIn ∧
      ((List.range (2 * numPts)).all fun j => decide (xs.getD (11 + jobsLen + j) 0 ≤ 2 * bIn + 1)) = true)) :
    dwRunStageRaw c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv bJobs xs = none := by
  dsimp only [dwRunStageRaw]
  split_ifs with h11 hcond
  · have hokF : ((List.range (2 * xs.getD 8 0)).all fun j =>
        decide (xs.getD (11 + xs.getD 10 0 + j) 0 ≤ 2 * xs.getD 0 0 + 1)) = false := by
      cases hb : ((List.range (2 * xs.getD 8 0)).all fun j =>
          decide (xs.getD (11 + xs.getD 10 0 + j) 0 ≤ 2 * xs.getD 0 0 + 1))
      · rfl
      · exfalso; exact hnot ⟨h11, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.1,
          hcond.2.2.2.2.2.1, hcond.2.2.2.2.2.2.1, hcond.2.2.2.2.2.2.2.1, hcond.2.2.2.2.2.2.2.2.1,
          hcond.2.2.2.2.2.2.2.2.2.1, hcond.2.2.2.2.2.2.2.2.2.2.1, hcond.2.2.2.2.2.2.2.2.2.2.2.1,
          hcond.2.2.2.2.2.2.2.2.2.2.2.2, hb⟩
    cases hdec : decodeJobsExact ((xs.drop 11).take (xs.getD 10 0)) (xs.getD 9 0) with
    | none => rfl
    | some jobs => rw [hokF]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · rfl
  · rfl

/-- Stage 2B string-level function: validates the Stage 2A job list, computes the full spectral
    schedule, evaluates all component jobs via fixed-point bisection and matrix sign iteration,
    assembles the exact threshold numerators, rounds via signed truncating division, and emits
    the Stage 3 payload (`dwRunStageRaw`) wrapped by `liftBudgetListFn`. -/
def dwRunStageFn (c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv : ℕ) :
    QAlgorithms.Complexity.Str → QAlgorithms.Complexity.Str :=
  liftBudgetListFn (dwRunStageRaw c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv)

/-- **Main Theorem (`dwRunStageFn_polyTimeComputable`)**:
    Stage 2B of the polynomial-time diamond-wires reduction is polynomial-time computable
    for EVERY choice of reduction parameters `(c_t_g, c_t0_g, k_cut, c_B, c_B0, c_den, c_den0, g_inv)`! -/
theorem dwRunStageFn_polyTimeComputable
    (c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv : ℕ) :
    QAlgorithms.Complexity.PolyTimeComputable
      (dwRunStageFn c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv) := by
  unfold dwRunStageFn
  refine rBudgetListStage_polyTimeComputable_R le_32_80_dr 0
    (dwRunStageRaw c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv)
    (progDR_body c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv)
    (drStepsPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv)
    (drBitsPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv)
    (drMemPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv) ?_ ?_ ?_
  · intro L
    have hB : (drBitsPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L =
        24 * (drLinPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L := by
      simp only [drBitsPoly, Polynomial.eval_mul, Polynomial.eval_C]
    obtain ⟨h5000, hL200, _, _, _⟩ := drLinPoly_lower c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv L
    omega
  · intro L
    have hM : (drMemPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L =
        2 * L + 60 + 3 * (drLinPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L +
        5 * (drDMaxPoly c_t_g c_t0_g k_cut).eval L * (drDMaxPoly c_t_g c_t0_g k_cut).eval L := by
      simp only [drMemPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  · intro L_in bJobs xs st hbJ hlen_L hxs_lt hr0 hr1 _ hout hmem hbd
    have hB_eq : (drBitsPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in =
        24 * (drLinPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in := by
      simp only [drBitsPoly, Polynomial.eval_mul, Polynomial.eval_C]
    have hM_eq : (drMemPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in =
        2 * L_in + 60 + 3 * (drLinPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in +
        5 * (drDMaxPoly c_t_g c_t0_g k_cut).eval L_in * (drDMaxPoly c_t_g c_t0_g k_cut).eval L_in := by
      simp only [drMemPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hS_small : 1 + ((25 * L_in + 380) + ((1 + 1) + 1)) ≤
        (drStepsPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in := by
      have hS_eq : (drStepsPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in =
          50000 * (L_in + 2) ^ 2 * ((drLinPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in) ^ 2 *
          ((drDMaxPoly c_t_g c_t0_g k_cut).eval L_in) ^ 3 * (drDenomPoly c_den c_den0).eval L_in := by
        simp only [drStepsPoly, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      obtain ⟨h5000, _, _, _, _⟩ := drLinPoly_lower c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv L_in
      have hDp1 : 1 ≤ (drDMaxPoly c_t_g c_t0_g k_cut).eval L_in := by
        simp only [drDMaxPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X]
        exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by omega))
      have hDenp1 : 1 ≤ (drDenomPoly c_den c_den0).eval L_in := by
        simp only [drDenomPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X]
        exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by omega))
      have h1 : 50000 * (L_in + 2) ≤ (drStepsPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in := by
        rw [hS_eq]
        calc 50000 * (L_in + 2)
            ≤ 50000 * (L_in + 2) ^ 2 := Nat.mul_le_mul_left _ (le_self_pow₀ (by omega) (by decide))
          _ ≤ 50000 * (L_in + 2) ^ 2 * ((drLinPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in) ^ 2 :=
              Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
          _ ≤ 50000 * (L_in + 2) ^ 2 * ((drLinPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in) ^ 2 *
              ((drDMaxPoly c_t_g c_t0_g k_cut).eval L_in) ^ 3 :=
              Nat.le_mul_of_pos_right _ (Nat.pow_pos hDp1)
          _ ≤ _ := Nat.le_mul_of_pos_right _ hDenp1
      exact le_trans (show 1 + ((25 * L_in + 380) + ((1 + 1) + 1)) ≤ 50000 * (L_in + 2) by
        linarith only []) h1
    have hB1 := drBits_phase1_bound c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv L_in
    obtain ⟨h5000, hL200, _, _, _⟩ := drLinPoly_lower c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv L_in
    have hB16 : 16 ≤ (drBitsPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in := by
      rw [hB_eq]; exact le_trans (by decide : 16 ≤ 24 * 5000) (Nat.mul_le_mul_left 24 h5000)
    have hM_48 : xs.length + 48 ≤ (drMemPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in := by
      rw [hM_eq]
      exact le_trans (show xs.length + 48 ≤ 2 * L_in + 60 by omega)
        (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hmem0 : ∀ j (hj : j < xs.length), memRead st.mem j = xs[j] := fun j hj => by
      simpa only [Nat.zero_add] using hmem j hj
    -- Step 0: `.copy (emb32_80_dr (uReg 1)) rDR_Par`
    generalize hBeq : (drBitsPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in = B at hbd hB1 hB16 ⊢
    generalize hMeq : (drMemPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in = M at hbd hM_48 ⊢
    generalize hSeq : (drStepsPoly c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).eval L_in = S at hS_small ⊢
    let s0 := st.setReg rDR_Par xs.length
    have hs0 : (RAMProg.copy (emb32_80_dr (uReg 1)) rDR_Par).ExecIn st s0 1 B M := by
      simpa [s0, hr1] using execIn_copy (src := emb32_80_dr (uReg 1)) (dst := rDR_Par) hbd
    have bs0 : s0.Bounded B M := (hs0.choose_spec.2.invariants).2.1
    -- Step 1: `progDR_validateHeaderAndPts`
    obtain ⟨s1, hs1, bs1, h1par, h1ok, h1hdr, h1ag, _, h1ou⟩ :=
      progDR_validateHeaderAndPts_execIn c_t_g c_t0_g g_inv bs0 hB16 hbJ hlen_L hxs_lt hB1 hM_48
        (by simp only [s0, RAMState.setReg, Function.update_of_ne (by decide : emb32_80_dr (uReg 0) ≠ rDR_Par), hr0])
        (by simp only [s0, RAMState.setReg, Function.update_of_ne (by decide : emb32_80_dr (uReg 1) ≠ rDR_Par), hr1])
        (by simp only [s0, RAMState.setReg, Function.update_self])
        (fun j hj => hmem0 j hj)
    have h1out : s1.out = [] := h1ou.trans hout
    set bIn := xs.getD 0 0; set nS := xs.getD 1 0; set q := xs.getD 2 0
    set t := xs.getD 3 0; set h := xs.getD 4 0; set aZ := xs.getD 5 0
    set bZ := xs.getD 6 0; set N := xs.getD 7 0; set numPts := xs.getD 8 0
    set numJobs := xs.getD 9 0; set jobsLen := xs.getD 10 0
    set okHdr : Prop :=
      11 ≤ xs.length ∧ xs.length = 11 + jobsLen + 2 * numPts ∧
      1 ≤ g_inv ∧ bIn ≤ bJobs ∧ 1 ≤ nS ∧ 1 ≤ q ∧ 12 ≤ t ∧ 3 * h ≤ t ∧
      N = nS * tileSize q ∧ N ≤ bIn ∧ numPts ≤ bIn ∧ aZ ≤ bIn ∧ bZ ≤ bIn ∧
      t ≤ dwGuardT c_t_g c_t0_g bIn ∧
      ((List.range (2 * numPts)).all fun j => decide (xs.getD (11 + jobsLen + j) 0 ≤ 2 * bIn + 1)) = true
    change s1.regs rDR_Ok = if okHdr then 1 else 0 at h1ok
    by_cases hOK1 : okHdr
    · -- Header & points valid: enter outer `.ifNz rDR_Ok`
      have h1ok1 : s1.regs rDR_Ok = 1 := by rw [h1ok]; simp only [hOK1, ↓reduceIte]
      obtain ⟨h11, hlen_eq, hg1, hbIn, hnS, hq, ht12, hh, hN_eq, hN, hP, haZ, hbZ, ht_g, hokPts⟩ := hOK1
      have hHdr1 := h1hdr ⟨h11, hlen_eq, hg1, hbIn, hnS, hq, ht12, hh, hN_eq, hN, hP, haZ, hbZ, ht_g, hokPts⟩
      have hAll := drBounds_all_valid c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv
        hbJ hlen_L hlen_eq hbIn hnS hq hN_eq hN hP haZ hbZ hh ht_g
      rw [hBeq, hMeq, hSeq] at hAll
      obtain ⟨hMemAll, hB2, hB3, hB4, hB5, hStepsAll, hMaxS, hLenS⟩ := hAll
      -- Step 2: `progDR_computeSchedule`
      obtain ⟨s2, hs2, bs2, h2par, h2sched, h2ag, _, h2ou⟩ :=
        progDR_computeSchedule_execIn k_cut c_B c_B0 c_den c_den0 g_inv bs1 hB16 hg1 h1par hHdr1 hM_48 hB2
      have hHdr2 : DRHeaderAt s2.mem xs.length bJobs xs.length bIn nS q t h aZ bZ N numPts numJobs jobsLen :=
        drHeaderAt_of_agree hHdr1 (fun addr hlt => h2ag addr (Or.inl hlt))
      have hMem2 : ∀ j (hj : j < xs.length), memRead s2.mem j = xs[j] := fun j hj => by
        rw [h2ag j (Or.inl (by omega)), h1ag j (Or.inl hj)]; exact hmem0 j hj
      -- Step 2.5: `.setConst rDR_Ok 1`
      have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hB16; omega)
      let s2b := s2.setReg rDR_Ok 1
      have hs2b : (RAMProg.setConst rDR_Ok 1).ExecIn s2 s2b 1 B M := execIn_setConst bs2 h1B
      have bs2b : s2b.Bounded B M := bs2.setReg h1B
      -- Step 3: `progDR_validateAllJobs`
      obtain ⟨s3, hs3, bs3, h3par, h3ok01, h3okIff, h3m, _, h3ou⟩ :=
        progDR_validateAllJobs_execIn k_cut c_B c_B0 c_den c_den0 g_inv bs2b hB16 hlen_eq hlen_L
          hMem2 (by simp only [s2b, RAMState.setReg, Function.update_of_ne (by decide : rDR_Par ≠ rDR_Ok), h2par])
          (by simp only [s2b, RAMState.setReg, Function.update_self]) hHdr2 h2sched hB3
      by_cases hOK2 : s3.regs rDR_Ok = 1
      · -- Jobs valid: enter inner `.ifNz rDR_Ok`
        obtain ⟨jobs, hDecE, hAllValid⟩ := h3okIff.mp hOK2
        have hValid : ∀ jb ∈ jobs, ValidJob (8 * t + 2) h k_cut bJobs jb := fun jb hjb =>
          (isValidJobBool_iff (8 * t + 2) h k_cut bJobs jb).mp (List.all_eq_true.mp hAllValid jb hjb)
        have hjobs_le_L : jobs.length ≤ L_in := by
          unfold decodeJobsExact at hDecE
          cases hd : decodeJobsAux ((xs.drop 11).take jobsLen) numJobs 0 with
          | none => simp [hd] at hDecE
          | some jp =>
            rcases jp with ⟨js, pos⟩
            simp only [hd] at hDecE
            split_ifs at hDecE with hpeq
            · simp only [Option.some.injEq] at hDecE; subst hDecE
              obtain ⟨h4, hle, hjl⟩ := decodeJobsAux_pos_ge (Nat.zero_le _) hd
              simp only [List.length_take, List.length_drop] at hle; omega
        -- Step 4: `progDR_runAllJobs`
        obtain ⟨s4, hs4, bs4, h4par, h4acc, h4ag, _, h4ou⟩ :=
          progDR_runAllJobs_execIn k_cut c_B c_B0 c_den c_den0 g_inv bs3 (by omega) hlen_eq hlen_L
            (fun j hj => by rw [h3m]; exact hMem2 j hj) h3par (h3m ▸ hHdr2) (h3m ▸ h2sched)
            hDecE hValid hMemAll hB4
        -- Step 5: `progDR_finalizeOutput`
        have hB5' :
            let L := 8 * t + 2
            let sc := dwSchedule L h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv
            let sv := 6 * q - 5
            let D_tot := 108 * sv * sv * 2 ^ (2 * sc.L_prec + k_cut + 2)
            let D_max := 2 ^ dwMaxQubits L h k_cut
            let P_u := 4 * D_max * D_max * sc.M_nat + 200 * dwMaxQubits L h k_cut + 4 * sc.M_nat
            let K_pol := P_u * (jobs.length * (1 + bJobs) + nS + max aZ bZ + 2)
            let denom := 2 ^ dwParamBDenom c_den c_den0 N
            xs.length + 48 + 6 + 2 * numPts + 16 * D_tot * K_pol * denom +
              18 * nS * sv * (sv + 2) + 2 * (aZ + bZ + 2) + 2 * bIn + 1024 < 2 ^ B := by
          dsimp only
          have hKj : jobs.length * (1 + bJobs) ≤ L_in * (1 + bJobs) := Nat.mul_le_mul_right _ hjobs_le_L
          have hP : (4 * 2 ^ dwMaxQubits (8 * t + 2) h k_cut * 2 ^ dwMaxQubits (8 * t + 2) h k_cut *
              (dwSchedule (8 * t + 2) h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv).M_nat +
              200 * dwMaxQubits (8 * t + 2) h k_cut +
              4 * (dwSchedule (8 * t + 2) h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv).M_nat) *
              (jobs.length * (1 + bJobs) + nS + max aZ bZ + 2) ≤
            (4 * 2 ^ dwMaxQubits (8 * t + 2) h k_cut * 2 ^ dwMaxQubits (8 * t + 2) h k_cut *
              (dwSchedule (8 * t + 2) h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv).M_nat +
              200 * dwMaxQubits (8 * t + 2) h k_cut +
              4 * (dwSchedule (8 * t + 2) h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv).M_nat) *
              (L_in * (1 + bJobs) + nS + max aZ bZ + 2) := Nat.mul_le_mul_left _ (by omega)
          have hmul : 16 * (108 * (6 * q - 5) * (6 * q - 5) *
              2 ^ (2 * (dwSchedule (8 * t + 2) h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv).L_prec + k_cut + 2)) *
              ((4 * 2 ^ dwMaxQubits (8 * t + 2) h k_cut * 2 ^ dwMaxQubits (8 * t + 2) h k_cut *
                (dwSchedule (8 * t + 2) h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv).M_nat +
                200 * dwMaxQubits (8 * t + 2) h k_cut +
                4 * (dwSchedule (8 * t + 2) h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv).M_nat) *
                (jobs.length * (1 + bJobs) + nS + max aZ bZ + 2)) * 2 ^ dwParamBDenom c_den c_den0 N ≤
            16 * (108 * (6 * q - 5) * (6 * q - 5) *
              2 ^ (2 * (dwSchedule (8 * t + 2) h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv).L_prec + k_cut + 2)) *
              ((4 * 2 ^ dwMaxQubits (8 * t + 2) h k_cut * 2 ^ dwMaxQubits (8 * t + 2) h k_cut *
                (dwSchedule (8 * t + 2) h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv).M_nat +
                200 * dwMaxQubits (8 * t + 2) h k_cut +
                4 * (dwSchedule (8 * t + 2) h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv).M_nat) *
                (L_in * (1 + bJobs) + nS + max aZ bZ + 2)) * 2 ^ dwParamBDenom c_den c_den0 N :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP)
          omega
        have hM_fin : xs.length + 48 + 6 + 2 * numPts ≤ M := by
          have : xs.length + 48 + 6 + 2 * numPts ≤
              drTotalMem xs.length numPts (dwMaxQubits (8 * t + 2) h k_cut) (dwMaxBondsWt (8 * t + 2) h k_cut) := by
            unfold drTotalMem; omega
          omega
        obtain ⟨s5, hs5, bs5, h5r18, h5r19, h5r20, h5mem, _, h5ou⟩ :=
          progDR_finalizeOutput_execIn k_cut c_B c_B0 c_den c_den0 g_inv (L_in := L_in)
            bs4 (by omega) hq hlen_eq hlen_L
            (fun j hj => by rw [h4ag j (by omega), h3m]; exact hMem2 j hj)
            h4par (drHeaderAt_of_agree (h3m ▸ hHdr2) (fun a ha => h4ag a (by omega)))
            (drSchedAt_of_agree (h3m ▸ h2sched) h4ag) hValid h4acc hM_fin hB5'
        -- Step 5.5: `.setConst rDR_Ok 1`
        let s5b := s5.setReg rDR_Ok 1
        have hs5b : (RAMProg.setConst rDR_Ok 1).ExecIn s5 s5b 1 B M := execIn_setConst bs5 h1B
        have bs5b : s5b.Bounded B M := bs5.setReg h1B
        -- Step 6: `.copy rDR_Ok (emb32_80_dr (uReg 2))`
        let s6 := s5b.setReg (emb32_80_dr (uReg 2)) 1
        have hs6 : (RAMProg.copy rDR_Ok (emb32_80_dr (uReg 2))).ExecIn s5b s6 1 B M := by
          simpa [s6, s5b, RAMState.setReg] using execIn_copy (src := rDR_Ok) (dst := emb32_80_dr (uReg 2)) bs5b
        have bs6 : s6.Bounded B M := (hs6.choose_spec.2.invariants).2.1
        have hIf2 := execIn_ifNz_true (cond := rDR_Ok) (els := .skip) (by omega) (hs4.seq (hs5.seq hs5b))
        have hIf1 := execIn_ifNz_true (cond := rDR_Ok) (els := .skip) (by omega) (hs2.seq (hs2b.seq (hs3.seq hIf2)))
        have hBodyEx : (progDR_body c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).ExecIn st s6 S B M :=
          (hs0.seq (hs1.seq (hIf1.seq hs6))).mono (by linarith only [hStepsAll]) le_rfl le_rfl
        -- Compute `dwRunStageRaw` value & `bFinal ≤ S`
        have hRawEq : dwRunStageRaw c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv bJobs xs =
            some (s5.regs (emb32_80_dr (uReg 18)),
              let L := 8 * t + 2
              let sc := dwSchedule L h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv
              let acc := evalJobsFold sc k_cut jobs
              let sv := 6 * q - 5
              let D_tot : ℕ := 108 * sv * sv * 2 ^ (2 * sc.L_prec + k_cut + 2)
              let N_z0 : ℤ := 216 * (sv : ℤ) * (sv : ℤ) * acc.2.2.2
              let N_F : ℤ := 27 * (sv : ℤ) * (sv : ℤ) * (2 : ℤ) ^ (k_cut + 2) * acc.1
              let N_J : ℤ := 9 * (sv : ℤ) * ((sv : ℤ) + 2) * (nS : ℤ) * (2 : ℤ) ^ (k_cut + 2) * acc.2.1
              let N_Lam : ℤ := ((sv : ℤ) + 2) * ((sv : ℤ) + 2) * (2 : ℤ) ^ (k_cut + 2) * acc.2.2.1
              let N_z' : ℤ := N_z0 - N_F - N_J
              let N_a : ℤ := N_z' + N_Lam * (zDec aZ + 1)
              let N_b : ℤ := N_z' + N_Lam * (zDec bZ - 1)
              let denom : ℕ := 2 ^ dwParamBDenom c_den c_den0 N
              let aSM := intToSignMag (Int.tdiv (N_a * (denom : ℤ)) (D_tot : ℤ))
              let bSM := intToSignMag (Int.tdiv (N_b * (denom : ℤ)) (D_tot : ℤ))
              [if aSM.1 then 1 else 0, aSM.2, if bSM.1 then 1 else 0, bSM.2, denom, numPts] ++ xs.drop (11 + jobsLen)) := by
          dsimp only [dwRunStageRaw]
          have hcond : xs.length = 11 + jobsLen + 2 * numPts ∧ 1 ≤ g_inv ∧ bIn ≤ bJobs ∧
              1 ≤ nS ∧ 1 ≤ q ∧ 12 ≤ t ∧ 3 * h ≤ t ∧ N = nS * tileSize q ∧
              N ≤ bIn ∧ numPts ≤ bIn ∧ aZ ≤ bIn ∧ bZ ≤ bIn ∧ t ≤ dwGuardT c_t_g c_t0_g bIn :=
            ⟨hlen_eq, hg1, hbIn, hnS, hq, ht12, hh, hN_eq, hN, hP, haZ, hbZ, ht_g⟩
          rw [ite_eq_left h11, ite_eq_left hcond]
          change (match decodeJobsExact ((xs.drop 11).take jobsLen) numJobs with | none => none | some jobs => _) = _
          rw [hDecE]
          change (if (((List.range (2 * numPts)).all fun j => decide (xs.getD (11 + jobsLen + j) 0 ≤ 2 * bIn + 1)) &&
              jobs.all (isValidJobBool (8 * t + 2) h k_cut bJobs)) = true then _ else none) = _
          have hok_and : (((List.range (2 * numPts)).all fun j => decide (xs.getD (11 + jobsLen + j) 0 ≤ 2 * bIn + 1)) &&
              jobs.all (isValidJobBool (8 * t + 2) h k_cut bJobs)) = true := by rw [hokPts, hAllValid]; rfl
          rw [hok_and, ite_eq_left rfl, h5r18]
        have hbFinal_le_S : s5.regs (emb32_80_dr (uReg 18)) ≤ S := by
          rw [h5r18]
          have hfin := fin_numerators_bounds (nS := nS) (B_acc := dwParamBAcc c_B c_B0 N aZ bZ) (g_inv := g_inv)
            (aZ := aZ) (bZ := bZ) hq hValid
          set L := 8 * t + 2
          set sc := dwSchedule L h k_cut (dwParamBAcc c_B c_B0 N aZ bZ) g_inv
          set sv := 6 * q - 5
          set D_tot := 108 * sv * sv * 2 ^ (2 * sc.L_prec + k_cut + 2)
          set D_max := 2 ^ dwMaxQubits L h k_cut
          set P_u := 4 * D_max * D_max * sc.M_nat + 200 * dwMaxQubits L h k_cut + 4 * sc.M_nat
          set K_j := P_u * (jobs.length * (1 + bJobs) + nS + max aZ bZ + 2)
          set K_L := P_u * (L_in * (1 + bJobs) + nS + max aZ bZ + 2)
          set denom := 2 ^ dwParamBDenom c_den c_den0 N
          have hKj_le : K_j ≤ K_L := Nat.mul_le_mul_left P_u (by
            have := Nat.mul_le_mul_right (1 + bJobs) hjobs_le_L; omega)
          have hNa_le : (intToSignMag (Int.tdiv ((216 * (sv : ℤ) * (sv : ℤ) * (evalJobsFold sc k_cut jobs).2.2.2 -
              27 * (sv : ℤ) * (sv : ℤ) * (2 : ℤ) ^ (k_cut + 2) * (evalJobsFold sc k_cut jobs).1 -
              9 * (sv : ℤ) * ((sv : ℤ) + 2) * (nS : ℤ) * (2 : ℤ) ^ (k_cut + 2) * (evalJobsFold sc k_cut jobs).2.1 +
              ((sv : ℤ) + 2) * ((sv : ℤ) + 2) * (2 : ℤ) ^ (k_cut + 2) * (evalJobsFold sc k_cut jobs).2.2.1 * (zDec aZ + 1)) *
              (denom : ℤ)) (D_tot : ℤ))).2 ≤ K_L * denom := by
            dsimp only [intToSignMag]
            apply tdiv_natAbs_le_of_mul (by exact hfin.1)
            rw [Int.natAbs_mul, Int.natAbs_natCast]
            calc _ ≤ (D_tot * K_j) * denom := Nat.mul_le_mul_right denom hfin.2.2.2.2.2.2.2.2.2.2.1
              _ = D_tot * (K_j * denom) := by ring
              _ ≤ D_tot * (K_L * denom) := Nat.mul_le_mul_left D_tot (Nat.mul_le_mul_right denom hKj_le)
          have hNb_le : (intToSignMag (Int.tdiv ((216 * (sv : ℤ) * (sv : ℤ) * (evalJobsFold sc k_cut jobs).2.2.2 -
              27 * (sv : ℤ) * (sv : ℤ) * (2 : ℤ) ^ (k_cut + 2) * (evalJobsFold sc k_cut jobs).1 -
              9 * (sv : ℤ) * ((sv : ℤ) + 2) * (nS : ℤ) * (2 : ℤ) ^ (k_cut + 2) * (evalJobsFold sc k_cut jobs).2.1 +
              ((sv : ℤ) + 2) * ((sv : ℤ) + 2) * (2 : ℤ) ^ (k_cut + 2) * (evalJobsFold sc k_cut jobs).2.2.1 * (zDec bZ - 1)) *
              (denom : ℤ)) (D_tot : ℤ))).2 ≤ K_L * denom := by
            dsimp only [intToSignMag]
            apply tdiv_natAbs_le_of_mul (by exact hfin.1)
            rw [Int.natAbs_mul, Int.natAbs_natCast]
            calc _ ≤ (D_tot * K_j) * denom := Nat.mul_le_mul_right denom hfin.2.2.2.2.2.2.2.2.2.2.2.1
              _ = D_tot * (K_j * denom) := by ring
              _ ≤ D_tot * (K_L * denom) := Nat.mul_le_mul_left D_tot (Nat.mul_le_mul_right denom hKj_le)
          change max bIn (max denom (max _ (max _ (numPts + 1)))) ≤ S
          omega
        refine ⟨s6, bs6, by change s5.out = []; exact h5ou.trans (h4ou.trans (h3ou.trans (h2ou.trans h1out))), ?_, hBodyEx⟩
        rw [hRawEq]
        refine ⟨by simp only [s6, RAMState.setReg, Function.update_self],
          by simp only [s6, s5b, RAMState.setReg,
               Function.update_of_ne (by decide : emb32_80_dr (uReg 18) ≠ emb32_80_dr (uReg 2)),
               Function.update_of_ne (by decide : emb32_80_dr (uReg 18) ≠ rDR_Ok)],
          xs.length + 48,
          by simp only [s6, s5b, RAMState.setReg,
               Function.update_of_ne (by decide : emb32_80_dr (uReg 19) ≠ emb32_80_dr (uReg 2)),
               Function.update_of_ne (by decide : emb32_80_dr (uReg 19) ≠ rDR_Ok), h5r19],
          by simp only [s6, s5b, RAMState.setReg,
               Function.update_of_ne (by decide : emb32_80_dr (uReg 20) ≠ emb32_80_dr (uReg 2)),
               Function.update_of_ne (by decide : emb32_80_dr (uReg 20) ≠ rDR_Ok), h5r20],
          hbFinal_le_S,
          by simp only [List.length_append, List.length_cons, List.length_nil, List.length_drop]; omega,
          by simp only [List.length_append, List.length_cons, List.length_nil, List.length_drop]; omega,
          fun j hj => by change memRead s5.mem (xs.length + 48 + j) = _; exact h5mem j hj⟩
      · -- Jobs invalid: skip inner branch, copy `rDR_Ok = 0` to `uReg 2`
        have h3ok0 : s3.regs rDR_Ok = 0 := by omega
        have hIf2 := execIn_ifNz_false (cond := rDR_Ok)
          (thn := seqList [progDR_runAllJobs, progDR_finalizeOutput, .setConst rDR_Ok 1]) h3ok0 (execIn_skip bs3)
        let s6 := s3.setReg (emb32_80_dr (uReg 2)) 0
        have hs6 : (RAMProg.copy rDR_Ok (emb32_80_dr (uReg 2))).ExecIn s3 s6 1 B M := by
          simpa [s6, h3ok0] using execIn_copy (src := rDR_Ok) (dst := emb32_80_dr (uReg 2)) bs3
        have bs6 : s6.Bounded B M := (hs6.choose_spec.2.invariants).2.1
        have hIf1 := execIn_ifNz_true (cond := rDR_Ok) (els := .skip) (by omega) (hs2.seq (hs2b.seq (hs3.seq hIf2)))
        have hBodyEx : (progDR_body c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).ExecIn st s6 S B M :=
          (hs0.seq (hs1.seq (hIf1.seq hs6))).mono (le_trans (by clear * -; omega) hStepsAll) le_rfl le_rfl
        have hRawNone : dwRunStageRaw c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv bJobs xs = none := by
          dsimp only [dwRunStageRaw]
          rw [ite_eq_left h11]
          split_ifs with hcond'
          · change (match decodeJobsExact ((xs.drop 11).take jobsLen) numJobs with | none => none | some jobs => _) = none
            cases hdec : decodeJobsExact ((xs.drop 11).take jobsLen) numJobs with
            | none => rfl
            | some jobs =>
              cases hall : jobs.all (isValidJobBool (8 * t + 2) h k_cut bJobs)
              · have hfalse : (((List.range (2 * numPts)).all fun j =>
                    decide (xs.getD (11 + jobsLen + j) 0 ≤ 2 * bIn + 1)) &&
                    jobs.all (isValidJobBool (8 * t + 2) h k_cut bJobs)) = false := by
                  rw [hall, Bool.and_false]
                change (if (((List.range (2 * numPts)).all fun j =>
                    decide (xs.getD (11 + jobsLen + j) 0 ≤ 2 * bIn + 1)) &&
                    jobs.all (isValidJobBool (8 * t + 2) h k_cut bJobs)) = true then _ else none) = none
                rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
              · exfalso; exact hOK2 (h3okIff.mpr ⟨jobs, hdec, hall⟩)
          · rfl
        refine ⟨s6, bs6, by change s3.out = []; exact h3ou.trans (h2ou.trans h1out), ?_, hBodyEx⟩
        rw [hRawNone]; simp only [s6, RAMState.setReg, Function.update_self]
    · -- Header or points invalid: skip outer branch, copy `rDR_Ok = 0` to `uReg 2`
      have h1ok0 : s1.regs rDR_Ok = 0 := by rw [h1ok]; simp only [hOK1, ↓reduceIte]
      have hIf1 := execIn_ifNz_false (cond := rDR_Ok)
        (thn := seqList [progDR_computeSchedule k_cut c_B c_B0 c_den c_den0 g_inv, .setConst rDR_Ok 1,
          progDR_validateAllJobs k_cut, .ifNz rDR_Ok (seqList [progDR_runAllJobs, progDR_finalizeOutput, .setConst rDR_Ok 1]) .skip])
        h1ok0 (execIn_skip bs1)
      let s6 := s1.setReg (emb32_80_dr (uReg 2)) 0
      have hs6 : (RAMProg.copy rDR_Ok (emb32_80_dr (uReg 2))).ExecIn s1 s6 1 B M := by
        simpa [s6, h1ok0] using execIn_copy (src := rDR_Ok) (dst := emb32_80_dr (uReg 2)) bs1
      have bs6 : s6.Bounded B M := (hs6.choose_spec.2.invariants).2.1
      have hBodyEx : (progDR_body c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv).ExecIn st s6 S B M :=
        (hs0.seq (hs1.seq (hIf1.seq hs6))).mono hS_small le_rfl le_rfl
      have hRawNone := dwRunStageRaw_eq_none_of_not_okHdr c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv bJobs xs hOK1
      refine ⟨s6, bs6, h1out, ?_, hBodyEx⟩
      rw [hRawNone]; simp only [s6, RAMState.setReg, Function.update_self]

end QMC.DiamondWires.DWEvalRunRAM
