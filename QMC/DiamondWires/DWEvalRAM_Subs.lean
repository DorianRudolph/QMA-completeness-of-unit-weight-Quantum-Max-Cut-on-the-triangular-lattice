import Mathlib.Tactic
import QMC.DiamondWires.DWEvalSpec

set_option backward.isDefEq.respectTransparency false

/-!
# Verified `PolyRAM` Component Bond Builder & Evaluator Subroutines (`DWEvalRAM_Subs.lean`)

Provides the modular, verified `PolyRAM` subroutines shared across Stage 2 of the polynomial-time
diamond-wires reduction:
1. **Unconditional `nsIter` Safety (`segsCompBonds_nsIter_bounds`)**:
   Proves that for EVERY valid segment list `(p, segs)` with `segsNumQubits p segs ≤ dwMaxQubits`
   and `bondsAbsWeight (segsCompBonds p segs) ≤ dwMaxBondsWt` (with ZERO spectral-gap assumption,
   holding even on adversarial inputs!), every Newton–Schulz iterate in both bisection and
   projector computation has `natAbs ≤ 2 * 2^{sc.L_prec}`, and bounds `|res.1|`, `|res.2|`.
2. **Segment Memory Layout (`SegsAt`) & Dynamic Bond Builder (`progBuildSegBonds : RAMProg 24`)**:
   Reads a dynamic list of `WireSeg`s from `[baseSegs, baseSegs + 4 * segs.length)` and emits
   the exact `BondsAt mem' baseBonds L_prec (segsCompBonds p segs)` array together with
   `(M = segsTotalDiamonds segs, d = 2^{segsNumQubits p segs}, numBonds = (segsCompBonds p segs).length)`.
3. **End-to-End Component Evaluator (`progEvalSegs : RAMProg 64`)**:
   Composes `progBuildSegBonds` → `DWCompEval.progBuildBondMat` → `DWCompEval.progEvalCompSpec`
   to evaluate `evalSegsWith sc p segs` bit-for-bit on any valid dynamic segment list.

- ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace QMC.DiamondWires.DWEvalRAMSubs

open Matrix BigOperators Finset
open QMC.Preconditions.BDL QMC.QMA.PolyRAM QMC.QMA.SpectralApprox QMC.QMA.Sec8MatRAM
open QMC.DiamondWires.DWCompEval QMC.DiamondWires.DWEvalPure QMC.DiamondWires.DWEvalSpec

/-! ## Section 1: Unconditional `nsIter` & Output Entry Bounds (No Spectral Gap Required!) -/

private lemma le_two_pow_log2_succ' (n : ℕ) : n ≤ 2 ^ (Nat.log2 n + 1) := by
  rw [Nat.log2_eq_log_two]
  exact le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)

private lemma six_pow_le_two_pow_three_mul' (k : ℕ) : (6 : ℝ) ^ k ≤ (2 : ℝ) ^ (3 * k) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num : (6 : ℝ) ≤ (2 : ℝ) ^ 3) k

/-- **Unconditional Newton–Schulz Entry Bounds (`segsCompBonds_nsIter_bounds`)**:
    Holds for EVERY valid segment list `(p, segs)` satisfying only the syntactic size bounds
    `segsNumQubits p segs ≤ dwMaxQubits L h k_cut` and `bondsAbsWeight ≤ dwMaxBondsWt L h k_cut`
    (with NO spectral gap hypothesis!). Guarantees every `nsIter` entry stays `≤ 2 * 2^{sc.L_prec}`
    and bounds both output integers `(res.1, res.2)`. -/
theorem segsCompBonds_nsIter_bounds {p L h k_cut B_acc g_inv : ℕ}
    {segs : List WireSeg} (hvalid : ValidSegs p segs)
    (hq : segsNumQubits p segs ≤ dwMaxQubits L h k_cut)
    (hwt : bondsAbsWeight (segsCompBonds p segs) ≤ dwMaxBondsWt L h k_cut) :
    let sc := dwSchedule L h k_cut B_acc g_inv
    let S_b := 4 * sc.k_gap_b + sc.S₂_b
    let S_p := 4 * sc.k_gap_p + sc.S₂_p
    let n := segsNumQubits p segs
    let bonds := segsCompBonds p segs
    let H_int := intMatOfBonds sc.L_prec n bonds
    let res := evalSegsWith sc p segs
    ValidBonds n bonds ∧
    (∀ t < sc.T,
      let br := (bisectStep sc.L_prec sc.p S_b sc.δ_int H_int)^[t]
        (-((sc.M_nat : ℤ) * (2 : ℤ) ^ sc.L_prec), (sc.M_nat : ℤ) * (2 : ℤ) ^ sc.L_prec)
      let mid := div2Pow (br.1 + br.2) 1
      ∀ j ≤ S_b, ∀ i k : Fin (2 ^ n),
        (nsIter sc.L_prec j (intMatShift sc.p (intMatSub H_int (intMatScalar (2 ^ n) mid))) i k).natAbs ≤
          2 * 2 ^ sc.L_prec) ∧
    (∀ j ≤ S_p, ∀ i k : Fin (2 ^ n),
      (nsIter sc.L_prec j (intMatShift sc.p (intMatSub H_int (intMatScalar (2 ^ n) (res.1 + sc.τ_off_int)))) i k).natAbs ≤
        2 * 2 ^ sc.L_prec) ∧
    res.1.natAbs ≤ sc.M_nat * 2 ^ sc.L_prec ∧
    sc.τ_off_int.natAbs ≤ 2 * 2 ^ sc.L_prec ∧
    res.2.natAbs ≤ 2 ^ n * 2 ^ n * (2 * 2 ^ sc.L_prec) * (2 * sc.M_nat * 2 ^ sc.L_prec) := by
  intro sc S_b S_p n bonds H_int res
  set C := componentOfSegs p segs hvalid
  have hcb : C.compBonds = bonds := componentOfSegs_compBonds p segs hvalid
  have hval : ValidBonds n bonds := hcb ▸ C.compBonds_valid
  have hM_ge : 3 * bondsAbsWeight bonds ≤ sc.M_nat := by
    dsimp only [sc, dwSchedule, mkSpectralSchedule, bonds]; exact le_trans (by omega) (le_max_right _ _)
  have hM_pos : 2 ≤ sc.M_nat := by dsimp only [sc, dwSchedule, mkSpectralSchedule]; exact le_max_left _ _
  have hp_nat : 4 * sc.M_nat ≤ 2 ^ sc.p := le_two_pow_log2_succ' (4 * sc.M_nat)
  have hp : 4 * (sc.M_nat : ℝ) ≤ (2 : ℝ) ^ sc.p := by exact_mod_cast hp_nat
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ sc.L_prec := by positivity
  have hH_sym : IsSymmIntMat H_int := intMatOfBonds_isSymm _ _ _
  have hH_op : opNormBound (toComplexMat sc.L_prec H_int) (sc.M_nat : ℝ) :=
    opNormBound_mono (opNormBound_intMatOfBonds bonds hval) (by exact_mod_cast hM_ge)
  have hscale_of_abs : ∀ τ_int : ℤ, |(τ_int : ℝ) / (2 : ℝ) ^ sc.L_prec| ≤ 2 * (sc.M_nat : ℝ) →
      opNormBound (toComplexMat sc.L_prec H_int -
        (((τ_int : ℝ) / (2 : ℝ) ^ sc.L_prec : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) ((2 : ℝ) ^ sc.p) := by
    intro τ_int hτa
    have h1 : opNormBound (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) 1 := ⟨zero_le_one, fun v => by simp⟩
    have h2 : opNormBound ((((τ_int : ℝ) / (2 : ℝ) ^ sc.L_prec : ℝ) : ℂ) •
        (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) (2 * (sc.M_nat : ℝ)) :=
      opNormBound_mono (opNormBound_smul_real_abs ((τ_int : ℝ) / (2 : ℝ) ^ sc.L_prec) h1)
        (by rw [mul_one]; exact hτa)
    have hneg : opNormBound (-((((τ_int : ℝ) / (2 : ℝ) ^ sc.L_prec : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
        (2 * (sc.M_nat : ℝ)) := ⟨by positivity, fun v => by
      have hv := h2.2 v
      have heq : vNormSq ((-((((τ_int : ℝ) / (2 : ℝ) ^ sc.L_prec : ℝ) : ℂ) •
          (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))) *ᵥ v) =
          vNormSq (((((τ_int : ℝ) / (2 : ℝ) ^ sc.L_prec : ℝ) : ℂ) •
          (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) *ᵥ v) := by
        simp [Matrix.neg_mulVec, vNormSq]
      rw [heq]; exact hv⟩
    rw [sub_eq_add_neg]
    exact opNormBound_mono (opNormBound_add hH_op hneg)
      (by linarith only [hp, show (0 : ℝ) ≤ (sc.M_nat : ℝ) by positivity])
  have hS_half : ∀ S_val : ℕ, 3 * S_val + n + 4 ≤ sc.L_prec →
      (6 : ℝ) ^ S_val * (4 * ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ sc.L_prec) ≤ 1 / 2 := by
    intro S_val hexp
    have h6 := six_pow_le_two_pow_three_mul' S_val
    have hnat : 8 * (2 ^ (3 * S_val) * 2 ^ n) ≤ 2 ^ sc.L_prec := by
      calc 8 * (2 ^ (3 * S_val) * 2 ^ n) = 2 ^ (3 * S_val + n + 3) := by
            rw [show 8 = 2 ^ 3 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ sc.L_prec := Nat.pow_le_pow_right (by omega) (by omega)
    have hr : 8 * ((2 : ℝ) ^ (3 * S_val) * ((2 ^ n : ℕ) : ℝ)) ≤ (2 : ℝ) ^ sc.L_prec := by exact_mod_cast hnat
    have hstep : (6 : ℝ) ^ S_val * (4 * ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ sc.L_prec) ≤
        (2 : ℝ) ^ (3 * S_val) * (4 * ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ sc.L_prec) := by gcongr
    have hdiv : (2 : ℝ) ^ (3 * S_val) * (4 * ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ sc.L_prec) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ h2L_pos]; linarith only [hr]
    exact hstep.trans hdiv
  have hLb_half := hS_half S_b (by dsimp only [S_b, sc, dwSchedule, mkSpectralSchedule]; omega)
  have hLp_half := hS_half S_p (by dsimp only [S_p, sc, dwSchedule, mkSpectralSchedule]; omega)
  have hτ_off_na : sc.τ_off_int.natAbs ≤ 2 * 2 ^ sc.L_prec := by
    dsimp only [sc, dwSchedule, mkSpectralSchedule]
    rw [Int.natAbs_natCast]
    exact Nat.div_le_self _ _
  have hτ_off_abs : |(sc.τ_off_int : ℝ) / (2 : ℝ) ^ sc.L_prec| ≤ (sc.M_nat : ℝ) := by
    have h1 : |(sc.τ_off_int : ℝ)| ≤ 2 * (2 : ℝ) ^ sc.L_prec := by
      have hcast : |(sc.τ_off_int : ℝ)| = (sc.τ_off_int.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hcast]; exact_mod_cast hτ_off_na
    rw [abs_div, abs_of_pos h2L_pos, div_le_iff₀ h2L_pos]
    have hM2 : (2 : ℝ) ≤ (sc.M_nat : ℝ) := by exact_mod_cast hM_pos
    nlinarith only [h1, hM2, h2L_pos]
  have hbrT := bisectGroundEnergyBracket_natAbs_le sc.L_prec sc.p S_b sc.T sc.M_nat sc.δ_int H_int
  set brT := (bisectStep sc.L_prec sc.p S_b sc.δ_int H_int)^[sc.T]
    (-((sc.M_nat : ℤ) * (2 : ℤ) ^ sc.L_prec), (sc.M_nat : ℤ) * (2 : ℤ) ^ sc.L_prec)
  have he0_na : res.1.natAbs ≤ sc.M_nat * 2 ^ sc.L_prec := by
    have hd := div2Pow_one_natAbs_le (brT.1 + brT.2)
    have ha := Int.natAbs_add_le brT.1 brT.2
    have hb1 : brT.1.natAbs ≤ sc.M_nat * 2 ^ sc.L_prec := hbrT.1
    have hb2 : brT.2.natAbs ≤ sc.M_nat * 2 ^ sc.L_prec := hbrT.2
    change (div2Pow (brT.1 + brT.2) 1).natAbs ≤ _
    omega
  have he0_abs : |(res.1 : ℝ) / (2 : ℝ) ^ sc.L_prec| ≤ (sc.M_nat : ℝ) := by
    have h1 : |(res.1 : ℝ)| ≤ (sc.M_nat : ℝ) * (2 : ℝ) ^ sc.L_prec := by
      have hcast : |(res.1 : ℝ)| = (res.1.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hcast]; exact_mod_cast he0_na
    rw [abs_div, abs_of_pos h2L_pos, div_le_iff₀ h2L_pos]; exact h1
  have hτ_abs : |((res.1 + sc.τ_off_int : ℤ) : ℝ) / (2 : ℝ) ^ sc.L_prec| ≤ 2 * (sc.M_nat : ℝ) := by
    rw [Int.cast_add, add_div]
    exact (abs_add_le _ _).trans (by linarith only [he0_abs, hτ_off_abs])
  have hnsP := shifted_nsIter_natAbs_le sc.L_prec sc.p S_p (res.1 + sc.τ_off_int) hH_sym
    (hscale_of_abs _ hτ_abs) hLp_half
  -- Bound `res.2.natAbs = (intMatFrobInner P_int H_int).natAbs`:
  have hres2_na : res.2.natAbs ≤ 2 ^ n * 2 ^ n * (2 * 2 ^ sc.L_prec) * (2 * sc.M_nat * 2 ^ sc.L_prec) := by
    set P_int := approxSpectralProj sc.L_prec sc.p S_p (res.1 + sc.τ_off_int) H_int
    have hPV : ∀ i j : Fin (2 ^ n), (P_int i j).natAbs ≤ 2 * 2 ^ sc.L_prec := fun i j => by
      dsimp only [P_int, approxSpectralProj, intMatShift, intMatSub, intMatId, intMatScalar]
      have hd := div2Pow_one_natAbs_le
        ((if i = j then (2 : ℤ) ^ sc.L_prec else 0) -
          nsIter sc.L_prec S_p (intMatShift sc.p (intMatSub H_int (intMatScalar (2 ^ n) (res.1 + sc.τ_off_int)))) i j)
      have hsub := Int.natAbs_sub_le (if i = j then (2 : ℤ) ^ sc.L_prec else 0)
        (nsIter sc.L_prec S_p (intMatShift sc.p (intMatSub H_int (intMatScalar (2 ^ n) (res.1 + sc.τ_off_int)))) i j)
      have hX := hnsP S_p le_rfl i j
      have hI : (if i = j then (2 : ℤ) ^ sc.L_prec else 0).natAbs ≤ 2 ^ sc.L_prec := by
        split_ifs
        · rw [Int.natAbs_pow]; rfl
        · exact Nat.zero_le _
      omega
    have hHV : ∀ i j : Fin (2 ^ n), (H_int i j).natAbs ≤ 2 * sc.M_nat * 2 ^ sc.L_prec := fun i j => by
      have h1 := intMatOfBonds_natAbs_le sc.L_prec n bonds i j
      have h2 : bondsAbsWeight bonds ≤ sc.M_nat := by omega
      exact h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h2))
    change (intMatFrobInner P_int H_int).natAbs ≤ _
    unfold intMatFrobInner
    have hsum_le : ∀ (s : Finset (Fin (2 ^ n))) (f : Fin (2 ^ n) → ℤ) (B : ℕ),
        (∀ x ∈ s, (f x).natAbs ≤ B) → (∑ x ∈ s, f x).natAbs ≤ s.card * B := by
      intro s f B hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        have h1 := Int.natAbs_add_le (f a) (∑ x ∈ s, f x)
        have haB := hf a (Finset.mem_insert_self a s)
        have hsB := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
        rw [Nat.add_mul, one_mul]; omega
    calc (∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ n), P_int i j * H_int j i).natAbs
        ≤ (Finset.univ : Finset (Fin (2 ^ n))).card *
            (2 ^ n * ((2 * 2 ^ sc.L_prec) * (2 * sc.M_nat * 2 ^ sc.L_prec))) := by
          refine hsum_le Finset.univ _ _ fun i _ => ?_
          have hrow := hsum_le (Finset.univ : Finset (Fin (2 ^ n))) (fun j => P_int i j * H_int j i)
            ((2 * 2 ^ sc.L_prec) * (2 * sc.M_nat * 2 ^ sc.L_prec)) fun j _ => by
              rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hPV i j) (hHV j i)
          simpa using hrow
      _ = 2 ^ n * 2 ^ n * (2 * 2 ^ sc.L_prec) * (2 * sc.M_nat * 2 ^ sc.L_prec) := by
          simp only [Finset.card_univ, Fintype.card_fin]; ring
  refine ⟨hval, ?_, hnsP, he0_na, hτ_off_na, hres2_na⟩
  intro t _
  set br := (bisectStep sc.L_prec sc.p S_b sc.δ_int H_int)^[t]
    (-((sc.M_nat : ℤ) * (2 : ℤ) ^ sc.L_prec), (sc.M_nat : ℤ) * (2 : ℤ) ^ sc.L_prec)
  set mid := div2Pow (br.1 + br.2) 1
  have hbr := bisectGroundEnergyBracket_natAbs_le sc.L_prec sc.p S_b t sc.M_nat sc.δ_int H_int
  have hmid_na : mid.natAbs ≤ sc.M_nat * 2 ^ sc.L_prec := by
    have hd := div2Pow_one_natAbs_le (br.1 + br.2)
    have ha := Int.natAbs_add_le br.1 br.2
    have hb1 : br.1.natAbs ≤ sc.M_nat * 2 ^ sc.L_prec := hbr.1
    have hb2 : br.2.natAbs ≤ sc.M_nat * 2 ^ sc.L_prec := hbr.2
    change (div2Pow (br.1 + br.2) 1).natAbs ≤ _
    omega
  have hmid_abs : |(mid : ℝ) / (2 : ℝ) ^ sc.L_prec| ≤ 2 * (sc.M_nat : ℝ) := by
    have h1 : |(mid : ℝ)| ≤ (sc.M_nat : ℝ) * (2 : ℝ) ^ sc.L_prec := by
      have hcast : |(mid : ℝ)| = (mid.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hcast]; exact_mod_cast hmid_na
    rw [abs_div, abs_of_pos h2L_pos, div_le_iff₀ h2L_pos]
    nlinarith only [h1, h2L_pos, show (0 : ℝ) ≤ (sc.M_nat : ℝ) by positivity]
  exact shifted_nsIter_natAbs_le sc.L_prec sc.p S_b mid hH_sym (hscale_of_abs mid hmid_abs) hLb_half

/-! ## Section 2: Segment Memory Layout & `progBuildSegBonds : RAMProg 24` -/

/-- Memory representation of a list of `WireSeg`s starting at `baseSegs` (4 words per segment:
    `[kind (0=full, 1=half), u, v, len]`). -/
def SegsAt (mem : List ℕ) (baseSegs : ℕ) (segs : List WireSeg) : Prop :=
  ∀ (k : ℕ) (hk : k < segs.length),
    match segs[k]'hk with
    | .full u v len =>
        memRead mem (baseSegs + 4 * k) = 0 ∧
        memRead mem (baseSegs + 4 * k + 1) = u ∧
        memRead mem (baseSegs + 4 * k + 2) = v ∧
        memRead mem (baseSegs + 4 * k + 3) = len
    | .half u len =>
        memRead mem (baseSegs + 4 * k) = 1 ∧
        memRead mem (baseSegs + 4 * k + 1) = u ∧
        memRead mem (baseSegs + 4 * k + 2) = 0 ∧
        memRead mem (baseSegs + 4 * k + 3) = len

/-- Helper: emit one bond `(rA, rB, rC)` at `rPtr, rPtr+1, rPtr+2` and advance `rPtr += 3` (6 steps). -/
def progEmitBond {R : ℕ} (rPtr rOne rA rB rC : Fin R) : RAMProg R :=
  seqList [
    .storeArr rPtr rA,
    .add rPtr rOne rPtr,
    .storeArr rPtr rB,
    .add rPtr rOne rPtr,
    .storeArr rPtr rC,
    .add rPtr rOne rPtr
  ]

theorem progEmitBond_execIn {R : ℕ} {rPtr rOne rA rB rC : Fin R}
    (hPO : rPtr ≠ rOne) (hPA : rPtr ≠ rA) (hPB : rPtr ≠ rB) (hPC : rPtr ≠ rC)
    {ptr a b c B M : ℕ} {s : RAMState R}
    (hs_bd : s.Bounded B M)
    (hPtr : s.regs rPtr = ptr) (hOne : s.regs rOne = 1)
    (hA : s.regs rA = a) (hB : s.regs rB = b) (hC : s.regs rC = c)
    (hPtrB : ptr + 3 < 2 ^ B) (hPtrM : ptr + 3 ≤ M) :
    ∃ s' : RAMState R,
      (progEmitBond rPtr rOne rA rB rC).ExecIn s s' 6 B M ∧
      s'.Bounded B M ∧
      s'.regs rPtr = ptr + 3 ∧
      (∀ r : Fin R, r ≠ rPtr → s'.regs r = s.regs r) ∧
      memRead s'.mem ptr = a ∧
      memRead s'.mem (ptr + 1) = b ∧
      memRead s'.mem (ptr + 2) = c ∧
      MemAgreeOutside s.mem s'.mem ptr (ptr + 3) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  let m1 := memWrite s.mem ptr a
  let m2 := memWrite m1 (ptr + 1) b
  let m3 := memWrite m2 (ptr + 2) c
  let s' : RAMState R := { regs := Function.update s.regs rPtr (ptr + 3), mem := m3, inp := s.inp, out := s.out }
  let t1 : RAMState R := { s with mem := m1 }
  have ht1 : (RAMProg.storeArr rPtr rA).ExecIn s t1 1 B M := by
    have h := execIn_storeArr (addr := rPtr) (val := rA) hs_bd (by rw [hPtr]; omega)
    simpa [t1, m1, hPtr, hA] using h
  have bt1 : t1.Bounded B M := (ht1.choose_spec.2.invariants).2.1
  let t2 : RAMState R := t1.setReg rPtr (ptr + 1)
  have ht2 : (RAMProg.add rPtr rOne rPtr).ExecIn t1 t2 1 B M := by
    have h := execIn_add (a := rPtr) (b := rOne) (dst := rPtr) bt1
      (by simp [t1, hPtr, hOne]; exact bitsLen_of_lt (by omega))
    simpa [t1, t2, hPtr, hOne] using h
  have bt2 : t2.Bounded B M := bt1.setReg (bitsLen_of_lt (by omega))
  have ht2_ptr : t2.regs rPtr = ptr + 1 := by simp [t2, RAMState.setReg]
  have ht2_B : t2.regs rB = b := by simp [t2, t1, RAMState.setReg, Function.update_of_ne hPB.symm, hB]
  let t3 : RAMState R := { t2 with mem := m2 }
  have ht3 : (RAMProg.storeArr rPtr rB).ExecIn t2 t3 1 B M := by
    have h := execIn_storeArr (addr := rPtr) (val := rB) bt2 (by rw [ht2_ptr]; omega)
    rw [ht2_ptr, ht2_B] at h
    exact h
  have bt3 : t3.Bounded B M := (ht3.choose_spec.2.invariants).2.1
  have ht3_ptr : t3.regs rPtr = ptr + 1 := ht2_ptr
  have ht3_O : t3.regs rOne = 1 := by simp [t3, t2, t1, RAMState.setReg, Function.update_of_ne hPO.symm, hOne]
  let t4 : RAMState R := t3.setReg rPtr (ptr + 2)
  have ht4 : (RAMProg.add rPtr rOne rPtr).ExecIn t3 t4 1 B M := by
    have h := execIn_add (a := rPtr) (b := rOne) (dst := rPtr) bt3
      (by rw [ht3_ptr, ht3_O]; exact bitsLen_of_lt (by omega))
    rw [ht3_ptr, ht3_O] at h
    exact h
  have bt4 : t4.Bounded B M := bt3.setReg (bitsLen_of_lt (by omega))
  have ht4_ptr : t4.regs rPtr = ptr + 2 := by simp [t4, RAMState.setReg]
  have ht4_C : t4.regs rC = c := by
    simp [t4, t3, t2, t1, RAMState.setReg, Function.update_of_ne hPC.symm, hC]
  let t5 : RAMState R := { t4 with mem := m3 }
  have ht5 : (RAMProg.storeArr rPtr rC).ExecIn t4 t5 1 B M := by
    have h := execIn_storeArr (addr := rPtr) (val := rC) bt4 (by rw [ht4_ptr]; omega)
    rw [ht4_ptr, ht4_C] at h
    exact h
  have bt5 : t5.Bounded B M := (ht5.choose_spec.2.invariants).2.1
  have ht5_ptr : t5.regs rPtr = ptr + 2 := ht4_ptr
  have ht5_O : t5.regs rOne = 1 := by
    simp [t5, t4, t3, t2, t1, RAMState.setReg, Function.update_of_ne hPO.symm, hOne]
  let t6 : RAMState R := t5.setReg rPtr (ptr + 3)
  have ht6 : (RAMProg.add rPtr rOne rPtr).ExecIn t5 t6 1 B M := by
    have h := execIn_add (a := rPtr) (b := rOne) (dst := rPtr) bt5
      (by rw [ht5_ptr, ht5_O]; exact bitsLen_of_lt (by omega))
    rw [ht5_ptr, ht5_O] at h
    exact h
  have bt6 : t6.Bounded B M := bt5.setReg (bitsLen_of_lt (by omega))
  have ht6_eq : t6 = s' := by
    cases s
    simp only [t6, t5, t4, t3, t2, t1, s', m3, m2, m1, RAMState.setReg]
    congr 1
    funext r
    by_cases hr : r = rPtr
    · subst hr; simp
    · simp [Function.update_of_ne hr]
  have hex : (progEmitBond rPtr rOne rA rB rC).ExecIn s s' 6 B M := by
    rw [← ht6_eq]
    exact (ht1.seq (ht2.seq (ht3.seq (ht4.seq (ht5.seq ht6))))).mono (by omega) le_rfl le_rfl
  refine ⟨s', hex, ht6_eq ▸ bt6, by simp [s'], fun r hr => by simp [s', Function.update_of_ne hr],
    ?_, ?_, ?_, ?_, rfl, rfl⟩
  · change memRead m3 ptr = a
    simp only [m3, m2, m1, memRead_memWrite]
    have h1 : ptr ≠ ptr + 2 := by omega
    have h2 : ptr ≠ ptr + 1 := by omega
    simp only [h1, h2, ↓reduceIte]
  · change memRead m3 (ptr + 1) = b
    simp only [m3, m2, m1, memRead_memWrite]
    have h1 : ptr + 1 ≠ ptr + 2 := by omega
    simp only [h1, ↓reduceIte]
  · change memRead m3 (ptr + 2) = c
    simp only [m3, memRead_memWrite, ↓reduceIte]
  · intro addr haddr
    change memRead m3 addr = memRead s.mem addr
    simp only [m3, m2, m1, memRead_memWrite]
    have h1 : addr ≠ ptr + 2 := by omega
    have h2 : addr ≠ ptr + 1 := by omega
    have h3 : addr ≠ ptr := by omega
    simp only [h1, h2, h3, ↓reduceIte]

/-- Helper: compute `rDst := 2 ^ (s.regs rExp)` using scratch registers `rIdx, rCond, rTwo` (memory untouched). -/
def progPow2 {R : ℕ} (rExp rDst rIdx rCond rTwo : Fin R) : RAMProg R :=
  seqList [
    .setConst rDst 1,
    .setConst rTwo 2,
    forLoop rIdx rExp rCond (.mul rDst rTwo rDst)
  ]

theorem progPow2_execIn {R : ℕ} {rExp rDst rIdx rCond rTwo : Fin R}
    (hIE : rIdx ≠ rExp) (hIC : rIdx ≠ rCond) (hEC : rExp ≠ rCond)
    (hDE : rDst ≠ rExp) (hDI : rDst ≠ rIdx) (hDC : rDst ≠ rCond) (hDT : rDst ≠ rTwo)
    (hTE : rTwo ≠ rExp) (hTI : rTwo ≠ rIdx) (hTC : rTwo ≠ rCond)
    {e B M : ℕ} {s : RAMState R}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B)
    (hExp : s.regs rExp = e) (heB : (bitsOfNat e).length ≤ B)
    (h2eB : 2 ^ e < 2 ^ B) :
    ∃ s' : RAMState R,
      (progPow2 rExp rDst rIdx rCond rTwo).ExecIn s s' (2 + (e * (1 + 4) + 3)) B M ∧
      s'.Bounded B M ∧
      s'.regs rDst = 2 ^ e ∧
      (∀ r : Fin R, r ≠ rDst → r ≠ rIdx → r ≠ rCond → r ≠ rTwo → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by
    have : 2 ^ 2 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega)
  have h2B : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by
    have : 2 ^ 2 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega)
  let s1 := s.setReg rDst 1
  have hs1 : (RAMProg.setConst rDst 1).ExecIn s s1 1 B M := execIn_setConst hs_bd h1B
  have bs1 : s1.Bounded B M := hs_bd.setReg h1B
  let s2 := s1.setReg rTwo 2
  have hs2 : (RAMProg.setConst rTwo 2).ExecIn s1 s2 1 B M := execIn_setConst bs1 h2B
  have bs2 : s2.Bounded B M := bs1.setReg h2B
  let Inv : ℕ → RAMState R → Prop := fun k u =>
    u.Bounded B M ∧
    u.regs rIdx = k ∧ u.regs rExp = e ∧ u.regs rCond = (if k < e then 1 else 0) ∧
    u.regs rDst = 2 ^ k ∧ u.regs rTwo = 2 ∧
    (∀ r : Fin R, r ≠ rDst → r ≠ rIdx → r ≠ rCond → r ≠ rTwo → u.regs r = s.regs r) ∧
    u.mem = s.mem ∧ u.inp = s.inp ∧ u.out = s.out
  have hloop := forLoop_execIn rIdx rExp rCond hIE hIC hEC (.mul rDst rTwo rDst) e 1 B M
    (by omega) heB Inv
    (fun k hk u hu => by
      obtain ⟨ubd, uI, uE, uC, uD, uT, uOth, uM, uIn, uOu⟩ := hu
      refine ⟨ubd, uI, uE, by simp [uC, hk], ?_⟩
      have hpow_lt : 2 ^ (k + 1) < 2 ^ B := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) h2eB
      let u1 := u.setReg rDst (2 ^ (k + 1))
      have hu1 : (RAMProg.mul rDst rTwo rDst).ExecIn u u1 1 B M := by
        have h := execIn_mul (a := rDst) (b := rTwo) (dst := rDst) ubd
          (by rw [uD, uT, ← pow_succ]; exact bitsLen_of_lt hpow_lt)
        simpa [u1, uD, uT, pow_succ] using h
      have bu1 : u1.Bounded B M := ubd.setReg (bitsLen_of_lt hpow_lt)
      have hk1B : (bitsOfNat (k + 1)).length ≤ B :=
        le_trans (bitsOfNat_length_mono (by omega : k + 1 ≤ e)) heB
      have hiteB : (bitsOfNat (if k + 1 < e then 1 else 0)).length ≤ B := by
        split_ifs <;> exact bitsLen_of_lt (by
          have : 2 ^ 2 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega)
      refine ⟨u1, hu1, bu1, by simp [u1, RAMState.setReg, Function.update_of_ne hDI.symm, uI],
        by simp [u1, RAMState.setReg, Function.update_of_ne hDE.symm, uE], ?_⟩
      refine ⟨((bu1.setReg h1B).setReg hk1B).setReg hiteB,
        by simp [RAMState.setReg, Function.update_of_ne hIC],
        by simp [u1, RAMState.setReg, Function.update_of_ne hEC, Function.update_of_ne hIE.symm,
          Function.update_of_ne hDE.symm, uE],
        by simp [RAMState.setReg],
        by simp [u1, RAMState.setReg, Function.update_of_ne hDC, Function.update_of_ne hDI],
        by simp [u1, RAMState.setReg, Function.update_of_ne hTC, Function.update_of_ne hTI,
          Function.update_of_ne hDT.symm, uT],
        fun r hrD hrI hrC hrT => by
          simp [u1, RAMState.setReg, Function.update_of_ne hrC, Function.update_of_ne hrI,
            Function.update_of_ne hrD, uOth r hrD hrI hrC hrT],
        uM, uIn, uOu⟩)
    (fun u hu => ⟨hu.1, by simp [hu.2.2.2.1]⟩)
    bs2
    (by simp [s2, s1, RAMState.setReg, Function.update_of_ne hTE.symm, Function.update_of_ne hDE.symm, hExp])
    (by
      have h0B : (bitsOfNat 0).length ≤ B := bitsLen_of_lt (by
        have : 2 ^ 2 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega)
      have hite0 : (bitsOfNat (if 0 < e then 1 else 0)).length ≤ B := by
        split_ifs <;> exact bitsLen_of_lt (by
          have : 2 ^ 2 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega)
      exact ⟨(bs2.setReg h0B).setReg hite0,
        by simp [RAMState.setReg, Function.update_of_ne hIC],
        by simp [s2, s1, RAMState.setReg, Function.update_of_ne hEC, Function.update_of_ne hIE.symm,
          Function.update_of_ne hTE.symm, Function.update_of_ne hDE.symm, hExp],
        by simp [RAMState.setReg],
        by simp [s2, s1, RAMState.setReg, Function.update_of_ne hDC, Function.update_of_ne hDI,
          Function.update_of_ne hDT],
        by simp [s2, RAMState.setReg, Function.update_of_ne hTC, Function.update_of_ne hTI],
        fun r hrD hrI hrC hrT => by
          simp [s2, s1, RAMState.setReg, Function.update_of_ne hrC, Function.update_of_ne hrI,
            Function.update_of_ne hrT, Function.update_of_ne hrD],
        rfl, rfl, rfl⟩)
  obtain ⟨s3, hInv3, hs3⟩ := hloop
  obtain ⟨bs3, _, _, _, hs3_D, _, hs3_O, hs3_M, hs3_I, hs3_O'⟩ := hInv3
  exact ⟨s3, (hs1.seq (hs2.seq hs3)).mono (by omega) le_rfl le_rfl, bs3, hs3_D, hs3_O, hs3_M, hs3_I, hs3_O'⟩

/-! ### `progBuildSegBonds : RAMProg 24` -/

abbrev rSB_P : Fin 24 := 0          -- input: `p` (number of centers)
abbrev rSB_NumSegs : Fin 24 := 1    -- input: `segs.length`
abbrev rSB_BaseSegs : Fin 24 := 2   -- input: `baseSegs`
abbrev rSB_BaseBonds : Fin 24 := 3  -- input: `baseBonds`
abbrev rSB_CNeg99 : Fin 24 := 4     -- input: `encInt (-99 * 2^L)`
abbrev rSB_CPos1 : Fin 24 := 5      -- input: `encInt (2^L)`
abbrev rSB_OutM : Fin 24 := 6       -- output: `M = segsTotalDiamonds segs`
abbrev rSB_OutD : Fin 24 := 7       -- output: `d = 2 ^ (p + 4 * M)`
abbrev rSB_OutNumBonds : Fin 24 := 8 -- output: `(segsCompBonds p segs).length`
abbrev rSB_One : Fin 24 := 9
abbrev rSB_Two : Fin 24 := 10
abbrev rSB_Ptr : Fin 24 := 11       -- write cursor in `baseBonds`
abbrev rSB_PowP : Fin 24 := 12      -- `2 ^ p`
abbrev rSB_PowCur : Fin 24 := 13    -- running `2 ^ (p + 4 * δ)` or `2 ^ (p + 4 * dOff)`
abbrev rSB_Idx : Fin 24 := 14       -- outer loop index
abbrev rSB_Cond : Fin 24 := 15      -- outer loop condition
abbrev rSB_Tmp1 : Fin 24 := 16      -- scratch / `kind` / `powQ1`
abbrev rSB_Tmp2 : Fin 24 := 17      -- scratch / `u` / `powQ2`
abbrev rSB_Tmp3 : Fin 24 := 18      -- scratch / `v` / `powQ3`
abbrev rSB_Tmp4 : Fin 24 := 19      -- scratch / `len` / `powU`
abbrev rSB_KIdx : Fin 24 := 20      -- inner loop index
abbrev rSB_KLim : Fin 24 := 21      -- inner loop limit
abbrev rSB_KCond : Fin 24 := 22     -- inner loop condition
abbrev rSB_PowK : Fin 24 := 23      -- inner running `2 ^ (base + 4 * k)` / `powTmp`

/-- Helper subprogram (Stage 1 of `progBuildSegBonds`): compute `M = segsTotalDiamonds segs`,
    `powP = 2^p`, and `d = 2^{p + 4*M}`. -/
def progSB_stage1 : RAMProg 24 :=
  seqList [
    .setConst rSB_One 1,
    .setConst rSB_OutM 0,
    .copy rSB_BaseSegs rSB_Ptr,
    forLoop rSB_Idx rSB_NumSegs rSB_Cond (seqList [
      .setConst rSB_Tmp1 3,
      .add rSB_Ptr rSB_Tmp1 rSB_Tmp2,
      .loadArr rSB_Tmp2 rSB_Tmp3,
      .add rSB_OutM rSB_Tmp3 rSB_OutM,
      .setConst rSB_Tmp1 4,
      .add rSB_Ptr rSB_Tmp1 rSB_Ptr
    ]),
    progPow2 rSB_P rSB_PowP rSB_Idx rSB_Cond rSB_Two,
    .copy rSB_PowP rSB_OutD,
    .setConst rSB_Tmp1 16,
    forLoop rSB_Idx rSB_OutM rSB_Cond (.mul rSB_OutD rSB_Tmp1 rSB_OutD)
  ]

/-- Helper subprogram (Stage 2 of `progBuildSegBonds`): emit all `5 * M` diamond bonds of
    `chainDiamondBonds p M` starting at `baseBonds`, leaving `rSB_Ptr = baseBonds + 15 * M`. -/
def progSB_stage2 : RAMProg 24 :=
  seqList [
    .copy rSB_BaseBonds rSB_Ptr,
    .copy rSB_PowP rSB_PowCur,
    .setConst rSB_Two 2,
    forLoop rSB_Idx rSB_OutM rSB_Cond (seqList [
      .mul rSB_PowCur rSB_Two rSB_Tmp1,    -- `2^{q+1}`
      .mul rSB_Tmp1 rSB_Two rSB_Tmp2,      -- `2^{q+2}`
      .mul rSB_Tmp2 rSB_Two rSB_Tmp3,      -- `2^{q+3}`
      progEmitBond rSB_Ptr rSB_One rSB_PowCur rSB_Tmp1 rSB_CNeg99,
      progEmitBond rSB_Ptr rSB_One rSB_PowCur rSB_Tmp2 rSB_CPos1,
      progEmitBond rSB_Ptr rSB_One rSB_Tmp1 rSB_Tmp2 rSB_CPos1,
      progEmitBond rSB_Ptr rSB_One rSB_PowCur rSB_Tmp3 rSB_CPos1,
      progEmitBond rSB_Ptr rSB_One rSB_Tmp1 rSB_Tmp3 rSB_CPos1,
      .mul rSB_Tmp3 rSB_Two rSB_PowCur     -- `2^{q+4}`
    ])
  ]

/-- Helper subprogram (Stage 3 of `progBuildSegBonds`): emit all connector bonds of
    `segsAllConnBonds p segs` immediately after `chainDiamondBonds`, and compute `rSB_OutNumBonds`. -/
def progSB_stage3 : RAMProg 24 :=
  seqList [
    .copy rSB_PowP rSB_PowCur,
    .setConst rSB_Tmp1 0,
    forLoop rSB_Idx rSB_NumSegs rSB_Cond (seqList [
      -- Load `(kind, u, v, len)` from `baseSegs + 4 * Idx`:
      .setConst rSB_PowK 4,
      .mul rSB_Idx rSB_PowK rSB_PowK,
      .add rSB_BaseSegs rSB_PowK rSB_PowK,
      .loadArr rSB_PowK rSB_Tmp1,          -- `kind`
      .add rSB_PowK rSB_One rSB_PowK,
      .loadArr rSB_PowK rSB_Tmp2,          -- `u`
      .add rSB_PowK rSB_One rSB_PowK,
      .loadArr rSB_PowK rSB_Tmp3,          -- `v`
      .add rSB_PowK rSB_One rSB_PowK,
      .loadArr rSB_PowK rSB_Tmp4,          -- `len`
      .ifNz rSB_Tmp4 (seqList [
        -- Compute `2^u` into `rSB_PowK` (using `rSB_KIdx, rSB_KCond, rSB_Two`):
        progPow2 rSB_Tmp2 rSB_PowK rSB_KIdx rSB_KCond rSB_Two,
        -- Emit `(2^u, 4 * powCur, cPos1)`:
        .setConst rSB_KLim 4,
        .mul rSB_PowCur rSB_KLim rSB_KLim,
        progEmitBond rSB_Ptr rSB_One rSB_PowK rSB_KLim rSB_CPos1,
        -- Loop `k = 0 .. len - 2` emitting `(8 * powCur, 64 * powCur, cPos1)` and `powCur *= 16`:
        .sub rSB_Tmp4 rSB_One rSB_KLim,
        forLoop rSB_KIdx rSB_KLim rSB_KCond (seqList [
          .setConst rSB_PowK 8,
          .mul rSB_PowCur rSB_PowK rSB_PowK,      -- `8 * powCur = 2^{base + 4k + 3}`
          .setConst rSB_Two 8,
          .mul rSB_PowK rSB_Two rSB_Two,          -- `64 * powCur = 2^{base + 4(k+1) + 2}`
          progEmitBond rSB_Ptr rSB_One rSB_PowK rSB_Two rSB_CPos1,
          .setConst rSB_Two 16,
          .mul rSB_PowCur rSB_Two rSB_PowCur
        ]),
        -- Now `powCur = 2^{base + 4*(len - 1)}`. If `kind = 0` (`.full`), emit `(8 * powCur, 2^v, cPos1)`:
        .ifNz rSB_Tmp1 .skip (seqList [
          progPow2 rSB_Tmp3 rSB_PowK rSB_KIdx rSB_KCond rSB_Two,
          .setConst rSB_KLim 8,
          .mul rSB_PowCur rSB_KLim rSB_KLim,
          progEmitBond rSB_Ptr rSB_One rSB_KLim rSB_PowK rSB_CPos1
        ]),
        -- Advance `powCur := 16 * powCur = 2^{base + 4*len}`:
        .setConst rSB_Two 16,
        .mul rSB_PowCur rSB_Two rSB_PowCur
      ]) .skip
    ]),
    -- `numBonds = (ptr - baseBonds) / 3`:
    .sub rSB_Ptr rSB_BaseBonds rSB_OutNumBonds,
    .setConst rSB_Tmp1 3,
    .div rSB_OutNumBonds rSB_Tmp1 rSB_OutNumBonds
  ]

/-- Full dynamic segment-to-bond-list compiler (`progBuildSegBonds : RAMProg 24`). -/
def progBuildSegBonds : RAMProg 24 :=
  seqList [progSB_stage1, progSB_stage2, progSB_stage3]

private lemma chainDiamondBonds_length (base M : ℕ) : (chainDiamondBonds base M).length = 5 * M := by
  unfold chainDiamondBonds
  induction M with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [diamondBondsAt]; omega

private lemma chainDiamondBonds_getElem (base M δ r : ℕ) (hδ : δ < M) (hr : r < 5) :
    (chainDiamondBonds base M)[5 * δ + r]'(by rw [chainDiamondBonds_length]; omega) =
      (diamondBondsAt base δ)[r]'(by simp [diamondBondsAt]; omega) := by
  induction M with
  | zero => omega
  | succ m ih =>
    have hsplit : chainDiamondBonds base (m + 1) = chainDiamondBonds base m ++ diamondBondsAt base m := by
      unfold chainDiamondBonds; rw [List.range_succ, List.flatMap_append]; simp
    by_cases hlt : δ < m
    · simp only [hsplit]
      rw [List.getElem_append_left (by rw [chainDiamondBonds_length]; omega)]
      exact ih hlt
    · have heq : δ = m := by omega
      subst heq
      simp only [hsplit]
      rw [List.getElem_append_right (by rw [chainDiamondBonds_length]; omega)]
      have hsub : 5 * δ + r - (chainDiamondBonds base δ).length = r := by
        rw [chainDiamondBonds_length]; omega
      simp [hsub]

private lemma segsAllConnBonds_take_succ (p : ℕ) (segs : List WireSeg) (k : ℕ) (hk : k < segs.length) :
    segsAllConnBonds p (segs.take (k + 1)) =
      segsAllConnBonds p (segs.take k) ++ segConnBonds p (segsTotalDiamonds (segs.take k)) (segs[k]'hk) := by
  have hgo : ∀ (acc : ℕ) (l₁ l₂ : List WireSeg),
      segOffset.go acc (l₁ ++ l₂) = segOffset.go acc l₁ ++ segOffset.go (acc + segsTotalDiamonds l₁) l₂ := by
    intro acc l₁
    induction l₁ generalizing acc with
    | nil => intro l₂; simp [segOffset.go, segsTotalDiamonds]
    | cons a rest ih =>
      intro l₂
      simp only [List.cons_append, segOffset.go, segsTotalDiamonds, List.map_cons, List.sum_cons]
      rw [ih (acc + a.len) l₂, Nat.add_assoc]; rfl
  unfold segsAllConnBonds segOffset
  rw [List.take_succ_eq_append_getElem hk, hgo 0, List.flatMap_append]
  simp [segOffset.go]

private lemma bondsAt_append {mem : List ℕ} {base L : ℕ} {b₁ b₂ : List (ℕ × ℕ × ℤ)}
    (h1 : BondsAt mem base L b₁) (h2 : BondsAt mem (base + 3 * b₁.length) L b₂) :
    BondsAt mem base L (b₁ ++ b₂) := by
  intro k hk
  by_cases hlt : k < b₁.length
  · have hget : (b₁ ++ b₂)[k]'hk = b₁[k]'hlt := List.getElem_append_left hlt
    dsimp only; rw [hget]; exact h1 k hlt
  · have hget : (b₁ ++ b₂)[k]'hk = b₂[k - b₁.length]'(by simp at hk; omega) :=
      List.getElem_append_right (by omega)
    dsimp only; rw [hget]
    have h2k := h2 (k - b₁.length) (by simp at hk; omega)
    have ha : base + 3 * b₁.length + 3 * (k - b₁.length) = base + 3 * k := by omega
    simpa only [ha] using h2k

private lemma bondsAt_of_agree {m₁ m₂ : List ℕ} {base L : ℕ} {bs : List (ℕ × ℕ × ℤ)}
    (h : BondsAt m₁ base L bs)
    (hag : ∀ addr, base ≤ addr → addr < base + 3 * bs.length → memRead m₂ addr = memRead m₁ addr) :
    BondsAt m₂ base L bs := by
  intro k hk
  have hk' := h k hk
  refine ⟨?_, ?_, ?_⟩
  · rw [hag _ (by omega) (by omega)]; exact hk'.1
  · rw [hag _ (by omega) (by omega)]; exact hk'.2.1
  · rw [hag _ (by omega) (by omega)]; exact hk'.2.2

/-- Stage 1 execution spec: computes `M = segsTotalDiamonds segs`, `powP = 2^p`, `d = 2^{p + 4*M}`. -/
theorem progSB_stage1_execIn {p baseSegs baseBonds cNeg99 cPos1 B M_mem : ℕ}
    {segs : List WireSeg} {s : RAMState 24}
    (hs_bd : s.Bounded B M_mem) (hB : 5 ≤ B)
    (hP : s.regs rSB_P = p) (hNS : s.regs rSB_NumSegs = segs.length)
    (hBS : s.regs rSB_BaseSegs = baseSegs) (hBB : s.regs rSB_BaseBonds = baseBonds)
    (hCN : s.regs rSB_CNeg99 = cNeg99) (hCP : s.regs rSB_CPos1 = cPos1)
    (hSegs : SegsAt s.mem baseSegs segs)
    (hSegsB : baseSegs + 4 * segs.length < 2 ^ B)
    (hDB : 2 ^ (p + 4 * segsTotalDiamonds segs) < 2 ^ B) :
    let M_d := segsTotalDiamonds segs
    let steps := 3 + (segs.length * (6 + 4) + 3) + (2 + (p * 5 + 3)) + 2 + (M_d * 5 + 3)
    ∃ s' : RAMState 24,
      progSB_stage1.ExecIn s s' steps B M_mem ∧
      s'.Bounded B M_mem ∧
      s'.regs rSB_P = p ∧ s'.regs rSB_NumSegs = segs.length ∧
      s'.regs rSB_BaseSegs = baseSegs ∧ s'.regs rSB_BaseBonds = baseBonds ∧
      s'.regs rSB_CNeg99 = cNeg99 ∧ s'.regs rSB_CPos1 = cPos1 ∧
      s'.regs rSB_One = 1 ∧ s'.regs rSB_OutM = M_d ∧
      s'.regs rSB_PowP = 2 ^ p ∧ s'.regs rSB_OutD = 2 ^ (p + 4 * M_d) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  intro M_d steps
  have h32 : 32 ≤ 2 ^ B := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by omega)
  have h0B : (bitsOfNat 0).length ≤ B := bitsLen_of_lt (by omega)
  have h3B : (bitsOfNat 3).length ≤ B := bitsLen_of_lt (by omega)
  have h4B : (bitsOfNat 4).length ≤ B := bitsLen_of_lt (by omega)
  have h16B : (bitsOfNat 16).length ≤ B := bitsLen_of_lt (by omega)
  have hNS_B : (bitsOfNat segs.length).length ≤ B := bitsLen_of_lt (by omega)
  have hMd_lt : M_d < 2 ^ B := lt_of_le_of_lt (by
    have h1 : M_d ≤ p + 4 * M_d := by omega
    exact le_trans h1 (le_of_lt (Nat.lt_two_pow_self))) hDB
  have hp_lt : p < 2 ^ B := lt_of_le_of_lt (by
    have h1 : p ≤ p + 4 * M_d := by omega
    exact le_trans h1 (le_of_lt (Nat.lt_two_pow_self))) hDB
  have h2p_lt : 2 ^ p < 2 ^ B := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hDB
  -- Prefix: setConst rSB_One 1, setConst rSB_OutM 0, copy rSB_BaseSegs rSB_Ptr
  let s1 := s.setReg rSB_One 1
  let s2 := s1.setReg rSB_OutM 0
  let s3 := s2.setReg rSB_Ptr baseSegs
  have hs1 : (RAMProg.setConst rSB_One 1).ExecIn s s1 1 B M_mem := execIn_setConst hs_bd h1B
  have bs1 : s1.Bounded B M_mem := hs_bd.setReg h1B
  have hs2 : (RAMProg.setConst rSB_OutM 0).ExecIn s1 s2 1 B M_mem := execIn_setConst bs1 h0B
  have bs2 : s2.Bounded B M_mem := bs1.setReg h0B
  have hs3 : (RAMProg.copy rSB_BaseSegs rSB_Ptr).ExecIn s2 s3 1 B M_mem := by
    simpa [s3, s2, s1, hBS] using execIn_copy (src := rSB_BaseSegs) (dst := rSB_Ptr) bs2
  have bs3 : s3.Bounded B M_mem := bs2.setReg (by rw [← hBS]; exact hs_bd.1 rSB_BaseSegs)
  -- Loop 1: sum `segs[k].len` into `rSB_OutM`
  let Inv1 : ℕ → RAMState 24 → Prop := fun k u =>
    u.Bounded B M_mem ∧
    u.regs rSB_Idx = k ∧ u.regs rSB_NumSegs = segs.length ∧
    u.regs rSB_Cond = (if k < segs.length then 1 else 0) ∧
    u.regs rSB_P = p ∧ u.regs rSB_BaseSegs = baseSegs ∧ u.regs rSB_BaseBonds = baseBonds ∧
    u.regs rSB_CNeg99 = cNeg99 ∧ u.regs rSB_CPos1 = cPos1 ∧ u.regs rSB_One = 1 ∧
    u.regs rSB_Ptr = baseSegs + 4 * k ∧
    u.regs rSB_OutM = segsTotalDiamonds (segs.take k) ∧
    u.mem = s.mem ∧ u.inp = s.inp ∧ u.out = s.out
  have htake_le : ∀ k ≤ segs.length, segsTotalDiamonds (segs.take k) ≤ M_d := fun k hk => by
    have hsp : segs = segs.take k ++ segs.drop k := (List.take_append_drop k segs).symm
    have hsum : M_d = segsTotalDiamonds (segs.take k) + segsTotalDiamonds (segs.drop k) := by
      dsimp only [M_d, segsTotalDiamonds]; conv_lhs => rw [hsp]
      rw [List.map_append, List.sum_append]
    omega
  have hloop1 := forLoop_execIn rSB_Idx rSB_NumSegs rSB_Cond (by decide) (by decide) (by decide)
    (seqList [
      .setConst rSB_Tmp1 3,
      .add rSB_Ptr rSB_Tmp1 rSB_Tmp2,
      .loadArr rSB_Tmp2 rSB_Tmp3,
      .add rSB_OutM rSB_Tmp3 rSB_OutM,
      .setConst rSB_Tmp1 4,
      .add rSB_Ptr rSB_Tmp1 rSB_Ptr
    ]) segs.length 6 B M_mem (by omega) hNS_B Inv1
    (fun k hk u hu => by
      obtain ⟨ubd, uI, uNS, uC, uP, uBS, uBB, uCN, uCP, uO, uPtr, uM, uMem, uIn, uOu⟩ := hu
      refine ⟨ubd, uI, uNS, by simp [uC, hk], ?_⟩
      have hlen_read : memRead u.mem (baseSegs + 4 * k + 3) = (segs[k]'hk).len := by
        rw [uMem]
        have hsk := hSegs k hk
        cases hseg : segs[k]'hk with
        | full u0 v0 l0 => rw [hseg] at hsk; exact hsk.2.2.2
        | half u0 l0 => rw [hseg] at hsk; exact hsk.2.2.2
      have htake_succ : segsTotalDiamonds (segs.take (k + 1)) =
          segsTotalDiamonds (segs.take k) + (segs[k]'hk).len := by
        unfold segsTotalDiamonds; rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append]; simp
      have hnextM_lt : segsTotalDiamonds (segs.take k) + (segs[k]'hk).len < 2 ^ B := by
        rw [← htake_succ]; exact lt_of_le_of_lt (htake_le (k + 1) (by omega)) hMd_lt
      let t1 := u.setReg rSB_Tmp1 3
      let t2 := t1.setReg rSB_Tmp2 (baseSegs + 4 * k + 3)
      let t3 := t2.setReg rSB_Tmp3 (segs[k]'hk).len
      let t4 := t3.setReg rSB_OutM (segsTotalDiamonds (segs.take k) + (segs[k]'hk).len)
      let t5 := t4.setReg rSB_Tmp1 4
      let t6 := t5.setReg rSB_Ptr (baseSegs + 4 * (k + 1))
      have ht1 : (RAMProg.setConst rSB_Tmp1 3).ExecIn u t1 1 B M_mem := execIn_setConst ubd h3B
      have bt1 : t1.Bounded B M_mem := ubd.setReg h3B
      have ht2 : (RAMProg.add rSB_Ptr rSB_Tmp1 rSB_Tmp2).ExecIn t1 t2 1 B M_mem := by
        simpa [t2, t1, uPtr] using execIn_add (a := rSB_Ptr) (b := rSB_Tmp1) (dst := rSB_Tmp2) bt1
          (by simp [t1, uPtr]; exact bitsLen_of_lt (by omega))
      have bt2 : t2.Bounded B M_mem := bt1.setReg (bitsLen_of_lt (by omega))
      have ht3 : (RAMProg.loadArr rSB_Tmp2 rSB_Tmp3).ExecIn t2 t3 1 B M_mem := by
        simpa [t3, t2, t1, hlen_read] using execIn_loadArr (addr := rSB_Tmp2) (dst := rSB_Tmp3) bt2
      have bt3 : t3.Bounded B M_mem := (ht3.choose_spec.2.invariants).2.1
      have ht4 : (RAMProg.add rSB_OutM rSB_Tmp3 rSB_OutM).ExecIn t3 t4 1 B M_mem := by
        simpa [t4, t3, t2, t1, uM] using execIn_add (a := rSB_OutM) (b := rSB_Tmp3) (dst := rSB_OutM) bt3
          (by simp [t3, t2, t1, uM]; exact bitsLen_of_lt hnextM_lt)
      have bt4 : t4.Bounded B M_mem := bt3.setReg (bitsLen_of_lt hnextM_lt)
      have ht5 : (RAMProg.setConst rSB_Tmp1 4).ExecIn t4 t5 1 B M_mem := execIn_setConst bt4 h4B
      have bt5 : t5.Bounded B M_mem := bt4.setReg h4B
      have ht6 : (RAMProg.add rSB_Ptr rSB_Tmp1 rSB_Ptr).ExecIn t5 t6 1 B M_mem := by
        have h4 : baseSegs + 4 * k + 4 = baseSegs + 4 * (k + 1) := by omega
        simpa [t6, t5, t4, t3, t2, t1, uPtr, h4] using
          execIn_add (a := rSB_Ptr) (b := rSB_Tmp1) (dst := rSB_Ptr) bt5
            (by simp [t5, t4, t3, t2, t1, uPtr]; exact bitsLen_of_lt (by omega))
      have bt6 : t6.Bounded B M_mem := bt5.setReg (bitsLen_of_lt (by omega))
      have hk1B : (bitsOfNat (k + 1)).length ≤ B :=
        le_trans (bitsOfNat_length_mono (by omega : k + 1 ≤ segs.length)) hNS_B
      have hiteB : (bitsOfNat (if k + 1 < segs.length then 1 else 0)).length ≤ B := by
        split_ifs <;> exact bitsLen_of_lt (by omega)
      refine ⟨t6, (ht1.seq (ht2.seq (ht3.seq (ht4.seq (ht5.seq ht6))))).mono (by omega) le_rfl le_rfl,
        bt6, by simp [t6, t5, t4, t3, t2, t1, uI], by simp [t6, t5, t4, t3, t2, t1, uNS], ?_⟩
      refine ⟨((bt6.setReg h1B).setReg hk1B).setReg hiteB,
        by simp [RAMState.setReg, Fin.ext_iff],
        by simp [t6, t5, t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, uNS],
        by simp [RAMState.setReg],
        by simp [t6, t5, t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, uP],
        by simp [t6, t5, t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, uBS],
        by simp [t6, t5, t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, uBB],
        by simp [t6, t5, t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, uCN],
        by simp [t6, t5, t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, uCP],
        by simp [t6, t5, t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, uO],
        by simp [t6, RAMState.setReg, Fin.ext_iff],
        by rw [htake_succ]; simp [t6, t5, t4, RAMState.setReg, Fin.ext_iff],
        uMem, uIn, uOu⟩)
    (fun u hu => ⟨hu.1, by simp [hu.2.2.2.1]⟩)
    bs3 (by simp [s3, s2, s1, hNS])
    (by
      have hite0 : (bitsOfNat (if 0 < segs.length then 1 else 0)).length ≤ B := by
        split_ifs <;> exact bitsLen_of_lt (by omega)
      exact ⟨(bs3.setReg h0B).setReg hite0,
        by simp [RAMState.setReg, Fin.ext_iff],
        by simp [s3, s2, s1, RAMState.setReg, Fin.ext_iff, hNS],
        by simp [RAMState.setReg],
        by simp [s3, s2, s1, RAMState.setReg, Fin.ext_iff, hP],
        by simp [s3, s2, s1, RAMState.setReg, Fin.ext_iff, hBS],
        by simp [s3, s2, s1, RAMState.setReg, Fin.ext_iff, hBB],
        by simp [s3, s2, s1, RAMState.setReg, Fin.ext_iff, hCN],
        by simp [s3, s2, s1, RAMState.setReg, Fin.ext_iff, hCP],
        by simp [s3, s2, s1, RAMState.setReg, Fin.ext_iff],
        by simp [s3, RAMState.setReg, Fin.ext_iff],
        by simp [s3, s2, RAMState.setReg, Fin.ext_iff, segsTotalDiamonds],
        rfl, rfl, rfl⟩)
  obtain ⟨s4, ⟨bs4, _, hs4_NS, _, hs4_P, hs4_BS, hs4_BB, hs4_CN, hs4_CP, hs4_O, _, hs4_M, hs4_mem, hs4_in, hs4_ou⟩, hs4⟩ := hloop1
  have hs4_M' : s4.regs rSB_OutM = M_d := by rw [hs4_M, List.take_length]
  -- Pow2: compute `2^p` into `rSB_PowP`
  obtain ⟨s5, hs5, bs5, hs5_PowP, hs5_oth, hs5_mem, hs5_in, hs5_ou⟩ :=
    progPow2_execIn (rExp := rSB_P) (rDst := rSB_PowP) (rIdx := rSB_Idx) (rCond := rSB_Cond) (rTwo := rSB_Two)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      bs4 (by omega) hs4_P (bitsLen_of_lt hp_lt) h2p_lt
  let s6 := s5.setReg rSB_OutD (2 ^ p)
  have hs6 : (RAMProg.copy rSB_PowP rSB_OutD).ExecIn s5 s6 1 B M_mem := by
    simpa [s6, hs5_PowP] using execIn_copy (src := rSB_PowP) (dst := rSB_OutD) bs5
  have bs6 : s6.Bounded B M_mem := bs5.setReg (by rw [← hs5_PowP]; exact bs5.1 rSB_PowP)
  let s7 := s6.setReg rSB_Tmp1 16
  have hs7 : (RAMProg.setConst rSB_Tmp1 16).ExecIn s6 s7 1 B M_mem := execIn_setConst bs6 h16B
  have bs7 : s7.Bounded B M_mem := bs6.setReg h16B
  have h5_pres : ∀ r : Fin 24, r ≠ rSB_PowP → r ≠ rSB_Idx → r ≠ rSB_Cond → r ≠ rSB_Two → s5.regs r = s4.regs r :=
    hs5_oth
  -- Loop 2: multiply `rSB_OutD` by 16 `M_d` times -> `2 ^ (p + 4 * M_d)`
  let Inv2 : ℕ → RAMState 24 → Prop := fun k u =>
    u.Bounded B M_mem ∧
    u.regs rSB_Idx = k ∧ u.regs rSB_OutM = M_d ∧
    u.regs rSB_Cond = (if k < M_d then 1 else 0) ∧
    u.regs rSB_P = p ∧ u.regs rSB_NumSegs = segs.length ∧
    u.regs rSB_BaseSegs = baseSegs ∧ u.regs rSB_BaseBonds = baseBonds ∧
    u.regs rSB_CNeg99 = cNeg99 ∧ u.regs rSB_CPos1 = cPos1 ∧ u.regs rSB_One = 1 ∧
    u.regs rSB_PowP = 2 ^ p ∧ u.regs rSB_Tmp1 = 16 ∧
    u.regs rSB_OutD = 2 ^ (p + 4 * k) ∧
    u.mem = s.mem ∧ u.inp = s.inp ∧ u.out = s.out
  have hloop2 := forLoop_execIn rSB_Idx rSB_OutM rSB_Cond (by decide) (by decide) (by decide)
    (.mul rSB_OutD rSB_Tmp1 rSB_OutD) M_d 1 B M_mem (by omega) (bitsLen_of_lt hMd_lt) Inv2
    (fun k hk u hu => by
      obtain ⟨ubd, uI, uM, uC, uP, uNS, uBS, uBB, uCN, uCP, uO, uPP, uT1, uD, uMem, uIn, uOu⟩ := hu
      refine ⟨ubd, uI, uM, by simp [uC, hk], ?_⟩
      have hmul_eq : 2 ^ (p + 4 * k) * 16 = 2 ^ (p + 4 * (k + 1)) := by
        rw [show 16 = 2 ^ 4 by norm_num, ← pow_add]; congr 1
      have hnext_lt : 2 ^ (p + 4 * (k + 1)) < 2 ^ B :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hDB
      let u1 := u.setReg rSB_OutD (2 ^ (p + 4 * (k + 1)))
      have hu1 : (RAMProg.mul rSB_OutD rSB_Tmp1 rSB_OutD).ExecIn u u1 1 B M_mem := by
        simpa [u1, uD, uT1, hmul_eq] using execIn_mul (a := rSB_OutD) (b := rSB_Tmp1) (dst := rSB_OutD) ubd
          (by rw [uD, uT1, hmul_eq]; exact bitsLen_of_lt hnext_lt)
      have bu1 : u1.Bounded B M_mem := ubd.setReg (bitsLen_of_lt hnext_lt)
      have hk1B : (bitsOfNat (k + 1)).length ≤ B :=
        le_trans (bitsOfNat_length_mono (by omega : k + 1 ≤ M_d)) (bitsLen_of_lt hMd_lt)
      have hiteB : (bitsOfNat (if k + 1 < M_d then 1 else 0)).length ≤ B := by
        split_ifs <;> exact bitsLen_of_lt (by omega)
      refine ⟨u1, hu1, bu1, by simp [u1, uI], by simp [u1, uM], ?_⟩
      exact ⟨((bu1.setReg h1B).setReg hk1B).setReg hiteB,
        by simp [RAMState.setReg, Fin.ext_iff],
        by simp [u1, RAMState.setReg, Fin.ext_iff, uM],
        by simp [RAMState.setReg],
        by simp [u1, RAMState.setReg, Fin.ext_iff, uP],
        by simp [u1, RAMState.setReg, Fin.ext_iff, uNS],
        by simp [u1, RAMState.setReg, Fin.ext_iff, uBS],
        by simp [u1, RAMState.setReg, Fin.ext_iff, uBB],
        by simp [u1, RAMState.setReg, Fin.ext_iff, uCN],
        by simp [u1, RAMState.setReg, Fin.ext_iff, uCP],
        by simp [u1, RAMState.setReg, Fin.ext_iff, uO],
        by simp [u1, RAMState.setReg, Fin.ext_iff, uPP],
        by simp [u1, RAMState.setReg, Fin.ext_iff, uT1],
        by simp [u1, RAMState.setReg, Fin.ext_iff],
        uMem, uIn, uOu⟩)
    (fun u hu => ⟨hu.1, by simp [hu.2.2.2.1]⟩)
    bs7
    (by simp [s7, s6, h5_pres rSB_OutM (by decide) (by decide) (by decide) (by decide), hs4_M'])
    (by
      have hite0 : (bitsOfNat (if 0 < M_d then 1 else 0)).length ≤ B := by
        split_ifs <;> exact bitsLen_of_lt (by omega)
      exact ⟨(bs7.setReg h0B).setReg hite0,
        by simp [RAMState.setReg, Fin.ext_iff],
        by simp [s7, s6, RAMState.setReg, Fin.ext_iff, h5_pres rSB_OutM (by decide) (by decide) (by decide) (by decide), hs4_M'],
        by simp [RAMState.setReg],
        by simp [s7, s6, RAMState.setReg, Fin.ext_iff, h5_pres rSB_P (by decide) (by decide) (by decide) (by decide), hs4_P],
        by simp [s7, s6, RAMState.setReg, Fin.ext_iff, h5_pres rSB_NumSegs (by decide) (by decide) (by decide) (by decide), hs4_NS],
        by simp [s7, s6, RAMState.setReg, Fin.ext_iff, h5_pres rSB_BaseSegs (by decide) (by decide) (by decide) (by decide), hs4_BS],
        by simp [s7, s6, RAMState.setReg, Fin.ext_iff, h5_pres rSB_BaseBonds (by decide) (by decide) (by decide) (by decide), hs4_BB],
        by simp [s7, s6, RAMState.setReg, Fin.ext_iff, h5_pres rSB_CNeg99 (by decide) (by decide) (by decide) (by decide), hs4_CN],
        by simp [s7, s6, RAMState.setReg, Fin.ext_iff, h5_pres rSB_CPos1 (by decide) (by decide) (by decide) (by decide), hs4_CP],
        by simp [s7, s6, RAMState.setReg, Fin.ext_iff, h5_pres rSB_One (by decide) (by decide) (by decide) (by decide), hs4_O],
        by simp [s7, s6, RAMState.setReg, Fin.ext_iff, hs5_PowP],
        by simp [s7, RAMState.setReg, Fin.ext_iff],
        by simp [s7, s6, RAMState.setReg, Fin.ext_iff],
        by simp [RAMState.setReg, s7, s6, hs5_mem, hs4_mem],
        by simp [RAMState.setReg, s7, s6, hs5_in, hs4_in],
        by simp [RAMState.setReg, s7, s6, hs5_ou, hs4_ou]⟩)
  obtain ⟨s8, ⟨bs8, _, hs8_M, _, hs8_P, hs8_NS, hs8_BS, hs8_BB, hs8_CN, hs8_CP, hs8_O, hs8_PP, _, hs8_D, hs8_mem, hs8_in, hs8_ou⟩, hs8⟩ := hloop2
  have hex : progSB_stage1.ExecIn s s8 steps B M_mem :=
    (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hs7.seq hs8))))))).mono (by dsimp only [steps]; omega) le_rfl le_rfl
  exact ⟨s8, hex, bs8, hs8_P, hs8_NS, hs8_BS, hs8_BB, hs8_CN, hs8_CP, hs8_O, hs8_M, hs8_PP, hs8_D, hs8_mem, hs8_in, hs8_ou⟩

/-- Stage 2 execution spec: emits `chainDiamondBonds p M_d` at `baseBonds`, advancing `rSB_Ptr` to
    `baseBonds + 15 * M_d` and modifying memory ONLY inside `[baseBonds, baseBonds + 15 * M_d)`. -/
theorem progSB_stage2_execIn {p numSegs baseSegs baseBonds L M_d B M_mem : ℕ} {s : RAMState 24}
    (hs_bd : s.Bounded B M_mem) (hB : 5 ≤ B)
    (hP : s.regs rSB_P = p) (hNS : s.regs rSB_NumSegs = numSegs)
    (hBS : s.regs rSB_BaseSegs = baseSegs) (hBB : s.regs rSB_BaseBonds = baseBonds)
    (hCN : s.regs rSB_CNeg99 = encInt ((-99 : ℤ) * (2 : ℤ) ^ L))
    (hCP : s.regs rSB_CPos1 = encInt ((1 : ℤ) * (2 : ℤ) ^ L))
    (hOne : s.regs rSB_One = 1) (hM : s.regs rSB_OutM = M_d)
    (hPP : s.regs rSB_PowP = 2 ^ p) (hD : s.regs rSB_OutD = 2 ^ (p + 4 * M_d))
    (hDB : 2 ^ (p + 4 * M_d) < 2 ^ B)
    (hBondsB : baseBonds + 15 * M_d < 2 ^ B) (hBondsM : baseBonds + 15 * M_d ≤ M_mem) :
    let steps := 3 + (M_d * (34 + 4) + 3)
    ∃ s' : RAMState 24,
      progSB_stage2.ExecIn s s' steps B M_mem ∧
      s'.Bounded B M_mem ∧
      s'.regs rSB_P = p ∧ s'.regs rSB_NumSegs = numSegs ∧
      s'.regs rSB_BaseSegs = baseSegs ∧ s'.regs rSB_BaseBonds = baseBonds ∧
      s'.regs rSB_CNeg99 = encInt ((-99 : ℤ) * (2 : ℤ) ^ L) ∧
      s'.regs rSB_CPos1 = encInt ((1 : ℤ) * (2 : ℤ) ^ L) ∧
      s'.regs rSB_One = 1 ∧ s'.regs rSB_OutM = M_d ∧
      s'.regs rSB_PowP = 2 ^ p ∧ s'.regs rSB_OutD = 2 ^ (p + 4 * M_d) ∧
      s'.regs rSB_Ptr = baseBonds + 15 * M_d ∧
      BondsAt s'.mem baseBonds L (chainDiamondBonds p M_d) ∧
      MemAgreeOutside s.mem s'.mem baseBonds (baseBonds + 15 * M_d) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro steps
  have h32 : 32 ≤ 2 ^ B := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
  have h2B : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by omega)
  have hMd_lt : M_d < 2 ^ B := lt_of_le_of_lt (by
    have h1 : M_d ≤ p + 4 * M_d := by omega
    exact le_trans h1 (le_of_lt Nat.lt_two_pow_self)) hDB
  let s1 := s.setReg rSB_Ptr baseBonds
  let s2 := s1.setReg rSB_PowCur (2 ^ p)
  let s3 := s2.setReg rSB_Two 2
  have hs1 : (RAMProg.copy rSB_BaseBonds rSB_Ptr).ExecIn s s1 1 B M_mem := by
    simpa [s1, hBB] using execIn_copy (src := rSB_BaseBonds) (dst := rSB_Ptr) hs_bd
  have bs1 : s1.Bounded B M_mem := hs_bd.setReg (by rw [← hBB]; exact hs_bd.1 rSB_BaseBonds)
  have hs2 : (RAMProg.copy rSB_PowP rSB_PowCur).ExecIn s1 s2 1 B M_mem := by
    simpa [s2, s1, hPP] using execIn_copy (src := rSB_PowP) (dst := rSB_PowCur) bs1
  have bs2 : s2.Bounded B M_mem := bs1.setReg (by rw [← hPP]; exact hs_bd.1 rSB_PowP)
  have hs3 : (RAMProg.setConst rSB_Two 2).ExecIn s2 s3 1 B M_mem := execIn_setConst bs2 h2B
  have bs3 : s3.Bounded B M_mem := bs2.setReg h2B
  let Inv : ℕ → RAMState 24 → Prop := fun δ u =>
    u.Bounded B M_mem ∧
    u.regs rSB_Idx = δ ∧ u.regs rSB_OutM = M_d ∧
    u.regs rSB_Cond = (if δ < M_d then 1 else 0) ∧
    u.regs rSB_P = p ∧ u.regs rSB_NumSegs = numSegs ∧
    u.regs rSB_BaseSegs = baseSegs ∧ u.regs rSB_BaseBonds = baseBonds ∧
    u.regs rSB_CNeg99 = encInt ((-99 : ℤ) * (2 : ℤ) ^ L) ∧
    u.regs rSB_CPos1 = encInt ((1 : ℤ) * (2 : ℤ) ^ L) ∧
    u.regs rSB_One = 1 ∧ u.regs rSB_Two = 2 ∧
    u.regs rSB_PowP = 2 ^ p ∧ u.regs rSB_OutD = 2 ^ (p + 4 * M_d) ∧
    u.regs rSB_Ptr = baseBonds + 15 * δ ∧
    u.regs rSB_PowCur = 2 ^ (p + 4 * δ) ∧
    BondsAt u.mem baseBonds L (chainDiamondBonds p δ) ∧
    MemAgreeOutside s.mem u.mem baseBonds (baseBonds + 15 * δ) ∧
    u.inp = s.inp ∧ u.out = s.out
  have hloop := forLoop_execIn rSB_Idx rSB_OutM rSB_Cond (by decide) (by decide) (by decide)
    (seqList [
      .mul rSB_PowCur rSB_Two rSB_Tmp1,
      .mul rSB_Tmp1 rSB_Two rSB_Tmp2,
      .mul rSB_Tmp2 rSB_Two rSB_Tmp3,
      progEmitBond rSB_Ptr rSB_One rSB_PowCur rSB_Tmp1 rSB_CNeg99,
      progEmitBond rSB_Ptr rSB_One rSB_PowCur rSB_Tmp2 rSB_CPos1,
      progEmitBond rSB_Ptr rSB_One rSB_Tmp1 rSB_Tmp2 rSB_CPos1,
      progEmitBond rSB_Ptr rSB_One rSB_PowCur rSB_Tmp3 rSB_CPos1,
      progEmitBond rSB_Ptr rSB_One rSB_Tmp1 rSB_Tmp3 rSB_CPos1,
      .mul rSB_Tmp3 rSB_Two rSB_PowCur
    ]) M_d 34 B M_mem (by omega) (bitsLen_of_lt hMd_lt) Inv
    (fun δ hδ u hu => by
      obtain ⟨ubd, uI, uM, uC, uP, uNS, uBS, uBB, uCN, uCP, uO, uTw, uPP, uD, uPtr, uPC, uBnd, uAg, uIn, uOu⟩ := hu
      refine ⟨ubd, uI, uM, by simp [uC, hδ], ?_⟩
      set q := p + 4 * δ
      have hq1_lt : 2 ^ (q + 1) < 2 ^ B := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hDB
      have hq2_lt : 2 ^ (q + 2) < 2 ^ B := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hDB
      have hq3_lt : 2 ^ (q + 3) < 2 ^ B := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hDB
      have hq4_lt : 2 ^ (q + 4) < 2 ^ B := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hDB
      let t1 := u.setReg rSB_Tmp1 (2 ^ (q + 1))
      let t2 := t1.setReg rSB_Tmp2 (2 ^ (q + 2))
      let t3 := t2.setReg rSB_Tmp3 (2 ^ (q + 3))
      have ht1 : (RAMProg.mul rSB_PowCur rSB_Two rSB_Tmp1).ExecIn u t1 1 B M_mem := by
        simpa [t1, uPC, uTw, pow_succ] using execIn_mul (a := rSB_PowCur) (b := rSB_Two) (dst := rSB_Tmp1) ubd
          (by rw [uPC, uTw, ← pow_succ]; exact bitsLen_of_lt hq1_lt)
      have bt1 : t1.Bounded B M_mem := ubd.setReg (bitsLen_of_lt hq1_lt)
      have ht2 : (RAMProg.mul rSB_Tmp1 rSB_Two rSB_Tmp2).ExecIn t1 t2 1 B M_mem := by
        simpa [t2, t1, uTw, pow_succ] using execIn_mul (a := rSB_Tmp1) (b := rSB_Two) (dst := rSB_Tmp2) bt1
          (by simp [t1, uTw, ← pow_succ]; exact bitsLen_of_lt hq2_lt)
      have bt2 : t2.Bounded B M_mem := bt1.setReg (bitsLen_of_lt hq2_lt)
      have ht3 : (RAMProg.mul rSB_Tmp2 rSB_Two rSB_Tmp3).ExecIn t2 t3 1 B M_mem := by
        simpa [t3, t2, t1, uTw, pow_succ] using execIn_mul (a := rSB_Tmp2) (b := rSB_Two) (dst := rSB_Tmp3) bt2
          (by simp [t2, t1, uTw, ← pow_succ]; exact bitsLen_of_lt hq3_lt)
      have bt3 : t3.Bounded B M_mem := bt2.setReg (bitsLen_of_lt hq3_lt)
      -- 5 bond emissions (abstract `u4..u8`, zero nested `memWrite`s!):
      obtain ⟨u4, e1, be1, hu4_p, hu4_o, he1_0, he1_1, he1_2, he1_ag, hu4_in, hu4_ou⟩ :=
        progEmitBond_execIn (rPtr := rSB_Ptr) (rOne := rSB_One) (rA := rSB_PowCur) (rB := rSB_Tmp1) (rC := rSB_CNeg99)
          (ptr := baseBonds + 15 * δ) (a := 2 ^ q) (b := 2 ^ (q + 1)) (c := encInt ((-99 : ℤ) * (2 : ℤ) ^ L))
          (by decide) (by decide) (by decide) (by decide) bt3
          (by simp [t3, t2, t1, RAMState.setReg, Fin.ext_iff, uPtr])
          (by simp [t3, t2, t1, RAMState.setReg, Fin.ext_iff, uO])
          (by simp [t3, t2, t1, RAMState.setReg, Fin.ext_iff, uPC])
          (by simp [t3, t2, t1, RAMState.setReg, Fin.ext_iff])
          (by simp [t3, t2, t1, RAMState.setReg, Fin.ext_iff, uCN]) (by omega) (by omega)
      obtain ⟨u5, e2, be2, hu5_p, hu5_o, he2_0, he2_1, he2_2, he2_ag, hu5_in, hu5_ou⟩ :=
        progEmitBond_execIn (rPtr := rSB_Ptr) (rOne := rSB_One) (rA := rSB_PowCur) (rB := rSB_Tmp2) (rC := rSB_CPos1)
          (ptr := baseBonds + 15 * δ + 3) (a := 2 ^ q) (b := 2 ^ (q + 2)) (c := encInt ((1 : ℤ) * (2 : ℤ) ^ L))
          (by decide) (by decide) (by decide) (by decide) be1
          hu4_p
          (by rw [hu4_o _ (by decide)]; simp [t3, t2, t1, RAMState.setReg, Fin.ext_iff, uO])
          (by rw [hu4_o _ (by decide)]; simp [t3, t2, t1, RAMState.setReg, Fin.ext_iff, uPC])
          (by rw [hu4_o _ (by decide)]; simp [t3, t2, RAMState.setReg, Fin.ext_iff])
          (by rw [hu4_o _ (by decide)]; simp [t3, t2, t1, RAMState.setReg, Fin.ext_iff, uCP]) (by omega) (by omega)
      obtain ⟨u6, e3, be3, hu6_p, hu6_o, he3_0, he3_1, he3_2, he3_ag, hu6_in, hu6_ou⟩ :=
        progEmitBond_execIn (rPtr := rSB_Ptr) (rOne := rSB_One) (rA := rSB_Tmp1) (rB := rSB_Tmp2) (rC := rSB_CPos1)
          (ptr := baseBonds + 15 * δ + 3 + 3) (a := 2 ^ (q + 1)) (b := 2 ^ (q + 2)) (c := encInt ((1 : ℤ) * (2 : ℤ) ^ L))
          (by decide) (by decide) (by decide) (by decide) be2
          hu5_p
          (by rw [hu5_o _ (by decide), hu4_o _ (by decide)]; simp [t3, t2, t1, RAMState.setReg, Fin.ext_iff, uO])
          (by rw [hu5_o _ (by decide), hu4_o _ (by decide)]; simp [t3, t2, t1, RAMState.setReg, Fin.ext_iff])
          (by rw [hu5_o _ (by decide), hu4_o _ (by decide)]; simp [t3, t2, RAMState.setReg, Fin.ext_iff])
          (by rw [hu5_o _ (by decide), hu4_o _ (by decide)]; simp [t3, t2, t1, RAMState.setReg, Fin.ext_iff, uCP]) (by omega) (by omega)
      obtain ⟨u7, e4, be4, hu7_p, hu7_o, he4_0, he4_1, he4_2, he4_ag, hu7_in, hu7_ou⟩ :=
        progEmitBond_execIn (rPtr := rSB_Ptr) (rOne := rSB_One) (rA := rSB_PowCur) (rB := rSB_Tmp3) (rC := rSB_CPos1)
          (ptr := baseBonds + 15 * δ + 3 + 3 + 3) (a := 2 ^ q) (b := 2 ^ (q + 3)) (c := encInt ((1 : ℤ) * (2 : ℤ) ^ L))
          (by decide) (by decide) (by decide) (by decide) be3
          hu6_p
          (by rw [hu6_o _ (by decide), hu5_o _ (by decide), hu4_o _ (by decide)]; simp [t3, t2, t1, RAMState.setReg, Fin.ext_iff, uO])
          (by rw [hu6_o _ (by decide), hu5_o _ (by decide), hu4_o _ (by decide)]; simp [t3, t2, t1, RAMState.setReg, Fin.ext_iff, uPC])
          (by rw [hu6_o _ (by decide), hu5_o _ (by decide), hu4_o _ (by decide)]; simp [t3, RAMState.setReg])
          (by rw [hu6_o _ (by decide), hu5_o _ (by decide), hu4_o _ (by decide)]; simp [t3, t2, t1, RAMState.setReg, Fin.ext_iff, uCP]) (by omega) (by omega)
      obtain ⟨u8, e5, be5, hu8_p, hu8_o, he5_0, he5_1, he5_2, he5_ag, hu8_in, hu8_ou⟩ :=
        progEmitBond_execIn (rPtr := rSB_Ptr) (rOne := rSB_One) (rA := rSB_Tmp1) (rB := rSB_Tmp3) (rC := rSB_CPos1)
          (ptr := baseBonds + 15 * δ + 3 + 3 + 3 + 3) (a := 2 ^ (q + 1)) (b := 2 ^ (q + 3)) (c := encInt ((1 : ℤ) * (2 : ℤ) ^ L))
          (by decide) (by decide) (by decide) (by decide) be4
          hu7_p
          (by rw [hu7_o _ (by decide), hu6_o _ (by decide), hu5_o _ (by decide), hu4_o _ (by decide)]; simp [t3, t2, t1, RAMState.setReg, Fin.ext_iff, uO])
          (by rw [hu7_o _ (by decide), hu6_o _ (by decide), hu5_o _ (by decide), hu4_o _ (by decide)]; simp [t3, t2, t1, RAMState.setReg, Fin.ext_iff])
          (by rw [hu7_o _ (by decide), hu6_o _ (by decide), hu5_o _ (by decide), hu4_o _ (by decide)]; simp [t3, RAMState.setReg])
          (by rw [hu7_o _ (by decide), hu6_o _ (by decide), hu5_o _ (by decide), hu4_o _ (by decide)]; simp [t3, t2, t1, RAMState.setReg, Fin.ext_iff, uCP]) (by omega) (by omega)
      have hu8_pres : ∀ r : Fin 24, r ≠ rSB_Ptr → u8.regs r = t3.regs r := fun r hr => by
        rw [hu8_o r hr, hu7_o r hr, hu6_o r hr, hu5_o r hr, hu4_o r hr]
      let u9 := u8.setReg rSB_PowCur (2 ^ (q + 4))
      have hu9 : (RAMProg.mul rSB_Tmp3 rSB_Two rSB_PowCur).ExecIn u8 u9 1 B M_mem := by
        have hT3 : u8.regs rSB_Tmp3 = 2 ^ (q + 3) := by rw [hu8_pres _ (by decide)]; simp [t3, RAMState.setReg]
        have hTw : u8.regs rSB_Two = 2 := by rw [hu8_pres _ (by decide)]; simp [t3, t2, t1, RAMState.setReg, Fin.ext_iff, uTw]
        simpa [u9, hT3, hTw, pow_succ] using execIn_mul (a := rSB_Tmp3) (b := rSB_Two) (dst := rSB_PowCur) be5
          (by rw [hT3, hTw, ← pow_succ]; exact bitsLen_of_lt hq4_lt)
      have bu9 : u9.Bounded B M_mem := be5.setReg (bitsLen_of_lt hq4_lt)
      -- Memory agreement outside `[baseBonds + 15*δ, baseBonds + 15*(δ+1))`:
      have hag_step : MemAgreeOutside u.mem u9.mem (baseBonds + 15 * δ) (baseBonds + 15 * (δ + 1)) := by
        intro addr haddr
        change memRead u8.mem addr = memRead u.mem addr
        rw [he5_ag addr (by omega), he4_ag addr (by omega), he3_ag addr (by omega),
            he2_ag addr (by omega), he1_ag addr (by omega)]
        rfl
      have hBnd_new : BondsAt u9.mem (baseBonds + 15 * δ) L (diamondBondsAt p δ) := by
        intro r hr
        have hr5 : r < 5 := by simp [diamondBondsAt] at hr; exact hr
        change memRead u8.mem _ = _ ∧ memRead u8.mem _ = _ ∧ memRead u8.mem _ = _
        have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl | rfl
        · refine ⟨?_, ?_, ?_⟩
          · rw [he5_ag _ (by omega), he4_ag _ (by omega), he3_ag _ (by omega), he2_ag _ (by omega)]
            simpa [diamondBondsAt, q] using he1_0
          · rw [he5_ag _ (by omega), he4_ag _ (by omega), he3_ag _ (by omega), he2_ag _ (by omega)]
            simpa [diamondBondsAt, q] using he1_1
          · rw [he5_ag _ (by omega), he4_ag _ (by omega), he3_ag _ (by omega), he2_ag _ (by omega)]
            simpa [diamondBondsAt, q] using he1_2
        · refine ⟨?_, ?_, ?_⟩
          · rw [he5_ag _ (by omega), he4_ag _ (by omega), he3_ag _ (by omega)]
            simpa [diamondBondsAt, q] using he2_0
          · rw [he5_ag _ (by omega), he4_ag _ (by omega), he3_ag _ (by omega)]
            simpa [diamondBondsAt, q] using he2_1
          · rw [he5_ag _ (by omega), he4_ag _ (by omega), he3_ag _ (by omega)]
            simpa [diamondBondsAt, q] using he2_2
        · refine ⟨?_, ?_, ?_⟩
          · rw [he5_ag _ (by omega), he4_ag _ (by omega)]
            simpa [diamondBondsAt, q] using he3_0
          · rw [he5_ag _ (by omega), he4_ag _ (by omega)]
            simpa [diamondBondsAt, q] using he3_1
          · rw [he5_ag _ (by omega), he4_ag _ (by omega)]
            simpa [diamondBondsAt, q] using he3_2
        · refine ⟨?_, ?_, ?_⟩
          · rw [he5_ag _ (by omega)]
            simpa [diamondBondsAt, q] using he4_0
          · rw [he5_ag _ (by omega)]
            simpa [diamondBondsAt, q] using he4_1
          · rw [he5_ag _ (by omega)]
            simpa [diamondBondsAt, q] using he4_2
        · refine ⟨?_, ?_, ?_⟩
          · simpa [diamondBondsAt, q] using he5_0
          · simpa [diamondBondsAt, q] using he5_1
          · simpa [diamondBondsAt, q] using he5_2
      have hBnd_succ : BondsAt u9.mem baseBonds L (chainDiamondBonds p (δ + 1)) := by
        have hsp : chainDiamondBonds p (δ + 1) = chainDiamondBonds p δ ++ diamondBondsAt p δ := by
          unfold chainDiamondBonds; rw [List.range_succ, List.flatMap_append]; simp
        rw [hsp]
        refine bondsAt_append (bondsAt_of_agree uBnd fun addr h1 h2 => ?_) ?_
        · rw [chainDiamondBonds_length] at h2; exact hag_step addr (Or.inl (by omega))
        · rw [chainDiamondBonds_length, show 3 * (5 * δ) = 15 * δ by omega]
          exact hBnd_new
      have hAg_succ : MemAgreeOutside s.mem u9.mem baseBonds (baseBonds + 15 * (δ + 1)) := by
        intro addr haddr
        rw [hag_step addr (by omega), uAg addr (by omega)]
      have hbody : (seqList [
          .mul rSB_PowCur rSB_Two rSB_Tmp1,
          .mul rSB_Tmp1 rSB_Two rSB_Tmp2,
          .mul rSB_Tmp2 rSB_Two rSB_Tmp3,
          progEmitBond rSB_Ptr rSB_One rSB_PowCur rSB_Tmp1 rSB_CNeg99,
          progEmitBond rSB_Ptr rSB_One rSB_PowCur rSB_Tmp2 rSB_CPos1,
          progEmitBond rSB_Ptr rSB_One rSB_Tmp1 rSB_Tmp2 rSB_CPos1,
          progEmitBond rSB_Ptr rSB_One rSB_PowCur rSB_Tmp3 rSB_CPos1,
          progEmitBond rSB_Ptr rSB_One rSB_Tmp1 rSB_Tmp3 rSB_CPos1,
          .mul rSB_Tmp3 rSB_Two rSB_PowCur]).ExecIn u u9 34 B M_mem :=
        (ht1.seq (ht2.seq (ht3.seq (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq hu9)))))))).mono
          (by omega) le_rfl le_rfl
      have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by omega)
      have hδ1B : (bitsOfNat (δ + 1)).length ≤ B :=
        le_trans (bitsOfNat_length_mono (by omega : δ + 1 ≤ M_d)) (bitsLen_of_lt hMd_lt)
      have hiteB : (bitsOfNat (if δ + 1 < M_d then 1 else 0)).length ≤ B := by
        split_ifs <;> exact bitsLen_of_lt (by omega)
      have hu9_reg : ∀ r : Fin 24, r ≠ rSB_PowCur → r ≠ rSB_Ptr → r ≠ rSB_Tmp1 → r ≠ rSB_Tmp2 → r ≠ rSB_Tmp3 →
          u9.regs r = u.regs r := fun r hr1 hr2 hr3 hr4 hr5 => by
        simp only [u9, RAMState.setReg, Function.update_of_ne hr1]
        rw [hu8_pres r hr2]
        simp [t3, t2, t1, RAMState.setReg, Function.update_of_ne hr5, Function.update_of_ne hr4, Function.update_of_ne hr3]
      refine ⟨u9, hbody, bu9,
        by rw [hu9_reg rSB_Idx (by decide) (by decide) (by decide) (by decide) (by decide), uI],
        by rw [hu9_reg rSB_OutM (by decide) (by decide) (by decide) (by decide) (by decide), uM], ?_⟩
      exact ⟨((bu9.setReg h1B).setReg hδ1B).setReg hiteB,
        by simp [RAMState.setReg, Fin.ext_iff],
        by simp [RAMState.setReg, Fin.ext_iff, hu9_reg rSB_OutM (by decide) (by decide) (by decide) (by decide) (by decide), uM],
        by simp [RAMState.setReg],
        by simp [RAMState.setReg, Fin.ext_iff, hu9_reg rSB_P (by decide) (by decide) (by decide) (by decide) (by decide), uP],
        by simp [RAMState.setReg, Fin.ext_iff, hu9_reg rSB_NumSegs (by decide) (by decide) (by decide) (by decide) (by decide), uNS],
        by simp [RAMState.setReg, Fin.ext_iff, hu9_reg rSB_BaseSegs (by decide) (by decide) (by decide) (by decide) (by decide), uBS],
        by simp [RAMState.setReg, Fin.ext_iff, hu9_reg rSB_BaseBonds (by decide) (by decide) (by decide) (by decide) (by decide), uBB],
        by simp [RAMState.setReg, Fin.ext_iff, hu9_reg rSB_CNeg99 (by decide) (by decide) (by decide) (by decide) (by decide), uCN],
        by simp [RAMState.setReg, Fin.ext_iff, hu9_reg rSB_CPos1 (by decide) (by decide) (by decide) (by decide) (by decide), uCP],
        by simp [RAMState.setReg, Fin.ext_iff, hu9_reg rSB_One (by decide) (by decide) (by decide) (by decide) (by decide), uO],
        by simp [RAMState.setReg, Fin.ext_iff, hu9_reg rSB_Two (by decide) (by decide) (by decide) (by decide) (by decide), uTw],
        by simp [RAMState.setReg, Fin.ext_iff, hu9_reg rSB_PowP (by decide) (by decide) (by decide) (by decide) (by decide), uPP],
        by simp [RAMState.setReg, Fin.ext_iff, hu9_reg rSB_OutD (by decide) (by decide) (by decide) (by decide) (by decide), uD],
        by simp only [u9, RAMState.setReg, Function.update_of_ne (by decide : rSB_Ptr ≠ rSB_Cond),
            Function.update_of_ne (by decide : rSB_Ptr ≠ rSB_Idx),
            Function.update_of_ne (by decide : rSB_Ptr ≠ rSB_PowCur)]; rw [hu8_p]; omega,
        by simp only [RAMState.setReg, Function.update_of_ne (by decide : rSB_PowCur ≠ rSB_Cond),
            Function.update_of_ne (by decide : rSB_PowCur ≠ rSB_Idx), u9, Function.update_self]
           exact congrArg (2 ^ ·) (by omega),
        hBnd_succ, hAg_succ,
        by change u8.inp = s.inp; rw [hu8_in, hu7_in, hu6_in, hu5_in, hu4_in]; exact uIn,
        by change u8.out = s.out; rw [hu8_ou, hu7_ou, hu6_ou, hu5_ou, hu4_ou]; exact uOu⟩)
    (fun u hu => ⟨hu.1, by simp [hu.2.2.2.1]⟩)
    bs3 (by simp [s3, s2, s1, hM])
    (by
      have h0B : (bitsOfNat 0).length ≤ B := bitsLen_of_lt (by omega)
      have hite0 : (bitsOfNat (if 0 < M_d then 1 else 0)).length ≤ B := by
        split_ifs <;> exact bitsLen_of_lt (by omega)
      exact ⟨(bs3.setReg h0B).setReg hite0,
        by simp [RAMState.setReg, Fin.ext_iff],
        by simp [s3, s2, s1, RAMState.setReg, Fin.ext_iff, hM],
        by simp [RAMState.setReg],
        by simp [s3, s2, s1, RAMState.setReg, Fin.ext_iff, hP],
        by simp [s3, s2, s1, RAMState.setReg, Fin.ext_iff, hNS],
        by simp [s3, s2, s1, RAMState.setReg, Fin.ext_iff, hBS],
        by simp [s3, s2, s1, RAMState.setReg, Fin.ext_iff, hBB],
        by simp [s3, s2, s1, RAMState.setReg, Fin.ext_iff, hCN],
        by simp [s3, s2, s1, RAMState.setReg, Fin.ext_iff, hCP],
        by simp [s3, s2, s1, RAMState.setReg, Fin.ext_iff, hOne],
        by simp [s3, RAMState.setReg, Fin.ext_iff],
        by simp [s3, s2, s1, RAMState.setReg, Fin.ext_iff, hPP],
        by simp [s3, s2, s1, RAMState.setReg, Fin.ext_iff, hD],
        by simp [s3, s2, s1, RAMState.setReg, Fin.ext_iff],
        by simp [s3, s2, RAMState.setReg, Fin.ext_iff],
        fun k hk => by simp [chainDiamondBonds] at hk,
        fun addr _ => rfl, rfl, rfl⟩)
  obtain ⟨s4, ⟨bs4, _, hs4_M, _, hs4_P, hs4_NS, hs4_BS, hs4_BB, hs4_CN, hs4_CP, hs4_O, _,
    hs4_PP, hs4_D, hs4_Ptr, _, hs4_Bnd, hs4_Ag, hs4_in, hs4_ou⟩, hs4⟩ := hloop
  exact ⟨s4, (hs1.seq (hs2.seq (hs3.seq hs4))).mono (by dsimp only [steps]; omega) le_rfl le_rfl,
    bs4, hs4_P, hs4_NS, hs4_BS, hs4_BB, hs4_CN, hs4_CP, hs4_O, hs4_M, hs4_PP, hs4_D, hs4_Ptr,
    hs4_Bnd, hs4_Ag, hs4_in, hs4_ou⟩

/-- Helpers extracting segment fields without pattern-match discriminant capture. -/
def segKindTag : WireSeg → ℕ | .full _ _ _ => 0 | .half _ _ => 1
def segUIdx : WireSeg → ℕ | .full u _ _ => u | .half u _ => u
def segVIdx : WireSeg → ℕ | .full _ v _ => v | .half _ _ => 0

private lemma sb_stage3_step_le (a b c d : ℕ) (h1 : a ≤ b) (h2 : c ≤ d) :
    1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
      ((2 + (a * (1 + 4) + 3) + (1 + (1 + (6 + (1 + (((c - 1) * (12 + 4) + 3) +
        ((5 * b + 15) + (1 + 1)))))))) + 1)))))))))) ≤ 10 * b + 16 * d + 50 := by
  omega

set_option maxHeartbeats 300000 in
/-- Stage 3 execution spec: emits all connector bonds of `segsAllConnBonds p segs` immediately
    after `chainDiamondBonds p M_d`, yielding complete `BondsAt s'.mem baseBonds L (segsCompBonds p segs)`
    and `rSB_OutNumBonds = (segsCompBonds p segs).length`. -/
theorem progSB_stage3_execIn {p baseSegs baseBonds L B M_mem : ℕ}
    {segs : List WireSeg} {s : RAMState 24}
    (hval : ValidSegs p segs)
    (hs_bd : s.Bounded B M_mem) (hB : 5 ≤ B)
    (hP : s.regs rSB_P = p) (hNS : s.regs rSB_NumSegs = segs.length)
    (hBS : s.regs rSB_BaseSegs = baseSegs) (hBB : s.regs rSB_BaseBonds = baseBonds)
    (hCP : s.regs rSB_CPos1 = encInt ((1 : ℤ) * (2 : ℤ) ^ L))
    (hOne : s.regs rSB_One = 1) (hM : s.regs rSB_OutM = segsTotalDiamonds segs)
    (hPP : s.regs rSB_PowP = 2 ^ p)
    (hD : s.regs rSB_OutD = 2 ^ (segsNumQubits p segs))
    (hPtr : s.regs rSB_Ptr = baseBonds + 15 * segsTotalDiamonds segs)
    (hSegs : SegsAt s.mem baseSegs segs)
    (hDiam : BondsAt s.mem baseBonds L (chainDiamondBonds p (segsTotalDiamonds segs)))
    (hDisj : baseSegs + 4 * segs.length ≤ baseBonds ∨
      baseBonds + 3 * (segsCompBonds p segs).length ≤ baseSegs)
    (hSegsB : baseSegs + 4 * segs.length < 2 ^ B)
    (hDB : 2 ^ (segsNumQubits p segs) < 2 ^ B)
    (hBondsB : baseBonds + 3 * (segsCompBonds p segs).length < 2 ^ B)
    (hBondsM : baseBonds + 3 * (segsCompBonds p segs).length ≤ M_mem) :
    let M_d := segsTotalDiamonds segs
    let bodySteps := 10 * p + 16 * M_d + 50
    let steps := 2 + (segs.length * (bodySteps + 4) + 3) + 3
    ∃ s' : RAMState 24,
      progSB_stage3.ExecIn s s' steps B M_mem ∧
      s'.Bounded B M_mem ∧
      s'.regs rSB_OutM = M_d ∧
      s'.regs rSB_OutD = 2 ^ (segsNumQubits p segs) ∧
      s'.regs rSB_OutNumBonds = (segsCompBonds p segs).length ∧
      BondsAt s'.mem baseBonds L (segsCompBonds p segs) ∧
      MemAgreeOutside s.mem s'.mem (baseBonds + 15 * M_d) (baseBonds + 3 * (segsCompBonds p segs).length) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro M_d bodySteps steps
  have h32 : 32 ≤ 2 ^ B := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
  have h0B : (bitsOfNat 0).length ≤ B := bitsLen_of_lt (by omega)
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by omega)
  have h3B : (bitsOfNat 3).length ≤ B := bitsLen_of_lt (by omega)
  have h4B : (bitsOfNat 4).length ≤ B := bitsLen_of_lt (by omega)
  have h8B : (bitsOfNat 8).length ≤ B := bitsLen_of_lt (by omega)
  have h16B : (bitsOfNat 16).length ≤ B := bitsLen_of_lt (by omega)
  have hNS_B : (bitsOfNat segs.length).length ≤ B := bitsLen_of_lt (by omega)
  have hMd_lt : M_d < 2 ^ B := lt_of_le_of_lt (by
    have h1 : M_d ≤ segsNumQubits p segs := by unfold segsNumQubits; omega
    exact le_trans h1 (le_of_lt Nat.lt_two_pow_self)) hDB
  have hp_lt : p < 2 ^ B := lt_of_le_of_lt (by
    have h1 : p ≤ segsNumQubits p segs := by unfold segsNumQubits; omega
    exact le_trans h1 (le_of_lt Nat.lt_two_pow_self)) hDB
  have hcomp_len : (segsCompBonds p segs).length = 5 * M_d + (segsAllConnBonds p segs).length := by
    unfold segsCompBonds; rw [List.length_append, chainDiamondBonds_length, List.length_map]
  have hconn_mono : ∀ k ≤ segs.length,
      (segsAllConnBonds p (segs.take k)).length ≤ (segsAllConnBonds p segs).length := fun k hk => by
    have hsp : segs = segs.take k ++ segs.drop k := (List.take_append_drop k segs).symm
    have hgo : ∀ (acc : ℕ) (l₁ l₂ : List WireSeg),
        segOffset.go acc (l₁ ++ l₂) = segOffset.go acc l₁ ++ segOffset.go (acc + segsTotalDiamonds l₁) l₂ := by
      intro acc l₁
      induction l₁ generalizing acc with
      | nil => intro l₂; simp [segOffset.go, segsTotalDiamonds]
      | cons a rest ih =>
        intro l₂
        simp only [List.cons_append, segOffset.go, segsTotalDiamonds, List.map_cons, List.sum_cons]
        rw [ih (acc + a.len) l₂, Nat.add_assoc]; rfl
    unfold segsAllConnBonds segOffset
    conv_rhs => rw [hsp]
    rw [hgo 0, List.flatMap_append, List.length_append]
    omega
  have hdiam_mono : ∀ k ≤ segs.length, segsTotalDiamonds (segs.take k) ≤ M_d := fun k hk => by
    have hsp : segs = segs.take k ++ segs.drop k := (List.take_append_drop k segs).symm
    have hsum : M_d = segsTotalDiamonds (segs.take k) + segsTotalDiamonds (segs.drop k) := by
      dsimp only [M_d, segsTotalDiamonds]; conv_lhs => rw [hsp]
      rw [List.map_append, List.sum_append]
    omega
  let s1 := s.setReg rSB_PowCur (2 ^ p)
  let s2 := s1.setReg rSB_Tmp1 0
  have hs1 : (RAMProg.copy rSB_PowP rSB_PowCur).ExecIn s s1 1 B M_mem := by
    simpa [s1, hPP] using execIn_copy (src := rSB_PowP) (dst := rSB_PowCur) hs_bd
  have bs1 : s1.Bounded B M_mem := hs_bd.setReg (by rw [← hPP]; exact hs_bd.1 rSB_PowP)
  have hs2 : (RAMProg.setConst rSB_Tmp1 0).ExecIn s1 s2 1 B M_mem := execIn_setConst bs1 h0B
  have bs2 : s2.Bounded B M_mem := bs1.setReg h0B
  let prefBonds : ℕ → List (ℕ × ℕ × ℤ) := fun k =>
    (segsAllConnBonds p (segs.take k)).map fun e => (e.1, e.2, (1 : ℤ))
  let Inv : ℕ → RAMState 24 → Prop := fun k u =>
    u.Bounded B M_mem ∧
    u.regs rSB_Idx = k ∧ u.regs rSB_NumSegs = segs.length ∧
    u.regs rSB_Cond = (if k < segs.length then 1 else 0) ∧
    u.regs rSB_P = p ∧ u.regs rSB_BaseSegs = baseSegs ∧ u.regs rSB_BaseBonds = baseBonds ∧
    u.regs rSB_CPos1 = encInt ((1 : ℤ) * (2 : ℤ) ^ L) ∧
    u.regs rSB_One = 1 ∧ u.regs rSB_OutM = M_d ∧
    u.regs rSB_OutD = 2 ^ (segsNumQubits p segs) ∧
    u.regs rSB_Ptr = baseBonds + 15 * M_d + 3 * (prefBonds k).length ∧
    u.regs rSB_PowCur = 2 ^ (p + 4 * segsTotalDiamonds (segs.take k)) ∧
    BondsAt u.mem (baseBonds + 15 * M_d) L (prefBonds k) ∧
    MemAgreeOutside s.mem u.mem (baseBonds + 15 * M_d) (baseBonds + 15 * M_d + 3 * (prefBonds k).length) ∧
    u.inp = s.inp ∧ u.out = s.out
  have hloop := forLoop_execIn rSB_Idx rSB_NumSegs rSB_Cond (by decide) (by decide) (by decide)
    (seqList [
      .setConst rSB_PowK 4,
      .mul rSB_Idx rSB_PowK rSB_PowK,
      .add rSB_BaseSegs rSB_PowK rSB_PowK,
      .loadArr rSB_PowK rSB_Tmp1,
      .add rSB_PowK rSB_One rSB_PowK,
      .loadArr rSB_PowK rSB_Tmp2,
      .add rSB_PowK rSB_One rSB_PowK,
      .loadArr rSB_PowK rSB_Tmp3,
      .add rSB_PowK rSB_One rSB_PowK,
      .loadArr rSB_PowK rSB_Tmp4,
      .ifNz rSB_Tmp4 (seqList [
        progPow2 rSB_Tmp2 rSB_PowK rSB_KIdx rSB_KCond rSB_Two,
        .setConst rSB_KLim 4,
        .mul rSB_PowCur rSB_KLim rSB_KLim,
        progEmitBond rSB_Ptr rSB_One rSB_PowK rSB_KLim rSB_CPos1,
        .sub rSB_Tmp4 rSB_One rSB_KLim,
        forLoop rSB_KIdx rSB_KLim rSB_KCond (seqList [
          .setConst rSB_PowK 8,
          .mul rSB_PowCur rSB_PowK rSB_PowK,
          .setConst rSB_Two 8,
          .mul rSB_PowK rSB_Two rSB_Two,
          progEmitBond rSB_Ptr rSB_One rSB_PowK rSB_Two rSB_CPos1,
          .setConst rSB_Two 16,
          .mul rSB_PowCur rSB_Two rSB_PowCur
        ]),
        .ifNz rSB_Tmp1 .skip (seqList [
          progPow2 rSB_Tmp3 rSB_PowK rSB_KIdx rSB_KCond rSB_Two,
          .setConst rSB_KLim 8,
          .mul rSB_PowCur rSB_KLim rSB_KLim,
          progEmitBond rSB_Ptr rSB_One rSB_KLim rSB_PowK rSB_CPos1
        ]),
        .setConst rSB_Two 16,
        .mul rSB_PowCur rSB_Two rSB_PowCur
      ]) .skip
    ]) segs.length bodySteps B M_mem (by omega) hNS_B Inv
    (fun k hk u hu => by
      obtain ⟨ubd, uI, uNS, uC, uP, uBS, uBB, uCP, uO, uM, uD, uPtr, uPC, uBnd, uAg, uIn, uOu⟩ := hu
      refine ⟨ubd, uI, uNS, by simp [uC, hk], ?_⟩
      set dOff := segsTotalDiamonds (segs.take k)
      set ptr0 := baseBonds + 15 * M_d + 3 * (prefBonds k).length
      set seg := segs[k]'hk
      -- Extract `(kindVal, uVal, vVal, lenVal)` and `SegsAt` reads on `u.mem`:
      have hseg_ag : ∀ off < 4, memRead u.mem (baseSegs + 4 * k + off) = memRead s.mem (baseSegs + 4 * k + off) :=
        fun off hoff => uAg (baseSegs + 4 * k + off) (by
          have hpk : (prefBonds k).length ≤ (segsAllConnBonds p segs).length := by
            dsimp only [prefBonds]; rw [List.length_map]; exact hconn_mono k (by omega)
          rcases hDisj with h1 | h2
          · exact Or.inl (by omega)
          · exact Or.inr (by omega))
      let kindVal : ℕ := segKindTag seg
      let uVal : ℕ := segUIdx seg
      let vVal : ℕ := segVIdx seg
      let lenVal : ℕ := seg.len
      have hseg_info :
          (memRead u.mem (baseSegs + 4 * k) = kindVal ∧
           memRead u.mem (baseSegs + 4 * k + 1) = uVal ∧
           memRead u.mem (baseSegs + 4 * k + 2) = vVal ∧
           memRead u.mem (baseSegs + 4 * k + 3) = lenVal) ∧
          1 ≤ lenVal ∧ uVal < p ∧ (kindVal = 0 → vVal < p) ∧
          (segConnBonds p dOff seg).length = lenVal + (if kindVal = 0 then 1 else 0) := by
        have h0 := hseg_ag 0 (by omega); simp only [add_zero] at h0
        have h1 := hseg_ag 1 (by omega)
        have h2 := hseg_ag 2 (by omega)
        have h3 := hseg_ag 3 (by omega)
        have hsk := hSegs k hk
        have hv0 := hval (segs[k]'hk) (List.getElem_mem hk)
        dsimp only [kindVal, uVal, vVal, lenVal, seg]
        rw [h0, h1, h2, h3]
        refine (show ∀ x : WireSeg,
          (match x with
            | .full u v len => memRead s.mem (baseSegs + 4 * k) = 0 ∧ memRead s.mem (baseSegs + 4 * k + 1) = u ∧
                memRead s.mem (baseSegs + 4 * k + 2) = v ∧ memRead s.mem (baseSegs + 4 * k + 3) = len
            | .half u len => memRead s.mem (baseSegs + 4 * k) = 1 ∧ memRead s.mem (baseSegs + 4 * k + 1) = u ∧
                memRead s.mem (baseSegs + 4 * k + 2) = 0 ∧ memRead s.mem (baseSegs + 4 * k + 3) = len) →
          (match x with | .full u v l => u < p ∧ v < p ∧ u ≠ v ∧ 1 ≤ l | .half u l => u < p ∧ 1 ≤ l) →
          (memRead s.mem (baseSegs + 4 * k) = segKindTag x ∧
           memRead s.mem (baseSegs + 4 * k + 1) = segUIdx x ∧
           memRead s.mem (baseSegs + 4 * k + 2) = segVIdx x ∧
           memRead s.mem (baseSegs + 4 * k + 3) = x.len) ∧
          1 ≤ x.len ∧ segUIdx x < p ∧ (segKindTag x = 0 → segVIdx x < p) ∧
          (segConnBonds p dOff x).length = x.len + (if segKindTag x = 0 then 1 else 0) by
          intro x hsk' hv0'
          cases x with
          | full u0 v0 l0 =>
            have hl0 : l0 ≠ 0 := by omega
            refine ⟨hsk', hv0'.2.2.2, hv0'.1, fun _ => hv0'.2.1, ?_⟩
            simp [segKindTag, segConnBonds, wireConnBonds, hl0, WireSeg.len]; omega
          | half u0 l0 =>
            have hl0 : l0 ≠ 0 := by omega
            refine ⟨hsk', hv0'.2, hv0'.1, fun h => by simp [segKindTag] at h, ?_⟩
            simp [segKindTag, segConnBonds, halfWireConnBonds, hl0, WireSeg.len]; omega)
          (segs[k]'hk) hsk hv0
      have hreads := hseg_info.1
      have hlen_pos : 1 ≤ lenVal := hseg_info.2.1
      have hu_lt_p : uVal < p := hseg_info.2.2.1
      have hv_lt_p : kindVal = 0 → vVal < p := hseg_info.2.2.2.1
      have hseg_conn_len : (segConnBonds p dOff seg).length = lenVal + (if kindVal = 0 then 1 else 0) :=
        hseg_info.2.2.2.2
      have hdiam_succ : segsTotalDiamonds (segs.take (k + 1)) = dOff + lenVal := by
        dsimp only [dOff, lenVal, seg, segsTotalDiamonds]
        rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append]; simp
      have hdOff_len_le : dOff + lenVal ≤ M_d := by
        rw [← hdiam_succ]; exact hdiam_mono (k + 1) (by omega)
      have hconn_succ : prefBonds (k + 1) = prefBonds k ++ (segConnBonds p dOff seg).map fun e => (e.1, e.2, (1 : ℤ)) := by
        dsimp only [prefBonds, dOff, seg]
        rw [segsAllConnBonds_take_succ p segs k hk, List.map_append]
      have hptr_end_le : ptr0 + 3 * (lenVal + (if kindVal = 0 then 1 else 0)) ≤
          baseBonds + 3 * (segsCompBonds p segs).length := by
        have h1 : (prefBonds (k + 1)).length ≤ (segsAllConnBonds p segs).length := by
          dsimp only [prefBonds]; rw [List.length_map]; exact hconn_mono (k + 1) (by omega)
        have h2 : (prefBonds (k + 1)).length = (prefBonds k).length + (lenVal + (if kindVal = 0 then 1 else 0)) := by
          simp only [hconn_succ, List.length_append, List.length_map, hseg_conn_len]
        omega
      -- Step A: 10 load instructions into `t10`
      let t1 := u.setReg rSB_PowK 4
      let t2 := t1.setReg rSB_PowK (4 * k)
      let t3 := t2.setReg rSB_PowK (baseSegs + 4 * k)
      let t4 := t3.setReg rSB_Tmp1 kindVal
      let t5 := t4.setReg rSB_PowK (baseSegs + 4 * k + 1)
      let t6 := t5.setReg rSB_Tmp2 uVal
      let t7 := t6.setReg rSB_PowK (baseSegs + 4 * k + 2)
      let t8 := t7.setReg rSB_Tmp3 vVal
      let t9 := t8.setReg rSB_PowK (baseSegs + 4 * k + 3)
      let t10 := t9.setReg rSB_Tmp4 lenVal
      have ht1 : (RAMProg.setConst rSB_PowK 4).ExecIn u t1 1 B M_mem := execIn_setConst ubd h4B
      have bt1 : t1.Bounded B M_mem := ubd.setReg h4B
      have ht2 : (RAMProg.mul rSB_Idx rSB_PowK rSB_PowK).ExecIn t1 t2 1 B M_mem := by
        simpa [t2, t1, RAMState.setReg, Fin.ext_iff, uI, Nat.mul_comm] using
          execIn_mul (a := rSB_Idx) (b := rSB_PowK) (dst := rSB_PowK) bt1
            (by simp [t1, RAMState.setReg, Fin.ext_iff, uI]; exact bitsLen_of_lt (by omega))
      have bt2 : t2.Bounded B M_mem := bt1.setReg (bitsLen_of_lt (by omega))
      have ht3 : (RAMProg.add rSB_BaseSegs rSB_PowK rSB_PowK).ExecIn t2 t3 1 B M_mem := by
        simpa [t3, t2, t1, RAMState.setReg, Fin.ext_iff, uBS] using
          execIn_add (a := rSB_BaseSegs) (b := rSB_PowK) (dst := rSB_PowK) bt2
            (by simp [t2, t1, RAMState.setReg, Fin.ext_iff, uBS]; exact bitsLen_of_lt (by omega))
      have bt3 : t3.Bounded B M_mem := bt2.setReg (bitsLen_of_lt (by omega))
      have ht4 : (RAMProg.loadArr rSB_PowK rSB_Tmp1).ExecIn t3 t4 1 B M_mem := by
        simpa [t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, hreads.1] using
          execIn_loadArr (addr := rSB_PowK) (dst := rSB_Tmp1) bt3
      have bt4 : t4.Bounded B M_mem := (ht4.choose_spec.2.invariants).2.1
      have ht5 : (RAMProg.add rSB_PowK rSB_One rSB_PowK).ExecIn t4 t5 1 B M_mem := by
        simpa [t5, t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, uO] using
          execIn_add (a := rSB_PowK) (b := rSB_One) (dst := rSB_PowK) bt4
            (by simp [t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, uO]; exact bitsLen_of_lt (by omega))
      have bt5 : t5.Bounded B M_mem := bt4.setReg (bitsLen_of_lt (by omega))
      have ht6 : (RAMProg.loadArr rSB_PowK rSB_Tmp2).ExecIn t5 t6 1 B M_mem := by
        simpa [t6, t5, t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, hreads.2.1] using
          execIn_loadArr (addr := rSB_PowK) (dst := rSB_Tmp2) bt5
      have bt6 : t6.Bounded B M_mem := (ht6.choose_spec.2.invariants).2.1
      have ht7 : (RAMProg.add rSB_PowK rSB_One rSB_PowK).ExecIn t6 t7 1 B M_mem := by
        simpa [t7, t6, t5, t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, uO] using
          execIn_add (a := rSB_PowK) (b := rSB_One) (dst := rSB_PowK) bt6
            (by simp [t6, t5, t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, uO]; exact bitsLen_of_lt (by omega))
      have bt7 : t7.Bounded B M_mem := bt6.setReg (bitsLen_of_lt (by omega))
      have ht8 : (RAMProg.loadArr rSB_PowK rSB_Tmp3).ExecIn t7 t8 1 B M_mem := by
        simpa [t8, t7, t6, t5, t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, hreads.2.2.1] using
          execIn_loadArr (addr := rSB_PowK) (dst := rSB_Tmp3) bt7
      have bt8 : t8.Bounded B M_mem := (ht8.choose_spec.2.invariants).2.1
      have ht9 : (RAMProg.add rSB_PowK rSB_One rSB_PowK).ExecIn t8 t9 1 B M_mem := by
        simpa [t9, t8, t7, t6, t5, t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, uO] using
          execIn_add (a := rSB_PowK) (b := rSB_One) (dst := rSB_PowK) bt8
            (by simp [t8, t7, t6, t5, t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, uO]; exact bitsLen_of_lt (by omega))
      have bt9 : t9.Bounded B M_mem := bt8.setReg (bitsLen_of_lt (by omega))
      have ht10 : (RAMProg.loadArr rSB_PowK rSB_Tmp4).ExecIn t9 t10 1 B M_mem := by
        simpa [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, hreads.2.2.2] using
          execIn_loadArr (addr := rSB_PowK) (dst := rSB_Tmp4) bt9
      have bt10 : t10.Bounded B M_mem := (ht10.choose_spec.2.invariants).2.1
      have ht10_pres : ∀ r : Fin 24, r ≠ rSB_PowK → r ≠ rSB_Tmp1 → r ≠ rSB_Tmp2 → r ≠ rSB_Tmp3 → r ≠ rSB_Tmp4 →
          t10.regs r = u.regs r := fun r h1 h2 h3 h4 h5 => by
        simp [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, RAMState.setReg, Function.update_of_ne h1,
          Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h4, Function.update_of_ne h5]
      -- Step B: inside `ifNz rSB_Tmp4`: compute `2^uVal` and emit first bond `(2^uVal, 2^{base + 2}, cPos1)`
      set base := p + 4 * dOff
      have h2u_lt : 2 ^ uVal < 2 ^ B := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by unfold segsNumQubits; omega)) hDB
      obtain ⟨w1, hw1, bw1, hw1_PK, hw1_o, hw1_m, hw1_i, hw1_ou⟩ :=
        progPow2_execIn (rExp := rSB_Tmp2) (rDst := rSB_PowK) (rIdx := rSB_KIdx) (rCond := rSB_KCond) (rTwo := rSB_Two)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
          bt10 (by omega) (by simp [t10, t9, t8, t7, t6, RAMState.setReg, Fin.ext_iff])
          (bitsLen_of_lt (by omega)) h2u_lt
      let w2 := w1.setReg rSB_KLim 4
      have hw2 : (RAMProg.setConst rSB_KLim 4).ExecIn w1 w2 1 B M_mem := execIn_setConst bw1 h4B
      have bw2 : w2.Bounded B M_mem := bw1.setReg h4B
      have hbase2_lt : 2 ^ (base + 2) < 2 ^ B :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by unfold segsNumQubits; omega)) hDB
      have hmul4 : 2 ^ base * 4 = 2 ^ (base + 2) := by rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]
      let w3 := w2.setReg rSB_KLim (2 ^ (base + 2))
      have hw3 : (RAMProg.mul rSB_PowCur rSB_KLim rSB_KLim).ExecIn w2 w3 1 B M_mem := by
        have hPC2 : w2.regs rSB_PowCur = 2 ^ base := by
          simp [w2, RAMState.setReg, Fin.ext_iff, hw1_o rSB_PowCur (by decide) (by decide) (by decide) (by decide),
            ht10_pres rSB_PowCur (by decide) (by decide) (by decide) (by decide) (by decide), uPC]
        have hmul_eq : w2.regs rSB_PowCur * w2.regs rSB_KLim = 2 ^ (base + 2) := by
          rw [hPC2]; simp [w2, RAMState.setReg, hmul4]
        simpa [w3, hmul_eq] using
          execIn_mul (a := rSB_PowCur) (b := rSB_KLim) (dst := rSB_KLim) bw2
            (by rw [hmul_eq]; exact bitsLen_of_lt hbase2_lt)
      have bw3 : w3.Bounded B M_mem := bw2.setReg (bitsLen_of_lt hbase2_lt)
      obtain ⟨w4, hw4, bw4, hw4_p, hw4_o, hw4_b0, hw4_b1, hw4_b2, hw4_ag, hw4_in, hw4_ou⟩ :=
        progEmitBond_execIn (rPtr := rSB_Ptr) (rOne := rSB_One) (rA := rSB_PowK) (rB := rSB_KLim) (rC := rSB_CPos1)
          (ptr := ptr0) (a := 2 ^ uVal) (b := 2 ^ (base + 2)) (c := encInt ((1 : ℤ) * (2 : ℤ) ^ L))
          (by decide) (by decide) (by decide) (by decide) bw3
          (by simp [w3, w2, RAMState.setReg, Fin.ext_iff, hw1_o rSB_Ptr (by decide) (by decide) (by decide) (by decide),
                ht10_pres rSB_Ptr (by decide) (by decide) (by decide) (by decide) (by decide), uPtr])
          (by simp [w3, w2, RAMState.setReg, Fin.ext_iff, hw1_o rSB_One (by decide) (by decide) (by decide) (by decide),
                ht10_pres rSB_One (by decide) (by decide) (by decide) (by decide) (by decide), uO])
          (by simp [w3, w2, RAMState.setReg, Fin.ext_iff, hw1_PK])
          (by simp [w3, RAMState.setReg])
          (by simp [w3, w2, RAMState.setReg, Fin.ext_iff, hw1_o rSB_CPos1 (by decide) (by decide) (by decide) (by decide),
                ht10_pres rSB_CPos1 (by decide) (by decide) (by decide) (by decide) (by decide), uCP])
          (by omega) (by omega)
      -- Step C: `sub rSB_Tmp4 rSB_One rSB_KLim` + inner `forLoop` (`j = 0 .. lenVal - 2`)
      let w5 := w4.setReg rSB_KLim (lenVal - 1)
      have hw5 : (RAMProg.sub rSB_Tmp4 rSB_One rSB_KLim).ExecIn w4 w5 1 B M_mem := by
        have hT4 : w4.regs rSB_Tmp4 = lenVal := by
          rw [hw4_o _ (by decide)]; simp [w3, w2, RAMState.setReg, Fin.ext_iff,
            hw1_o rSB_Tmp4 (by decide) (by decide) (by decide) (by decide), t10]
        have hO4 : w4.regs rSB_One = 1 := by
          rw [hw4_o _ (by decide)]; simp [w3, w2, RAMState.setReg, Fin.ext_iff,
            hw1_o rSB_One (by decide) (by decide) (by decide) (by decide),
            ht10_pres rSB_One (by decide) (by decide) (by decide) (by decide) (by decide), uO]
        simpa [w5, hT4, hO4] using execIn_sub (a := rSB_Tmp4) (b := rSB_One) (dst := rSB_KLim) bw4
      have bw5 : w5.Bounded B M_mem := bw4.setReg (bitsLen_of_lt (by omega))
      have hw5_pres : ∀ r : Fin 24, r ≠ rSB_Ptr → r ≠ rSB_KLim → r ≠ rSB_PowK → r ≠ rSB_KIdx → r ≠ rSB_KCond → r ≠ rSB_Two →
          w5.regs r = t10.regs r := fun r h1 h2 h3 h4 h5 h6 => by
        simp only [w5, RAMState.setReg, Function.update_of_ne h2]
        rw [hw4_o r h1]
        simp only [w3, w2, RAMState.setReg, Function.update_of_ne h2]
        exact hw1_o r h3 h4 h5 h6
      let midBonds : ℕ → List (ℕ × ℕ × ℤ) := fun j =>
        (List.range j).map fun i => (base + 4 * i + 3, base + 4 * (i + 1) + 2, (1 : ℤ))
      let InvIn : ℕ → RAMState 24 → Prop := fun j v =>
        v.Bounded B M_mem ∧
        v.regs rSB_KIdx = j ∧ v.regs rSB_KLim = lenVal - 1 ∧
        v.regs rSB_KCond = (if j < lenVal - 1 then 1 else 0) ∧
        v.regs rSB_Ptr = ptr0 + 3 + 3 * j ∧
        v.regs rSB_PowCur = 2 ^ (base + 4 * j) ∧
        (∀ r : Fin 24, r ≠ rSB_KIdx → r ≠ rSB_KCond → r ≠ rSB_Ptr → r ≠ rSB_PowCur → r ≠ rSB_PowK → r ≠ rSB_Two →
          v.regs r = w5.regs r) ∧
        BondsAt v.mem (ptr0 + 3) L (midBonds j) ∧
        MemAgreeOutside w4.mem v.mem (ptr0 + 3) (ptr0 + 3 + 3 * j) ∧
        v.inp = w4.inp ∧ v.out = w4.out
      have hloopIn := forLoop_execIn rSB_KIdx rSB_KLim rSB_KCond (by decide) (by decide) (by decide)
        (seqList [
          .setConst rSB_PowK 8,
          .mul rSB_PowCur rSB_PowK rSB_PowK,
          .setConst rSB_Two 8,
          .mul rSB_PowK rSB_Two rSB_Two,
          progEmitBond rSB_Ptr rSB_One rSB_PowK rSB_Two rSB_CPos1,
          .setConst rSB_Two 16,
          .mul rSB_PowCur rSB_Two rSB_PowCur
        ]) (lenVal - 1) 12 B M_mem (by omega) (bitsLen_of_lt (by omega)) InvIn
        (fun j hj v hv => by
          obtain ⟨vbd, vI, vLim, vC, vPtr, vPC, vOth, vBnd, vAg, vIn, vOu⟩ := hv
          refine ⟨vbd, vI, vLim, by simp [vC, hj], ?_⟩
          have h3_lt : 2 ^ (base + 4 * j + 3) < 2 ^ B :=
            lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by unfold segsNumQubits; omega)) hDB
          have h6_lt : 2 ^ (base + 4 * (j + 1) + 2) < 2 ^ B :=
            lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by unfold segsNumQubits; omega)) hDB
          have h4_lt : 2 ^ (base + 4 * (j + 1)) < 2 ^ B :=
            lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by unfold segsNumQubits; omega)) hDB
          have hm8 : 2 ^ (base + 4 * j) * 8 = 2 ^ (base + 4 * j + 3) := by
            rw [show 8 = 2 ^ 3 by norm_num, ← pow_add]
          have hm64 : 2 ^ (base + 4 * j + 3) * 8 = 2 ^ (base + 4 * (j + 1) + 2) := by
            rw [show 8 = 2 ^ 3 by norm_num, ← pow_add]; exact congrArg (2 ^ ·) (by omega)
          have hm16 : 2 ^ (base + 4 * j) * 16 = 2 ^ (base + 4 * (j + 1)) := by
            rw [show 16 = 2 ^ 4 by norm_num, ← pow_add]; exact congrArg (2 ^ ·) (by omega)
          let a1 := v.setReg rSB_PowK 8
          let a2 := a1.setReg rSB_PowK (2 ^ (base + 4 * j + 3))
          let a3 := a2.setReg rSB_Two 8
          let a4 := a3.setReg rSB_Two (2 ^ (base + 4 * (j + 1) + 2))
          have ha1 : (RAMProg.setConst rSB_PowK 8).ExecIn v a1 1 B M_mem := execIn_setConst vbd h8B
          have ba1 : a1.Bounded B M_mem := vbd.setReg h8B
          have ha2 : (RAMProg.mul rSB_PowCur rSB_PowK rSB_PowK).ExecIn a1 a2 1 B M_mem := by
            simpa [a2, a1, RAMState.setReg, Fin.ext_iff, vPC, hm8] using
              execIn_mul (a := rSB_PowCur) (b := rSB_PowK) (dst := rSB_PowK) ba1
                (by simp [a1, RAMState.setReg, Fin.ext_iff, vPC, hm8]; exact bitsLen_of_lt h3_lt)
          have ba2 : a2.Bounded B M_mem := ba1.setReg (bitsLen_of_lt h3_lt)
          have ha3 : (RAMProg.setConst rSB_Two 8).ExecIn a2 a3 1 B M_mem := execIn_setConst ba2 h8B
          have ba3 : a3.Bounded B M_mem := ba2.setReg h8B
          have ha4 : (RAMProg.mul rSB_PowK rSB_Two rSB_Two).ExecIn a3 a4 1 B M_mem := by
            simpa [a4, a3, a2, RAMState.setReg, Fin.ext_iff, hm64] using
              execIn_mul (a := rSB_PowK) (b := rSB_Two) (dst := rSB_Two) ba3
                (by simp [a3, a2, RAMState.setReg, Fin.ext_iff, hm64]; exact bitsLen_of_lt h6_lt)
          have ba4 : a4.Bounded B M_mem := ba3.setReg (bitsLen_of_lt h6_lt)
          have hvO : v.regs rSB_One = 1 := by
            rw [vOth _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hw5_pres _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                ht10_pres _ (by decide) (by decide) (by decide) (by decide) (by decide), uO]
          have hvCP : v.regs rSB_CPos1 = encInt ((1 : ℤ) * (2 : ℤ) ^ L) := by
            rw [vOth _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hw5_pres _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                ht10_pres _ (by decide) (by decide) (by decide) (by decide) (by decide), uCP]
          obtain ⟨a5, ha5, ba5, ha5_p, ha5_o, ha5_b0, ha5_b1, ha5_b2, ha5_ag, ha5_in, ha5_ou⟩ :=
            progEmitBond_execIn (rPtr := rSB_Ptr) (rOne := rSB_One) (rA := rSB_PowK) (rB := rSB_Two) (rC := rSB_CPos1)
              (ptr := ptr0 + 3 + 3 * j) (a := 2 ^ (base + 4 * j + 3)) (b := 2 ^ (base + 4 * (j + 1) + 2))
              (c := encInt ((1 : ℤ) * (2 : ℤ) ^ L))
              (by decide) (by decide) (by decide) (by decide) ba4
              (by simp [a4, a3, a2, a1, RAMState.setReg, Fin.ext_iff, vPtr])
              (by simp [a4, a3, a2, a1, RAMState.setReg, Fin.ext_iff, hvO])
              (by simp [a4, a3, a2, RAMState.setReg, Fin.ext_iff])
              (by simp [a4, RAMState.setReg])
              (by simp [a4, a3, a2, a1, RAMState.setReg, Fin.ext_iff, hvCP])
              (by omega) (by omega)
          let a6 := a5.setReg rSB_Two 16
          have ha6 : (RAMProg.setConst rSB_Two 16).ExecIn a5 a6 1 B M_mem := execIn_setConst ba5 h16B
          have ba6 : a6.Bounded B M_mem := ba5.setReg h16B
          let a7 := a6.setReg rSB_PowCur (2 ^ (base + 4 * (j + 1)))
          have ha7 : (RAMProg.mul rSB_PowCur rSB_Two rSB_PowCur).ExecIn a6 a7 1 B M_mem := by
            have hPC6 : a6.regs rSB_PowCur = 2 ^ (base + 4 * j) := by
              simp [a6, RAMState.setReg, Fin.ext_iff, ha5_o rSB_PowCur (by decide), a4, a3, a2, a1, vPC]
            have hmul_eq : a6.regs rSB_PowCur * a6.regs rSB_Two = 2 ^ (base + 4 * (j + 1)) := by
              rw [hPC6]; simp [a6, RAMState.setReg, hm16]
            simpa [a7, hmul_eq] using
              execIn_mul (a := rSB_PowCur) (b := rSB_Two) (dst := rSB_PowCur) ba6
                (by rw [hmul_eq]; exact bitsLen_of_lt h4_lt)
          have ba7 : a7.Bounded B M_mem := ba6.setReg (bitsLen_of_lt h4_lt)
          have hBnd_j1 : BondsAt a7.mem (ptr0 + 3) L (midBonds (j + 1)) := by
            have hsp : midBonds (j + 1) = midBonds j ++ [(base + 4 * j + 3, base + 4 * (j + 1) + 2, (1 : ℤ))] := by
              dsimp only [midBonds]; rw [List.range_succ, List.map_append]; simp
            rw [hsp]
            refine bondsAt_append (bondsAt_of_agree vBnd fun addr h1 h2 => ?_) ?_
            · have hlen : (midBonds j).length = j := by simp [midBonds]
              rw [hlen] at h2; exact ha5_ag addr (Or.inl (by omega))
            · have hlen : (midBonds j).length = j := by simp [midBonds]
              rw [hlen]; intro r hr; simp at hr; subst hr
              exact ⟨by simpa [a7, a6] using ha5_b0, by simpa [a7, a6] using ha5_b1, by simpa [a7, a6] using ha5_b2⟩
          have hAg_j1 : MemAgreeOutside w4.mem a7.mem (ptr0 + 3) (ptr0 + 3 + 3 * (j + 1)) := by
            intro addr haddr; change memRead a5.mem addr = memRead w4.mem addr
            rw [ha5_ag addr (by omega)]; exact vAg addr (by omega)
          have hj1B : (bitsOfNat (j + 1)).length ≤ B := bitsLen_of_lt (by omega)
          have hiteJ : (bitsOfNat (if j + 1 < lenVal - 1 then 1 else 0)).length ≤ B := by
            split_ifs <;> exact bitsLen_of_lt (by omega)
          have ha7_oth : ∀ r : Fin 24, r ≠ rSB_KIdx → r ≠ rSB_KCond → r ≠ rSB_Ptr → r ≠ rSB_PowCur → r ≠ rSB_PowK → r ≠ rSB_Two →
              a7.regs r = w5.regs r := fun r h1 h2 h3 h4 h5 h6 => by
            simp only [a7, a6, RAMState.setReg, Function.update_of_ne h4, Function.update_of_ne h6]
            rw [ha5_o r h3]
            simp only [a4, a3, a2, a1, RAMState.setReg, Function.update_of_ne h6, Function.update_of_ne h5]
            exact vOth r h1 h2 h3 h4 h5 h6
          refine ⟨a7, (ha1.seq (ha2.seq (ha3.seq (ha4.seq (ha5.seq (ha6.seq ha7)))))).mono (by omega) le_rfl le_rfl,
            ba7,
            by simp [a7, a6, RAMState.setReg, Fin.ext_iff, ha5_o rSB_KIdx (by decide), a4, a3, a2, a1, vI],
            by rw [ha7_oth rSB_KLim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [w5, RAMState.setReg], ?_⟩
          exact ⟨((ba7.setReg h1B).setReg hj1B).setReg hiteJ,
            by simp [RAMState.setReg, Fin.ext_iff],
            by simp [RAMState.setReg, Fin.ext_iff, ha7_oth rSB_KLim (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w5],
            by simp [RAMState.setReg],
            by simp [a7, a6, RAMState.setReg, Fin.ext_iff, ha5_p]; omega,
            by simp [a7, RAMState.setReg, Fin.ext_iff],
            fun r h1 h2 h3 h4 h5 h6 => by
              simp only [RAMState.setReg, Function.update_of_ne h2, Function.update_of_ne h1]
              exact ha7_oth r h1 h2 h3 h4 h5 h6,
            hBnd_j1, hAg_j1,
            by change a5.inp = w4.inp; rw [ha5_in]; exact vIn,
            by change a5.out = w4.out; rw [ha5_ou]; exact vOu⟩)
        (fun v hv => ⟨hv.1, by simp [hv.2.2.2.1]⟩)
        bw5 (by simp [w5, RAMState.setReg])
        (by
          have hite0 : (bitsOfNat (if 0 < lenVal - 1 then 1 else 0)).length ≤ B := by
            split_ifs <;> exact bitsLen_of_lt (by omega)
          have hPC5 : w5.regs rSB_PowCur = 2 ^ base := by
            rw [hw5_pres rSB_PowCur (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                ht10_pres rSB_PowCur (by decide) (by decide) (by decide) (by decide) (by decide), uPC]
          exact ⟨(bw5.setReg h0B).setReg hite0,
            by simp [RAMState.setReg, Fin.ext_iff],
            by simp [w5, RAMState.setReg, Fin.ext_iff],
            by simp [RAMState.setReg],
            by simp [w5, RAMState.setReg, Fin.ext_iff, hw4_p],
            by simp [RAMState.setReg, Fin.ext_iff, hPC5],
            fun r h1 h2 _ _ _ _ => by simp [RAMState.setReg, Function.update_of_ne h2, Function.update_of_ne h1],
            fun idx hidx => by simp [midBonds] at hidx,
            fun addr _ => rfl, rfl, rfl⟩)
      obtain ⟨w6, ⟨bw6, _, _, _, hw6_p, hw6_PC, hw6_oth, hw6_bnd, hw6_ag, hw6_in, hw6_ou⟩, hw6_ex⟩ := hloopIn
      -- Step D: `ifNz rSB_Tmp1 .skip (emit final bond for .full)` -> `w7`
      have hw6_T1 : w6.regs rSB_Tmp1 = kindVal := by
        rw [hw6_oth _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hw5_pres _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp [t10, t9, t8, t7, t6, t5, t4, RAMState.setReg, Fin.ext_iff]
      have hw6_T3 : w6.regs rSB_Tmp3 = vVal := by
        rw [hw6_oth _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hw5_pres _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp [t10, t9, t8, RAMState.setReg, Fin.ext_iff]
      have hw6_O : w6.regs rSB_One = 1 := by
        rw [hw6_oth _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hw5_pres _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            ht10_pres _ (by decide) (by decide) (by decide) (by decide) (by decide), uO]
      have hw6_CP : w6.regs rSB_CPos1 = encInt ((1 : ℤ) * (2 : ℤ) ^ L) := by
        rw [hw6_oth _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hw5_pres _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            ht10_pres _ (by decide) (by decide) (by decide) (by decide) (by decide), uCP]
      have hStepD : ∃ w7 : RAMState 24,
          (RAMProg.ifNz rSB_Tmp1 .skip (seqList [
            progPow2 rSB_Tmp3 rSB_PowK rSB_KIdx rSB_KCond rSB_Two,
            .setConst rSB_KLim 8,
            .mul rSB_PowCur rSB_KLim rSB_KLim,
            progEmitBond rSB_Ptr rSB_One rSB_KLim rSB_PowK rSB_CPos1
          ])).ExecIn w6 w7 (5 * p + 15) B M_mem ∧
          w7.Bounded B M_mem ∧
          w7.regs rSB_Ptr = ptr0 + 3 * (lenVal + (if kindVal = 0 then 1 else 0)) ∧
          w7.regs rSB_PowCur = 2 ^ (base + 4 * (lenVal - 1)) ∧
          (∀ r : Fin 24, r ≠ rSB_KIdx → r ≠ rSB_KLim → r ≠ rSB_KCond → r ≠ rSB_Ptr → r ≠ rSB_PowK → r ≠ rSB_Two →
            w7.regs r = w6.regs r) ∧
          BondsAt w7.mem ptr0 L ((segConnBonds p dOff seg).map fun e => (e.1, e.2, (1 : ℤ))) ∧
          MemAgreeOutside u.mem w7.mem ptr0 (ptr0 + 3 * (lenVal + (if kindVal = 0 then 1 else 0))) ∧
          w7.inp = u.inp ∧ w7.out = u.out := by
        -- First combine `(uVal, base+2)` + `midBonds (lenVal - 1)` on `w6.mem`:
        have hhalf_bnd : BondsAt w6.mem ptr0 L
            ([(uVal, base + 2, (1 : ℤ))] ++ midBonds (lenVal - 1)) := by
          refine bondsAt_append ?_ (by simpa using hw6_bnd)
          intro r hr; simp at hr; subst hr
          simp only [Nat.mul_zero, Nat.add_zero]
          refine ⟨?_, ?_, ?_⟩
          · rw [hw6_ag ptr0 (Or.inl (by omega))]; exact hw4_b0
          · rw [hw6_ag (ptr0 + 1) (Or.inl (by omega))]; exact hw4_b1
          · rw [hw6_ag (ptr0 + 2) (Or.inl (by omega))]; exact hw4_b2
        have hw6_ag_u : MemAgreeOutside u.mem w6.mem ptr0 (ptr0 + 3 * lenVal) := by
          intro addr haddr
          rw [hw6_ag addr (by omega), hw4_ag addr (by omega)]
          change memRead w1.mem addr = memRead u.mem addr
          rw [hw1_m]; rfl
        have hw6_in_u : w6.inp = u.inp := by rw [hw6_in, hw4_in]; change w1.inp = u.inp; rw [hw1_i]; rfl
        have hw6_ou_u : w6.out = u.out := by rw [hw6_ou, hw4_ou]; change w1.out = u.out; rw [hw1_ou]; rfl
        cases hcase : seg with
        | half u0 l0 =>
          have hk1 : kindVal = 1 := by dsimp only [kindVal]; rw [hcase]; rfl
          have hif : (RAMProg.ifNz rSB_Tmp1 .skip (seqList [
              progPow2 rSB_Tmp3 rSB_PowK rSB_KIdx rSB_KCond rSB_Two,
              .setConst rSB_KLim 8,
              .mul rSB_PowCur rSB_KLim rSB_KLim,
              progEmitBond rSB_Ptr rSB_One rSB_KLim rSB_PowK rSB_CPos1])).ExecIn w6 w6 (5 * p + 15) B M_mem :=
            (execIn_ifNz_true (by rw [hw6_T1, hk1]; omega) (execIn_skip bw6)).mono (by omega) le_rfl le_rfl
          have hmap_eq : (segConnBonds p dOff (WireSeg.half u0 l0)).map (fun e => (e.1, e.2, (1 : ℤ))) =
              [(uVal, base + 2, (1 : ℤ))] ++ midBonds (lenVal - 1) := by
            have hu0 : uVal = u0 := by dsimp only [uVal]; rw [hcase]; rfl
            have hl : lenVal = l0 := by dsimp only [lenVal]; rw [hcase]; rfl
            have hl0 : l0 ≠ 0 := by omega
            rw [hu0, hl]
            simp [segConnBonds, halfWireConnBonds, hl0, midBonds, base, List.map_map, Function.comp_def]
          refine ⟨w6, hif, bw6, by rw [hw6_p, hk1]; simp; omega, hw6_PC,
            fun _ _ _ _ _ _ _ => rfl, by rw [hmap_eq]; exact hhalf_bnd,
            by rw [hk1]; simpa using hw6_ag_u, hw6_in_u, hw6_ou_u⟩
        | full u0 v0 l0 =>
          have hk0 : kindVal = 0 := by dsimp only [kindVal]; rw [hcase]; rfl
          have hv0_lt : vVal < p := hv_lt_p hk0
          have h2v_lt : 2 ^ vVal < 2 ^ B :=
            lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by unfold segsNumQubits; omega)) hDB
          obtain ⟨z1, hz1, bz1, hz1_PK, hz1_o, hz1_m, hz1_i, hz1_ou⟩ :=
            progPow2_execIn (rExp := rSB_Tmp3) (rDst := rSB_PowK) (rIdx := rSB_KIdx) (rCond := rSB_KCond) (rTwo := rSB_Two)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)
              bw6 (by omega) hw6_T3 (bitsLen_of_lt (by omega)) h2v_lt
          let z2 := z1.setReg rSB_KLim 8
          have hz2 : (RAMProg.setConst rSB_KLim 8).ExecIn z1 z2 1 B M_mem := execIn_setConst bz1 h8B
          have bz2 : z2.Bounded B M_mem := bz1.setReg h8B
          have h3_lt : 2 ^ (base + 4 * (lenVal - 1) + 3) < 2 ^ B :=
            lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by unfold segsNumQubits; omega)) hDB
          have hm8 : 2 ^ (base + 4 * (lenVal - 1)) * 8 = 2 ^ (base + 4 * (lenVal - 1) + 3) := by
            rw [show 8 = 2 ^ 3 by norm_num, ← pow_add]
          let z3 := z2.setReg rSB_KLim (2 ^ (base + 4 * (lenVal - 1) + 3))
          have hz3 : (RAMProg.mul rSB_PowCur rSB_KLim rSB_KLim).ExecIn z2 z3 1 B M_mem := by
            have hPC2 : z2.regs rSB_PowCur = 2 ^ (base + 4 * (lenVal - 1)) := by
              simp [z2, RAMState.setReg, Fin.ext_iff, hz1_o rSB_PowCur (by decide) (by decide) (by decide) (by decide), hw6_PC]
            have hmul_eq : z2.regs rSB_PowCur * z2.regs rSB_KLim = 2 ^ (base + 4 * (lenVal - 1) + 3) := by
              rw [hPC2]; simp [z2, RAMState.setReg, hm8]
            simpa [z3, hmul_eq] using
              execIn_mul (a := rSB_PowCur) (b := rSB_KLim) (dst := rSB_KLim) bz2
                (by rw [hmul_eq]; exact bitsLen_of_lt h3_lt)
          have bz3 : z3.Bounded B M_mem := bz2.setReg (bitsLen_of_lt h3_lt)
          obtain ⟨z4, hz4, bz4, hz4_p, hz4_o, hz4_b0, hz4_b1, hz4_b2, hz4_ag, hz4_in, hz4_ou⟩ :=
            progEmitBond_execIn (rPtr := rSB_Ptr) (rOne := rSB_One) (rA := rSB_KLim) (rB := rSB_PowK) (rC := rSB_CPos1)
              (ptr := ptr0 + 3 * lenVal) (a := 2 ^ (base + 4 * (lenVal - 1) + 3)) (b := 2 ^ vVal)
              (c := encInt ((1 : ℤ) * (2 : ℤ) ^ L))
              (by decide) (by decide) (by decide) (by decide) bz3
              (by simp [z3, z2, RAMState.setReg, Fin.ext_iff, hz1_o rSB_Ptr (by decide) (by decide) (by decide) (by decide), hw6_p]; omega)
              (by simp [z3, z2, RAMState.setReg, Fin.ext_iff, hz1_o rSB_One (by decide) (by decide) (by decide) (by decide), hw6_O])
              (by simp [z3, RAMState.setReg])
              (by simp [z3, z2, RAMState.setReg, Fin.ext_iff, hz1_PK])
              (by simp [z3, z2, RAMState.setReg, Fin.ext_iff, hz1_o rSB_CPos1 (by decide) (by decide) (by decide) (by decide), hw6_CP])
              (by rw [hk0] at hptr_end_le; simp at hptr_end_le; omega)
              (by rw [hk0] at hptr_end_le; simp at hptr_end_le; omega)
          have hif : (RAMProg.ifNz rSB_Tmp1 .skip (seqList [
              progPow2 rSB_Tmp3 rSB_PowK rSB_KIdx rSB_KCond rSB_Two,
              .setConst rSB_KLim 8,
              .mul rSB_PowCur rSB_KLim rSB_KLim,
              progEmitBond rSB_Ptr rSB_One rSB_KLim rSB_PowK rSB_CPos1])).ExecIn w6 z4 (5 * p + 15) B M_mem :=
            (execIn_ifNz_false (by rw [hw6_T1, hk0]) (hz1.seq (hz2.seq (hz3.seq hz4)))).mono (by omega) le_rfl le_rfl
          have hmap_eq : (segConnBonds p dOff (WireSeg.full u0 v0 l0)).map (fun e => (e.1, e.2, (1 : ℤ))) =
              ([(uVal, base + 2, (1 : ℤ))] ++ midBonds (lenVal - 1)) ++ [(base + 4 * (lenVal - 1) + 3, vVal, (1 : ℤ))] := by
            have hu0 : uVal = u0 := by dsimp only [uVal]; rw [hcase]; rfl
            have hv0 : vVal = v0 := by dsimp only [vVal]; rw [hcase]; rfl
            have hl : lenVal = l0 := by dsimp only [lenVal]; rw [hcase]; rfl
            have hl0 : l0 ≠ 0 := by omega
            rw [hu0, hv0, hl]
            simp [segConnBonds, wireConnBonds, hl0, midBonds, base, List.map_map, Function.comp_def]
          have hfull_bnd : BondsAt z4.mem ptr0 L
              (([(uVal, base + 2, (1 : ℤ))] ++ midBonds (lenVal - 1)) ++ [(base + 4 * (lenVal - 1) + 3, vVal, (1 : ℤ))]) := by
            refine bondsAt_append (bondsAt_of_agree hhalf_bnd fun addr h1 h2 => ?_) ?_
            · have hlen : ([(uVal, base + 2, (1 : ℤ))] ++ midBonds (lenVal - 1)).length = lenVal := by
                simp [midBonds]; omega
              rw [hlen] at h2; rw [hz4_ag addr (Or.inl (by omega))]; change memRead z1.mem addr = _; rw [hz1_m]
            · have hlen : ([(uVal, base + 2, (1 : ℤ))] ++ midBonds (lenVal - 1)).length = lenVal := by
                simp [midBonds]; omega
              rw [hlen]; intro r hr; simp at hr; subst hr
              exact ⟨by simpa using hz4_b0, by simpa using hz4_b1, by simpa using hz4_b2⟩
          refine ⟨z4, hif, bz4, by rw [hz4_p, hk0]; simp; omega,
            by rw [hz4_o rSB_PowCur (by decide)]; simp [z3, z2, RAMState.setReg, Fin.ext_iff, hz1_o rSB_PowCur (by decide) (by decide) (by decide) (by decide), hw6_PC],
            fun r h1 h2 h3 h4 h5 h6 => by
              rw [hz4_o r h4]; simp only [z3, z2, RAMState.setReg, Function.update_of_ne h2]
              exact hz1_o r h5 h1 h3 h6,
            by rw [hmap_eq]; exact hfull_bnd,
            fun addr haddr => by
              rw [hk0] at haddr; simp at haddr
              rw [hz4_ag addr (by omega)]
              change memRead z1.mem addr = memRead u.mem addr
              rw [hz1_m, hw6_ag_u addr (by omega)],
            by rw [hz4_in]; change z1.inp = u.inp; rw [hz1_i, hw6_in_u],
            by rw [hz4_ou]; change z1.out = u.out; rw [hz1_ou, hw6_ou_u]⟩
      obtain ⟨w7, hw7_ex, bw7, hw7_p, hw7_PC, hw7_oth, hw7_bnd, hw7_ag, hw7_in, hw7_ou⟩ := hStepD
      -- Step E: `setConst rSB_Two 16; mul rSB_PowCur rSB_Two rSB_PowCur` -> `w9`
      let w8 := w7.setReg rSB_Two 16
      have hw8 : (RAMProg.setConst rSB_Two 16).ExecIn w7 w8 1 B M_mem := execIn_setConst bw7 h16B
      have bw8 : w8.Bounded B M_mem := bw7.setReg h16B
      have hnextPC_lt : 2 ^ (p + 4 * (dOff + lenVal)) < 2 ^ B :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by unfold segsNumQubits; omega)) hDB
      have hm16_end : 2 ^ (base + 4 * (lenVal - 1)) * 16 = 2 ^ (p + 4 * (dOff + lenVal)) := by
        rw [show 16 = 2 ^ 4 by norm_num, ← pow_add]; congr 1; dsimp only [base]; omega
      let w9 := w8.setReg rSB_PowCur (2 ^ (p + 4 * (dOff + lenVal)))
      have hw9 : (RAMProg.mul rSB_PowCur rSB_Two rSB_PowCur).ExecIn w8 w9 1 B M_mem := by
        have hPC8 : w8.regs rSB_PowCur = 2 ^ (base + 4 * (lenVal - 1)) := by
          simp [w8, RAMState.setReg, Fin.ext_iff, hw7_PC]
        have hmul_eq : w8.regs rSB_PowCur * w8.regs rSB_Two = 2 ^ (p + 4 * (dOff + lenVal)) := by
          rw [hPC8]; simp [w8, RAMState.setReg, hm16_end]
        simpa [w9, hmul_eq] using
          execIn_mul (a := rSB_PowCur) (b := rSB_Two) (dst := rSB_PowCur) bw8
            (by rw [hmul_eq]; exact bitsLen_of_lt hnextPC_lt)
      have bw9 : w9.Bounded B M_mem := bw8.setReg (bitsLen_of_lt hnextPC_lt)
      -- Assemble `ifNz rSB_Tmp4` and full outer-loop body:
      have hT4_10 : t10.regs rSB_Tmp4 ≠ 0 := by simp [t10, RAMState.setReg]; omega
      have hif4 := execIn_ifNz_true (els := .skip) hT4_10
        (hw1.seq (hw2.seq (hw3.seq (hw4.seq (hw5.seq (hw6_ex.seq (hw7_ex.seq (hw8.seq hw9))))))))
      have hstep_le : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
          ((2 + (uVal * (1 + 4) + 3) + (1 + (1 + (6 + (1 + (((lenVal - 1) * (12 + 4) + 3) +
            ((5 * p + 15) + (1 + 1)))))))) + 1)))))))))) ≤ bodySteps :=
        sb_stage3_step_le uVal p lenVal M_d (Nat.le_of_lt hu_lt_p)
          (Nat.le_trans (Nat.le_add_left lenVal dOff) hdOff_len_le)
      have hbody_ex : (seqList [
          .setConst rSB_PowK 4, .mul rSB_Idx rSB_PowK rSB_PowK, .add rSB_BaseSegs rSB_PowK rSB_PowK,
          .loadArr rSB_PowK rSB_Tmp1, .add rSB_PowK rSB_One rSB_PowK,
          .loadArr rSB_PowK rSB_Tmp2, .add rSB_PowK rSB_One rSB_PowK,
          .loadArr rSB_PowK rSB_Tmp3, .add rSB_PowK rSB_One rSB_PowK,
          .loadArr rSB_PowK rSB_Tmp4,
          .ifNz rSB_Tmp4 (seqList [
            progPow2 rSB_Tmp2 rSB_PowK rSB_KIdx rSB_KCond rSB_Two,
            .setConst rSB_KLim 4, .mul rSB_PowCur rSB_KLim rSB_KLim,
            progEmitBond rSB_Ptr rSB_One rSB_PowK rSB_KLim rSB_CPos1,
            .sub rSB_Tmp4 rSB_One rSB_KLim,
            forLoop rSB_KIdx rSB_KLim rSB_KCond (seqList [
              .setConst rSB_PowK 8, .mul rSB_PowCur rSB_PowK rSB_PowK,
              .setConst rSB_Two 8, .mul rSB_PowK rSB_Two rSB_Two,
              progEmitBond rSB_Ptr rSB_One rSB_PowK rSB_Two rSB_CPos1,
              .setConst rSB_Two 16, .mul rSB_PowCur rSB_Two rSB_PowCur
            ]),
            .ifNz rSB_Tmp1 .skip (seqList [
              progPow2 rSB_Tmp3 rSB_PowK rSB_KIdx rSB_KCond rSB_Two,
              .setConst rSB_KLim 8, .mul rSB_PowCur rSB_KLim rSB_KLim,
              progEmitBond rSB_Ptr rSB_One rSB_KLim rSB_PowK rSB_CPos1
            ]),
            .setConst rSB_Two 16, .mul rSB_PowCur rSB_Two rSB_PowCur
          ]) .skip]).ExecIn u w9 bodySteps B M_mem :=
        (ht1.seq (ht2.seq (ht3.seq (ht4.seq (ht5.seq (ht6.seq (ht7.seq (ht8.seq (ht9.seq (ht10.seq hif4)))))))))).mono
          hstep_le le_rfl le_rfl
      have hw9_pres : ∀ r : Fin 24, r ∈ [rSB_Idx, rSB_NumSegs, rSB_P, rSB_BaseSegs, rSB_BaseBonds,
          rSB_CPos1, rSB_One, rSB_OutM, rSB_OutD] → w9.regs r = u.regs r := by
        intro r hr
        have hne : r ≠ rSB_PowCur ∧ r ≠ rSB_Two ∧ r ≠ rSB_KIdx ∧ r ≠ rSB_KLim ∧ r ≠ rSB_KCond ∧
            r ≠ rSB_Ptr ∧ r ≠ rSB_PowK ∧ r ≠ rSB_Tmp1 ∧ r ≠ rSB_Tmp2 ∧ r ≠ rSB_Tmp3 ∧ r ≠ rSB_Tmp4 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        simp only [w9, w8, RAMState.setReg, Function.update_of_ne hne.1, Function.update_of_ne hne.2.1]
        rw [hw7_oth r hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.1,
            hw6_oth r hne.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.1 hne.2.2.2.2.2.2.1 hne.2.1,
            hw5_pres r hne.2.2.2.2.2.1 hne.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.1 hne.2.2.2.2.1 hne.2.1,
            ht10_pres r hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.1
              hne.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2]
      have hlen_succ : (prefBonds (k + 1)).length = (prefBonds k).length + (lenVal + (if kindVal = 0 then 1 else 0)) := by
        simp only [hconn_succ, List.length_append, List.length_map, hseg_conn_len]
      have hBnd_succ : BondsAt w9.mem (baseBonds + 15 * M_d) L (prefBonds (k + 1)) := by
        rw [hconn_succ]
        refine bondsAt_append (bondsAt_of_agree uBnd fun addr h1 h2 => ?_) ?_
        · exact hw7_ag addr (Or.inl h2)
        · simpa only [ptr0, w9, w8, RAMState.setReg] using hw7_bnd
      have hAg_succ : MemAgreeOutside s.mem w9.mem (baseBonds + 15 * M_d)
          (baseBonds + 15 * M_d + 3 * (prefBonds (k + 1)).length) := by
        intro addr haddr
        rw [hlen_succ] at haddr
        have h1 : addr < ptr0 ∨ ptr0 + 3 * (lenVal + (if kindVal = 0 then 1 else 0)) ≤ addr := by
          rcases haddr with hlt | hge
          · exact Or.inl (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _))
          · exact Or.inr (by dsimp only [ptr0]; rw [Nat.add_assoc, ← Nat.mul_add]; exact hge)
        have h2 : addr < baseBonds + 15 * M_d ∨ baseBonds + 15 * M_d + 3 * (prefBonds k).length ≤ addr := by
          rcases haddr with hlt | hge
          · exact Or.inl hlt
          · exact Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (Nat.le_add_right _ _)) _) hge)
        change memRead w7.mem addr = memRead s.mem addr
        rw [hw7_ag addr h1, uAg addr h2]
      have hk1B : (bitsOfNat (k + 1)).length ≤ B :=
        le_trans (bitsOfNat_length_mono hk) hNS_B
      have hiteK : (bitsOfNat (if k + 1 < segs.length then 1 else 0)).length ≤ B := by
        split_ifs
        · exact h1B
        · exact h0B
      refine ⟨w9, hbody_ex, bw9,
        by rw [hw9_pres rSB_Idx (by simp), uI],
        by rw [hw9_pres rSB_NumSegs (by simp), uNS], ?_⟩
      exact ⟨((bw9.setReg h1B).setReg hk1B).setReg hiteK,
        by simp [RAMState.setReg, Fin.ext_iff],
        by simp [RAMState.setReg, Fin.ext_iff, hw9_pres rSB_NumSegs (by simp), uNS],
        by simp [RAMState.setReg],
        by simp [RAMState.setReg, Fin.ext_iff, hw9_pres rSB_P (by simp), uP],
        by simp [RAMState.setReg, Fin.ext_iff, hw9_pres rSB_BaseSegs (by simp), uBS],
        by simp [RAMState.setReg, Fin.ext_iff, hw9_pres rSB_BaseBonds (by simp), uBB],
        by simp [RAMState.setReg, Fin.ext_iff, hw9_pres rSB_CPos1 (by simp), uCP],
        by simp [RAMState.setReg, Fin.ext_iff, hw9_pres rSB_One (by simp), uO],
        by simp [RAMState.setReg, Fin.ext_iff, hw9_pres rSB_OutM (by simp), uM],
        by simp [RAMState.setReg, Fin.ext_iff, hw9_pres rSB_OutD (by simp), uD],
        by simp [w9, w8, RAMState.setReg, Fin.ext_iff, hw7_p, hlen_succ, ptr0, Nat.mul_add, Nat.add_assoc],
        by simp [w9, RAMState.setReg, Fin.ext_iff, hdiam_succ],
        hBnd_succ, hAg_succ, hw7_in.trans uIn, hw7_ou.trans uOu⟩)
    (fun u hu => ⟨hu.1, by simp [hu.2.2.2.1]⟩)
    bs2 (by simp [s2, s1, RAMState.setReg, Fin.ext_iff, hNS])
    (by
      have hite0 : (bitsOfNat (if 0 < segs.length then 1 else 0)).length ≤ B := by
        split_ifs <;> exact bitsLen_of_lt (by omega)
      have hp0 : (prefBonds 0).length = 0 := by simp [prefBonds, segsAllConnBonds, segOffset, segOffset.go]
      exact ⟨(bs2.setReg h0B).setReg hite0,
        by simp [RAMState.setReg, Fin.ext_iff],
        by simp [s2, s1, RAMState.setReg, Fin.ext_iff, hNS],
        by simp [RAMState.setReg],
        by simp [s2, s1, RAMState.setReg, Fin.ext_iff, hP],
        by simp [s2, s1, RAMState.setReg, Fin.ext_iff, hBS],
        by simp [s2, s1, RAMState.setReg, Fin.ext_iff, hBB],
        by simp [s2, s1, RAMState.setReg, Fin.ext_iff, hCP],
        by simp [s2, s1, RAMState.setReg, Fin.ext_iff, hOne],
        by simp [s2, s1, RAMState.setReg, Fin.ext_iff, hM]; rfl,
        by simp [s2, s1, RAMState.setReg, Fin.ext_iff, hD],
        by simp [s2, s1, RAMState.setReg, Fin.ext_iff, hPtr, hp0]; rfl,
        by simp [s2, s1, RAMState.setReg, Fin.ext_iff, segsTotalDiamonds],
        fun idx hidx => by simp [prefBonds, segsAllConnBonds, segOffset, segOffset.go] at hidx,
        fun addr _ => rfl, rfl, rfl⟩)
  obtain ⟨s3, ⟨bs3, _, _, _, _, _, hs3_BB, _, _, hs3_M, hs3_D, hs3_Ptr, _, hs3_bnd, hs3_ag, hs3_in, hs3_ou⟩, hs3⟩ := hloop
  have hpref_full : prefBonds segs.length = (segsAllConnBonds p segs).map fun e => (e.1, e.2, (1 : ℤ)) := by
    simp [prefBonds]
  rw [hpref_full] at hs3_Ptr hs3_bnd hs3_ag
  have hptr_eq : s3.regs rSB_Ptr = baseBonds + 3 * (segsCompBonds p segs).length := by
    rw [hs3_Ptr, hcomp_len, List.length_map]; omega
  -- Final 3 instructions: `sub rSB_Ptr rSB_BaseBonds rSB_OutNumBonds; setConst rSB_Tmp1 3; div ...`
  let s4 := s3.setReg rSB_OutNumBonds (3 * (segsCompBonds p segs).length)
  have hs4 : (RAMProg.sub rSB_Ptr rSB_BaseBonds rSB_OutNumBonds).ExecIn s3 s4 1 B M_mem := by
    have hsub : baseBonds + 3 * (segsCompBonds p segs).length - baseBonds = 3 * (segsCompBonds p segs).length := by omega
    simpa [s4, hptr_eq, hs3_BB, hsub] using
      execIn_sub (a := rSB_Ptr) (b := rSB_BaseBonds) (dst := rSB_OutNumBonds) bs3
  have bs4 : s4.Bounded B M_mem := bs3.setReg (bitsLen_of_lt (by omega))
  let s5 := s4.setReg rSB_Tmp1 3
  have hs5 : (RAMProg.setConst rSB_Tmp1 3).ExecIn s4 s5 1 B M_mem := execIn_setConst bs4 h3B
  have bs5 : s5.Bounded B M_mem := bs4.setReg h3B
  let s6 := s5.setReg rSB_OutNumBonds (segsCompBonds p segs).length
  have hs6 : (RAMProg.div rSB_OutNumBonds rSB_Tmp1 rSB_OutNumBonds).ExecIn s5 s6 1 B M_mem := by
    have hdiv : 3 * (segsCompBonds p segs).length / 3 = (segsCompBonds p segs).length := by omega
    simpa [s6, s5, s4, RAMState.setReg, Fin.ext_iff, hdiv] using
      execIn_div (a := rSB_OutNumBonds) (b := rSB_Tmp1) (dst := rSB_OutNumBonds) bs5
  have bs6 : s6.Bounded B M_mem := bs5.setReg (bitsLen_of_lt (by omega))
  have hfull_bnd : BondsAt s6.mem baseBonds L (segsCompBonds p segs) := by
    unfold segsCompBonds
    refine bondsAt_append (bondsAt_of_agree hDiam fun addr h1 h2 => ?_) ?_
    · rw [chainDiamondBonds_length] at h2; exact hs3_ag addr (Or.inl (by omega))
    · rw [chainDiamondBonds_length, show 3 * (5 * M_d) = 15 * M_d by omega]; exact hs3_bnd
  have hag_full : MemAgreeOutside s.mem s6.mem (baseBonds + 15 * M_d) (baseBonds + 3 * (segsCompBonds p segs).length) := by
    intro addr haddr; exact hs3_ag addr (by rw [hcomp_len] at haddr; rw [List.length_map]; omega)
  exact ⟨s6, (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq hs6))))).mono (by dsimp only [steps]; omega) le_rfl le_rfl,
    bs6, by simp [s6, s5, s4, RAMState.setReg, Fin.ext_iff, hs3_M],
    by simp [s6, s5, s4, RAMState.setReg, Fin.ext_iff, hs3_D],
    by simp [s6, RAMState.setReg], hfull_bnd, hag_full, hs3_in, hs3_ou⟩

/-- Combined execution spec for `progBuildSegBonds : RAMProg 24`. -/
theorem progBuildSegBonds_execIn {p baseSegs baseBonds L B M_mem : ℕ}
    {segs : List WireSeg} {s : RAMState 24}
    (hval : ValidSegs p segs)
    (hs_bd : s.Bounded B M_mem) (hB : 5 ≤ B)
    (hP : s.regs rSB_P = p) (hNS : s.regs rSB_NumSegs = segs.length)
    (hBS : s.regs rSB_BaseSegs = baseSegs) (hBB : s.regs rSB_BaseBonds = baseBonds)
    (hCN : s.regs rSB_CNeg99 = encInt ((-99 : ℤ) * (2 : ℤ) ^ L))
    (hCP : s.regs rSB_CPos1 = encInt ((1 : ℤ) * (2 : ℤ) ^ L))
    (hSegs : SegsAt s.mem baseSegs segs)
    (hDisj : baseSegs + 4 * segs.length ≤ baseBonds ∨
      baseBonds + 3 * (segsCompBonds p segs).length ≤ baseSegs)
    (hSegsB : baseSegs + 4 * segs.length < 2 ^ B)
    (hDB : 2 ^ (segsNumQubits p segs) < 2 ^ B)
    (hBondsB : baseBonds + 3 * (segsCompBonds p segs).length < 2 ^ B)
    (hBondsM : baseBonds + 3 * (segsCompBonds p segs).length ≤ M_mem) :
    let M_d := segsTotalDiamonds segs
    let steps := (3 + (segs.length * 10 + 3) + (2 + (p * 5 + 3)) + 2 + (M_d * 5 + 3)) +
      (3 + (M_d * 38 + 3)) + (2 + (segs.length * (10 * p + 16 * M_d + 54) + 3) + 3)
    ∃ s' : RAMState 24,
      progBuildSegBonds.ExecIn s s' steps B M_mem ∧
      s'.Bounded B M_mem ∧
      s'.regs rSB_OutM = M_d ∧
      s'.regs rSB_OutD = 2 ^ (segsNumQubits p segs) ∧
      s'.regs rSB_OutNumBonds = (segsCompBonds p segs).length ∧
      BondsAt s'.mem baseBonds L (segsCompBonds p segs) ∧
      MemAgreeOutside s.mem s'.mem baseBonds (baseBonds + 3 * (segsCompBonds p segs).length) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro M_d steps
  have hcomp_len : (segsCompBonds p segs).length = 5 * M_d + (segsAllConnBonds p segs).length := by
    unfold segsCompBonds; rw [List.length_append, chainDiamondBonds_length, List.length_map]
  obtain ⟨s1, hs1, bs1, h1P, h1NS, h1BS, h1BB, h1CN, h1CP, h1O, h1M, h1PP, h1D, h1m, h1i, h1o⟩ :=
    progSB_stage1_execIn hs_bd hB hP hNS hBS hBB hCN hCP hSegs hSegsB hDB
  obtain ⟨s2, hs2, bs2, h2P, h2NS, h2BS, h2BB, _, h2CP, h2O, h2M, h2PP, h2D, h2Ptr, h2Bnd, h2Ag, h2i, h2o⟩ :=
    progSB_stage2_execIn bs1 hB h1P h1NS h1BS h1BB h1CN h1CP h1O h1M h1PP h1D hDB (by omega) (by omega)
  have hSegs2 : SegsAt s2.mem baseSegs segs := by
    intro k hk
    have hag : ∀ off < 4, memRead s2.mem (baseSegs + 4 * k + off) = memRead s.mem (baseSegs + 4 * k + off) :=
      fun off hoff => by
        rw [h2Ag (baseSegs + 4 * k + off) (by rcases hDisj with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega)), h1m]
    have h0 := hag 0 (by omega); simp only [add_zero] at h0
    have h1 := hag 1 (by omega); have h2 := hag 2 (by omega); have h3 := hag 3 (by omega)
    have hsk := hSegs k hk
    cases hcase : segs[k]'hk with
    | full u0 v0 l0 => rw [hcase] at hsk; rw [h0, h1, h2, h3]; exact hsk
    | half u0 l0 => rw [hcase] at hsk; rw [h0, h1, h2, h3]; exact hsk
  obtain ⟨s3, hs3, bs3, h3M, h3D, h3NB, h3Bnd, h3Ag, h3i, h3o⟩ :=
    progSB_stage3_execIn hval bs2 hB h2P h2NS h2BS h2BB h2CP h2O h2M h2PP h2D h2Ptr hSegs2 h2Bnd hDisj
      hSegsB hDB hBondsB hBondsM
  have hag : MemAgreeOutside s.mem s3.mem baseBonds (baseBonds + 3 * (segsCompBonds p segs).length) := by
    intro addr haddr
    rw [h3Ag addr (by omega), h2Ag addr (by omega), h1m]
  exact ⟨s3, (hs1.seq (hs2.seq hs3)).mono (by dsimp only [M_d, steps]; ring_nf; omega) le_rfl le_rfl,
    bs3, h3M, h3D, h3NB, h3Bnd, hag, h3i.trans (h2i.trans h1i), h3o.trans (h2o.trans h1o)⟩

/-! ## Section 3: End-to-End Dynamic Component Evaluator (`progEvalSegs : RAMProg 66`) -/

private lemma le_24_66_es : 24 ≤ 66 := by decide
private lemma le_36_66_es : 36 ≤ 66 := by decide
private lemma le_53_66_es : 53 ≤ 66 := by decide

abbrev emb24_66_es : Fin 24 → Fin 66 := embCast le_24_66_es
abbrev emb36_66_es : Fin 36 → Fin 66 := embCast le_36_66_es
abbrev emb53_66_es : Fin 53 → Fin 66 := embCast le_53_66_es

abbrev rES_P : Fin 66 := 53
abbrev rES_NumSegs : Fin 66 := 54
abbrev rES_BaseSegs : Fin 66 := 55
abbrev rES_BaseBonds : Fin 66 := 56
abbrev rES_CNeg99 : Fin 66 := 57
abbrev rES_CPos1 : Fin 66 := 58
abbrev rES_OutM : Fin 66 := 59
abbrev rES_OutD : Fin 66 := 60
abbrev rES_PowL : Fin 66 := 61
abbrev rES_PowP : Fin 66 := 62
abbrev rES_Sb : Fin 66 := 63
abbrev rES_T : Fin 66 := 64
abbrev rES_SaveNumBonds : Fin 66 := 65

/-- Single fixed `RAMProg 66` evaluating `evalSegsWith sc p segs` on ANY dynamic segment list
    stored at `rES_BaseSegs`:
    Entry registers:
    - `rES_P = p`, `rES_NumSegs = segs.length`, `rES_BaseSegs = baseSegs`, `rES_BaseBonds = baseBonds`,
    - `rES_CNeg99 = encInt (-99 * 2^{L_prec})`, `rES_CPos1 = encInt (2^{L_prec})`,
    - `rES_PowL = 2^{L_prec}`, `rES_PowP = 2^{sc.p}`, `rES_Sb = S_b`, `rES_T = sc.T`,
    - `emb53_66_es (emb48_53_dw rBG_M) = sc.M_nat`, `emb53_66_es (emb48_53_dw rBG_Delta) = sc.δ_int`,
    - `emb53_66_es (emb48_53_dw rBG_BaseH..rBG_BaseT2) = baseH..baseT2`,
    - `emb53_66_es rEC_Sp = S_p`, `emb53_66_es rEC_TauOff = encInt sc.τ_off_int`.
    Exit registers:
    - `rES_OutM = segsTotalDiamonds segs`, `rES_OutD = 2 ^ (segsNumQubits p segs)`,
    - `emb53_66_es rEC_OutE0 = encInt res.1`, `emb53_66_es rEC_OutTrHP = encInt res.2`. -/
def progEvalSegs : RAMProg 66 :=
  seqList [
    -- Stage 1: Load inputs for `progBuildSegBonds` and run -> writes `BondsAt` at `baseBonds`
    seqList [
      .copy rES_P (emb24_66_es rSB_P),
      .copy rES_NumSegs (emb24_66_es rSB_NumSegs),
      .copy rES_BaseSegs (emb24_66_es rSB_BaseSegs),
      .copy rES_BaseBonds (emb24_66_es rSB_BaseBonds),
      .copy rES_CNeg99 (emb24_66_es rSB_CNeg99),
      .copy rES_CPos1 (emb24_66_es rSB_CPos1),
      mapRegs emb24_66_es progBuildSegBonds,
      .copy (emb24_66_es rSB_OutM) rES_OutM,
      .copy (emb24_66_es rSB_OutD) rES_OutD,
      .copy (emb24_66_es rSB_OutNumBonds) rES_SaveNumBonds
    ],
    -- Stage 2: Build `intMatOfBonds` at `baseH` via `progBuildBondMat`
    seqList [
      .copy rES_OutD (emb36_66_es (emb28_36_dw rD)),
      .copy (emb53_66_es (emb48_53_dw rBG_BaseH)) (emb36_66_es (emb28_36_dw rBaseOut)),
      .copy rES_SaveNumBonds (emb36_66_es rBM_NumBonds),
      .copy rES_BaseBonds (emb36_66_es rBM_Ptr),
      mapRegs emb36_66_es progBuildBondMat
    ],
    -- Stage 3: Restore `rBG_D..rBG_T` (registers 31..35) and run `progEvalCompSpec`
    seqList [
      .copy rES_OutD (emb53_66_es (emb48_53_dw rBG_D)),
      .copy rES_PowL (emb53_66_es (emb48_53_dw rBG_PowL)),
      .copy rES_PowP (emb53_66_es (emb48_53_dw rBG_PowP)),
      .copy rES_Sb (emb53_66_es (emb48_53_dw rBG_S)),
      .copy rES_T (emb53_66_es (emb48_53_dw rBG_T)),
      mapRegs emb53_66_es progEvalCompSpec
    ]
  ]

/-- **Verified End-to-End Execution of `progEvalSegs : RAMProg 66`**:
    Evaluates `evalSegsWith (dwSchedule L h k_cut B_acc g_inv) p segs` bit-for-bit on ANY valid
    dynamic segment list stored at `baseSegs` with ZERO spectral gap hypothesis (unconditional
    safety via `segsCompBonds_nsIter_bounds`)! -/
theorem progEvalSegs_execIn
    {p L h k_cut B_acc g_inv baseSegs baseBonds baseH baseW baseOut baseT1 baseT2 B M_mem : ℕ}
    {segs : List WireSeg} {s : RAMState 66}
    (hval : ValidSegs p segs)
    (hq : segsNumQubits p segs ≤ dwMaxQubits L h k_cut)
    (hwt : bondsAbsWeight (segsCompBonds p segs) ≤ dwMaxBondsWt L h k_cut)
    (hs_bd : s.Bounded B M_mem) (hB : 5 ≤ B)
    (hP : s.regs rES_P = p)
    (hNS : s.regs rES_NumSegs = segs.length)
    (hBS : s.regs rES_BaseSegs = baseSegs)
    (hBB : s.regs rES_BaseBonds = baseBonds)
    (hCN : s.regs rES_CNeg99 = encInt ((-99 : ℤ) * (2 : ℤ) ^ (dwSchedule L h k_cut B_acc g_inv).L_prec))
    (hCP : s.regs rES_CPos1 = encInt ((1 : ℤ) * (2 : ℤ) ^ (dwSchedule L h k_cut B_acc g_inv).L_prec))
    (hPowL : s.regs rES_PowL = 2 ^ (dwSchedule L h k_cut B_acc g_inv).L_prec)
    (hPowP : s.regs rES_PowP = 2 ^ (dwSchedule L h k_cut B_acc g_inv).p)
    (hSb : s.regs rES_Sb = 4 * (dwSchedule L h k_cut B_acc g_inv).k_gap_b + (dwSchedule L h k_cut B_acc g_inv).S₂_b)
    (hT : s.regs rES_T = (dwSchedule L h k_cut B_acc g_inv).T)
    (hM : s.regs (emb53_66_es (emb48_53_dw rBG_M)) = (dwSchedule L h k_cut B_acc g_inv).M_nat)
    (hDelta : s.regs (emb53_66_es (emb48_53_dw rBG_Delta)) = (dwSchedule L h k_cut B_acc g_inv).δ_int)
    (hBH : s.regs (emb53_66_es (emb48_53_dw rBG_BaseH)) = baseH)
    (hBW : s.regs (emb53_66_es (emb48_53_dw rBG_BaseW)) = baseW)
    (hBO : s.regs (emb53_66_es (emb48_53_dw rBG_BaseOut)) = baseOut)
    (hBT1 : s.regs (emb53_66_es (emb48_53_dw rBG_BaseT1)) = baseT1)
    (hBT2 : s.regs (emb53_66_es (emb48_53_dw rBG_BaseT2)) = baseT2)
    (hSp : s.regs (emb53_66_es rEC_Sp) = 4 * (dwSchedule L h k_cut B_acc g_inv).k_gap_p + (dwSchedule L h k_cut B_acc g_inv).S₂_p)
    (hTauOff : s.regs (emb53_66_es rEC_TauOff) = encInt (dwSchedule L h k_cut B_acc g_inv).τ_off_int)
    (hSegs : SegsAt s.mem baseSegs segs)
    (hd_SB : baseSegs + 4 * segs.length ≤ baseBonds ∨
      baseBonds + 3 * (segsCompBonds p segs).length ≤ baseSegs)
    (hd_HB : baseH + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ baseBonds ∨
      baseBonds + 3 * (segsCompBonds p segs).length ≤ baseH)
    (hd_HW : baseH + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ baseW ∨
      baseW + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ baseH)
    (hd_HO : baseH + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ baseOut ∨
      baseOut + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ baseH)
    (hd_HT1 : baseH + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ baseT1 ∨
      baseT1 + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ baseH)
    (hd_HT2 : baseH + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ baseT2 ∨
      baseT2 + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ baseH)
    (hd_WO : baseW + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ baseOut ∨
      baseOut + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ baseW)
    (hd_WT1 : baseW + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ baseT1 ∨
      baseT1 + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ baseW)
    (hd_WT2 : baseW + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ baseT2 ∨
      baseT2 + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ baseW)
    (hd_OT1 : baseOut + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ baseT1 ∨
      baseT1 + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ baseOut)
    (hd_OT2 : baseOut + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ baseT2 ∨
      baseT2 + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ baseOut)
    (hd_T12 : baseT1 + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ baseT2 ∨
      baseT2 + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ baseT1)
    (hSegsB : baseSegs + 4 * segs.length < 2 ^ B)
    (hBondsB : baseBonds + 3 * (segsCompBonds p segs).length < 2 ^ B)
    (hBondsM : baseBonds + 3 * (segsCompBonds p segs).length ≤ M_mem)
    (hHB : baseH + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) < 2 ^ B)
    (hWB : baseW + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) < 2 ^ B)
    (hOB : baseOut + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) < 2 ^ B)
    (hT1B : baseT1 + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) < 2 ^ B)
    (hT2B : baseT2 + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) < 2 ^ B)
    (hHM : baseH + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ M_mem)
    (hWM : baseW + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ M_mem)
    (hOM : baseOut + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ M_mem)
    (hT1M : baseT1 + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ M_mem)
    (hT2M : baseT2 + 2 ^ (segsNumQubits p segs) * 2 ^ (segsNumQubits p segs) ≤ M_mem)
    (hV_bound :
      let sc := dwSchedule L h k_cut B_acc g_inv
      let d := 2 ^ (segsNumQubits p segs)
      let V := 2 * sc.M_nat * 2 ^ sc.L_prec + sc.δ_int + 2 * 2 ^ sc.L_prec
      4 * (d * ((3 * V + d * V * V) * (3 * V + d * V * V))) + 1 < 2 ^ B) :
    let sc := dwSchedule L h k_cut B_acc g_inv
    let S_b := 4 * sc.k_gap_b + sc.S₂_b
    let S_p := 4 * sc.k_gap_p + sc.S₂_p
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
    let totSteps := sbSteps + bmSteps + ecSteps + 20
    let res := evalSegsWith sc p segs
    ∃ s' : RAMState 66,
      progEvalSegs.ExecIn s s' totSteps B M_mem ∧
      s'.Bounded B M_mem ∧
      s'.regs rES_OutM = M_d ∧
      s'.regs rES_OutD = d ∧
      s'.regs (emb53_66_es rEC_OutE0) = encInt res.1 ∧
      s'.regs (emb53_66_es rEC_OutTrHP) = encInt res.2 ∧
      (∀ r : Fin 66, 53 ≤ r.val → r ≠ rES_OutM → r ≠ rES_OutD → r ≠ rES_SaveNumBonds →
        s'.regs r = s.regs r) ∧
      (∀ addr : ℕ,
        (addr < baseBonds ∨ baseBonds + 3 * nb ≤ addr) →
        (addr < baseH ∨ baseH + d * d ≤ addr) →
        (addr < baseOut ∨ baseOut + d * d ≤ addr) →
        (addr < baseW ∨ baseW + d * d ≤ addr) →
        (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
        (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
        memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro sc S_b S_p M_d n d nb sbSteps bmSteps nsStepCost bisStepCost bisSteps spSteps ecSteps totSteps res
  set V := 2 * sc.M_nat * 2 ^ sc.L_prec + sc.δ_int + 2 * 2 ^ sc.L_prec
  have hns := segsCompBonds_nsIter_bounds (B_acc := B_acc) (g_inv := g_inv) hval hq hwt
  have hvalid_b : ValidBonds n (segsCompBonds p segs) := hns.1
  have hIterVb_raw := hns.2.1
  have hIterVp_raw := hns.2.2.1
  have hτ_off_na : sc.τ_off_int.natAbs ≤ 2 * 2 ^ sc.L_prec := hns.2.2.2.2.1
  have hd_pos : 1 ≤ d := Nat.one_le_two_pow
  have hd_le_dd : d ≤ d * d := Nat.le_mul_of_pos_right d hd_pos
  have hDB : d < 2 ^ B := lt_of_le_of_lt (by omega : d ≤ baseH + d * d) hHB
  have hdB : (bitsOfNat d).length ≤ B := bitsLen_of_lt hDB
  have hnbB : (bitsOfNat nb).length ≤ B := bitsLen_of_lt (by omega)
  have hSbB : (bitsOfNat S_b).length ≤ B := by dsimp only [S_b, sc]; rw [← hSb]; exact hs_bd.1 rES_Sb
  have hSpB : (bitsOfNat S_p).length ≤ B := by dsimp only [S_p, sc]; rw [← hSp]; exact hs_bd.1 (emb53_66_es rEC_Sp)
  have hTB : (bitsOfNat sc.T).length ≤ B := by dsimp only [sc]; rw [← hT]; exact hs_bd.1 rES_T
  -- Stage 1: Copy 6 inputs into `0..23`, run `progBuildSegBonds`, copy 3 outputs to `59, 60, 65`.
  let a1 := s.setReg (emb24_66_es rSB_P) (s.regs rES_P)
  let a2 := a1.setReg (emb24_66_es rSB_NumSegs) (a1.regs rES_NumSegs)
  let a3 := a2.setReg (emb24_66_es rSB_BaseSegs) (a2.regs rES_BaseSegs)
  let a4 := a3.setReg (emb24_66_es rSB_BaseBonds) (a3.regs rES_BaseBonds)
  let a5 := a4.setReg (emb24_66_es rSB_CNeg99) (a4.regs rES_CNeg99)
  let a6 := a5.setReg (emb24_66_es rSB_CPos1) (a5.regs rES_CPos1)
  have ha1 : (RAMProg.copy rES_P (emb24_66_es rSB_P)).ExecIn s a1 1 B M_mem := execIn_copy hs_bd
  have ba1 : a1.Bounded B M_mem := hs_bd.setReg (hs_bd.1 _)
  have ha2 : (RAMProg.copy rES_NumSegs (emb24_66_es rSB_NumSegs)).ExecIn a1 a2 1 B M_mem := execIn_copy ba1
  have ba2 : a2.Bounded B M_mem := ba1.setReg (ba1.1 _)
  have ha3 : (RAMProg.copy rES_BaseSegs (emb24_66_es rSB_BaseSegs)).ExecIn a2 a3 1 B M_mem := execIn_copy ba2
  have ba3 : a3.Bounded B M_mem := ba2.setReg (ba2.1 _)
  have ha4 : (RAMProg.copy rES_BaseBonds (emb24_66_es rSB_BaseBonds)).ExecIn a3 a4 1 B M_mem := execIn_copy ba3
  have ba4 : a4.Bounded B M_mem := ba3.setReg (ba3.1 _)
  have ha5 : (RAMProg.copy rES_CNeg99 (emb24_66_es rSB_CNeg99)).ExecIn a4 a5 1 B M_mem := execIn_copy ba4
  have ba5 : a5.Bounded B M_mem := ba4.setReg (ba4.1 _)
  have ha6 : (RAMProg.copy rES_CPos1 (emb24_66_es rSB_CPos1)).ExecIn a5 a6 1 B M_mem := execIn_copy ba5
  have ba6 : a6.Bounded B M_mem := ba5.setReg (ba5.1 _)
  have ha6_hi : ∀ r : Fin 66, 24 ≤ r.val → a6.regs r = s.regs r := fun r hr => by
    have hne : ∀ x : Fin 24, r ≠ emb24_66_es x := fun x h => by
      have := congrArg Fin.val h; simp at this; omega
    simp only [a6, a5, a4, a3, a2, a1, RAMState.setReg,
      Function.update_of_ne (hne rSB_CPos1), Function.update_of_ne (hne rSB_CNeg99),
      Function.update_of_ne (hne rSB_BaseBonds), Function.update_of_ne (hne rSB_BaseSegs),
      Function.update_of_ne (hne rSB_NumSegs), Function.update_of_ne (hne rSB_P)]
  obtain ⟨m1, hm1_ex, bm1, hm1_M, hm1_D, hm1_NB, hm1_bnd, hm1_ag, hm1_in, hm1_ou⟩ :=
    progBuildSegBonds_execIn hval (projCast_bounded le_24_66_es ba6) hB
      (by simp [projCast, a6, a5, a4, a3, a2, a1, RAMState.setReg, Fin.ext_iff, hP])
      (by simp [projCast, a6, a5, a4, a3, a2, a1, RAMState.setReg, Fin.ext_iff, hNS])
      (by simp [projCast, a6, a5, a4, a3, a2, a1, RAMState.setReg, Fin.ext_iff, hBS])
      (by simp [projCast, a6, a5, a4, a3, a2, a1, RAMState.setReg, Fin.ext_iff, hBB])
      (by simp only [projCast, a6, a5, a4, a3, a2, a1, RAMState.setReg,
            Function.update_of_ne (by decide : emb24_66_es rSB_CNeg99 ≠ emb24_66_es rSB_CPos1),
            Function.update_self,
            Function.update_of_ne (by decide : rES_CNeg99 ≠ emb24_66_es rSB_BaseBonds),
            Function.update_of_ne (by decide : rES_CNeg99 ≠ emb24_66_es rSB_BaseSegs),
            Function.update_of_ne (by decide : rES_CNeg99 ≠ emb24_66_es rSB_NumSegs),
            Function.update_of_ne (by decide : rES_CNeg99 ≠ emb24_66_es rSB_P)]; exact hCN)
      (by simp only [projCast, a6, a5, a4, a3, a2, a1, RAMState.setReg, Function.update_self,
            Function.update_of_ne (by decide : rES_CPos1 ≠ emb24_66_es rSB_CNeg99),
            Function.update_of_ne (by decide : rES_CPos1 ≠ emb24_66_es rSB_BaseBonds),
            Function.update_of_ne (by decide : rES_CPos1 ≠ emb24_66_es rSB_BaseSegs),
            Function.update_of_ne (by decide : rES_CPos1 ≠ emb24_66_es rSB_NumSegs),
            Function.update_of_ne (by decide : rES_CPos1 ≠ emb24_66_es rSB_P)]; exact hCP)
      hSegs hd_SB hSegsB hDB hBondsB hBondsM
  obtain ⟨a7, ha7, ba7, ha7_lo, ha7_hi, ha7_m, ha7_i, ha7_o⟩ :=
    mapRegs_execIn_cast_ex le_24_66_es ba6 bm1 hm1_ex
  let a8 := a7.setReg rES_OutM (a7.regs (emb24_66_es rSB_OutM))
  let a9 := a8.setReg rES_OutD (a8.regs (emb24_66_es rSB_OutD))
  let a10 := a9.setReg rES_SaveNumBonds (a9.regs (emb24_66_es rSB_OutNumBonds))
  have ha8 : (RAMProg.copy (emb24_66_es rSB_OutM) rES_OutM).ExecIn a7 a8 1 B M_mem := execIn_copy ba7
  have ba8 : a8.Bounded B M_mem := ba7.setReg (ba7.1 _)
  have ha9 : (RAMProg.copy (emb24_66_es rSB_OutD) rES_OutD).ExecIn a8 a9 1 B M_mem := execIn_copy ba8
  have ba9 : a9.Bounded B M_mem := ba8.setReg (ba8.1 _)
  have ha10 : (RAMProg.copy (emb24_66_es rSB_OutNumBonds) rES_SaveNumBonds).ExecIn a9 a10 1 B M_mem := execIn_copy ba9
  have ba10 : a10.Bounded B M_mem := ba9.setReg (ba9.1 _)
  have ha10_M : a10.regs rES_OutM = M_d := by
    simp only [a10, a9, a8, RAMState.setReg,
      Function.update_of_ne (by decide : rES_OutM ≠ rES_SaveNumBonds),
      Function.update_of_ne (by decide : rES_OutM ≠ rES_OutD), Function.update_self]
    rw [ha7_lo rSB_OutM]; exact hm1_M
  have ha10_D : a10.regs rES_OutD = d := by
    simp only [a10, a9, a8, RAMState.setReg,
      Function.update_of_ne (by decide : rES_OutD ≠ rES_SaveNumBonds), Function.update_self,
      Function.update_of_ne (by decide : emb24_66_es rSB_OutD ≠ rES_OutM)]
    rw [ha7_lo rSB_OutD]; exact hm1_D
  have ha10_NB : a10.regs rES_SaveNumBonds = nb := by
    simp only [a10, a9, a8, RAMState.setReg, Function.update_self,
      Function.update_of_ne (by decide : emb24_66_es rSB_OutNumBonds ≠ rES_OutD),
      Function.update_of_ne (by decide : emb24_66_es rSB_OutNumBonds ≠ rES_OutM)]
    rw [ha7_lo rSB_OutNumBonds]; exact hm1_NB
  have ha10_hi : ∀ r : Fin 66, 24 ≤ r.val → r ≠ rES_OutM → r ≠ rES_OutD → r ≠ rES_SaveNumBonds →
      a10.regs r = s.regs r := fun r hr h1 h2 h3 => by
    simp only [a10, a9, a8, RAMState.setReg, Function.update_of_ne h3, Function.update_of_ne h2,
      Function.update_of_ne h1]
    rw [ha7_hi r hr, ha6_hi r hr]
  have hStage1 : (seqList [
      .copy rES_P (emb24_66_es rSB_P),
      .copy rES_NumSegs (emb24_66_es rSB_NumSegs),
      .copy rES_BaseSegs (emb24_66_es rSB_BaseSegs),
      .copy rES_BaseBonds (emb24_66_es rSB_BaseBonds),
      .copy rES_CNeg99 (emb24_66_es rSB_CNeg99),
      .copy rES_CPos1 (emb24_66_es rSB_CPos1),
      mapRegs emb24_66_es progBuildSegBonds,
      .copy (emb24_66_es rSB_OutM) rES_OutM,
      .copy (emb24_66_es rSB_OutD) rES_OutD,
      .copy (emb24_66_es rSB_OutNumBonds) rES_SaveNumBonds]).ExecIn s a10 (sbSteps + 9) B M_mem :=
    (ha1.seq (ha2.seq (ha3.seq (ha4.seq (ha5.seq (ha6.seq (ha7.seq (ha8.seq (ha9.seq ha10))))))))).mono
      (by dsimp only [sbSteps, M_d]; omega) le_rfl le_rfl
  -- Stage 2: Copy 4 inputs into `0..35` and run `progBuildBondMat`.
  let b1 := a10.setReg (emb36_66_es (emb28_36_dw rD)) (a10.regs rES_OutD)
  let b2 := b1.setReg (emb36_66_es (emb28_36_dw rBaseOut)) (b1.regs (emb53_66_es (emb48_53_dw rBG_BaseH)))
  let b3 := b2.setReg (emb36_66_es rBM_NumBonds) (b2.regs rES_SaveNumBonds)
  let b4 := b3.setReg (emb36_66_es rBM_Ptr) (b3.regs rES_BaseBonds)
  have hb1 : (RAMProg.copy rES_OutD (emb36_66_es (emb28_36_dw rD))).ExecIn a10 b1 1 B M_mem := execIn_copy ba10
  have bb1 : b1.Bounded B M_mem := ba10.setReg (ba10.1 _)
  have hb2 : (RAMProg.copy (emb53_66_es (emb48_53_dw rBG_BaseH)) (emb36_66_es (emb28_36_dw rBaseOut))).ExecIn b1 b2 1 B M_mem :=
    execIn_copy bb1
  have bb2 : b2.Bounded B M_mem := bb1.setReg (bb1.1 _)
  have hb3 : (RAMProg.copy rES_SaveNumBonds (emb36_66_es rBM_NumBonds)).ExecIn b2 b3 1 B M_mem := execIn_copy bb2
  have bb3 : b3.Bounded B M_mem := bb2.setReg (bb2.1 _)
  have hb4 : (RAMProg.copy rES_BaseBonds (emb36_66_es rBM_Ptr)).ExecIn b3 b4 1 B M_mem := execIn_copy bb3
  have bb4 : b4.Bounded B M_mem := bb3.setReg (bb3.1 _)
  have hb4_hi : ∀ r : Fin 66, 36 ≤ r.val → b4.regs r = a10.regs r := fun r hr => by
    have hne : ∀ x : Fin 36, r ≠ emb36_66_es x := fun x h => by
      have := congrArg Fin.val h; simp at this; omega
    simp only [b4, b3, b2, b1, RAMState.setReg,
      Function.update_of_ne (hne rBM_Ptr), Function.update_of_ne (hne rBM_NumBonds),
      Function.update_of_ne (hne (emb28_36_dw rBaseOut)), Function.update_of_ne (hne (emb28_36_dw rD))]
  have hM_ge_wt : bondsAbsWeight (segsCompBonds p segs) ≤ sc.M_nat := by
    dsimp only [sc, dwSchedule, mkSpectralSchedule]; exact le_trans (by omega) (le_max_right _ _)
  have h2M_assoc : 2 * sc.M_nat * 2 ^ sc.L_prec = 2 * (sc.M_nat * 2 ^ sc.L_prec) := by ring
  have hV_le_B : 2 * V + 1 < 2 ^ B := by
    have h1 : V ≤ 3 * V + d * V * V := by omega
    have h2 : V ≤ (3 * V + d * V * V) * (3 * V + d * V * V) :=
      h1.trans (Nat.le_mul_of_pos_right _ (by have : 1 ≤ 2 ^ sc.L_prec := Nat.one_le_two_pow; dsimp only [V]; omega))
    have h3 : (3 * V + d * V * V) * (3 * V + d * V * V) ≤
        d * ((3 * V + d * V * V) * (3 * V + d * V * V)) := Nat.le_mul_of_pos_left _ hd_pos
    have hv : 4 * (d * ((3 * V + d * V * V) * (3 * V + d * V * V))) + 1 < 2 ^ B := hV_bound
    omega
  have hVB_bm : 2 * (2 * bondsAbsWeight (segsCompBonds p segs) * 2 ^ sc.L_prec) + 1 < 2 ^ B := by
    have h1 : 2 * bondsAbsWeight (segsCompBonds p segs) * 2 ^ sc.L_prec ≤ V := by
      have : 2 * bondsAbsWeight (segsCompBonds p segs) * 2 ^ sc.L_prec ≤ 2 * sc.M_nat * 2 ^ sc.L_prec :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hM_ge_wt)
      dsimp only [V]; omega
    omega
  obtain ⟨m2, hm2_ex, bm2, hm2_mat, hm2_ag, hm2_in, hm2_ou⟩ :=
    progBuildBondMat_execIn hvalid_b (projCast_bounded le_36_66_es bb4) (by omega) hdB hnbB
      (by simp only [projCast, b4, b3, b2, b1, RAMState.setReg,
            Function.update_of_ne (by decide : emb36_66_es (emb28_36_dw rD) ≠ emb36_66_es rBM_Ptr),
            Function.update_of_ne (by decide : emb36_66_es (emb28_36_dw rD) ≠ emb36_66_es rBM_NumBonds),
            Function.update_of_ne (by decide : emb36_66_es (emb28_36_dw rD) ≠ emb36_66_es (emb28_36_dw rBaseOut)),
            Function.update_self]; exact ha10_D)
      (by simp [projCast, b4, b3, b2, b1, RAMState.setReg, Fin.ext_iff,
            ha10_hi (emb53_66_es (emb48_53_dw rBG_BaseH)) (by decide) (by decide) (by decide) (by decide), hBH])
      (by simp only [projCast, b4, b3, b2, b1, RAMState.setReg,
            Function.update_of_ne (by decide : emb36_66_es rBM_NumBonds ≠ emb36_66_es rBM_Ptr),
            Function.update_self,
            Function.update_of_ne (by decide : rES_SaveNumBonds ≠ emb36_66_es (emb28_36_dw rBaseOut)),
            Function.update_of_ne (by decide : rES_SaveNumBonds ≠ emb36_66_es (emb28_36_dw rD))]; exact ha10_NB)
      (by simp [projCast, b4, b3, b2, b1, RAMState.setReg, Fin.ext_iff,
            ha10_hi rES_BaseBonds (by decide) (by decide) (by decide) (by decide), hBB])
      (by change BondsAt a7.mem baseBonds sc.L_prec (segsCompBonds p segs); rw [ha7_m]; exact hm1_bnd)
      hd_HB hHB hHM hBondsB hVB_bm
  obtain ⟨b5, hb5, bb5, _, hb5_hi, hb5_m, hb5_i, hb5_o⟩ :=
    mapRegs_execIn_cast_ex le_36_66_es bb4 bm2 hm2_ex
  have hb5_hi_s : ∀ r : Fin 66, 36 ≤ r.val → r ≠ rES_OutM → r ≠ rES_OutD → r ≠ rES_SaveNumBonds →
      b5.regs r = s.regs r := fun r hr h1 h2 h3 => by
    rw [hb5_hi r hr, hb4_hi r hr, ha10_hi r (by omega) h1 h2 h3]
  have hStage2 : (seqList [
      .copy rES_OutD (emb36_66_es (emb28_36_dw rD)),
      .copy (emb53_66_es (emb48_53_dw rBG_BaseH)) (emb36_66_es (emb28_36_dw rBaseOut)),
      .copy rES_SaveNumBonds (emb36_66_es rBM_NumBonds),
      .copy rES_BaseBonds (emb36_66_es rBM_Ptr),
      mapRegs emb36_66_es progBuildBondMat]).ExecIn a10 b5 (bmSteps + 4) B M_mem :=
    (hb1.seq (hb2.seq (hb3.seq (hb4.seq hb5)))).mono (by dsimp only [bmSteps, d, nb]; omega) le_rfl le_rfl
  -- Stage 3: Restore `rBG_D..rBG_T` (`31..35`) and run `progEvalCompSpec`.
  let c1 := b5.setReg (emb53_66_es (emb48_53_dw rBG_D)) (b5.regs rES_OutD)
  let c2 := c1.setReg (emb53_66_es (emb48_53_dw rBG_PowL)) (c1.regs rES_PowL)
  let c3 := c2.setReg (emb53_66_es (emb48_53_dw rBG_PowP)) (c2.regs rES_PowP)
  let c4 := c3.setReg (emb53_66_es (emb48_53_dw rBG_S)) (c3.regs rES_Sb)
  let c5 := c4.setReg (emb53_66_es (emb48_53_dw rBG_T)) (c4.regs rES_T)
  have hc1 : (RAMProg.copy rES_OutD (emb53_66_es (emb48_53_dw rBG_D))).ExecIn b5 c1 1 B M_mem := execIn_copy bb5
  have bc1 : c1.Bounded B M_mem := bb5.setReg (bb5.1 _)
  have hc2 : (RAMProg.copy rES_PowL (emb53_66_es (emb48_53_dw rBG_PowL))).ExecIn c1 c2 1 B M_mem := execIn_copy bc1
  have bc2 : c2.Bounded B M_mem := bc1.setReg (bc1.1 _)
  have hc3 : (RAMProg.copy rES_PowP (emb53_66_es (emb48_53_dw rBG_PowP))).ExecIn c2 c3 1 B M_mem := execIn_copy bc2
  have bc3 : c3.Bounded B M_mem := bc2.setReg (bc2.1 _)
  have hc4 : (RAMProg.copy rES_Sb (emb53_66_es (emb48_53_dw rBG_S))).ExecIn c3 c4 1 B M_mem := execIn_copy bc3
  have bc4 : c4.Bounded B M_mem := bc3.setReg (bc3.1 _)
  have hc5 : (RAMProg.copy rES_T (emb53_66_es (emb48_53_dw rBG_T))).ExecIn c4 c5 1 B M_mem := execIn_copy bc4
  have bc5 : c5.Bounded B M_mem := bc4.setReg (bc4.1 _)
  have hc5_ge36 : ∀ r : Fin 66, 36 ≤ r.val → c5.regs r = b5.regs r := fun r hr => by
    have hne : ∀ x : Fin 66, x.val < 36 → r ≠ x := fun x hx h => by
      have := congrArg Fin.val h; omega
    simp only [c5, c4, c3, c2, c1, RAMState.setReg,
      Function.update_of_ne (hne (emb53_66_es (emb48_53_dw rBG_T)) (by decide)),
      Function.update_of_ne (hne (emb53_66_es (emb48_53_dw rBG_S)) (by decide)),
      Function.update_of_ne (hne (emb53_66_es (emb48_53_dw rBG_PowP)) (by decide)),
      Function.update_of_ne (hne (emb53_66_es (emb48_53_dw rBG_PowL)) (by decide)),
      Function.update_of_ne (hne (emb53_66_es (emb48_53_dw rBG_D)) (by decide))]
  have hHV : ∀ i j : Fin d, (intMatOfBonds sc.L_prec n (segsCompBonds p segs) i j).natAbs ≤ V := fun i j => by
    have h1 := intMatOfBonds_natAbs_le sc.L_prec n (segsCompBonds p segs) i j
    have h2 : 2 * bondsAbsWeight (segsCompBonds p segs) * 2 ^ sc.L_prec ≤ 2 * sc.M_nat * 2 ^ sc.L_prec :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hM_ge_wt)
    dsimp only [V]; omega
  have h2L_le_V : 2 ^ sc.L_prec ≤ V := by dsimp only [V]; omega
  have hMD_le_V : sc.M_nat * 2 ^ sc.L_prec + sc.δ_int ≤ V := by dsimp only [V]; omega
  have hTau_le_V : sc.M_nat * 2 ^ sc.L_prec + sc.τ_off_int.natAbs ≤ V := by dsimp only [V]; omega
  have h2_2L_le_V : 2 * 2 ^ sc.L_prec ≤ V := by dsimp only [V]; omega
  obtain ⟨m3, hm3_ex, bm3, hm3_E0, hm3_Tr, _, hm3_ag, hm3_in, hm3_ou⟩ :=
    progEvalCompSpec_execIn hd_pos (projCast_bounded le_53_66_es bc5) (by omega) hdB hSbB hSpB hTB
      (by simp [projCast, c5, c4, c3, c2, c1, RAMState.setReg, Fin.ext_iff, hb5_hi rES_OutD (by decide),
            hb4_hi rES_OutD (by decide), ha10_D])
      (by simp [projCast, c5, c4, c3, c2, c1, RAMState.setReg, Fin.ext_iff,
            hb5_hi_s rES_PowL (by decide) (by decide) (by decide) (by decide), hPowL]; rfl)
      (by simp [projCast, c5, c4, c3, c2, c1, RAMState.setReg, Fin.ext_iff,
            hb5_hi_s rES_PowP (by decide) (by decide) (by decide) (by decide), hPowP])
      (by simp only [projCast, c5, c4, c3, c2, c1, RAMState.setReg,
            Function.update_of_ne (by decide : emb53_66_es (emb48_53_dw rBG_S) ≠ emb53_66_es (emb48_53_dw rBG_T)),
            Function.update_self,
            Function.update_of_ne (by decide : rES_Sb ≠ emb53_66_es (emb48_53_dw rBG_PowP)),
            Function.update_of_ne (by decide : rES_Sb ≠ emb53_66_es (emb48_53_dw rBG_PowL)),
            Function.update_of_ne (by decide : rES_Sb ≠ emb53_66_es (emb48_53_dw rBG_D))]
          rw [hb5_hi_s rES_Sb (by decide) (by decide) (by decide) (by decide)]; exact hSb)
      (by rw [projCast, hc5_ge36 (emb53_66_es rEC_Sp) (by decide),
            hb5_hi_s (emb53_66_es rEC_Sp) (by decide) (by decide) (by decide) (by decide), hSp])
      (by simp only [projCast, c5, c4, c3, c2, c1, RAMState.setReg, Function.update_self,
            Function.update_of_ne (by decide : rES_T ≠ emb53_66_es (emb48_53_dw rBG_S)),
            Function.update_of_ne (by decide : rES_T ≠ emb53_66_es (emb48_53_dw rBG_PowP)),
            Function.update_of_ne (by decide : rES_T ≠ emb53_66_es (emb48_53_dw rBG_PowL)),
            Function.update_of_ne (by decide : rES_T ≠ emb53_66_es (emb48_53_dw rBG_D))]
          rw [hb5_hi_s rES_T (by decide) (by decide) (by decide) (by decide)]; exact hT)
      (by rw [projCast, hc5_ge36 (emb53_66_es (emb48_53_dw rBG_M)) (by decide),
            hb5_hi_s (emb53_66_es (emb48_53_dw rBG_M)) (by decide) (by decide) (by decide) (by decide), hM])
      (by rw [projCast, hc5_ge36 (emb53_66_es (emb48_53_dw rBG_Delta)) (by decide),
            hb5_hi_s (emb53_66_es (emb48_53_dw rBG_Delta)) (by decide) (by decide) (by decide) (by decide), hDelta])
      (by rw [projCast, hc5_ge36 (emb53_66_es rEC_TauOff) (by decide),
            hb5_hi_s (emb53_66_es rEC_TauOff) (by decide) (by decide) (by decide) (by decide), hTauOff])
      (by rw [projCast, hc5_ge36 (emb53_66_es (emb48_53_dw rBG_BaseH)) (by decide),
            hb5_hi_s (emb53_66_es (emb48_53_dw rBG_BaseH)) (by decide) (by decide) (by decide) (by decide), hBH])
      (by rw [projCast, hc5_ge36 (emb53_66_es (emb48_53_dw rBG_BaseW)) (by decide),
            hb5_hi_s (emb53_66_es (emb48_53_dw rBG_BaseW)) (by decide) (by decide) (by decide) (by decide), hBW])
      (by rw [projCast, hc5_ge36 (emb53_66_es (emb48_53_dw rBG_BaseOut)) (by decide),
            hb5_hi_s (emb53_66_es (emb48_53_dw rBG_BaseOut)) (by decide) (by decide) (by decide) (by decide), hBO])
      (by rw [projCast, hc5_ge36 (emb53_66_es (emb48_53_dw rBG_BaseT1)) (by decide),
            hb5_hi_s (emb53_66_es (emb48_53_dw rBG_BaseT1)) (by decide) (by decide) (by decide) (by decide), hBT1])
      (by rw [projCast, hc5_ge36 (emb53_66_es (emb48_53_dw rBG_BaseT2)) (by decide),
            hb5_hi_s (emb53_66_es (emb48_53_dw rBG_BaseT2)) (by decide) (by decide) (by decide) (by decide), hBT2])
      hd_HW hd_HO hd_HT1 hd_HT2 hd_WO hd_WT1 hd_WT2 hd_OT1 hd_OT2 hd_T12
      hHB hWB hOB hT1B hT2B hWM hOM hT1M hT2M
      (by change MatAt b5.mem baseH d _; rw [hb5_m]; exact hm2_mat)
      hHV h2L_le_V hMD_le_V hTau_le_V
      (fun t ht j hj i k => (hIterVb_raw t ht j hj i k).trans h2_2L_le_V)
      (fun j hj i k => (hIterVp_raw j hj i k).trans h2_2L_le_V)
      hV_bound
  obtain ⟨c6, hc6, bc6, hc6_lo, hc6_hi, hc6_m, hc6_i, hc6_o⟩ :=
    mapRegs_execIn_cast_ex le_53_66_es bc5 bm3 hm3_ex
  have hStage3 : (seqList [
      .copy rES_OutD (emb53_66_es (emb48_53_dw rBG_D)),
      .copy rES_PowL (emb53_66_es (emb48_53_dw rBG_PowL)),
      .copy rES_PowP (emb53_66_es (emb48_53_dw rBG_PowP)),
      .copy rES_Sb (emb53_66_es (emb48_53_dw rBG_S)),
      .copy rES_T (emb53_66_es (emb48_53_dw rBG_T)),
      mapRegs emb53_66_es progEvalCompSpec]).ExecIn b5 c6 (ecSteps + 5) B M_mem :=
    (hc1.seq (hc2.seq (hc3.seq (hc4.seq (hc5.seq hc6))))).mono
      (by dsimp only [ecSteps, bisSteps, spSteps, bisStepCost, nsStepCost, S_b, S_p, d]; omega) le_rfl le_rfl
  refine ⟨c6, (hStage1.seq (hStage2.seq hStage3)).mono (by dsimp only [totSteps]; omega) le_rfl le_rfl,
    bc6,
    by rw [hc6_hi rES_OutM (by decide), hc5_ge36 rES_OutM (by decide), hb5_hi rES_OutM (by decide),
        hb4_hi rES_OutM (by decide), ha10_M],
    by rw [hc6_hi rES_OutD (by decide), hc5_ge36 rES_OutD (by decide), hb5_hi rES_OutD (by decide),
        hb4_hi rES_OutD (by decide), ha10_D],
    by rw [hc6_lo rEC_OutE0]; exact hm3_E0,
    by rw [hc6_lo rEC_OutTrHP]; exact hm3_Tr,
    fun r hr h1 h2 h3 => by
      rw [hc6_hi r hr, hc5_ge36 r (by omega), hb5_hi_s r (by omega) h1 h2 h3],
    fun addr hBnd hH hO hW hT1 hT2 => by
      rw [hc6_m, hm3_ag addr hO hW hT1 hT2]
      change memRead b5.mem addr = memRead s.mem addr
      rw [hb5_m, hm2_ag addr hH]
      change memRead a7.mem addr = memRead s.mem addr
      rw [ha7_m, hm1_ag addr hBnd]; rfl,
    by rw [hc6_i, hm3_in]; change b5.inp = s.inp; rw [hb5_i, hm2_in]; change a7.inp = s.inp; rw [ha7_i, hm1_in]; rfl,
    by rw [hc6_o, hm3_ou]; change b5.out = s.out; rw [hb5_o, hm2_ou]; change a7.out = s.out; rw [ha7_o, hm1_ou]; rfl⟩

end QMC.DiamondWires.DWEvalRAMSubs
