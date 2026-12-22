import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import QMC.QMA.PolyRAM
import QMC.QMA.GateCompilers
import QMC.QMA.QMCProblem
import QMC.Preconditions.PiddockFull
import QMC.Preconditions.PiddockGadgets
import QMC.Reduction.MainTheorem

import QMC.QMA.ComputablePiddock_Imp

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


/-! ## Section 2: Stage 0 — Constructive QMA Amplification, Output Flip, and `HT → RealGate` Bridge -/

section Stage0

open Matrix BigOperators
open QAlgorithms.Complexity QMAPerfectCompleteness.Main QMC.QMA.GateCompilers
open QMC.Preconditions.RealCircuit QMC.Preconditions.SnakeCircuit QMC.Preconditions.Tensor
  QMC.Preconditions.CMPGlobal QMC.Preconditions.Mediator QMC.Spin

/-- Fixed parallel repetition count `R = 2304` and threshold `1152` amplifying `(2/3, 1/3)` to
    `(1 - 1/144, 1/144)` via `GateCompilers.thresholdVerifierG2_exp_amplification`. -/
def R_amp : ℕ := 2304
def thresh_amp : ℕ := 1152

lemma log_144_le_eight : Real.log 144 ≤ 8 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h8 : (144 : ℝ) ≤ Real.exp 8 := by
    calc (144 : ℝ) ≤ (2 : ℝ) ^ 8 := by norm_num
      _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) h2 8
      _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr h8

/-- Append `g2X W.output` to flip acceptance (`|1⟩`) into rejection (`|1⟩`) for Feynman–Kitaev. -/
noncomputable def flipOutputVerifierG2 (W : Verifier gatesG2) : Verifier gatesG2 where
  proofQubits := W.proofQubits
  ancillaQubits := W.ancillaQubits
  gates := W.gates ++ [g2X W.output]
  output := W.output

lemma g2X_matrix_apply {n : ℕ} (q : Fin n) (y x : Basis n) :
    (g2X q).matrix y x = if y = Function.update x q (!x q) then 1 else 0 := by
  rw [g2X_matrix]; rfl

lemma flipOutputVerifierG2_acceptanceOperator (W : Verifier gatesG2) :
    (flipOutputVerifierG2 W).acceptanceOperator = (1 : Matrix W.Proof W.Proof ℂ) - W.acceptanceOperator := by
  have hU : (flipOutputVerifierG2 W).unitary = (g2X W.output).matrix * W.unitary := by
    simp [Verifier.unitary, flipOutputVerifierG2, circuitMatrix_append]
  have hX_proj : (g2X W.output).matrixᴴ * W.acceptProjector * (g2X W.output).matrix = 1 - W.acceptProjector := by
    ext y x
    dsimp only [Verifier.acceptProjector]
    rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (Function.update x W.output (!x W.output))]
    · rw [g2X_matrix_apply, if_pos rfl, mul_one, Matrix.mul_apply]
      rw [Finset.sum_eq_single (Function.update x W.output (!x W.output))]
      · rw [Matrix.conjTranspose_apply, g2X_matrix_apply, Matrix.diagonal_apply_eq]
        have hinv : Function.update (Function.update x W.output (!x W.output)) W.output
            (!(Function.update x W.output (!x W.output) W.output)) = x := by
          funext w; by_cases hw : w = W.output
          · subst hw; simp
          · simp [Function.update_of_ne hw]
        by_cases hyx : y = x
        · subst hyx; cases hy : y W.output <;> simp [hy]
        · have hne : Function.update x W.output (!x W.output) ≠ Function.update y W.output (!y W.output) := by
            intro h
            have h' := congrArg (fun f => Function.update f W.output (!f W.output)) h
            have hinvY : Function.update (Function.update y W.output (!y W.output)) W.output
                (!(Function.update y W.output (!y W.output) W.output)) = y := by
              funext w; by_cases hw : w = W.output
              · subst hw; simp
              · simp [Function.update_of_ne hw]
            rw [hinv, hinvY] at h'
            exact hyx h'.symm
          simp [hyx, hne]
      · intro k _ hk
        simp [Matrix.diagonal_apply, hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hk
      rw [g2X_matrix_apply, if_neg hk, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hUunit : W.unitaryᴴ * W.unitary = 1 := by
    have hmem := circuitMatrix_unitary W.gates
    rw [Matrix.mem_unitaryGroup_iff'] at hmem
    exact hmem
  have hAnc : W.ancillaZeroᴴ * W.ancillaZero = 1 := ancillaZero_isometry W
  have hacc_eq : (flipOutputVerifierG2 W).acceptanceOperator =
      W.ancillaZeroᴴ * ((g2X W.output).matrix * W.unitary)ᴴ * W.acceptProjector *
      ((g2X W.output).matrix * W.unitary) * W.ancillaZero := by
    dsimp only [Verifier.acceptanceOperator]; rw [hU]; rfl
  rw [hacc_eq, Matrix.conjTranspose_mul]
  calc W.ancillaZeroᴴ * (W.unitaryᴴ * (g2X W.output).matrixᴴ) * W.acceptProjector *
        ((g2X W.output).matrix * W.unitary) * W.ancillaZero
      = W.ancillaZeroᴴ * W.unitaryᴴ *
          ((g2X W.output).matrixᴴ * W.acceptProjector * (g2X W.output).matrix) *
          W.unitary * W.ancillaZero := by simp only [Matrix.mul_assoc]
    _ = W.ancillaZeroᴴ * W.unitaryᴴ * (1 - W.acceptProjector) * W.unitary * W.ancillaZero := by
          rw [hX_proj]
    _ = W.ancillaZeroᴴ * (W.unitaryᴴ * W.unitary) * W.ancillaZero - W.acceptanceOperator := by
          simp only [Verifier.acceptanceOperator, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
            Matrix.mul_assoc]
    _ = 1 - W.acceptanceOperator := by rw [hUunit, Matrix.mul_one, hAnc]

/-- Amplified & output-flipped `gatesG2` verifier: YES gives rejection `≤ 1/144`, NO gives `≥ 1/2`. -/
noncomputable def ampFlipVerifierG2 (V : Verifier gatesG2) : Verifier gatesG2 :=
  flipOutputVerifierG2 (thresholdVerifierG2 V R_amp thresh_amp)

lemma ampFlipVerifierG2_rayleigh (V : Verifier gatesG2) :
    (V.AcceptsSomeProof (2 / 3) →
      ∃ ψ : (ampFlipVerifierG2 V).Proof → ℂ, (∑ p, ‖ψ p‖ ^ 2 = 1) ∧
        (star ψ ⬝ᵥ ((ampFlipVerifierG2 V).acceptanceOperator *ᵥ ψ)).re ≤ 1 / 144) ∧
    (V.AcceptsAllProofsAtMost (1 / 3) →
      ∀ ψ : (ampFlipVerifierG2 V).Proof → ℂ, (∑ p, ‖ψ p‖ ^ 2 = 1) →
        1 / 2 ≤ (star ψ ⬝ᵥ ((ampFlipVerifierG2 V).acceptanceOperator *ᵥ ψ)).re) := by
  have hR : (32 / ((2 / 3 : ℝ) - 1 / 3) ^ 2) * Real.log (1 / (1 / 144 : ℝ)) ≤ (R_amp : ℝ) := by
    have hlog := log_144_le_eight
    have h1 : (1 / (1 / 144 : ℝ)) = 144 := by norm_num
    rw [h1]
    have h2 : (32 / ((2 / 3 : ℝ) - 1 / 3) ^ 2) = 288 := by norm_num
    rw [h2]; dsimp only [R_amp]; push_cast; linarith
  have hamp := thresholdVerifierG2_exp_amplification V (c := 2 / 3) (s := 1 / 3) (δ := 1 / 144)
    (R := R_amp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR
  have hceil : Nat.ceil ((R_amp : ℝ) * (2 / 3 + 1 / 3) / 2) = thresh_amp := by
    norm_num [R_amp, thresh_amp]
  rw [hceil] at hamp
  have hray_flip : ∀ (W : Verifier gatesG2) (ψ : W.Proof → ℂ), (∑ p, ‖ψ p‖ ^ 2 = 1) →
      (star ψ ⬝ᵥ ((flipOutputVerifierG2 W).acceptanceOperator *ᵥ ψ)).re =
      1 - (star ψ ⬝ᵥ (W.acceptanceOperator *ᵥ ψ)).re := by
    intro W ψ hψ
    rw [flipOutputVerifierG2_acceptanceOperator, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      Complex.sub_re]
    have hdot1 : (star ψ ⬝ᵥ ψ).re = 1 := by
      rw [← hψ, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.mul_re]
    rw [hdot1]
  refine ⟨fun hY => ?_, fun hN ψ hψ => ?_⟩
  · obtain ⟨ψ, hψ, hge⟩ := (acceptsSomeProof_iff_rayleigh _ _).mp (hamp.1 hY)
    refine ⟨ψ, hψ, ?_⟩
    dsimp only [ampFlipVerifierG2]; rw [hray_flip (thresholdVerifierG2 V R_amp thresh_amp) ψ hψ]; linarith
  · have hle := (acceptsAllProofsAtMost_iff_rayleigh _ _).mp (hamp.2 hN) ψ hψ
    dsimp only [ampFlipVerifierG2]; rw [hray_flip (thresholdVerifierG2 V R_amp thresh_amp) ψ hψ]; linarith

/-! ### Exact `Basis n ≃ Fin (2 ^ n)` Equivalence & `Verifier gatesHT → RealGate` Bridge -/

lemma nat_bit_sum_lt (n : ℕ) (b : Basis n) :
    (∑ i : Fin n, if b i then 2 ^ i.val else 0) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i => b i.castSucc)
    have h2 : (if b (Fin.last n) then 2 ^ (Fin.last n).val else 0) ≤ 2 ^ n := by
      split_ifs <;> simp
    simp only [Fin.val_castSucc, pow_succ] at h1 ⊢
    omega

lemma nat_bit_sum_testBit (n : ℕ) (b : Basis n) (j : Fin n) :
    (∑ i : Fin n, if b i then 2 ^ i.val else 0).testBit j.val = b j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    set low := ∑ i : Fin n, if b i.castSucc then 2 ^ i.val else 0
    have hlow : low < 2 ^ n := nat_bit_sum_lt n (fun i => b i.castSucc)
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hj : j.val < n
    · have hj' : j = Fin.castSucc ⟨j.val, hj⟩ := Fin.ext rfl
      rw [hj']
      cases hb : b (Fin.last n) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact ih (fun i => b i.castSucc) ⟨j.val, hj⟩
      | true =>
        simp only [↓reduceIte, Fin.val_castSucc]
        have htb : (low + 2 ^ n).testBit j.val = low.testBit j.val := by
          rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ n = 2 ^ (n - j.val) * 2 ^ j.val := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j.val)]
          obtain ⟨c, hc⟩ : 2 ∣ 2 ^ (n - j.val) := dvd_pow_self 2 (by omega)
          rw [hc]
          have h1 : 1 &&& (low / 2 ^ j.val + 2 * c) = 1 &&& (low / 2 ^ j.val) := by
            rw [Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two]; omega
          rw [h1]
        exact htb.trans (ih (fun i => b i.castSucc) ⟨j.val, hj⟩)
    · have hj_eq : j = Fin.last n := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
      rw [hj_eq, Fin.val_last]
      cases hb : b (Fin.last n) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact Nat.testBit_eq_false_of_lt hlow
      | true =>
        simp only [↓reduceIte]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : (low + 2 ^ n) / 2 ^ n = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlow]
        rw [hdiv]; rfl

lemma sum_testBit_eq (n : ℕ) (k : ℕ) (hk : k < 2 ^ n) :
    (∑ i : Fin n, if k.testBit i.val then 2 ^ i.val else 0) = k := by
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < n
  · exact nat_bit_sum_testBit n (fun i => k.testBit i.val) ⟨m, hm⟩
  · have hnm : n ≤ m := Nat.le_of_not_lt hm
    have h1 := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (nat_bit_sum_lt n (fun i => k.testBit i.val))
      (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hnm))
    have h2 := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hnm))
    rw [h1, h2]

/-- Canonical little-endian binary equivalence `Basis n ≃ Fin (2 ^ n)`. -/
def basisEquiv (n : ℕ) : Basis n ≃ Fin (2 ^ n) where
  toFun b := ⟨∑ i : Fin n, if b i then 2 ^ i.val else 0, nat_bit_sum_lt n b⟩
  invFun k i := k.val.testBit i.val
  left_inv b := by funext i; exact nat_bit_sum_testBit n b i
  right_inv k := Fin.ext (sum_testBit_eq n k.val k.isLt)

@[simp] lemma basisEquiv_symm_apply (n : ℕ) (k : Fin (2 ^ n)) (i : Fin n) :
    (basisEquiv n).symm k i = k.val.testBit i.val := rfl

/-- Compile one `Instr gatesHT n` (`H` or `Toffoli`) into `≤ 3` exact `RealGate n`s! -/
def htInstrToRealGates {n : ℕ} (i : Instr gatesHT n) : List (RealGate n) :=
  match i with
  | ⟨⟨0, h0⟩, t⟩ => [RealGate.H (t ⟨0, by simp [gatesHT, gateH]⟩)]
  | ⟨⟨1, h1⟩, t⟩ =>
      let a := t ⟨0, by simp [gatesHT, gateToffoli]⟩
      let b := t ⟨1, by simp [gatesHT, gateToffoli]⟩
      let c := t ⟨2, by simp [gatesHT, gateToffoli]⟩
      have hab : a ≠ b := fun h => by have := congrArg Fin.val (t.injective h); simp at this
      have hac : a ≠ c := fun h => by have := congrArg Fin.val (t.injective h); simp at this
      have hbc : b ≠ c := fun h => by have := congrArg Fin.val (t.injective h); simp at this
      [RealGate.H c, RealGate.CCZ a b c hab hac hbc, RealGate.H c]
  | ⟨⟨_ + 2, hlt⟩, _⟩ => absurd hlt (by simp [gatesHT])

/-- Compile a `gatesHT` circuit to a non-empty `RealGate n` list (padding `[]` with `[H out, H out]`). -/
def htGatesToRealGates {n : ℕ} (out : Fin n) (gs : List (Instr gatesHT n)) : List (RealGate n) :=
  let rg := gs.flatMap htInstrToRealGates
  if rg = [] then [RealGate.H out, RealGate.H out] else rg

lemma htGatesToRealGates_pos {n : ℕ} (out : Fin n) (gs : List (Instr gatesHT n)) :
    1 ≤ (htGatesToRealGates out gs).length := by
  unfold htGatesToRealGates
  dsimp only
  split_ifs with h
  · simp
  · exact Nat.pos_of_ne_zero (List.length_pos_iff.mpr h).ne'

lemma htGatesToRealGates_length_le {n : ℕ} (out : Fin n) (gs : List (Instr gatesHT n)) :
    (htGatesToRealGates out gs).length ≤ 3 * gs.length + 2 := by
  unfold htGatesToRealGates
  dsimp only
  split_ifs
  · simp
  · have hflat : ∀ l : List (Instr gatesHT n), (l.flatMap htInstrToRealGates).length ≤ 3 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons hd tl ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        have hhd : (htInstrToRealGates hd).length ≤ 3 := by
          rcases hd with ⟨⟨g, hg⟩, t⟩
          match g, hg with
          | 0, _ => simp [htInstrToRealGates]
          | 1, _ => simp [htInstrToRealGates]
          | _ + 2, hlt => exact absurd hlt (by simp [gatesHT])
        omega
    have := hflat gs; omega

lemma bitFlip_testBit {n : ℕ} (q : Fin n) (k : Fin (2 ^ n)) (w : Fin n) :
    (bitFlip n q k).val.testBit w.val = if w = q then !k.val.testBit q.val else k.val.testBit w.val := by
  unfold bitFlip
  dsimp only
  rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases hw : w = q
  · subst hw; simp [Bool.bne_true]
  · have hne : q.val ≠ w.val := fun h => hw (Fin.ext h.symm)
    simp [hw, hne]

lemma realGate_H_apply {n : ℕ} (q : Fin n) (r c : Fin (2 ^ n)) :
    (RealGate.H q).mat r c =
      if ∀ w : Fin n, w ≠ q → r.val.testBit w.val = c.val.testBit w.val then
        (if r.val.testBit q.val && c.val.testBit q.val then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹
         else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
      else 0 := by
  have hmat : (RealGate.H q).mat =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • σX n q + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • σZ n q := by
    simp [RealGate.mat, RealGate.pauliTerms, pauliXZHamMat, PauliXZTerm.toMatrix,
      pauliOpsMat, pauliXZMat, embedOp_singleEmb_matX2_eq_σX, embedOp_singleEmb_matZ2_eq_σZ]
  rw [hmat, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have hX : σX n q r c = if r = bitFlip n q c then 1 else 0 := rfl
  have hZ : σZ n q r c = if r = c then (if c.val.testBit q.val then -1 else 1) else 0 := rfl
  rw [hX, hZ]
  have hne_flip : bitFlip n q c ≠ c := by
    intro heq
    have := congrArg (fun x : Fin (2 ^ n) => x.val.testBit q.val) heq
    rw [bitFlip_testBit, if_pos rfl] at this
    cases hc : c.val.testBit q.val <;> simp [hc] at this
  have h_off : (∀ w : Fin n, w ≠ q → r.val.testBit w.val = c.val.testBit w.val) ↔
      (r = c ∨ r = bitFlip n q c) := by
    constructor
    · intro hall
      by_cases hq : r.val.testBit q.val = c.val.testBit q.val
      · left; apply (basisEquiv n).symm.injective; funext w
        by_cases hw : w = q
        · subst hw; exact hq
        · exact hall w hw
      · right; apply (basisEquiv n).symm.injective; funext w
        simp only [basisEquiv_symm_apply, bitFlip_testBit]
        by_cases hw : w = q
        · subst hw; rw [if_pos rfl]; cases hr : r.val.testBit w.val <;> cases hc : c.val.testBit w.val <;> simp_all
        · rw [if_neg hw]; exact hall w hw
    · rintro (rfl | rfl) w hw
      · rfl
      · rw [bitFlip_testBit, if_neg hw]
  by_cases hrc : r = c
  · subst hrc
    rw [if_neg hne_flip.symm, if_pos rfl, if_pos (h_off.mpr (Or.inl rfl))]
    cases hc : r.val.testBit q.val <;> simp [hc]
  · by_cases hrf : r = bitFlip n q c
    · subst hrf
      rw [if_pos rfl, if_neg hne_flip, if_pos (h_off.mpr (Or.inr rfl)), bitFlip_testBit, if_pos rfl]
      cases hc : c.val.testBit q.val <;> simp [hc]
    · have hno : ¬(∀ w : Fin n, w ≠ q → r.val.testBit w.val = c.val.testBit w.val) := by
        rw [h_off]; push_neg; exact ⟨hrc, hrf⟩
      rw [if_neg hrf, if_neg hrc, if_neg hno]; simp

lemma realGate_CCZ_apply {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (r k : Fin (2 ^ n)) :
    (RealGate.CCZ a b c hab hac hbc).mat r k =
      if r = k then (if r.val.testBit a.val && r.val.testBit b.val && r.val.testBit c.val then -1 else 1) else 0 := by
  have hmat : (RealGate.CCZ a b c hab hac hbc).mat =
      ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) +
      ((1 / 4 : ℝ) : ℂ) • σZ n a + ((1 / 4 : ℝ) : ℂ) • σZ n b + ((1 / 4 : ℝ) : ℂ) • σZ n c +
      ((-(1 / 4) : ℝ) : ℂ) • (σZ n a * σZ n b) +
      ((-(1 / 4) : ℝ) : ℂ) • (σZ n a * σZ n c) +
      ((-(1 / 4) : ℝ) : ℂ) • (σZ n b * σZ n c) +
      ((1 / 4 : ℝ) : ℂ) • (σZ n a * σZ n b * σZ n c) := by
    simp only [RealGate.mat, RealGate.pauliTerms, pauliXZHamMat, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, PauliXZTerm.toMatrix, pauliOpsMat, pauliXZMat,
      Matrix.mul_one, embedOp_singleEmb_matZ2_eq_σZ, Matrix.mul_assoc]
    abel
  have hdiag2 : ∀ (p q : Fin n) (x y : Fin (2 ^ n)),
      (σZ n p * σZ n q) x y =
      if x = y then (if x.val.testBit p.val then -1 else 1) * (if x.val.testBit q.val then -1 else 1) else 0 := by
    intro p q x y
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · by_cases hxy : x = y
      · subst hxy; simp [σZ]
      · simp [σZ, hxy]
    · intro j _ hj; simp [σZ, Ne.symm hj]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hdiag3 : ∀ (x y : Fin (2 ^ n)),
      (σZ n a * σZ n b * σZ n c) x y =
      if x = y then (if x.val.testBit a.val then -1 else 1) *
        (if x.val.testBit b.val then -1 else 1) * (if x.val.testBit c.val then -1 else 1) else 0 := by
    intro x y
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [hdiag2 a b x x, if_pos rfl]
      by_cases hxy : x = y
      · subst hxy; simp [σZ]
      · simp [σZ, hxy]
    · intro j _ hj; rw [hdiag2 a b x j, if_neg (Ne.symm hj), zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hmat]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hdiag2, hdiag3]
  by_cases hrk : r = k
  · subst hrk
    simp only [↓reduceIte, σZ, Matrix.of_apply]
    cases ha : r.val.testBit a.val <;> cases hb : r.val.testBit b.val <;> cases hc : r.val.testBit c.val <;>
      norm_num
  · simp [σZ, hrk]

theorem htInstrToRealGates_mat {n : ℕ} (i : Instr gatesHT n) :
    gateListMat (htInstrToRealGates i) =
      i.matrix.submatrix (basisEquiv n).symm (basisEquiv n).symm := by
  rcases i with ⟨⟨g, hg⟩, t⟩
  match g, hg with
  | 0, h0 =>
    ext r k
    set q := t ⟨0, by simp [gatesHT, gateH]⟩
    change ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) * (RealGate.H q).mat) r k =
      if ∀ w : Fin n, (∀ a : Fin 1, t a ≠ w) → r.val.testBit w.val = k.val.testBit w.val then
        (if r.val.testBit q.val && k.val.testBit q.val then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹
         else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
      else 0
    rw [Matrix.one_mul, realGate_H_apply q r k]
    have hoff : (∀ w : Fin n, w ≠ q → r.val.testBit w.val = k.val.testBit w.val) ↔
        (∀ w : Fin n, (∀ a : Fin 1, t a ≠ w) → r.val.testBit w.val = k.val.testBit w.val) := by
      constructor
      · intro h w hw; exact h w (fun heq => hw 0 heq.symm)
      · intro h w hw; exact h w (fun a => by fin_cases a; exact hw.symm)
    by_cases h : ∀ w : Fin n, w ≠ q → r.val.testBit w.val = k.val.testBit w.val
    · rw [if_pos h, if_pos (hoff.mp h)]
    · rw [if_neg h, if_neg (mt hoff.mpr h)]
  | 1, h1 =>
    set a := t ⟨0, by simp [gatesHT, gateToffoli]⟩
    set b := t ⟨1, by simp [gatesHT, gateToffoli]⟩
    set c := t ⟨2, by simp [gatesHT, gateToffoli]⟩
    have hab : a ≠ b := fun h => by have := congrArg Fin.val (t.injective h); simp [a, b] at this
    have hac : a ≠ c := fun h => by have := congrArg Fin.val (t.injective h); simp [a, c] at this
    have hbc : b ≠ c := fun h => by have := congrArg Fin.val (t.injective h); simp [b, c] at this
    ext r k
    simp only [htInstrToRealGates, gateListMat, Matrix.one_mul, Matrix.submatrix_apply]
    have h1eq : ((RealGate.H c).mat * (RealGate.CCZ a b c hab hac hbc).mat * (RealGate.H c).mat) r k =
        if r = (if k.val.testBit a.val && k.val.testBit b.val then bitFlip n c k else k) then 1 else 0 := by
      rw [Matrix.mul_apply]
      have hH_sum : ∀ (f : Fin (2 ^ n) → ℂ),
          ∑ j : Fin (2 ^ n), f j * (RealGate.H c).mat j k =
          f k * (RealGate.H c).mat k k + f (bitFlip n c k) * (RealGate.H c).mat (bitFlip n c k) k := by
        intro f
        have hne : k ≠ bitFlip n c k := by
          intro heq
          have := congrArg (fun x : Fin (2 ^ n) => x.val.testBit c.val) heq
          rw [bitFlip_testBit, if_pos rfl] at this
          cases hck : k.val.testBit c.val <;> simp [hck] at this
        rw [← Finset.sum_subset (Finset.subset_univ ({k, bitFlip n c k} : Finset (Fin (2 ^ n))))]
        · rw [Finset.sum_pair hne]
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have h0 : (RealGate.H c).mat j k = 0 := by
            rw [realGate_H_apply]
            rw [if_neg]; intro hall
            by_cases hjc : j.val.testBit c.val = k.val.testBit c.val
            · apply hj.1; apply (basisEquiv n).symm.injective; funext w
              by_cases hw : w = c
              · subst hw; exact hjc
              · exact hall w hw
            · apply hj.2; apply (basisEquiv n).symm.injective; funext w
              simp only [basisEquiv_symm_apply, bitFlip_testBit]
              by_cases hw : w = c
              · subst hw; rw [if_pos rfl]
                cases h1' : j.val.testBit c.val <;> cases h2' : k.val.testBit c.val <;> simp_all
              · rw [if_neg hw]; exact hall w hw
          rw [h0, mul_zero]
      have hHC_eq : ∀ j : Fin (2 ^ n),
          ((RealGate.H c).mat * (RealGate.CCZ a b c hab hac hbc).mat) r j =
          (RealGate.H c).mat r j *
            (if j.val.testBit a.val && j.val.testBit b.val && j.val.testBit c.val then -1 else 1) := by
        intro j
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · rw [realGate_CCZ_apply, if_pos rfl]
        · intro m _ hm; rw [realGate_CCZ_apply, if_neg hm, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hH_sum, hHC_eq, hHC_eq]
      have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hfa : (bitFlip n c k).val.testBit a.val = k.val.testBit a.val := by
        rw [bitFlip_testBit, if_neg hac]
      have hfb : (bitFlip n c k).val.testBit b.val = k.val.testBit b.val := by
        rw [bitFlip_testBit, if_neg hbc]
      have hfc : (bitFlip n c k).val.testBit c.val = !k.val.testBit c.val := by
        rw [bitFlip_testBit, if_pos rfl]
      by_cases hoff : ∀ w : Fin n, w ≠ c → r.val.testBit w.val = k.val.testBit w.val
      · have hoff_f : ∀ w : Fin n, w ≠ c → r.val.testBit w.val = (bitFlip n c k).val.testBit w.val := by
          intro w hw; rw [bitFlip_testBit, if_neg hw]; exact hoff w hw
        have hself : ∀ w : Fin n, w ≠ c → k.val.testBit w.val = k.val.testBit w.val := fun _ _ => rfl
        have hflp : ∀ w : Fin n, w ≠ c → (bitFlip n c k).val.testBit w.val = k.val.testBit w.val := by
          intro w hw; rw [bitFlip_testBit, if_neg hw]
        rw [realGate_H_apply c r k, realGate_H_apply c r (bitFlip n c k),
          realGate_H_apply c k k, realGate_H_apply c (bitFlip n c k) k,
          if_pos hoff, if_pos hoff_f, if_pos hself, if_pos hflp, hfa, hfb, hfc]
        have hr_cases : r = k ∨ r = bitFlip n c k := by
          by_cases hrc : r.val.testBit c.val = k.val.testBit c.val
          · left; apply (basisEquiv n).symm.injective; funext w
            by_cases hw : w = c
            · subst hw; exact hrc
            · exact hoff w hw
          · right; apply (basisEquiv n).symm.injective; funext w
            simp only [basisEquiv_symm_apply, bitFlip_testBit]
            by_cases hw : w = c
            · subst hw; rw [if_pos rfl]
              cases h1' : r.val.testBit c.val <;> cases h2' : k.val.testBit c.val <;> simp_all
            · rw [if_neg hw]; exact hoff w hw
        have hne : bitFlip n c k ≠ k := by
          intro heq
          have := congrArg (fun x : Fin (2 ^ n) => x.val.testBit c.val) heq
          rw [bitFlip_testBit, if_pos rfl] at this
          cases hck : k.val.testBit c.val <;> simp [hck] at this
        have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by rw [sq]; exact hs
        rcases hr_cases with rfl | rfl
        · cases hka : r.val.testBit a.val <;> cases hkb : r.val.testBit b.val <;> cases hkc : r.val.testBit c.val <;>
            simp [hne.symm, hka, hkb, hkc] <;> ring_nf <;> simp [hs2] <;> norm_num
        · rw [bitFlip_testBit, if_pos rfl]
          cases hka : k.val.testBit a.val <;> cases hkb : k.val.testBit b.val <;> cases hkc : k.val.testBit c.val <;>
            simp [hne, hka, hkb, hkc] <;> ring_nf <;> simp [hs2] <;> norm_num
      · have hoff_f : ¬(∀ w : Fin n, w ≠ c → r.val.testBit w.val = (bitFlip n c k).val.testBit w.val) := by
          intro h; apply hoff; intro w hw; rw [h w hw, bitFlip_testBit, if_neg hw]
        have hne1 : r ≠ k := fun h => hoff (fun w _ => h ▸ rfl)
        have hne2 : r ≠ bitFlip n c k := fun h => hoff_f (fun w _ => h ▸ rfl)
        rw [realGate_H_apply c r k, realGate_H_apply c r (bitFlip n c k), if_neg hoff, if_neg hoff_f]
        split_ifs <;> simp_all
    rw [h1eq]
    -- Match with `Instr.matrix` of `gateToffoli`
    change (if r = (if k.val.testBit a.val && k.val.testBit b.val then bitFlip n c k else k) then (1 : ℂ) else 0) =
      if ∀ w : Fin n, (∀ j : Fin 3, t j ≠ w) → r.val.testBit w.val = k.val.testBit w.val then
        (if (fun j : Fin 3 => r.val.testBit (t j).val) =
          ![k.val.testBit a.val, k.val.testBit b.val,
            xor (k.val.testBit c.val) (k.val.testBit a.val && k.val.testBit b.val)] then 1 else 0)
      else 0
    have hiff : (r = if k.val.testBit a.val && k.val.testBit b.val then bitFlip n c k else k) ↔
        ((∀ w : Fin n, (∀ j : Fin 3, t j ≠ w) → r.val.testBit w.val = k.val.testBit w.val) ∧
         (fun j : Fin 3 => r.val.testBit (t j).val) =
          ![k.val.testBit a.val, k.val.testBit b.val,
            xor (k.val.testBit c.val) (k.val.testBit a.val && k.val.testBit b.val)]) := by
      constructor
      · intro hr; subst hr
        split_ifs with hab_on
        · refine ⟨fun w hw => ?_, ?_⟩
          · rw [bitFlip_testBit, if_neg (fun heq => hw 2 heq.symm)]
          · funext j; fin_cases j
            · change (bitFlip n c k).val.testBit a.val = _; rw [bitFlip_testBit, if_neg hac]; rfl
            · change (bitFlip n c k).val.testBit b.val = _; rw [bitFlip_testBit, if_neg hbc]; rfl
            · change (bitFlip n c k).val.testBit c.val = _; rw [bitFlip_testBit, if_pos rfl]; simp [hab_on]
        · refine ⟨fun _ _ => rfl, ?_⟩
          funext j; fin_cases j
          · rfl
          · rfl
          · change k.val.testBit c.val = _; simp [hab_on]
      · rintro ⟨hoff, hon⟩
        apply (basisEquiv n).symm.injective
        funext w
        simp only [basisEquiv_symm_apply]
        by_cases hwa : w = a
        · subst hwa
          have h0 : r.val.testBit a.val = k.val.testBit a.val := congrFun hon 0
          split_ifs <;> simp [h0, bitFlip_testBit, hac, Fin.val_ne_of_ne hac]
        · by_cases hwb : w = b
          · subst hwb
            have h1' : r.val.testBit b.val = k.val.testBit b.val := congrFun hon 1
            split_ifs <;> simp [h1', bitFlip_testBit, hbc, Fin.val_ne_of_ne hbc]
          · by_cases hwc : w = c
            · subst hwc
              have h2' : r.val.testBit c.val = xor (k.val.testBit c.val) (k.val.testBit a.val && k.val.testBit b.val) :=
                congrFun hon 2
              split_ifs with hab_on <;> simp [h2', bitFlip_testBit, hab_on]
            · have hnot : ∀ j : Fin 3, t j ≠ w := by
                intro j; fin_cases j
                · exact Ne.symm hwa
                · exact Ne.symm hwb
                · exact Ne.symm hwc
              have hw := hoff w hnot
              split_ifs <;> simp [hw, bitFlip_testBit, hwc, Fin.val_ne_of_ne hwc]
    by_cases hr : r = if k.val.testBit a.val && k.val.testBit b.val then bitFlip n c k else k
    · rw [if_pos hr]
      have ⟨h1', h2'⟩ := hiff.mp hr
      rw [if_pos h1', if_pos h2']
    · rw [if_neg hr]
      by_cases h1' : ∀ w : Fin n, (∀ j : Fin 3, t j ≠ w) → r.val.testBit w.val = k.val.testBit w.val
      · rw [if_pos h1']
        have h2' : ¬((fun j : Fin 3 => r.val.testBit (t j).val) =
            ![k.val.testBit a.val, k.val.testBit b.val,
              xor (k.val.testBit c.val) (k.val.testBit a.val && k.val.testBit b.val)]) :=
          fun h2' => hr (hiff.mpr ⟨h1', h2'⟩)
        rw [if_neg h2']
      · rw [if_neg h1']
  | _ + 2, hlt => exact absurd hlt (by simp [gatesHT])

theorem htGatesToRealGates_mat {n : ℕ} (out : Fin n) (gs : List (Instr gatesHT n)) :
    gateListMat (htGatesToRealGates out gs) =
      (circuitMatrix gs).submatrix (basisEquiv n).symm (basisEquiv n).symm := by
  have hflat : ∀ l : List (Instr gatesHT n),
      gateListMat (l.flatMap htInstrToRealGates) =
      (circuitMatrix l).submatrix (basisEquiv n).symm (basisEquiv n).symm := by
    intro l
    induction l with
    | nil =>
      ext r k
      simp [gateListMat, circuitMatrix, Matrix.submatrix_apply, Matrix.one_apply]
    | cons hd tl ih =>
      rw [List.flatMap_cons, gateListMat_append, ih, htInstrToRealGates_mat, circuitMatrix,
        Matrix.submatrix_mul_equiv]
  unfold htGatesToRealGates
  dsimp only
  split_ifs with h
  · have hnil : gs = [] := by
      cases gs with
      | nil => rfl
      | cons hd tl =>
        exfalso
        have hne : htInstrToRealGates hd ≠ [] := by
          rcases hd with ⟨⟨g, hg⟩, t⟩
          match g, hg with
          | 0, _ => simp [htInstrToRealGates]
          | 1, _ => simp [htInstrToRealGates]
          | _ + 2, hlt => exact absurd hlt (by simp [gatesHT])
        simp [hne] at h
    subst hnil
    simp only [gateListMat, Matrix.one_mul, RealGate.mat_sq]
    ext r k; simp [circuitMatrix, Matrix.submatrix_apply, Matrix.one_apply]
  · exact hflat gs

/-- Ancilla wire list `[m, m + 1, ..., m + a - 1]` for a `Verifier G`. -/
def verifierAncList {G : GateSet} (W : Verifier G) : List (Fin (W.proofQubits + W.ancillaQubits)) :=
  (List.finRange W.ancillaQubits).map (Fin.natAdd W.proofQubits)

/-- Abstract Rayleigh-quotient bridge for ANY `W : Verifier gatesHT` (avoids unfolding concrete
    repetition counts inside matrix arithmetic!). -/
lemma htVerifier_to_realGates_bridge (W : Verifier gatesHT) :
    let n := W.proofQubits + W.ancillaQubits
    let gs := htGatesToRealGates W.output W.gates
    let anc := verifierAncList W
    (∀ φ : W.Proof → ℂ,
      let ψ : Fin (2 ^ n) → ℂ := fun k => (W.ancillaZero *ᵥ φ) ((basisEquiv n).symm k)
      vNormSq ψ = (∑ p : W.Proof, ‖φ p‖ ^ 2) ∧
      ancProjector anc *ᵥ ψ = 0 ∧
      (star (gateListMat gs *ᵥ ψ) ⬝ᵥ (outProjector W.output *ᵥ (gateListMat gs *ᵥ ψ))).re =
        (star φ ⬝ᵥ (W.acceptanceOperator *ᵥ φ)).re) ∧
    (∀ ψ : Fin (2 ^ n) → ℂ, ancProjector anc *ᵥ ψ = 0 →
      ∃ φ : W.Proof → ℂ,
        vNormSq ψ = (∑ p : W.Proof, ‖φ p‖ ^ 2) ∧
        (star (gateListMat gs *ᵥ ψ) ⬝ᵥ (outProjector W.output *ᵥ (gateListMat gs *ᵥ ψ))).re =
          (star φ ⬝ᵥ (W.acceptanceOperator *ᵥ φ)).re) := by
  intro n gs anc
  have hU_eq : gateListMat gs = W.unitary.submatrix (basisEquiv n).symm (basisEquiv n).symm :=
    htGatesToRealGates_mat W.output W.gates
  have hP1_mulVec : ∀ (q : Fin n) (v : Fin (2 ^ n) → ℂ) (x : Fin (2 ^ n)),
      (embedOp (singleEmb n q) matP1 *ᵥ v) x =
      (if x.val.testBit q.val then (1 : ℂ) else 0) * v x := by
    intro q v x
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
    · simp only [embedOp, sameOutside, ↓reduceIte, matP1_apply]
      have htb := extractBits_testBit (singleEmb n q) x 0
      simp only [singleEmb_apply] at htb
      cases hbit : x.val.testBit q.val
      · have hne1 : extractBits (singleEmb n q) x ≠ 1 := by
          intro h1; rw [h1] at htb; simp at htb; rw [hbit] at htb; cases htb
        simp [hne1]
      · have heq1 : extractBits (singleEmb n q) x = 1 := by
          have hlt := (extractBits (singleEmb n q) x).isLt
          apply Fin.ext
          have h0 : (extractBits (singleEmb n q) x).val = 0 ∨ (extractBits (singleEmb n q) x).val = 1 := by omega
          rcases h0 with h0 | h1
          · rw [h0] at htb; simp at htb; rw [hbit] at htb; cases htb
          · exact h1
        simp [heq1]
    · intro j _ hj
      have h0 : embedOp (singleEmb n q) matP1 x j = 0 := by
        change (if sameOutside (singleEmb n q) x j then
          matP1 (extractBits (singleEmb n q) x) (extractBits (singleEmb n q) j) else 0) = 0
        split_ifs with hsame
        · simp only [matP1_apply]
          split_ifs with h11
          · exfalso; apply hj; apply (basisEquiv n).symm.injective; funext w
            by_cases hw : w = q
            · subst hw
              have h1' := extractBits_testBit (singleEmb n w) x 0
              have h2'' := extractBits_testBit (singleEmb n w) j 0
              rw [h11.1] at h1'; rw [h11.2] at h2''; simpa [singleEmb] using h2''.symm.trans h1'
            · exact (hsame w (fun a => by fin_cases a; exact Ne.symm hw)).symm
          · rfl
        · rfl
      rw [h0, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hanc_diag : ∀ (l : List (Fin n)) (v : Fin (2 ^ n) → ℂ) (x : Fin (2 ^ n)),
      (ancProjector l *ᵥ v) x =
      (if ∃ a ∈ l, x.val.testBit a.val = true then (1 : ℂ) else 0) * v x := by
    intro l v x
    simp [ancProjector, Matrix.mulVec_diagonal]
  have hlift : ∀ φ : W.Proof → ℂ,
      let ψ : Fin (2 ^ n) → ℂ := fun k => (W.ancillaZero *ᵥ φ) ((basisEquiv n).symm k)
      vNormSq ψ = (∑ p : W.Proof, ‖φ p‖ ^ 2) ∧
      ancProjector anc *ᵥ ψ = 0 ∧
      (star (gateListMat gs *ᵥ ψ) ⬝ᵥ (outProjector W.output *ᵥ (gateListMat gs *ᵥ ψ))).re =
        (star φ ⬝ᵥ (W.acceptanceOperator *ᵥ φ)).re := by
    intro φ ψ
    have hmul_sub : ∀ (A : Matrix W.Wire W.Wire ℂ) (v : W.Wire → ℂ) (k : Fin (2 ^ n)),
        (A.submatrix (basisEquiv n).symm (basisEquiv n).symm *ᵥ (fun j => v ((basisEquiv n).symm j))) k =
        (A *ᵥ v) ((basisEquiv n).symm k) := by
      intro A v k
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      exact (basisEquiv n).symm.sum_comp (fun w => A ((basisEquiv n).symm k) w * v w)
    have hanc_eval : ∀ w : W.Wire,
        (W.ancillaZero *ᵥ φ) w =
        if ∀ a : Fin W.ancillaQubits, w (Fin.natAdd W.proofQubits a) = false then
          φ (fun p => w (Fin.castAdd W.ancillaQubits p))
        else 0 := by
      intro w
      simp only [Matrix.mulVec, dotProduct, Verifier.ancillaZero, Matrix.of_apply]
      by_cases h0 : ∀ a : Fin W.ancillaQubits, w (Fin.natAdd W.proofQubits a) = false
      · rw [if_pos h0]
        let p0 : W.Proof := fun p => w (Fin.castAdd W.ancillaQubits p)
        rw [Finset.sum_eq_single p0]
        · have hw : w = W.initialState p0 := by
            funext i
            refine Fin.addCases (fun p => ?_) (fun a => ?_) i
            · simp [Verifier.initialState, Fin.append_left, p0]
            · simp [Verifier.initialState, Fin.append_right, h0 a]
          simp [hw, Verifier.initialState, Fin.append_left]
        · intro p _ hp
          have hne : w ≠ W.initialState p := by
            intro heq; apply hp; funext j
            have := congrFun heq (Fin.castAdd W.ancillaQubits j)
            simpa [Verifier.initialState, Fin.append_left, p0] using this.symm
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · rw [if_neg h0]
        refine Finset.sum_eq_zero fun p _ => ?_
        have hne : w ≠ W.initialState p := by
          intro heq; apply h0; intro a
          have := congrFun heq (Fin.natAdd W.proofQubits a)
          simpa [Verifier.initialState, Fin.append_right] using this
        simp [hne]
    have hvnorm : vNormSq ψ = ∑ p : W.Proof, ‖φ p‖ ^ 2 := by
      rw [vNormSq]
      simp only [Complex.normSq_eq_norm_sq]
      have h1 : (∑ k : Fin (2 ^ n), ‖ψ k‖ ^ 2) = ∑ w : W.Wire, ‖(W.ancillaZero *ᵥ φ) w‖ ^ 2 :=
        (basisEquiv n).symm.sum_comp (fun w => ‖(W.ancillaZero *ᵥ φ) w‖ ^ 2)
      rw [h1]
      have hdot : ∀ v : W.Wire → ℂ, (∑ w : W.Wire, ‖v w‖ ^ 2) = (star v ⬝ᵥ v).re := by
        intro v; rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [Complex.mul_re]
      rw [hdot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        ancillaZero_isometry W, Matrix.one_mulVec, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.mul_re]
    have hanc0 : ancProjector anc *ᵥ ψ = 0 := by
      funext k
      rw [Pi.zero_apply, hanc_diag anc ψ k]
      by_cases hall : ∀ a : Fin W.ancillaQubits, k.val.testBit (Fin.natAdd W.proofQubits a).val = false
      · have hno : ¬(∃ q ∈ anc, k.val.testBit q.val = true) := by
          rintro ⟨q, hq, hbit⟩
          rcases List.mem_map.mp hq with ⟨a, _, rfl⟩
          rw [hall a] at hbit; cases hbit
        rw [if_neg hno, zero_mul]
      · have hψ0 : ψ k = 0 := by
          dsimp only [ψ]; rw [hanc_eval]; exact if_neg hall
        rw [hψ0, mul_zero]
    have hray : (star (gateListMat gs *ᵥ ψ) ⬝ᵥ (outProjector W.output *ᵥ (gateListMat gs *ᵥ ψ))).re =
        (star φ ⬝ᵥ (W.acceptanceOperator *ᵥ φ)).re := by
      have hout_sub : outProjector W.output =
          W.acceptProjector.submatrix (basisEquiv n).symm (basisEquiv n).symm := by
        ext r k
        dsimp only [outProjector, Verifier.acceptProjector]
        rw [Matrix.submatrix_apply, Matrix.diagonal_apply]
        by_cases hrk : r = k
        · subst hrk
          rw [if_pos rfl]
          change (if sameOutside (singleEmb n W.output) r r then
            matP1 (extractBits (singleEmb n W.output) r) (extractBits (singleEmb n W.output) r) else 0) =
            if r.val.testBit W.output.val = true then 1 else 0
          have hsame_rr : sameOutside (singleEmb n W.output) r r := fun _ _ => rfl
          rw [if_pos hsame_rr, matP1_apply]
          have htb := extractBits_testBit (singleEmb n W.output) r 0
          simp only [singleEmb_apply] at htb
          cases hbit : r.val.testBit W.output.val
          · have hne1 : extractBits (singleEmb n W.output) r ≠ 1 := by
              intro h1; rw [h1] at htb; simp at htb; rw [hbit] at htb; cases htb
            simp [hne1]
          · have heq1 : extractBits (singleEmb n W.output) r = 1 := by
              have hlt := (extractBits (singleEmb n W.output) r).isLt
              apply Fin.ext
              have h0 : (extractBits (singleEmb n W.output) r).val = 0 ∨
                  (extractBits (singleEmb n W.output) r).val = 1 := by omega
              rcases h0 with h0 | h1
              · rw [h0] at htb; simp at htb; rw [hbit] at htb; cases htb
              · exact h1
            simp [heq1]
        · have hne : (basisEquiv n).symm r ≠ (basisEquiv n).symm k := fun h => hrk ((basisEquiv n).symm.injective h)
          rw [if_neg hne]
          change (if sameOutside (singleEmb n W.output) r k then
            matP1 (extractBits (singleEmb n W.output) r) (extractBits (singleEmb n W.output) k) else 0) = 0
          split_ifs with hsame
          · simp only [matP1_apply]
            split_ifs with h11
            · exfalso; apply hrk; apply (basisEquiv n).symm.injective; funext w
              by_cases hw : w = W.output
              · subst hw
                have h1' := extractBits_testBit (singleEmb n W.output) r 0
                have h2' := extractBits_testBit (singleEmb n W.output) k 0
                rw [h11.1] at h1'; rw [h11.2] at h2'; simpa [singleEmb] using h1'.symm.trans h2'
              · exact hsame w (fun a => by fin_cases a; exact Ne.symm hw)
            · rfl
          · rfl
      have hUψ : gateListMat gs *ᵥ ψ = fun k => (W.unitary *ᵥ (W.ancillaZero *ᵥ φ)) ((basisEquiv n).symm k) := by
        funext k; rw [hU_eq]; exact hmul_sub W.unitary (W.ancillaZero *ᵥ φ) k
      have hPUψ : outProjector W.output *ᵥ (gateListMat gs *ᵥ ψ) =
          fun k => (W.acceptProjector *ᵥ (W.unitary *ᵥ (W.ancillaZero *ᵥ φ))) ((basisEquiv n).symm k) := by
        funext k; rw [hout_sub, hUψ]; exact hmul_sub W.acceptProjector (W.unitary *ᵥ (W.ancillaZero *ᵥ φ)) k
      rw [hPUψ, hUψ, dotProduct]
      simp only [Pi.star_apply]
      have hsum := (basisEquiv n).symm.sum_comp
        (fun w => star ((W.unitary *ᵥ (W.ancillaZero *ᵥ φ)) w) *
          (W.acceptProjector *ᵥ (W.unitary *ᵥ (W.ancillaZero *ᵥ φ))) w)
      rw [hsum]
      change (star (W.unitary *ᵥ (W.ancillaZero *ᵥ φ)) ⬝ᵥ
          (W.acceptProjector *ᵥ (W.unitary *ᵥ (W.ancillaZero *ᵥ φ)))).re = _
      simp only [Verifier.acceptanceOperator, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    exact ⟨hvnorm, hanc0, hray⟩
  refine ⟨hlift, fun ψ hψanc => ?_⟩
  let φ : W.Proof → ℂ := fun p => ψ (basisEquiv n (W.initialState p))
  have hzero_on_bad : ∀ k : Fin (2 ^ n),
      (∃ a : Fin W.ancillaQubits, k.val.testBit (Fin.natAdd W.proofQubits a).val = true) → ψ k = 0 := by
    intro k ⟨a, ha⟩
    have hk0 := congrFun hψanc k
    rw [Pi.zero_apply, hanc_diag anc ψ k] at hk0
    have hex : ∃ q ∈ anc, k.val.testBit q.val = true :=
      ⟨Fin.natAdd W.proofQubits a, List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩, ha⟩
    rw [if_pos hex, one_mul] at hk0
    exact hk0
  have hψ_eq : ψ = fun k => (W.ancillaZero *ᵥ φ) ((basisEquiv n).symm k) := by
    funext k
    simp only [Matrix.mulVec, dotProduct, Verifier.ancillaZero, Matrix.of_apply]
    by_cases hall : ∀ a : Fin W.ancillaQubits, k.val.testBit (Fin.natAdd W.proofQubits a).val = false
    · let p0 : W.Proof := fun p => k.val.testBit (Fin.castAdd W.ancillaQubits p).val
      rw [Finset.sum_eq_single p0]
      · have hw : (basisEquiv n).symm k = W.initialState p0 := by
          funext i; refine Fin.addCases (fun p => ?_) (fun a => ?_) i
          · simp [Verifier.initialState, Fin.append_left, p0]
          · simpa [Verifier.initialState, Fin.append_right, Fin.val_natAdd] using hall a
        rw [if_pos hw, one_mul]
        dsimp only [φ]
        rw [← hw, Equiv.apply_symm_apply]
      · intro p _ hp
        have hne : (basisEquiv n).symm k ≠ W.initialState p := by
          intro heq; apply hp; funext j
          have := congrFun heq (Fin.castAdd W.ancillaQubits j)
          simpa [Verifier.initialState, Fin.append_left, p0] using this.symm
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · push_neg at hall
      obtain ⟨a, ha⟩ := hall
      have ha' : k.val.testBit (Fin.natAdd W.proofQubits a).val = true := by
        cases hb : k.val.testBit (Fin.natAdd W.proofQubits a).val <;> simp_all
      rw [hzero_on_bad k ⟨a, ha'⟩]
      symm; refine Finset.sum_eq_zero fun p _ => ?_
      have hne : (basisEquiv n).symm k ≠ W.initialState p := by
        intro heq
        have := congrFun heq (Fin.natAdd W.proofQubits a)
        simp only [basisEquiv_symm_apply, Verifier.initialState, Fin.append_right] at this
        rw [ha'] at this; cases this
      simp [hne]
  obtain ⟨hvnorm, _, hray⟩ := hlift φ
  refine ⟨φ, ?_, ?_⟩
  · rw [hψ_eq]; exact hvnorm
  · rw [hψ_eq]; exact hray

/-- Abstract Rayleigh transfer through `htCompileVerifier` for an opaque `V_af : Verifier gatesG2`
    (keeps concrete repetition counts like `R_amp = 2304` completely out of matrix proofs!). -/
lemma htCompile_realGates_of_rayleigh (V_af : Verifier gatesG2)
    (hY : ∃ φ : V_af.Proof → ℂ, (∑ p, ‖φ p‖ ^ 2 = 1) ∧
      (star φ ⬝ᵥ (V_af.acceptanceOperator *ᵥ φ)).re ≤ 1 / 144) :
    let W := htCompileVerifier V_af
    let n := W.proofQubits + W.ancillaQubits
    let gs := htGatesToRealGates W.output W.gates
    let anc := verifierAncList W
    ∃ ψ : Fin (2 ^ n) → ℂ, vNormSq ψ = 1 ∧ ancProjector anc *ᵥ ψ = 0 ∧
      (star (gateListMat gs *ᵥ ψ) ⬝ᵥ (outProjector W.output *ᵥ (gateListMat gs *ᵥ ψ))).re ≤ 1 / 144 := by
  intro W n gs anc
  have hE_eq : W.acceptanceOperator = V_af.acceptanceOperator :=
    htCompileVerifier_acceptanceOperator V_af
  obtain ⟨hlift, _⟩ := htVerifier_to_realGates_bridge W
  obtain ⟨φ, hφ1, hφle⟩ := hY
  obtain ⟨h1, h2, h3⟩ := hlift φ
  refine ⟨_, h1.trans hφ1, h2, ?_⟩
  rw [h3, hE_eq]; exact hφle

lemma htCompile_realGates_of_rayleigh_no (V_af : Verifier gatesG2)
    (hN : ∀ φ : V_af.Proof → ℂ, (∑ p, ‖φ p‖ ^ 2 = 1) →
      1 / 2 ≤ (star φ ⬝ᵥ (V_af.acceptanceOperator *ᵥ φ)).re) :
    let W := htCompileVerifier V_af
    let n := W.proofQubits + W.ancillaQubits
    let gs := htGatesToRealGates W.output W.gates
    let anc := verifierAncList W
    ∀ ψ : Fin (2 ^ n) → ℂ, ancProjector anc *ᵥ ψ = 0 →
      (1 / 2 : ℝ) * vNormSq ψ ≤
        (star (gateListMat gs *ᵥ ψ) ⬝ᵥ (outProjector W.output *ᵥ (gateListMat gs *ᵥ ψ))).re := by
  intro W n gs anc ψ hψanc
  have hE_eq : W.acceptanceOperator = V_af.acceptanceOperator :=
    htCompileVerifier_acceptanceOperator V_af
  obtain ⟨_, hproj⟩ := htVerifier_to_realGates_bridge W
  obtain ⟨φ, hvnorm, hray⟩ := hproj ψ hψanc
  rw [hvnorm, hray, hE_eq]
  let φ' : V_af.Proof → ℂ := φ
  change (1 / 2 : ℝ) * (∑ p : V_af.Proof, ‖φ' p‖ ^ 2) ≤ (star φ' ⬝ᵥ (V_af.acceptanceOperator *ᵥ φ')).re
  by_cases hφ0 : (∑ p : V_af.Proof, ‖φ' p‖ ^ 2) = 0
  · have hφ_zero : φ' = 0 := by
      funext p
      have hle : ‖φ' p‖ ^ 2 ≤ ∑ q : V_af.Proof, ‖φ' q‖ ^ 2 :=
        Finset.single_le_sum (fun q _ => sq_nonneg ‖φ' q‖) (Finset.mem_univ p)
      have h0 : ‖φ' p‖ ^ 2 = 0 := le_antisymm (hφ0 ▸ hle) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    rw [hφ0, hφ_zero]; simp
  · have hpos : 0 < ∑ p : V_af.Proof, ‖φ' p‖ ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hφ0)
    set r := Real.sqrt (∑ p : V_af.Proof, ‖φ' p‖ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = ∑ p : V_af.Proof, ‖φ' p‖ ^ 2 := Real.sq_sqrt hpos.le
    let φ1 : V_af.Proof → ℂ := fun p => ((r⁻¹ : ℝ) : ℂ) * φ' p
    have hφ1_norm : ∑ p : V_af.Proof, ‖φ1 p‖ ^ 2 = 1 := by
      simp only [φ1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
        mul_pow, ← Finset.mul_sum, ← hr_sq]
      field_simp [hr_pos.ne']
    have hge := hN φ1 hφ1_norm
    have hscale : (star φ1 ⬝ᵥ (V_af.acceptanceOperator *ᵥ φ1)).re =
        r⁻¹ ^ 2 * (star φ' ⬝ᵥ (V_af.acceptanceOperator *ᵥ φ')).re := by
      have hmul : V_af.acceptanceOperator *ᵥ φ1 =
          ((r⁻¹ : ℝ) : ℂ) • (V_af.acceptanceOperator *ᵥ φ') := by
        funext p; simp only [φ1, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hmul, dotProduct_smul, smul_eq_mul]
      have hstar : star φ1 = ((r⁻¹ : ℝ) : ℂ) • star φ' := by
        funext p; simp [φ1, Complex.conj_ofReal]
      rw [hstar, smul_dotProduct, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, ← sq,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hscale] at hge
    have hmul_r := mul_le_mul_of_nonneg_left hge (sq_nonneg r)
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, one_mul, hr_sq] at hmul_r
    linarith

/-- Exact YES/NO Rayleigh bridge from `Verifier gatesHT` (compiled from `ampFlipVerifierG2 V`)
    directly into the `SnakeCircuit` / `RealLocalCircuit` convention (`ancProjector *ᵥ ψ = 0`,
    `outProjector W.output`)! -/
theorem htCompiled_to_realGates_yes_no (V : Verifier gatesG2) :
    let W := htCompileVerifier (ampFlipVerifierG2 V)
    let n := W.proofQubits + W.ancillaQubits
    let gs := htGatesToRealGates W.output W.gates
    let anc := verifierAncList W
    0 < n ∧ 1 ≤ gs.length ∧
    (V.AcceptsSomeProof (2 / 3) →
      ∃ ψ : Fin (2 ^ n) → ℂ, vNormSq ψ = 1 ∧ ancProjector anc *ᵥ ψ = 0 ∧
        (star (gateListMat gs *ᵥ ψ) ⬝ᵥ (outProjector W.output *ᵥ (gateListMat gs *ᵥ ψ))).re ≤ 1 / 144) ∧
    (V.AcceptsAllProofsAtMost (1 / 3) →
      ∀ ψ : Fin (2 ^ n) → ℂ, ancProjector anc *ᵥ ψ = 0 →
        (1 / 2 : ℝ) * vNormSq ψ ≤
          (star (gateListMat gs *ᵥ ψ) ⬝ᵥ (outProjector W.output *ᵥ (gateListMat gs *ᵥ ψ))).re) := by
  intro W n gs anc
  exact ⟨Nat.pos_of_ne_zero (Fin.pos W.output).ne',
    htGatesToRealGates_pos W.output W.gates,
    fun hY => htCompile_realGates_of_rayleigh (ampFlipVerifierG2 V) ((ampFlipVerifierG2_rayleigh V).1 hY),
    fun hN => htCompile_realGates_of_rayleigh_no (ampFlipVerifierG2 V) ((ampFlipVerifierG2_rayleigh V).2 hN)⟩

/-! ### Constructive Raw Compiler `ampFlipRawG2` & `ampFlipCodeG2` -/

/-- Executable raw-circuit compiler corresponding to `ampFlipVerifierG2`. -/
def ampFlipRawG2 (R thresh : ℕ) (C : RawEncoding.Circuit) : RawEncoding.Circuit :=
  let m := C.proofQubits
  let a := C.ancillaQubits
  let o := C.output
  let mapW (j w : ℕ) : ℕ := if w < m then j * m + w else R * m + j * a + (w - m)
  let dpBase := R * m + R * a
  let dpW (i k : ℕ) : ℕ := dpBase + (i * (R + 1) + k)
  let outW := dpBase + (R + 1) * (R + 1)
  let parallelGates : List RawEncoding.Instruction :=
    (List.range R).flatMap fun j =>
      C.gates.map fun instr => ⟨instr.gate, instr.wires.map (mapW j)⟩
  let layerGates : List RawEncoding.Instruction :=
    (List.range R).flatMap fun i =>
      let b := mapW i o
      [⟨1, [dpW i 0, dpW (i + 1) 0]⟩, ⟨2, [b, dpW i 0, dpW (i + 1) 0]⟩] ++
      (List.range R).flatMap fun k =>
        [⟨1, [dpW i (k + 1), dpW (i + 1) (k + 1)]⟩,
         ⟨2, [b, dpW i (k + 1), dpW (i + 1) (k + 1)]⟩,
         ⟨2, [b, dpW i k, dpW (i + 1) (k + 1)]⟩]
  let readoutGates : List RawEncoding.Instruction :=
    ((List.range (R + 1)).filter fun k => decide (thresh ≤ k)).map fun k =>
      ⟨1, [dpW R k, outW]⟩
  { proofQubits := R * m
    ancillaQubits := R * a + (R + 1) * (R + 1) + 1
    output := outW
    gates := parallelGates ++ ([⟨0, [dpW 0 0]⟩] ++ layerGates ++ readoutGates) ++ [⟨0, [outW]⟩] }

lemma finProdFinEquiv_val {m n : ℕ} (a : Fin m) (b : Fin n) :
    (finProdFinEquiv (a, b)).val = a.val * n + b.val := by
  simp [finProdFinEquiv]; ring

theorem ampFlipRawG2_erase (V : Verifier gatesG2) (R thresh : ℕ) :
    ampFlipRawG2 R thresh (RawEncoding.eraseVerifier V) =
      RawEncoding.eraseVerifier (flipOutputVerifierG2 (thresholdVerifierG2 V R thresh)) := by
  have hcopy : ∀ (j : Fin R) (w : Fin (V.proofQubits + V.ancillaQubits)),
      (majCopyEmb V R j w).val =
        if w.val < V.proofQubits then j.val * V.proofQubits + w.val
        else R * V.proofQubits + j.val * V.ancillaQubits + (w.val - V.proofQubits) := by
    intro j w
    refine Fin.addCases (fun p => ?_) (fun a => ?_) w
    · rw [majCopyEmb_proof]
      simp only [Fin.val_castAdd, majCopyIndex, Function.Embedding.coeFn_mk, finProdFinEquiv_val, p.isLt, ↓reduceIte]
    · rw [majCopyEmb_ancilla]
      have hnot : ¬(V.proofQubits + a.val < V.proofQubits) := by omega
      simp only [Fin.val_natAdd, Fin.val_castAdd, majCopyIndex, Function.Embedding.coeFn_mk,
        finProdFinEquiv_val, majProofCount, hnot, ↓reduceIte, Nat.add_sub_cancel_left, Nat.add_assoc]
  have hdp : ∀ (i k : Fin (R + 1)),
      (majDpWire V R (i, k)).val = R * V.proofQubits + R * V.ancillaQubits + (i.val * (R + 1) + k.val) := by
    intro i k
    simp only [majDpWire, Fin.val_natAdd, Fin.val_castAdd, majProofCount, finProdFinEquiv_val, Nat.add_assoc]
  have hout : (majOutWire V R).val = R * V.proofQubits + R * V.ancillaQubits + (R + 1) * (R + 1) := by
    simp only [majOutWire, Fin.val_natAdd, Fin.val_last, majProofCount, majDpSize, Nat.add_assoc]
  have hfinRange_eq : ∀ (N : ℕ) {α : Type} (f : ℕ → α),
      ((List.finRange N).map fun i => f i.val) = (List.range N).map f := by
    intro N α f
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2; simp
  have hfinRange_flatMap : ∀ (N : ℕ) {α : Type} (f : ℕ → List α),
      ((List.finRange N).flatMap fun i => f i.val) = (List.range N).flatMap f := by
    intro N α f
    rw [List.flatMap_def, List.flatMap_def, hfinRange_eq]
  unfold ampFlipRawG2 RawEncoding.eraseVerifier flipOutputVerifierG2 thresholdVerifierG2
  dsimp only
  congr 1
  · exact hout.symm
  · simp only [List.map_append, List.map_singleton]
    congr 1
    · congr 1
      · -- parallelGates
        unfold majParallelGates
        rw [List.map_flatMap, ← hfinRange_flatMap]
        refine List.flatMap_congr fun j _ => ?_
        rw [List.map_map, RawEncoding.erase_mapGates (majCopyEmb V R j)
          (fun w => if w < V.proofQubits then j.val * V.proofQubits + w
            else R * V.proofQubits + j.val * V.ancillaQubits + (w - V.proofQubits))
          (fun w => hcopy j w)]
        simp [RawEncoding.placeTags, Function.comp_def]
      · -- postGates
        unfold majPostGates
        simp only [List.map_append, List.map_singleton, List.map_flatMap]
        congr 1
        · congr 1
          · simp [RawEncoding.eraseInstr, g2X, hdp]
          · rw [← hfinRange_flatMap]
            refine List.flatMap_congr fun i _ => ?_
            unfold majLayerGates
            simp only [List.map_append, List.map_cons, List.map_nil, List.map_flatMap]
            congr 1
            · simp [RawEncoding.eraseInstr, g2CNOT, g2Toffoli, List.ofFn_succ, List.ofFn_zero,
                gatesG2, hdp, hcopy]
            · rw [← hfinRange_flatMap]
              refine List.flatMap_congr fun k _ => ?_
              simp [RawEncoding.eraseInstr, g2CNOT, g2Toffoli, List.ofFn_succ, List.ofFn_zero,
                gatesG2, hdp, hcopy]
        · -- readoutGates
          unfold majReadoutGates
          rw [List.map_map]
          have hfilt : ((List.finRange (R + 1)).filter fun k => decide (thresh ≤ k.val)).map
              (fun k => (RawEncoding.eraseInstr (g2CNOT (majDpWire V R (Fin.last R, k))
                (majOutWire V R) (majDpWire_ne_out V R _)))) =
              ((List.range (R + 1)).filter fun k => decide (thresh ≤ k)).map
                (fun k => ⟨1, [R * V.proofQubits + R * V.ancillaQubits + (R * (R + 1) + k),
                  R * V.proofQubits + R * V.ancillaQubits + (R + 1) * (R + 1)]⟩) := by
            have h1 : ((List.finRange (R + 1)).filter fun k => decide (thresh ≤ k.val)).map Fin.val =
                (List.range (R + 1)).filter fun k => decide (thresh ≤ k) := by
              rw [show (fun k : Fin (R + 1) => decide (thresh ≤ k.val)) =
                (fun n => decide (thresh ≤ n)) ∘ Fin.val from rfl, ← List.filter_map,
                show ((List.finRange (R + 1)).map Fin.val) = List.range (R + 1) from by
                  simpa using hfinRange_eq (R + 1) id]
            rw [← h1, List.map_map]
            refine List.map_congr_left fun k _ => ?_
            simp [RawEncoding.eraseInstr, g2CNOT, List.ofFn_succ, List.ofFn_zero, gatesG2, hdp, hout]
          exact hfilt.symm
    · simp [RawEncoding.eraseInstr, g2X, hout]

/-- Flat `List ℕ` representation of a `RawEncoding.Circuit`. -/
def circuitFlat (C : RawEncoding.Circuit) : List ℕ :=
  [C.proofQubits, C.ancillaQubits, C.output, C.gates.length] ++
    C.gates.flatMap (fun i => i.gate :: i.wires)

lemma circuitFlat_encode (C : RawEncoding.Circuit) :
    (circuitFlat C).flatMap encNat = C.encode := by
  simp [circuitFlat, RawEncoding.Circuit.encode, List.flatMap_assoc, List.append_assoc]
  rfl

/-- Flat `List ℕ` parser for `gatesG2` circuits (matching `g2Table = [1, 2, 3, 2]`). -/
def parseFlatGatesG2 : ℕ → List ℕ → Option (List RawEncoding.Instruction × List ℕ)
  | 0, rest => some ([], rest)
  | k + 1, 0 :: w0 :: rest =>
      (parseFlatGatesG2 k rest).map fun p => (⟨0, [w0]⟩ :: p.1, p.2)
  | k + 1, 1 :: w0 :: w1 :: rest =>
      (parseFlatGatesG2 k rest).map fun p => (⟨1, [w0, w1]⟩ :: p.1, p.2)
  | k + 1, 2 :: w0 :: w1 :: w2 :: rest =>
      (parseFlatGatesG2 k rest).map fun p => (⟨2, [w0, w1, w2]⟩ :: p.1, p.2)
  | k + 1, 3 :: w0 :: w1 :: rest =>
      (parseFlatGatesG2 k rest).map fun p => (⟨3, [w0, w1]⟩ :: p.1, p.2)
  | _ + 1, _ => none

def parseFlatCircuitG2 : List ℕ → Option RawEncoding.Circuit
  | m :: a :: o :: g :: rest =>
      match parseFlatGatesG2 g rest with
      | some (gs, []) => some ⟨m, a, o, gs⟩
      | _ => none
  | _ => none

lemma parseFlatGatesG2_erase {n : ℕ} (gs : List (Instr gatesG2 n)) (tail : List ℕ) :
    parseFlatGatesG2 gs.length ((gs.map RawEncoding.eraseInstr).flatMap (fun i => i.gate :: i.wires) ++ tail) =
      some (gs.map RawEncoding.eraseInstr, tail) := by
  induction gs with
  | nil => rfl
  | cons i gs ih =>
    rcases i with ⟨⟨g, hg⟩, t⟩
    match g, hg with
    | 0, _ =>
      simp [parseFlatGatesG2, RawEncoding.eraseInstr, List.ofFn_succ, List.ofFn_zero, gatesG2, gateX, ih]
    | 1, _ =>
      simp [parseFlatGatesG2, RawEncoding.eraseInstr, List.ofFn_succ, List.ofFn_zero, gatesG2, gateCNOT, ih]
    | 2, _ =>
      simp [parseFlatGatesG2, RawEncoding.eraseInstr, List.ofFn_succ, List.ofFn_zero, gatesG2, gateToffoli, ih]
    | 3, _ =>
      simp [parseFlatGatesG2, RawEncoding.eraseInstr, List.ofFn_succ, List.ofFn_zero, gatesG2, gateHH, ih]
    | _ + 4, hlt => exact absurd hlt (by simp [gatesG2])

lemma parseFlatCircuitG2_erase (V : Verifier gatesG2) :
    parseFlatCircuitG2 (circuitFlat (RawEncoding.eraseVerifier V)) = some (RawEncoding.eraseVerifier V) := by
  have h := parseFlatGatesG2_erase V.gates []
  simp only [List.append_nil] at h
  simp [parseFlatCircuitG2, circuitFlat, RawEncoding.eraseVerifier, h]

/-- Total flat-list specification of Stage 0 (`ampFlipRawG2`). -/
def ampFlipFlatSpec (R thresh : ℕ) (xs : List ℕ) : Str :=
  match parseFlatCircuitG2 xs with
  | some C => (ampFlipRawG2 R thresh C).encode
  | none => []

/-- Total string-level Stage 0 compiler `ampFlipCodeG2 : Str → Str`. -/
def ampFlipCodeG2 (s : Str) : Str :=
  match parseAllUnary s with
  | some xs => ampFlipFlatSpec R_amp thresh_amp xs
  | none => []

theorem ampFlipCodeG2_encode (V : Verifier gatesG2) :
    ampFlipCodeG2 V.encode = (ampFlipVerifierG2 V).encode := by
  have hve : V.encode = (circuitFlat (RawEncoding.eraseVerifier V)).flatMap encNat := by
    rw [circuitFlat_encode, RawEncoding.eraseVerifier_encode]
  unfold ampFlipCodeG2 ampFlipFlatSpec ampFlipVerifierG2
  rw [hve, parseAllUnary_flatMap_encNat]
  dsimp only
  rw [parseFlatCircuitG2_erase]
  dsimp only
  rw [ampFlipRawG2_erase, RawEncoding.eraseVerifier_encode]

/-! ### `BImp` Compiler & `PolyTimeComputable` Proof for `ampFlipCodeG2` -/

/-- Syntactic check that an `RExpr` does not read register `r`. -/
def RExpr.noReg (r : Fin 16) : RExpr → Bool
  | .const _ => true
  | .reg k => k != r
  | .load a => a.noReg r
  | .add a b => a.noReg r && b.noReg r
  | .sub a b => a.noReg r && b.noReg r
  | .mul a b => a.noReg r && b.noReg r
  | .div a b => a.noReg r && b.noReg r
  | .mod a b => a.noReg r && b.noReg r
  | .eq a b => a.noReg r && b.noReg r
  | .lt a b => a.noReg r && b.noReg r

lemma RExpr.noReg_eval : ∀ (e : RExpr) (r : Fin 16), e.noReg r = true →
    ∀ (regs : Fin 16 → ℕ) (mem : List ℕ) (v : ℕ),
      e.eval (Function.update regs r v) mem = e.eval regs mem
  | .const _, _, _, _, _, _ => rfl
  | .reg k, r, h, regs, _, v => by
      simp only [RExpr.noReg, bne_iff_ne] at h
      simp [RExpr.eval, Function.update_of_ne h]
  | .load a, r, h, regs, mem, v => by simp [RExpr.eval, a.noReg_eval r h regs mem v]
  | .add a b, r, h, regs, mem, v => by
      simp only [RExpr.noReg, Bool.and_eq_true] at h
      simp [RExpr.eval, a.noReg_eval r h.1 regs mem v, b.noReg_eval r h.2 regs mem v]
  | .sub a b, r, h, regs, mem, v => by
      simp only [RExpr.noReg, Bool.and_eq_true] at h
      simp [RExpr.eval, a.noReg_eval r h.1 regs mem v, b.noReg_eval r h.2 regs mem v]
  | .mul a b, r, h, regs, mem, v => by
      simp only [RExpr.noReg, Bool.and_eq_true] at h
      simp [RExpr.eval, a.noReg_eval r h.1 regs mem v, b.noReg_eval r h.2 regs mem v]
  | .div a b, r, h, regs, mem, v => by
      simp only [RExpr.noReg, Bool.and_eq_true] at h
      simp [RExpr.eval, a.noReg_eval r h.1 regs mem v, b.noReg_eval r h.2 regs mem v]
  | .mod a b, r, h, regs, mem, v => by
      simp only [RExpr.noReg, Bool.and_eq_true] at h
      simp [RExpr.eval, a.noReg_eval r h.1 regs mem v, b.noReg_eval r h.2 regs mem v]
  | .eq a b, r, h, regs, mem, v => by
      simp only [RExpr.noReg, Bool.and_eq_true] at h
      simp [RExpr.eval, a.noReg_eval r h.1 regs mem v, b.noReg_eval r h.2 regs mem v]
  | .lt a b, r, h, regs, mem, v => by
      simp only [RExpr.noReg, Bool.and_eq_true] at h
      simp [RExpr.eval, a.noReg_eval r h.1 regs mem v, b.noReg_eval r h.2 regs mem v]

lemma RExpr.noReg_maxVal : ∀ (e : RExpr) (r : Fin 16), e.noReg r = true →
    ∀ (regs : Fin 16 → ℕ) (mem : List ℕ) (v : ℕ),
      e.maxVal (Function.update regs r v) mem = e.maxVal regs mem
  | .const _, _, _, _, _, _ => rfl
  | .reg k, r, h, regs, _, v => by
      simp only [RExpr.noReg, bne_iff_ne] at h
      simp [RExpr.maxVal, Function.update_of_ne h]
  | .load a, r, h, regs, mem, v => by
      simp [RExpr.maxVal, a.noReg_eval r h regs mem v, a.noReg_maxVal r h regs mem v]
  | .add a b, r, h, regs, mem, v => by
      simp only [RExpr.noReg, Bool.and_eq_true] at h
      simp [RExpr.maxVal, a.noReg_eval r h.1 regs mem v, b.noReg_eval r h.2 regs mem v,
        a.noReg_maxVal r h.1 regs mem v, b.noReg_maxVal r h.2 regs mem v]
  | .sub a b, r, h, regs, mem, v => by
      simp only [RExpr.noReg, Bool.and_eq_true] at h
      simp [RExpr.maxVal, a.noReg_eval r h.1 regs mem v, b.noReg_eval r h.2 regs mem v,
        a.noReg_maxVal r h.1 regs mem v, b.noReg_maxVal r h.2 regs mem v]
  | .mul a b, r, h, regs, mem, v => by
      simp only [RExpr.noReg, Bool.and_eq_true] at h
      simp [RExpr.maxVal, a.noReg_eval r h.1 regs mem v, b.noReg_eval r h.2 regs mem v,
        a.noReg_maxVal r h.1 regs mem v, b.noReg_maxVal r h.2 regs mem v]
  | .div a b, r, h, regs, mem, v => by
      simp only [RExpr.noReg, Bool.and_eq_true] at h
      simp [RExpr.maxVal, a.noReg_eval r h.1 regs mem v, b.noReg_eval r h.2 regs mem v,
        a.noReg_maxVal r h.1 regs mem v, b.noReg_maxVal r h.2 regs mem v]
  | .mod a b, r, h, regs, mem, v => by
      simp only [RExpr.noReg, Bool.and_eq_true] at h
      simp [RExpr.maxVal, a.noReg_eval r h.1 regs mem v, b.noReg_eval r h.2 regs mem v,
        a.noReg_maxVal r h.1 regs mem v, b.noReg_maxVal r h.2 regs mem v]
  | .eq a b, r, h, regs, mem, v => by
      simp only [RExpr.noReg, Bool.and_eq_true] at h
      simp [RExpr.maxVal, a.noReg_eval r h.1 regs mem v, b.noReg_eval r h.2 regs mem v,
        a.noReg_maxVal r h.1 regs mem v, b.noReg_maxVal r h.2 regs mem v]
  | .lt a b, r, h, regs, mem, v => by
      simp only [RExpr.noReg, Bool.and_eq_true] at h
      simp [RExpr.maxVal, a.noReg_eval r h.1 regs mem v, b.noReg_eval r h.2 regs mem v,
        a.noReg_maxVal r h.1 regs mem v, b.noReg_maxVal r h.2 regs mem v]

@[simp] lemma BImp.exec_seq (p q : BImp) (s : ImpState) : (BImp.seq p q).exec s = q.exec (p.exec s) := rfl
@[simp] lemma BImp.steps_seq (p q : BImp) (s : ImpState) :
    (BImp.seq p q).steps s = p.steps s + q.steps (p.exec s) := rfl
@[simp] lemma BImp.maxVal_seq (p q : BImp) (s : ImpState) :
    (BImp.seq p q).maxVal s = max (p.maxVal s) (q.maxVal (p.exec s)) := rfl
@[simp] lemma BImp.maxMem_seq (p q : BImp) (s : ImpState) :
    (BImp.seq p q).maxMem s = max (p.maxMem s) (q.maxMem (p.exec s)) := rfl

/-- Helper `BImp` statement: evaluate `e` into `r12` and emit `encNat` using counter `r15`. -/
def emitUnary (e : RExpr) : BImp :=
  .seq (.assign 12 e) (.writeUnary 12 15)

lemma emitUnary_exec (e : RExpr) (s : ImpState) :
    (emitUnary e).exec s =
      { (s.setReg 12 (e.eval s.regs s.mem)).setReg 15 (e.eval s.regs s.mem) with
        out := s.out ++ encNat (e.eval s.regs s.mem) } := by
  simp [emitUnary, BImp.exec, ImpState.setReg]

lemma emitUnary_metrics (e : RExpr) (s : ImpState) :
    (emitUnary e).steps s = e.steps + 1 + (10 * e.eval s.regs s.mem + 8) ∧
    (emitUnary e).maxVal s = max (e.maxVal s.regs s.mem) 1 ∧
    (emitUnary e).maxMem s = 0 := by
  simp [emitUnary, BImp.steps, BImp.maxVal, BImp.maxMem, BImp.metrics, BImp.exec, ImpState.setReg]

/-- Emit a list of expressions in unary without duplicating state terms. -/
def emitUnaryList (es : List RExpr) : BImp := bSeq (es.map emitUnary)

/-- Helper `BImp` emitting `mapW j w` for wire expression `wExpr`, copy register `jReg`,
    given `r2 = m`, `r3 = a`. Uses scratch `r14, r12, r15`. -/
def emitMapW (R : ℕ) (jReg : Fin 16) (wExpr : RExpr) : BImp :=
  .seq (.assign 14 wExpr)
    (.ifNz (.lt (.reg 14) (.reg 2))
      (emitUnary (.add (.mul (.reg jReg) (.reg 2)) (.reg 14)))
      (emitUnary (.add (.add (.mul (.const R) (.reg 2)) (.mul (.reg jReg) (.reg 3))) (.sub (.reg 14) (.reg 2)))))

/-- Validation pass of `ampFlipBImp`: checks `xs` encodes a valid `gatesG2` circuit in `mem[0..r0-1]`,
    setting `r1 = 1` iff valid (with `r2=m, r3=a, r4=o, r5=g`), else `r1 = 0`. -/
def ampFlipValidateBImp : BImp :=
  .ifNz (.lt (.reg 0) (.const 4))
    (.assign 1 (.const 0))
    (bSeq [
      .assign 2 (.load (.const 0)),
      .assign 3 (.load (.const 1)),
      .assign 4 (.load (.const 2)),
      .assign 5 (.load (.const 3)),
      .assign 6 (.const 4),
      .forLoop 7 8 (.reg 5) (
        .ifNz (.reg 1)
          (.ifNz (.lt (.reg 6) (.reg 0))
            (bSeq [
              .assign 11 (.load (.reg 6)),
              .ifNz (.eq (.reg 11) (.const 0)) (.assign 13 (.const 2))
                (.ifNz (.eq (.reg 11) (.const 1)) (.assign 13 (.const 3))
                  (.ifNz (.eq (.reg 11) (.const 2)) (.assign 13 (.const 4))
                    (.ifNz (.eq (.reg 11) (.const 3)) (.assign 13 (.const 3))
                      (.assign 1 (.const 0))))),
              .ifNz (.reg 1)
                (.ifNz (.lt (.reg 0) (.add (.reg 6) (.reg 13)))
                  (.assign 1 (.const 0))
                  (.assign 6 (.add (.reg 6) (.reg 13))))
                .skip
            ])
            (.assign 1 (.const 0)))
          .skip
      ),
      .ifNz (.eq (.reg 6) (.reg 0)) .skip (.assign 1 (.const 0))
    ])

/-- Parallel-copy gate emission loop for `ampFlipEmitBImp`. -/
def ampFlipParallelBImp (R : ℕ) : BImp :=
  .forLoop 7 8 (.const R) (
    bSeq [
      .assign 6 (.const 4),
      .forLoop 9 10 (.reg 5) (
        bSeq [
          .assign 11 (.load (.reg 6)),
          emitUnary (.reg 11),
          emitMapW R 7 (.load (.add (.reg 6) (.const 1))),
          .ifNz (.eq (.reg 11) (.const 0))
            (.assign 6 (.add (.reg 6) (.const 2)))
            (bSeq [
              emitMapW R 7 (.load (.add (.reg 6) (.const 2))),
              .ifNz (.eq (.reg 11) (.const 2))
                (bSeq [
                  emitMapW R 7 (.load (.add (.reg 6) (.const 3))),
                  .assign 6 (.add (.reg 6) (.const 4))
                ])
                (.assign 6 (.add (.reg 6) (.const 3)))
            ])
        ]
      )
    ]
  )

/-- Pre-loop prefix of each DP layer in `ampFlipLayersBImp`. -/
def ampFlipLayerPreBImp (R : ℕ) : BImp :=
  .seq
    (bSeq [
      .ifNz (.lt (.reg 4) (.reg 2))
        (.assign 13 (.add (.mul (.reg 7) (.reg 2)) (.reg 4)))
        (.assign 13 (.add (.add (.mul (.const R) (.reg 2)) (.mul (.reg 7) (.reg 3))) (.sub (.reg 4) (.reg 2)))),
      .assign 6 (.add (.reg 11) (.mul (.reg 7) (.const (R + 1)))),
      .assign 14 (.add (.reg 6) (.const (R + 1)))
    ])
    (emitUnaryList [.const 1, .reg 6, .reg 14, .const 2, .reg 13, .reg 6, .reg 14])

/-- Inner k-loop body of each DP layer in `ampFlipLayersBImp`. -/
def ampFlipLayerKBody : BImp :=
  emitUnaryList [
    .const 1,
    .add (.reg 6) (.add (.reg 9) (.const 1)),
    .add (.reg 14) (.add (.reg 9) (.const 1)),
    .const 2,
    .reg 13,
    .add (.reg 6) (.add (.reg 9) (.const 1)),
    .add (.reg 14) (.add (.reg 9) (.const 1)),
    .const 2,
    .reg 13,
    .add (.reg 6) (.reg 9),
    .add (.reg 14) (.add (.reg 9) (.const 1))
  ]

/-- DP layer gate emission loop for `ampFlipEmitBImp`. -/
def ampFlipLayersBImp (R : ℕ) : BImp :=
  .forLoop 7 8 (.const R) (.seq (ampFlipLayerPreBImp R) (.forLoop 9 10 (.const R) ampFlipLayerKBody))

/-- Threshold readout gate emission loop for `ampFlipEmitBImp`. -/
def ampFlipReadoutBImp (R thresh : ℕ) : BImp :=
  .forLoop 7 8 (.const (R + 1)) (
    .ifNz (.lt (.const thresh) (.add (.reg 7) (.const 1)))
      (emitUnaryList [.const 1, .add (.reg 6) (.reg 7), .reg 14])
      .skip
  )

/-- Emission pass of `ampFlipBImp R thresh` (assuming valid `gatesG2` circuit in `mem[0..r0-1]`
    with `r2=m, r3=a, r4=o, r5=g`). -/
def ampFlipEmitBImp (R thresh : ℕ) : BImp :=
  let readoutCnt : ℕ := ((List.range (R + 1)).filter fun k => decide (thresh ≤ k)).length
  let extraGates : ℕ := 1 + R * (2 + 3 * R) + readoutCnt + 1
  .seq
    (emitUnaryList [
      .mul (.const R) (.reg 2),
      .add (.mul (.const R) (.reg 3)) (.const ((R + 1) * (R + 1) + 1)),
      .add (.add (.mul (.const R) (.reg 2)) (.mul (.const R) (.reg 3))) (.const ((R + 1) * (R + 1))),
      .add (.mul (.const R) (.reg 5)) (.const extraGates)
    ])
    (.seq (ampFlipParallelBImp R)
      (.seq (.assign 11 (.add (.mul (.const R) (.reg 2)) (.mul (.const R) (.reg 3))))
        (.seq (emitUnaryList [.const 0, .reg 11])
          (.seq (ampFlipLayersBImp R)
            (.seq (.assign 6 (.add (.reg 11) (.const (R * (R + 1)))))
              (.seq (.assign 14 (.add (.reg 11) (.const ((R + 1) * (R + 1)))))
                (.seq (ampFlipReadoutBImp R thresh)
                  (emitUnaryList [.const 0, .reg 14]))))))))

def ampFlipBImp (R thresh : ℕ) : BImp :=
  .seq ampFlipValidateBImp (.ifNz (.reg 1) (ampFlipEmitBImp R thresh) .skip)

lemma ampFlipBImp_ok (R thresh : ℕ) : (ampFlipBImp R thresh).ok = true := by
  simp [ampFlipBImp, ampFlipValidateBImp, ampFlipEmitBImp, ampFlipParallelBImp,
    ampFlipLayersBImp, ampFlipLayerPreBImp, ampFlipLayerKBody, ampFlipReadoutBImp,
    emitMapW, emitUnaryList, emitUnary, bSeq, BImp.ok, BImp.writesReg, RExpr.depth]


lemma emitUnary_run {e : RExpr} {s : ImpState} {v V M : ℕ}
    (hv : e.eval s.regs s.mem = v) (hV : e.maxVal s.regs s.mem ≤ V) (h1V : 1 ≤ V) :
    (emitUnary e).Run s
      { (s.setReg 12 v).setReg 15 v with out := s.out ++ encNat v }
      (e.steps + 10 * V + 9) V M := by
  have hvV : v ≤ V := hv ▸ le_trans (e.eval_le_maxVal s.regs s.mem) hV
  have h1 : (BImp.assign 12 e).Run s (s.setReg 12 v) (e.steps + 1) V M := BImp.Run.assign hv hV
  have h2 : (BImp.writeUnary 12 15).Run (s.setReg 12 v)
      { (s.setReg 12 v).setReg 15 v with out := s.out ++ encNat v } (10 * v + 8) V M :=
    BImp.Run.writeUnary (by simp [ImpState.setReg]) h1V
  exact (h1.seq h2).mono (by omega) le_rfl le_rfl

lemma emitUnaryList_run (es : List RExpr) (s : ImpState) (V M : ℕ)
    (h12 : ∀ e ∈ es, e.noReg 12 = true) (h15 : ∀ e ∈ es, e.noReg 15 = true)
    (hV : ∀ e ∈ es, e.maxVal s.regs s.mem ≤ V) (h1V : 1 ≤ V) :
    ∃ s' : ImpState,
      (emitUnaryList es).Run s s' ((es.map fun e => e.steps + 10 * V + 9).sum + 1) V M ∧
      s'.mem = s.mem ∧
      s'.out = s.out ++ (es.map fun e => e.eval s.regs s.mem).flatMap encNat ∧
      (∀ r, r ≠ 12 → r ≠ 15 → s'.regs r = s.regs r) := by
  induction es generalizing s with
  | nil =>
    exact ⟨s, BImp.Run.skip s V M, rfl, by simp, fun _ _ _ => rfl⟩
  | cons e tl ih =>
    have he1 := emitUnary_run (M := M) (e := e) (s := s) rfl (hV e (List.mem_cons_self ..)) h1V
    let s1 : ImpState := { (s.setReg 12 (e.eval s.regs s.mem)).setReg 15 (e.eval s.regs s.mem) with
      out := s.out ++ encNat (e.eval s.regs s.mem) }
    have hs1_regs : s1.regs = Function.update (Function.update s.regs 12 (e.eval s.regs s.mem)) 15 (e.eval s.regs s.mem) := rfl
    have hs1_mem : s1.mem = s.mem := rfl
    have htl_eval : ∀ x ∈ tl, x.eval s1.regs s1.mem = x.eval s.regs s.mem := by
      intro x hx
      rw [hs1_regs, hs1_mem, x.noReg_eval 15 (h15 x (List.mem_cons_of_mem _ hx)) _ _ _,
        x.noReg_eval 12 (h12 x (List.mem_cons_of_mem _ hx)) _ _ _]
    have htl_max : ∀ x ∈ tl, x.maxVal s1.regs s1.mem = x.maxVal s.regs s.mem := by
      intro x hx
      rw [hs1_regs, hs1_mem, x.noReg_maxVal 15 (h15 x (List.mem_cons_of_mem _ hx)) _ _ _,
        x.noReg_maxVal 12 (h12 x (List.mem_cons_of_mem _ hx)) _ _ _]
    obtain ⟨s', hr', hm', ho', hregs'⟩ := ih s1
      (fun x hx => h12 x (List.mem_cons_of_mem _ hx))
      (fun x hx => h15 x (List.mem_cons_of_mem _ hx))
      (fun x hx => by rw [htl_max x hx]; exact hV x (List.mem_cons_of_mem _ hx))
    have hmap_eq : (tl.map fun x => x.eval s1.regs s1.mem) = tl.map fun x => x.eval s.regs s.mem :=
      List.map_congr_left htl_eval
    refine ⟨s', (he1.seq hr').mono (by simp [List.sum_cons]; omega) le_rfl le_rfl, hm', ?_, ?_⟩
    · rw [ho', hmap_eq]; simp [s1, List.append_assoc]
    · intro r hr12 hr15
      rw [hregs' r hr12 hr15, hs1_regs, Function.update_of_ne hr15, Function.update_of_ne hr12]

lemma parseFlatGatesG2_valid : ∀ (k : ℕ) (l : List ℕ) (gs : List RawEncoding.Instruction) (tail : List ℕ),
    parseFlatGatesG2 k l = some (gs, tail) →
    ∀ i ∈ gs, (i.gate = 0 ∧ i.wires.length = 1) ∨
      ((i.gate = 1 ∨ i.gate = 3) ∧ i.wires.length = 2) ∨
      (i.gate = 2 ∧ i.wires.length = 3)
  | 0, _, gs, _, h => by
      simp only [parseFlatGatesG2, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; intro _ hi; nomatch hi
  | k + 1, 0 :: w0 :: rest, gs, tail, h => by
      simp only [parseFlatGatesG2, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨gs', tail'⟩, hrec, rfl, rfl⟩
      intro i hi; rcases List.mem_cons.mp hi with rfl | htl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact parseFlatGatesG2_valid k rest gs' tail' hrec i htl
  | k + 1, 1 :: w0 :: w1 :: rest, gs, tail, h => by
      simp only [parseFlatGatesG2, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨gs', tail'⟩, hrec, rfl, rfl⟩
      intro i hi; rcases List.mem_cons.mp hi with rfl | htl
      · exact Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩)
      · exact parseFlatGatesG2_valid k rest gs' tail' hrec i htl
  | k + 1, 2 :: w0 :: w1 :: w2 :: rest, gs, tail, h => by
      simp only [parseFlatGatesG2, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨gs', tail'⟩, hrec, rfl, rfl⟩
      intro i hi; rcases List.mem_cons.mp hi with rfl | htl
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact parseFlatGatesG2_valid k rest gs' tail' hrec i htl
  | k + 1, 3 :: w0 :: w1 :: rest, gs, tail, h => by
      simp only [parseFlatGatesG2, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨gs', tail'⟩, hrec, rfl, rfl⟩
      intro i hi; rcases List.mem_cons.mp hi with rfl | htl
      · exact Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩)
      · exact parseFlatGatesG2_valid k rest gs' tail' hrec i htl
  | _ + 1, [], _, _, h => by simp [parseFlatGatesG2] at h
  | _ + 1, [_], _, _, h => by simp [parseFlatGatesG2] at h
  | _ + 1, [1, _], _, _, h => by simp [parseFlatGatesG2] at h
  | _ + 1, [2, _], _, _, h => by simp [parseFlatGatesG2] at h
  | _ + 1, [2, _, _], _, _, h => by simp [parseFlatGatesG2] at h
  | _ + 1, [3, _], _, _, h => by simp [parseFlatGatesG2] at h
  | _ + 1, (_ + 4) :: _ :: _, _, _, h => by simp [parseFlatGatesG2] at h

/-- `BImp.Run` specification of `emitMapW`. -/
lemma emitMapW_run (R L V M : ℕ) (jReg : Fin 16) (hj2 : jReg ≠ 2) (hj3 : jReg ≠ 3)
    (hj14 : jReg ≠ 14) (hj12 : jReg ≠ 12) (hj15 : jReg ≠ 15)
    (wExpr : RExpr) (s : ImpState) (m a j w : ℕ)
    (hm : s.regs 2 = m) (ha : s.regs 3 = a) (hj : s.regs jReg = j)
    (hw : wExpr.eval s.regs s.mem = w)
    (hmL : m ≤ L) (haL : a ≤ L) (hjR : j ≤ R) (hwL : w ≤ L)
    (hweV : wExpr.maxVal s.regs s.mem ≤ V)
    (hV : (2 * R + 1) * L + R + 10 ≤ V) :
    let mapW := fun w => if w < m then j * m + w else R * m + j * a + (w - m)
    ∃ s' : ImpState,
      (emitMapW R jReg wExpr).Run s s' (wExpr.steps + 10 * V + 40) V M ∧
      s'.mem = s.mem ∧ s'.out = s.out ++ encNat (mapW w) ∧
      ∀ r, r ≠ 12 → r ≠ 14 → r ≠ 15 → s'.regs r = s.regs r := by
  have hL_le : L ≤ (2 * R + 1) * L := Nat.le_mul_of_pos_left L (by omega)
  have h2RL : (2 * R + 1) * L = R * L + R * L + L := by ring
  have h1 : R * m ≤ R * L := Nat.mul_le_mul_left R hmL
  have h2 : j * a ≤ R * L := Nat.mul_le_mul hjR haL
  have h3 : j * m ≤ R * L := Nat.mul_le_mul hjR hmL
  have hsub : w - m ≤ L := by omega
  have hA : (BImp.assign 14 wExpr).Run s (s.setReg 14 w) (wExpr.steps + 1) V M :=
    BImp.Run.assign hw hweV
  let s1 := s.setReg 14 w
  have hr14 : s1.regs 14 = w := by simp [s1, ImpState.setReg]
  have hr2 : s1.regs 2 = m := by simp [s1, ImpState.setReg, hm]
  have hr3 : s1.regs 3 = a := by simp [s1, ImpState.setReg, ha]
  have hrj : s1.regs jReg = j := by simp [s1, ImpState.setReg, Function.update_of_ne hj14, hj]
  by_cases hwm : w < m
  · have hjm : j * m + w ≤ V := by omega
    have hE := emitUnary_run (M := M) (V := V) (s := s1)
      (e := .add (.mul (.reg jReg) (.reg 2)) (.reg 14)) (v := j * m + w)
      (by simp [RExpr.eval, hrj, hr2, hr14])
      (by simp only [RExpr.maxVal, RExpr.eval, hrj, hr2, hr14, max_le_iff]; omega) (by omega)
    have hIf := BImp.Run.ifNz_true (c := .lt (.reg 14) (.reg 2))
      (e := emitUnary (.add (.add (.mul (.const R) (.reg 2)) (.mul (.reg jReg) (.reg 3))) (.sub (.reg 14) (.reg 2))))
      (by simp [RExpr.eval, hr14, hr2, hwm])
      (by simp only [RExpr.maxVal, hr14, hr2, max_le_iff]; omega) hE
    refine ⟨_, (hA.seq hIf).mono (by simp [RExpr.steps]; omega) le_rfl le_rfl,
      rfl, by simp [s1, ImpState.setReg, hwm], fun r hr12 hr14' hr15 => by
        simp [s1, ImpState.setReg, Function.update_of_ne hr12, Function.update_of_ne hr14', Function.update_of_ne hr15]⟩
  · have hrmja : R * m + j * a + (w - m) ≤ V := by omega
    have hE := emitUnary_run (M := M) (V := V) (s := s1)
      (e := .add (.add (.mul (.const R) (.reg 2)) (.mul (.reg jReg) (.reg 3))) (.sub (.reg 14) (.reg 2)))
      (v := R * m + j * a + (w - m))
      (by simp [RExpr.eval, hrj, hr2, hr3, hr14])
      (by simp only [RExpr.maxVal, RExpr.eval, hrj, hr2, hr3, hr14, max_le_iff]; omega) (by omega)
    have hIf := BImp.Run.ifNz_false (c := .lt (.reg 14) (.reg 2))
      (t := emitUnary (.add (.mul (.reg jReg) (.reg 2)) (.reg 14)))
      (by simp [RExpr.eval, hr14, hr2, hwm])
      (by simp only [RExpr.maxVal, hr14, hr2, max_le_iff]; omega) hE
    refine ⟨_, (hA.seq hIf).mono (by simp [RExpr.steps]; omega) le_rfl le_rfl,
      rfl, by simp [s1, ImpState.setReg, hwm], fun r hr12 hr14' hr15 => by
        simp [s1, ImpState.setReg, Function.update_of_ne hr12, Function.update_of_ne hr14', Function.update_of_ne hr15]⟩

/-- `BImp.Run` specification of `ampFlipValidateBImp` (zero `metrics` unfolding!). -/
def ampFlipValInnerProg : BImp := bSeq [
  .assign 11 (.load (.reg 6)),
  .ifNz (.eq (.reg 11) (.const 0)) (.assign 13 (.const 2))
    (.ifNz (.eq (.reg 11) (.const 1)) (.assign 13 (.const 3))
      (.ifNz (.eq (.reg 11) (.const 2)) (.assign 13 (.const 4))
        (.ifNz (.eq (.reg 11) (.const 3)) (.assign 13 (.const 3))
          (.assign 1 (.const 0))))),
  .ifNz (.reg 1)
    (.ifNz (.lt (.reg 0) (.add (.reg 6) (.reg 13)))
      (.assign 1 (.const 0))
      (.assign 6 (.add (.reg 6) (.reg 13))))
    .skip
]

lemma ampFlipValInnerProg_run_valid (L V M len pos tag step : ℕ) (s : ImpState)
    (hlenL : len ≤ L) (hpos : pos < len) (htag : memRead s.mem pos = tag) (htagL : tag ≤ L)
    (hVL : L + 10 ≤ V) (hr0 : s.regs 0 = len) (hr1 : s.regs 1 = 1) (hr6 : s.regs 6 = pos)
    (h0123 : (tag = 0 ∧ step = 2) ∨ (tag = 1 ∧ step = 3) ∨ (tag = 2 ∧ step = 4) ∨ (tag = 3 ∧ step = 3)) :
    ∃ st', ampFlipValInnerProg.Run s st' 55 V M ∧
      st'.mem = s.mem ∧ st'.out = s.out ∧
      (∀ r : Fin 16, r ≠ 1 → r ≠ 6 → r ≠ 11 → r ≠ 13 → st'.regs r = s.regs r) ∧
      if pos + step ≤ len then st'.regs 1 = 1 ∧ st'.regs 6 = pos + step
      else st'.regs 1 = 0 ∧ st'.regs 6 = pos := by
  have hstep_le : step ≤ 4 := by rcases h0123 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hA : (BImp.assign 11 (.load (.reg 6))).Run s (s.setReg 11 tag) 3 V M :=
    BImp.Run.assign (by simp [RExpr.eval, hr6, htag])
      (by simp only [RExpr.maxVal, RExpr.eval, hr6, htag, max_le_iff]; omega)
  let sA := s.setReg 11 tag
  let b3 : BImp := .ifNz (.eq (.reg 11) (.const 3)) (.assign 13 (.const 3)) (.assign 1 (.const 0))
  let b2 : BImp := .ifNz (.eq (.reg 11) (.const 2)) (.assign 13 (.const 4)) b3
  let b1 : BImp := .ifNz (.eq (.reg 11) (.const 1)) (.assign 13 (.const 3)) b2
  let b0 : BImp := .ifNz (.eq (.reg 11) (.const 0)) (.assign 13 (.const 2)) b1
  have hr11 : sA.regs 11 = tag := by simp [sA, ImpState.setReg]
  have hB : b0.Run sA (sA.setReg 13 step) 30 V M := by
    rcases h0123 with ⟨ht, hs⟩ | ⟨ht, hs⟩ | ⟨ht, hs⟩ | ⟨ht, hs⟩ <;> subst hs
    · exact (BImp.Run.ifNz_true (s := sA) (c := .eq (.reg 11) (.const 0)) (e := b1)
        (by simp [RExpr.eval, hr11, ht]) (by simp only [RExpr.maxVal, hr11, max_le_iff]; omega)
        (BImp.Run.assign (s := sA) (dst := 13) (e := .const 2) rfl (by simp only [RExpr.maxVal]; omega))).mono
          (by simp only [RExpr.steps]; omega) le_rfl le_rfl
    · exact (BImp.Run.ifNz_false (s := sA) (c := .eq (.reg 11) (.const 0)) (t := .assign 13 (.const 2))
        (by simp [RExpr.eval, hr11, ht]) (by simp only [RExpr.maxVal, hr11, max_le_iff]; omega)
        (BImp.Run.ifNz_true (s := sA) (c := .eq (.reg 11) (.const 1)) (e := b2)
          (by simp [RExpr.eval, hr11, ht]) (by simp only [RExpr.maxVal, hr11, max_le_iff]; omega)
          (BImp.Run.assign (s := sA) (dst := 13) (e := .const 3) rfl (by simp only [RExpr.maxVal]; omega)))).mono
          (by simp only [RExpr.steps]; omega) le_rfl le_rfl
    · exact (BImp.Run.ifNz_false (s := sA) (c := .eq (.reg 11) (.const 0)) (t := .assign 13 (.const 2))
        (by simp [RExpr.eval, hr11, ht]) (by simp only [RExpr.maxVal, hr11, max_le_iff]; omega)
        (BImp.Run.ifNz_false (s := sA) (c := .eq (.reg 11) (.const 1)) (t := .assign 13 (.const 3))
          (by simp [RExpr.eval, hr11, ht]) (by simp only [RExpr.maxVal, hr11, max_le_iff]; omega)
          (BImp.Run.ifNz_true (s := sA) (c := .eq (.reg 11) (.const 2)) (e := b3)
            (by simp [RExpr.eval, hr11, ht]) (by simp only [RExpr.maxVal, hr11, max_le_iff]; omega)
            (BImp.Run.assign (s := sA) (dst := 13) (e := .const 4) rfl (by simp only [RExpr.maxVal]; omega))))).mono
          (by simp only [RExpr.steps]; omega) le_rfl le_rfl
    · exact (BImp.Run.ifNz_false (s := sA) (c := .eq (.reg 11) (.const 0)) (t := .assign 13 (.const 2))
        (by simp [RExpr.eval, hr11, ht]) (by simp only [RExpr.maxVal, hr11, max_le_iff]; omega)
        (BImp.Run.ifNz_false (s := sA) (c := .eq (.reg 11) (.const 1)) (t := .assign 13 (.const 3))
          (by simp [RExpr.eval, hr11, ht]) (by simp only [RExpr.maxVal, hr11, max_le_iff]; omega)
          (BImp.Run.ifNz_false (s := sA) (c := .eq (.reg 11) (.const 2)) (t := .assign 13 (.const 4))
            (by simp [RExpr.eval, hr11, ht]) (by simp only [RExpr.maxVal, hr11, max_le_iff]; omega)
            (BImp.Run.ifNz_true (s := sA) (c := .eq (.reg 11) (.const 3)) (e := .assign 1 (.const 0))
              (by simp [RExpr.eval, hr11, ht]) (by simp only [RExpr.maxVal, hr11, max_le_iff]; omega)
              (BImp.Run.assign (s := sA) (dst := 13) (e := .const 3) rfl (by simp only [RExpr.maxVal]; omega)))))).mono
          (by simp only [RExpr.steps]; omega) le_rfl le_rfl
  let sB := sA.setReg 13 step
  have hr1B : sB.regs 1 = 1 := by simp [sB, sA, ImpState.setReg, hr1]
  have hr0B : sB.regs 0 = len := by simp [sB, sA, ImpState.setReg, hr0]
  have hr6B : sB.regs 6 = pos := by simp [sB, sA, ImpState.setReg, hr6]
  have hr13B : sB.regs 13 = step := by simp [sB, ImpState.setReg]
  by_cases hfit : pos + step ≤ len
  · have hC_in := BImp.Run.ifNz_false (s := sB) (c := .lt (.reg 0) (.add (.reg 6) (.reg 13))) (t := .assign 1 (.const 0))
      (by simp [RExpr.eval, hr0B, hr6B, hr13B, show ¬(len < pos + step) by omega])
      (by simp only [RExpr.maxVal, RExpr.eval, hr0B, hr6B, hr13B, max_le_iff]; omega)
      (BImp.Run.assign (s := sB) (dst := 6) (e := .add (.reg 6) (.reg 13)) (v := pos + step) (M := M) (V := V)
        (by simp [RExpr.eval, hr6B, hr13B]) (by simp only [RExpr.maxVal, RExpr.eval, hr6B, hr13B, max_le_iff]; omega))
    have hC := BImp.Run.ifNz_true (s := sB) (c := .reg 1) (e := .skip) (by simp [RExpr.eval, hr1B])
      (by simp only [RExpr.maxVal, hr1B]; omega) hC_in
    refine ⟨sB.setReg 6 (pos + step),
      (hA.seq (hB.seq (hC.seq (BImp.Run.skip (sB.setReg 6 (pos + step)) V M)))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
      rfl, rfl, fun r _ h6 h11 h13 => by
        simp only [sB, sA, ImpState.setReg, Function.update_of_ne h6, Function.update_of_ne h13, Function.update_of_ne h11],
      by rw [if_pos hfit]; exact ⟨by simp [sB, sA, ImpState.setReg, hr1], by simp [ImpState.setReg]⟩⟩
  · have hC_in := BImp.Run.ifNz_true (s := sB) (c := .lt (.reg 0) (.add (.reg 6) (.reg 13))) (e := .assign 6 (.add (.reg 6) (.reg 13)))
      (by simp [RExpr.eval, hr0B, hr6B, hr13B, show len < pos + step by omega])
      (by simp only [RExpr.maxVal, RExpr.eval, hr0B, hr6B, hr13B, max_le_iff]; omega)
      (BImp.Run.assign (s := sB) (dst := 1) (e := .const 0) (v := 0) (M := M) (V := V) rfl (by simp [RExpr.maxVal]))
    have hC := BImp.Run.ifNz_true (s := sB) (c := .reg 1) (e := .skip) (by simp [RExpr.eval, hr1B])
      (by simp only [RExpr.maxVal, hr1B]; omega) hC_in
    refine ⟨sB.setReg 1 0,
      (hA.seq (hB.seq (hC.seq (BImp.Run.skip (sB.setReg 1 0) V M)))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
      rfl, rfl, fun r h1 _ h11 h13 => by
        simp only [sB, sA, ImpState.setReg, Function.update_of_ne h1, Function.update_of_ne h13, Function.update_of_ne h11],
      by rw [if_neg hfit]; exact ⟨by simp [ImpState.setReg], by simp [sB, sA, ImpState.setReg, hr6]⟩⟩

lemma list_drop_two {α : Type} (l : List α) (p : ℕ) (h0 : p < l.length) (h1 : p + 1 < l.length) :
    l.drop p = l[p]'h0 :: l[p + 1]'h1 :: l.drop (p + 2) := by
  rw [List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1]

lemma list_drop_three {α : Type} (l : List α) (p : ℕ) (h0 : p < l.length)
    (h1 : p + 1 < l.length) (h2 : p + 2 < l.length) :
    l.drop p = l[p]'h0 :: l[p + 1]'h1 :: l[p + 2]'h2 :: l.drop (p + 3) := by
  rw [list_drop_two l p h0 h1, List.drop_eq_getElem_cons h2]

lemma list_drop_four {α : Type} (l : List α) (p : ℕ) (h0 : p < l.length)
    (h1 : p + 1 < l.length) (h2 : p + 2 < l.length) (h3 : p + 3 < l.length) :
    l.drop p = l[p]'h0 :: l[p + 1]'h1 :: l[p + 2]'h2 :: l[p + 3]'h3 :: l.drop (p + 4) := by
  rw [list_drop_three l p h0 h1 h2, List.drop_eq_getElem_cons h3]

set_option maxHeartbeats 800000 in
lemma ampFlipValidateBImp_run (L V M : ℕ) (xs : List ℕ) (st : ImpState)
    (hxs_len : xs.length ≤ L) (hxs_le : ∀ x ∈ xs, x ≤ L)
    (hV : L + 10 ≤ V)
    (hr0 : st.regs 0 = xs.length) (hr1 : st.regs 1 = 1) (hout : st.out = [])
    (hmem : ∀ j (hj : j < xs.length), memRead st.mem j = xs[j]) :
    ∃ st' : ImpState,
      ampFlipValidateBImp.Run st st' (100 * (L + 1)) V M ∧
      st'.mem = st.mem ∧ st'.out = [] ∧ st'.regs 0 = xs.length ∧
      match parseFlatCircuitG2 xs with
      | some C =>
        st'.regs 1 = 1 ∧ st'.regs 2 = C.proofQubits ∧ st'.regs 3 = C.ancillaQubits ∧
        st'.regs 4 = C.output ∧ st'.regs 5 = C.gates.length ∧ xs = circuitFlat C
      | none => st'.regs 1 = 0 := by
  have hget_le : ∀ j (hj : j < xs.length), xs[j] ≤ L := fun j hj => hxs_le _ (List.getElem_mem hj)
  by_cases h4 : xs.length < 4
  · have hnone : parseFlatCircuitG2 xs = none := by
      rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> first | rfl | (simp at h4; omega)
    have hA : (BImp.assign 1 (.const 0)).Run st (st.setReg 1 0) 2 V M :=
      BImp.Run.assign rfl (by simp [RExpr.maxVal])
    refine ⟨st.setReg 1 0, ?_, rfl, hout, by simp [ImpState.setReg, hr0], by simp [hnone, ImpState.setReg]⟩
    unfold ampFlipValidateBImp
    exact (BImp.Run.ifNz_true (c := .lt (.reg 0) (.const 4)) (by simp [RExpr.eval, hr0, h4])
      (by simp only [RExpr.maxVal, hr0, max_le_iff]; omega) hA).mono
      (by simp [RExpr.steps]; omega) le_rfl le_rfl
  · have h4ge : 4 ≤ xs.length := by omega
    have hm0 : memRead st.mem 0 = xs[0] := hmem 0 (by omega)
    have hm1 : memRead st.mem 1 = xs[1] := hmem 1 (by omega)
    have hm2 : memRead st.mem 2 = xs[2] := hmem 2 (by omega)
    have hm3 : memRead st.mem 3 = xs[3] := hmem 3 (by omega)
    have h0L := hget_le 0 (by omega); have h1L := hget_le 1 (by omega)
    have h2L := hget_le 2 (by omega); have h3L := hget_le 3 (by omega)
    have hxs4 : xs = xs[0] :: xs[1] :: xs[2] :: xs[3] :: xs.drop 4 := by
      conv_lhs => rw [← List.drop_zero (l := xs), List.drop_eq_getElem_cons (by omega),
        List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
        List.drop_eq_getElem_cons (by omega)]
    -- 5 setup assignments
    have ha2 : (BImp.assign 2 (.load (.const 0))).Run st (st.setReg 2 xs[0]) 3 V M :=
      BImp.Run.assign (by simp [RExpr.eval, hm0]) (by simp only [RExpr.maxVal, RExpr.eval, hm0, max_le_iff]; omega)
    let s2 := st.setReg 2 xs[0]
    have ha3 : (BImp.assign 3 (.load (.const 1))).Run s2 (s2.setReg 3 xs[1]) 3 V M :=
      BImp.Run.assign (by simp [s2, ImpState.setReg, RExpr.eval, hm1])
        (by simp only [s2, ImpState.setReg, RExpr.maxVal, RExpr.eval, hm1, max_le_iff]; omega)
    let s3 := s2.setReg 3 xs[1]
    have ha4 : (BImp.assign 4 (.load (.const 2))).Run s3 (s3.setReg 4 xs[2]) 3 V M :=
      BImp.Run.assign (by simp [s3, s2, ImpState.setReg, RExpr.eval, hm2])
        (by simp only [s3, s2, ImpState.setReg, RExpr.maxVal, RExpr.eval, hm2, max_le_iff]; omega)
    let s4 := s3.setReg 4 xs[2]
    have ha5 : (BImp.assign 5 (.load (.const 3))).Run s4 (s4.setReg 5 xs[3]) 3 V M :=
      BImp.Run.assign (by simp [s4, s3, s2, ImpState.setReg, RExpr.eval, hm3])
        (by simp only [s4, s3, s2, ImpState.setReg, RExpr.maxVal, RExpr.eval, hm3, max_le_iff]; omega)
    let s5 := s4.setReg 5 xs[3]
    have ha6 : (BImp.assign 6 (.const 4)).Run s5 (s5.setReg 6 4) 2 V M :=
      BImp.Run.assign rfl (by simp only [RExpr.maxVal]; omega)
    let s6 := s5.setReg 6 4
    -- Loop invariant on `r` parsed gates:
    let Inv : ℕ → ImpState → Prop := fun r s =>
      s.mem = st.mem ∧ s.out = [] ∧ s.regs 0 = xs.length ∧ s.regs 2 = xs[0] ∧
      s.regs 3 = xs[1] ∧ s.regs 4 = xs[2] ∧ s.regs 5 = xs[3] ∧ s.regs 6 ≤ xs.length ∧
      match parseFlatGatesG2 r (xs.drop 4) with
      | some (gs, tail) =>
        s.regs 1 = 1 ∧ s.regs 6 = xs.length - tail.length ∧
        xs.drop 4 = gs.flatMap (fun i => i.gate :: i.wires) ++ tail ∧ gs.length = r
      | none => s.regs 1 = 0
    -- Helper: parseFlatGatesG2 (r + 1) l splits cleanly via `parseFlatGatesG2 r l`
    have hparse_succ : ∀ (r : ℕ) (l : List ℕ),
        parseFlatGatesG2 (r + 1) l =
          match parseFlatGatesG2 r l with
          | none => none
          | some (gs, tail) =>
            match parseFlatGatesG2 1 tail with
            | none => none
            | some (gs1, tail') => some (gs ++ gs1, tail') := by
      intro r; induction r with
      | zero =>
        intro l; simp only [parseFlatGatesG2]
        cases h1 : parseFlatGatesG2 1 l with
        | none => rfl
        | some p => rcases p with ⟨gs1, tail'⟩; simp
      | succ r ih =>
        intro l
        match l with
        | 0 :: w0 :: rest =>
          simp only [parseFlatGatesG2, ih rest]
          cases h1 : parseFlatGatesG2 r rest with
          | none => simp
          | some p => rcases p with ⟨gs, tail⟩; cases h2 : parseFlatGatesG2 1 tail with | none => simp [h2] | some q => rcases q with ⟨gs1, tail'⟩; simp [h2]
        | 1 :: w0 :: w1 :: rest =>
          simp only [parseFlatGatesG2, ih rest]
          cases h1 : parseFlatGatesG2 r rest with
          | none => simp
          | some p => rcases p with ⟨gs, tail⟩; cases h2 : parseFlatGatesG2 1 tail with | none => simp [h2] | some q => rcases q with ⟨gs1, tail'⟩; simp [h2]
        | 2 :: w0 :: w1 :: w2 :: rest =>
          simp only [parseFlatGatesG2, ih rest]
          cases h1 : parseFlatGatesG2 r rest with
          | none => simp
          | some p => rcases p with ⟨gs, tail⟩; cases h2 : parseFlatGatesG2 1 tail with | none => simp [h2] | some q => rcases q with ⟨gs1, tail'⟩; simp [h2]
        | 3 :: w0 :: w1 :: rest =>
          simp only [parseFlatGatesG2, ih rest]
          cases h1 : parseFlatGatesG2 r rest with
          | none => simp
          | some p => rcases p with ⟨gs, tail⟩; cases h2 : parseFlatGatesG2 1 tail with | none => simp [h2] | some q => rcases q with ⟨gs1, tail'⟩; simp [h2]
        | [] => simp [parseFlatGatesG2]
        | [a] => rcases a with _ | _ | _ | _ | _ <;> simp [parseFlatGatesG2]
        | [1, _] => simp [parseFlatGatesG2]
        | [2, _] => simp [parseFlatGatesG2]
        | [2, _, _] => simp [parseFlatGatesG2]
        | [3, _] => simp [parseFlatGatesG2]
        | (_ + 4) :: _ :: _ => simp [parseFlatGatesG2]
    let thenBranch : BImp := .ifNz (.lt (.reg 6) (.reg 0)) ampFlipValInnerProg (.assign 1 (.const 0))
    have hloop := BImp.Run.forLoop (i := 7) (limReg := 8) (lim := .reg 5)
      (body := .ifNz (.reg 1) thenBranch .skip)
      (s := s6) (N := xs[3]) (K := 70) (V := V) (M := M) Inv
      (by simp [s6, s5, s4, s3, s2, RExpr.eval, ImpState.setReg])
      (by simp [s6, s5, s4, s3, s2, RExpr.maxVal, ImpState.setReg]; omega)
      (by omega)
      (by refine ⟨rfl, hout, by simp [s6, s5, s4, s3, s2, ImpState.setReg, hr0],
            by simp [s6, s5, s4, s3, s2, ImpState.setReg],
            by simp [s6, s5, s4, s3, s2, ImpState.setReg],
            by simp [s6, s5, s4, s3, s2, ImpState.setReg],
            by simp [s6, s5, s4, s3, s2, ImpState.setReg],
            by simp [s6, ImpState.setReg]; omega, ?_⟩
          refine ⟨by simp [s6, s5, s4, s3, s2, ImpState.setReg, hr1],
            by simp [s6, ImpState.setReg]; omega, by simp, rfl⟩)
      (fun r hr s hinv => by
        rcases hinv with ⟨hms, hos, hr0s, hr2s, hr3s, hr4s, hr5s, hr6s, hmatch⟩
        dsimp only [Inv]
        rw [hparse_succ r (xs.drop 4)]
        cases hp : parseFlatGatesG2 r (xs.drop 4) with
        | none =>
          rw [hp] at hmatch
          have hrun := BImp.Run.ifNz_false (s := s) (c := .reg 1) (t := thenBranch) (e := .skip)
            (by simp [RExpr.eval, hmatch]) (by simp [RExpr.maxVal, hmatch]) (BImp.Run.skip s V M)
          refine ⟨s, hrun.mono (by simp [RExpr.steps]) le_rfl le_rfl,
            hms, hos, by simp [ImpState.setReg, hr0s], by simp [ImpState.setReg, hr2s],
            by simp [ImpState.setReg, hr3s], by simp [ImpState.setReg, hr4s],
            by simp [ImpState.setReg, hr5s], by simp [ImpState.setReg, hr6s],
            by simp [ImpState.setReg, hmatch]⟩
        | some p =>
          rw [hp] at hmatch
          rcases p with ⟨gs, tail⟩
          rcases hmatch with ⟨hr1s, hr6eq, hdeq, hglen⟩
          set pos := s.regs 6 with hpos_def
          have htail_eq : xs.drop pos = tail := by
            have h1 := congrArg List.length hdeq
            simp only [List.length_drop, List.length_append] at h1
            have hpos4 : pos = 4 + (gs.flatMap fun i => i.gate :: i.wires).length := by omega
            rw [hpos4, ← List.drop_drop, hdeq, List.drop_left]
          by_cases hlt : pos < xs.length
          · have htag_eq : memRead s.mem pos = xs[pos] := by rw [hms]; exact hmem pos hlt
            have htag_le : xs[pos] ≤ L := hget_le pos hlt
            have hA : (BImp.assign 11 (.load (.reg 6))).Run s (s.setReg 11 xs[pos]) 3 V M :=
              BImp.Run.assign (by simp [RExpr.eval, ← hpos_def, htag_eq])
                (by simp only [RExpr.maxVal, RExpr.eval, ← hpos_def, htag_eq, max_le_iff]; omega)
            let sA := s.setReg 11 xs[pos]
            -- Dispatch on `xs[pos] ∈ {0, 1, 2, 3}` vs `≥ 4`
            have hstep_tag : ∀ (step : ℕ) (h0123 : (xs[pos] = 0 ∧ step = 2) ∨ (xs[pos] = 1 ∧ step = 3) ∨
                (xs[pos] = 2 ∧ step = 4) ∨ (xs[pos] = 3 ∧ step = 3)),
                ∃ st', ampFlipValInnerProg.Run s st' 55 V M ∧
                st'.mem = st.mem ∧ st'.out = [] ∧ st'.regs 0 = xs.length ∧ st'.regs 2 = xs[0] ∧
                st'.regs 3 = xs[1] ∧ st'.regs 4 = xs[2] ∧ st'.regs 5 = xs[3] ∧
                if pos + step ≤ xs.length then st'.regs 1 = 1 ∧ st'.regs 6 = pos + step
                else st'.regs 1 = 0 ∧ st'.regs 6 = pos := by
              intro step h0123
              obtain ⟨st', hr', hm', ho', hregs', hres⟩ :=
                ampFlipValInnerProg_run_valid L V M xs.length pos xs[pos] step s
                  hxs_len hlt htag_eq htag_le hV hr0s hr1s hpos_def.symm h0123
              exact ⟨st', hr', hm'.trans hms, ho'.trans hos,
                (hregs' 0 (by decide) (by decide) (by decide) (by decide)).trans hr0s,
                (hregs' 2 (by decide) (by decide) (by decide) (by decide)).trans hr2s,
                (hregs' 3 (by decide) (by decide) (by decide) (by decide)).trans hr3s,
                (hregs' 4 (by decide) (by decide) (by decide) (by decide)).trans hr4s,
                (hregs' 5 (by decide) (by decide) (by decide) (by decide)).trans hr5s, hres⟩
            -- Helper wrapping `ampFlipValInnerProg` inside the two outer `ifNz`s
            have hwrap : ∀ st' (hinner : ampFlipValInnerProg.Run s st' 55 V M),
                (BImp.ifNz (.reg 1) thenBranch .skip).Run s st' 70 V M := fun st' hi =>
              (BImp.Run.ifNz_true (s := s) (c := .reg 1) (t := thenBranch) (e := .skip) (by simp [RExpr.eval, hr1s])
                (by simp only [RExpr.maxVal, hr1s]; omega)
                (BImp.Run.ifNz_true (s := s) (c := .lt (.reg 6) (.reg 0)) (e := .assign 1 (.const 0))
                  (by simp [RExpr.eval, hr0s, ← hpos_def, hlt])
                  (by simp only [RExpr.maxVal, hr0s, ← hpos_def, max_le_iff]; omega) hi)).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl
            by_cases ht0 : xs[pos] = 0
            · obtain ⟨st', hr', hm', ho', h0', h2', h3', h4', h5', hres⟩ := hstep_tag 2 (Or.inl ⟨ht0, rfl⟩)
              by_cases h2 : pos + 2 ≤ xs.length
              · simp only [h2, ↓reduceIte] at hres
                have hp1 : pos + 1 < xs.length := by omega
                have htail2 : tail = 0 :: xs[pos + 1]'hp1 :: xs.drop (pos + 2) := by
                  have hdrop := list_drop_two xs pos hlt hp1
                  rw [ht0] at hdrop
                  exact htail_eq.symm.trans hdrop
                refine ⟨st', hwrap st' hr', hm', ho', by simp [ImpState.setReg, h0'], by simp [ImpState.setReg, h2'],
                  by simp [ImpState.setReg, h3'], by simp [ImpState.setReg, h4'], by simp [ImpState.setReg, h5'],
                  by simp [ImpState.setReg, hres.2]; omega, ?_⟩
                simp only [htail2, parseFlatGatesG2, Option.map_some, List.length_drop, List.flatMap_append,
                  List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_cons, List.length_nil]
                refine ⟨by simp [ImpState.setReg, hres.1], by simp [ImpState.setReg, hres.2]; omega, ?_, by omega⟩
                calc xs.drop 4 = (gs.flatMap fun i => i.gate :: i.wires) ++ tail := hdeq
                  _ = (gs.flatMap fun i => i.gate :: i.wires) ++ (0 :: xs[pos + 1]'hp1 :: xs.drop (pos + 2)) := by rw [htail2]
                  _ = _ := by simp [List.append_assoc]
              · simp only [h2, ↓reduceIte] at hres
                have htail1 : tail = [0] := by
                  rw [← htail_eq, List.drop_eq_getElem_cons hlt, ht0]
                  have : pos + 1 = xs.length := by omega
                  simp [this]
                refine ⟨st', hwrap st' hr', hm', ho', by simp [ImpState.setReg, h0'], by simp [ImpState.setReg, h2'],
                  by simp [ImpState.setReg, h3'], by simp [ImpState.setReg, h4'], by simp [ImpState.setReg, h5'],
                  by simp [ImpState.setReg, hres.2]; omega, ?_⟩
                simp [htail1, parseFlatGatesG2, ImpState.setReg, hres.1]
            · by_cases ht1 : xs[pos] = 1
              · obtain ⟨st', hr', hm', ho', h0', h2', h3', h4', h5', hres⟩ := hstep_tag 3 (Or.inr (Or.inl ⟨ht1, rfl⟩))
                by_cases h3 : pos + 3 ≤ xs.length
                · simp only [h3, ↓reduceIte] at hres
                  have hp1 : pos + 1 < xs.length := by omega
                  have hp2 : pos + 2 < xs.length := by omega
                  have htail3 : tail = 1 :: xs[pos + 1]'hp1 :: xs[pos + 2]'hp2 :: xs.drop (pos + 3) := by
                    have hdrop := list_drop_three xs pos hlt hp1 hp2
                    rw [ht1] at hdrop
                    exact htail_eq.symm.trans hdrop
                  refine ⟨st', hwrap st' hr', hm', ho', by simp [ImpState.setReg, h0'], by simp [ImpState.setReg, h2'],
                    by simp [ImpState.setReg, h3'], by simp [ImpState.setReg, h4'], by simp [ImpState.setReg, h5'],
                    by simp [ImpState.setReg, hres.2]; omega, ?_⟩
                  simp only [htail3, parseFlatGatesG2, Option.map_some, List.length_drop, List.flatMap_append,
                    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_cons, List.length_nil]
                  refine ⟨by simp [ImpState.setReg, hres.1], by simp [ImpState.setReg, hres.2]; omega, ?_, by omega⟩
                  calc xs.drop 4 = (gs.flatMap fun i => i.gate :: i.wires) ++ tail := hdeq
                    _ = (gs.flatMap fun i => i.gate :: i.wires) ++ (1 :: xs[pos + 1]'hp1 :: xs[pos + 2]'hp2 :: xs.drop (pos + 3)) := by rw [htail3]
                    _ = _ := by simp [List.append_assoc]
                · simp only [h3, ↓reduceIte] at hres
                  have hpnone : parseFlatGatesG2 1 tail = none := by
                    rw [← htail_eq, List.drop_eq_getElem_cons hlt, ht1]
                    have htl : (xs.drop (pos + 1)).length ≤ 1 := by simp; omega
                    rcases hd1 : xs.drop (pos + 1) with _ | ⟨_, _ | ⟨_, _⟩⟩
                    · rfl
                    · rfl
                    · rw [hd1] at htl; simp at htl
                  refine ⟨st', hwrap st' hr', hm', ho', by simp [ImpState.setReg, h0'], by simp [ImpState.setReg, h2'],
                    by simp [ImpState.setReg, h3'], by simp [ImpState.setReg, h4'], by simp [ImpState.setReg, h5'],
                    by simp [ImpState.setReg, hres.2]; omega, by simp [hpnone, ImpState.setReg, hres.1]⟩
              · by_cases ht2 : xs[pos] = 2
                · obtain ⟨st', hr', hm', ho', h0', h2', h3', h4', h5', hres⟩ := hstep_tag 4 (Or.inr (Or.inr (Or.inl ⟨ht2, rfl⟩)))
                  by_cases hfit4 : pos + 4 ≤ xs.length
                  · simp only [hfit4, ↓reduceIte] at hres
                    have hp1 : pos + 1 < xs.length := by omega
                    have hp2 : pos + 2 < xs.length := by omega
                    have hp3 : pos + 3 < xs.length := by omega
                    have htail4 : tail = 2 :: xs[pos + 1]'hp1 :: xs[pos + 2]'hp2 :: xs[pos + 3]'hp3 :: xs.drop (pos + 4) := by
                      have hdrop := list_drop_four xs pos hlt hp1 hp2 hp3
                      rw [ht2] at hdrop
                      exact htail_eq.symm.trans hdrop
                    refine ⟨st', hwrap st' hr', hm', ho', by simp [ImpState.setReg, h0'], by simp [ImpState.setReg, h2'],
                      by simp [ImpState.setReg, h3'], by simp [ImpState.setReg, h4'], by simp [ImpState.setReg, h5'],
                      by simp [ImpState.setReg, hres.2]; omega, ?_⟩
                    simp only [htail4, parseFlatGatesG2, Option.map_some, List.length_drop, List.flatMap_append,
                      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_cons, List.length_nil]
                    refine ⟨by simp [ImpState.setReg, hres.1], by simp [ImpState.setReg, hres.2]; omega, ?_, by omega⟩
                    calc xs.drop 4 = (gs.flatMap fun i => i.gate :: i.wires) ++ tail := hdeq
                      _ = (gs.flatMap fun i => i.gate :: i.wires) ++ (2 :: xs[pos + 1]'hp1 :: xs[pos + 2]'hp2 :: xs[pos + 3]'hp3 :: xs.drop (pos + 4)) := by rw [htail4]
                      _ = _ := by simp [List.append_assoc]
                  · simp only [hfit4, ↓reduceIte] at hres
                    have hpnone : parseFlatGatesG2 1 tail = none := by
                      rw [← htail_eq, List.drop_eq_getElem_cons hlt, ht2]
                      have htl : (xs.drop (pos + 1)).length ≤ 2 := by simp; omega
                      rcases hd1 : xs.drop (pos + 1) with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
                      · rfl
                      · rfl
                      · rfl
                      · rw [hd1] at htl; simp at htl
                    refine ⟨st', hwrap st' hr', hm', ho', by simp [ImpState.setReg, h0'], by simp [ImpState.setReg, h2'],
                      by simp [ImpState.setReg, h3'], by simp [ImpState.setReg, h4'], by simp [ImpState.setReg, h5'],
                      by simp [ImpState.setReg, hres.2]; omega, by simp [hpnone, ImpState.setReg, hres.1]⟩
                · by_cases ht3 : xs[pos] = 3
                  · obtain ⟨st', hr', hm', ho', h0', h2', h3', h4', h5', hres⟩ := hstep_tag 3 (Or.inr (Or.inr (Or.inr ⟨ht3, rfl⟩)))
                    by_cases h3 : pos + 3 ≤ xs.length
                    · simp only [h3, ↓reduceIte] at hres
                      have hp1 : pos + 1 < xs.length := by omega
                      have hp2 : pos + 2 < xs.length := by omega
                      have htail3 : tail = 3 :: xs[pos + 1]'hp1 :: xs[pos + 2]'hp2 :: xs.drop (pos + 3) := by
                        have hdrop := list_drop_three xs pos hlt hp1 hp2
                        rw [ht3] at hdrop
                        exact htail_eq.symm.trans hdrop
                      refine ⟨st', hwrap st' hr', hm', ho', by simp [ImpState.setReg, h0'], by simp [ImpState.setReg, h2'],
                        by simp [ImpState.setReg, h3'], by simp [ImpState.setReg, h4'], by simp [ImpState.setReg, h5'],
                        by simp [ImpState.setReg, hres.2]; omega, ?_⟩
                      simp only [htail3, parseFlatGatesG2, Option.map_some, List.length_drop, List.flatMap_append,
                        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_cons, List.length_nil]
                      refine ⟨by simp [ImpState.setReg, hres.1], by simp [ImpState.setReg, hres.2]; omega, ?_, by omega⟩
                      calc xs.drop 4 = (gs.flatMap fun i => i.gate :: i.wires) ++ tail := hdeq
                        _ = (gs.flatMap fun i => i.gate :: i.wires) ++ (3 :: xs[pos + 1]'hp1 :: xs[pos + 2]'hp2 :: xs.drop (pos + 3)) := by rw [htail3]
                        _ = _ := by simp [List.append_assoc]
                    · simp only [h3, ↓reduceIte] at hres
                      have hpnone : parseFlatGatesG2 1 tail = none := by
                        rw [← htail_eq, List.drop_eq_getElem_cons hlt, ht3]
                        have htl : (xs.drop (pos + 1)).length ≤ 1 := by simp; omega
                        rcases hd1 : xs.drop (pos + 1) with _ | ⟨_, _ | ⟨_, _⟩⟩
                        · rfl
                        · rfl
                        · rw [hd1] at htl; simp at htl
                      refine ⟨st', hwrap st' hr', hm', ho', by simp [ImpState.setReg, h0'], by simp [ImpState.setReg, h2'],
                        by simp [ImpState.setReg, h3'], by simp [ImpState.setReg, h4'], by simp [ImpState.setReg, h5'],
                        by simp [ImpState.setReg, hres.2]; omega, by simp [hpnone, ImpState.setReg, hres.1]⟩
                  · -- Invalid tag ≥ 4
                    have hr11 : sA.regs 11 = xs[pos] := by simp [sA, ImpState.setReg]
                    have hB := BImp.Run.ifNz_false (s := sA) (c := .eq (.reg 11) (.const 0)) (t := .assign 13 (.const 2))
                      (by simp [RExpr.eval, hr11, ht0])
                      (by simp only [RExpr.maxVal, hr11, max_le_iff]; omega)
                      (BImp.Run.ifNz_false (s := sA) (c := .eq (.reg 11) (.const 1)) (t := .assign 13 (.const 3))
                        (by simp [RExpr.eval, hr11, ht1])
                        (by simp only [RExpr.maxVal, hr11, max_le_iff]; omega)
                        (BImp.Run.ifNz_false (s := sA) (c := .eq (.reg 11) (.const 2)) (t := .assign 13 (.const 4))
                          (by simp [RExpr.eval, hr11, ht2])
                          (by simp only [RExpr.maxVal, hr11, max_le_iff]; omega)
                          (BImp.Run.ifNz_false (s := sA) (c := .eq (.reg 11) (.const 3)) (t := .assign 13 (.const 3))
                            (by simp [RExpr.eval, hr11, ht3])
                            (by simp only [RExpr.maxVal, hr11, max_le_iff]; omega)
                            (BImp.Run.assign (s := sA) (dst := 1) (e := .const 0) (v := 0) (M := M) (V := V) rfl (by simp [RExpr.maxVal])))))
                    let sB := sA.setReg 1 0
                    have hC := BImp.Run.ifNz_false (s := sB) (c := .reg 1)
                      (t := .ifNz (.lt (.reg 0) (.add (.reg 6) (.reg 13))) (.assign 1 (.const 0)) (.assign 6 (.add (.reg 6) (.reg 13))))
                      (e := .skip)
                      (by simp [sB, RExpr.eval, ImpState.setReg]) (by simp [sB, RExpr.maxVal, ImpState.setReg])
                      (BImp.Run.skip sB V M)
                    have hinner : ampFlipValInnerProg.Run s sB 55 V M :=
                      (hA.seq (hB.seq (hC.seq (BImp.Run.skip sB V M)))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl
                    have hpnone : parseFlatGatesG2 1 tail = none := by
                      rw [← htail_eq, List.drop_eq_getElem_cons hlt]
                      obtain ⟨d, hd⟩ : ∃ d, xs[pos] = d + 4 := ⟨xs[pos] - 4, by omega⟩
                      rw [hd]; rfl
                    refine ⟨sB, hwrap sB hinner, hms, hos, by simp [sB, sA, ImpState.setReg, hr0s],
                      by simp [sB, sA, ImpState.setReg, hr2s], by simp [sB, sA, ImpState.setReg, hr3s],
                      by simp [sB, sA, ImpState.setReg, hr4s], by simp [sB, sA, ImpState.setReg, hr5s],
                      by simp [sB, sA, ImpState.setReg, ← hpos_def]; omega, by simp [hpnone, sB, ImpState.setReg]⟩
          · -- pos ≥ xs.length: tail = []
            have htail0 : tail = [] := by rw [← htail_eq]; exact List.drop_eq_nil_of_le (by omega)
            have hrun : (BImp.ifNz (.reg 1) thenBranch .skip).Run s (s.setReg 1 0) 70 V M :=
              (BImp.Run.ifNz_true (s := s) (c := .reg 1) (t := thenBranch) (e := .skip) (by simp [RExpr.eval, hr1s])
                (by simp only [RExpr.maxVal, hr1s]; omega)
                (BImp.Run.ifNz_false (s := s) (c := .lt (.reg 6) (.reg 0)) (t := ampFlipValInnerProg)
                  (by simp [RExpr.eval, hr0s, ← hpos_def, hlt])
                  (by simp only [RExpr.maxVal, hr0s, ← hpos_def, max_le_iff]; omega)
                  (BImp.Run.assign (s := s) (dst := 1) (e := .const 0) (v := 0) (M := M) (V := V) rfl (by simp [RExpr.maxVal])))).mono
                (by simp only [RExpr.steps]; omega) le_rfl le_rfl
            refine ⟨s.setReg 1 0, hrun, hms, hos, by simp [ImpState.setReg, hr0s], by simp [ImpState.setReg, hr2s],
              by simp [ImpState.setReg, hr3s], by simp [ImpState.setReg, hr4s], by simp [ImpState.setReg, hr5s],
              by simp [ImpState.setReg]; exact hr6s, by simp [htail0, parseFlatGatesG2, ImpState.setReg]⟩)
    obtain ⟨sf, ⟨hmf, hof, hr0f, hr2f, hr3f, hr4f, hr5f, hr6f, hmatchf⟩, hloop_run⟩ := hloop
    have hmul : xs[3] * (70 + 8) ≤ L * 78 := Nat.mul_le_mul_right 78 h3L
    -- Final check: `.ifNz (.eq (.reg 6) (.reg 0)) .skip (.assign 1 (.const 0))`
    by_cases h6eq : sf.regs 6 = xs.length
    · have hfin := BImp.Run.ifNz_true (s := sf) (c := .eq (.reg 6) (.reg 0)) (e := .assign 1 (.const 0))
        (by simp [RExpr.eval, hr0f, h6eq]) (by simp only [RExpr.maxVal, hr0f, h6eq, max_le_iff]; omega)
        (BImp.Run.skip sf V M)
      have hbody := ha2.seq (ha3.seq (ha4.seq (ha5.seq (ha6.seq (hloop_run.seq (hfin.seq (BImp.Run.skip sf V M)))))))
      have hfull : ampFlipValidateBImp.Run st sf (100 * (L + 1)) V M :=
        (BImp.Run.ifNz_false (s := st) (c := .lt (.reg 0) (.const 4)) (t := .assign 1 (.const 0))
          (by simp [RExpr.eval, hr0, h4]) (by simp only [RExpr.maxVal, hr0, max_le_iff]; omega) hbody).mono
          (by simp only [RExpr.steps]; omega) le_rfl le_rfl
      refine ⟨sf, hfull, hmf, hof, hr0f, ?_⟩
      rw [hxs4]; simp only [parseFlatCircuitG2]
      cases hp : parseFlatGatesG2 xs[3] (xs.drop 4) with
      | none => rw [hp] at hmatchf; exact hmatchf
      | some p =>
        rw [hp] at hmatchf; rcases p with ⟨gs, tail⟩
        rcases hmatchf with ⟨h1f, h6eq', hdeq, hglen⟩
        cases tail with
        | nil =>
          exact ⟨h1f, hr2f, hr3f, hr4f, by rw [hr5f, hglen], by simp [circuitFlat, hdeq, hglen]⟩
        | cons a tl =>
          have htl_le : (a :: tl).length ≤ xs.length := by
            have h1 := congrArg List.length hdeq; simp only [List.length_drop, List.length_append] at h1; omega
          simp at h6eq'; omega
    · have hfin := BImp.Run.ifNz_false (s := sf) (c := .eq (.reg 6) (.reg 0)) (t := .skip)
        (by simp [RExpr.eval, hr0f, h6eq]) (by simp only [RExpr.maxVal, hr0f, max_le_iff]; omega)
        (BImp.Run.assign (s := sf) (dst := 1) (e := .const 0) (v := 0) (M := M) (V := V) rfl (by simp [RExpr.maxVal]))
      have hbody := ha2.seq (ha3.seq (ha4.seq (ha5.seq (ha6.seq (hloop_run.seq (hfin.seq (BImp.Run.skip (sf.setReg 1 0) V M)))))))
      have hfull : ampFlipValidateBImp.Run st (sf.setReg 1 0) (100 * (L + 1)) V M :=
        (BImp.Run.ifNz_false (s := st) (c := .lt (.reg 0) (.const 4)) (t := .assign 1 (.const 0))
          (by simp [RExpr.eval, hr0, h4]) (by simp only [RExpr.maxVal, hr0, max_le_iff]; omega) hbody).mono
          (by simp only [RExpr.steps]; omega) le_rfl le_rfl
      refine ⟨sf.setReg 1 0, hfull, hmf, hof, by simp [ImpState.setReg, hr0f], ?_⟩
      rw [hxs4]; simp only [parseFlatCircuitG2]
      cases hp : parseFlatGatesG2 xs[3] (xs.drop 4) with
      | none => simp [ImpState.setReg]
      | some p =>
        rw [hp] at hmatchf; rcases p with ⟨gs, tail⟩
        rcases hmatchf with ⟨_, h6eq', _, _⟩
        cases tail with
        | nil => simp at h6eq'; exact absurd h6eq' h6eq
        | cons _ _ => simp [ImpState.setReg]

/-- `BImp.Run` specification of `ampFlipParallelBImp R`. -/
lemma ampFlipParallelBImp_run (R L V M : ℕ) (C : RawEncoding.Circuit) (xs : List ℕ) (st : ImpState)
    (hxs : xs = circuitFlat C) (hxs_len : xs.length ≤ L) (hxs_le : ∀ x ∈ xs, x ≤ L)
    (hV : (2 * R + 1) * L + R + 20 ≤ V)
    (hvalid : ∀ i ∈ C.gates, (i.gate = 0 ∧ i.wires.length = 1) ∨
      ((i.gate = 1 ∨ i.gate = 3) ∧ i.wires.length = 2) ∨ (i.gate = 2 ∧ i.wires.length = 3))
    (hr2 : st.regs 2 = C.proofQubits) (hr3 : st.regs 3 = C.ancillaQubits)
    (hr4 : st.regs 4 = C.output) (hr5 : st.regs 5 = C.gates.length)
    (hmem : ∀ j (hj : j < xs.length), memRead st.mem j = xs[j]) :
    let mapW := fun j w => if w < C.proofQubits then j * C.proofQubits + w
      else R * C.proofQubits + j * C.ancillaQubits + (w - C.proofQubits)
    let parallelGates : List RawEncoding.Instruction :=
      (List.range R).flatMap fun j => C.gates.map fun i => ⟨i.gate, i.wires.map (mapW j)⟩
    ∃ st' : ImpState,
      (ampFlipParallelBImp R).Run st st' ((R + 1) * ((L + 1) * (40 * V + 260) + 30) + 20) V M ∧
      st'.mem = st.mem ∧ st'.out = st.out ++ parallelGates.flatMap RawEncoding.Instruction.encode ∧
      st'.regs 2 = C.proofQubits ∧ st'.regs 3 = C.ancillaQubits ∧
      st'.regs 4 = C.output ∧ st'.regs 5 = C.gates.length := by
  have hL_le : L ≤ (2 * R + 1) * L := Nat.le_mul_of_pos_left L (by omega)
  have hget_le : ∀ j (hj : j < xs.length), xs[j] ≤ L := fun j hj => hxs_le _ (List.getElem_mem hj)
  have hmL : C.proofQubits ≤ L := hxs_le _ (by rw [hxs]; simp [circuitFlat])
  have haL : C.ancillaQubits ≤ L := hxs_le _ (by rw [hxs]; simp [circuitFlat])
  have hgL : C.gates.length ≤ L := hxs_le _ (by rw [hxs]; simp [circuitFlat])
  let mapW := fun j w => if w < C.proofQubits then j * C.proofQubits + w
    else R * C.proofQubits + j * C.ancillaQubits + (w - C.proofQubits)
  let InvOut : ℕ → ImpState → Prop := fun j s =>
    s.mem = st.mem ∧
    s.out = st.out ++ ((List.range j).flatMap fun c =>
      C.gates.map fun i => ⟨i.gate, i.wires.map (mapW c)⟩).flatMap RawEncoding.Instruction.encode ∧
    s.regs 2 = C.proofQubits ∧ s.regs 3 = C.ancillaQubits ∧
    s.regs 4 = C.output ∧ s.regs 5 = C.gates.length ∧ s.regs 7 = j
  have houter := BImp.Run.forLoop (i := 7) (limReg := 8) (lim := .const R)
    (body := bSeq [.assign 6 (.const 4), .forLoop 9 10 (.reg 5) (bSeq [
      .assign 11 (.load (.reg 6)),
      emitUnary (.reg 11),
      emitMapW R 7 (.load (.add (.reg 6) (.const 1))),
      .ifNz (.eq (.reg 11) (.const 0)) (.assign 6 (.add (.reg 6) (.const 2)))
        (bSeq [
          emitMapW R 7 (.load (.add (.reg 6) (.const 2))),
          .ifNz (.eq (.reg 11) (.const 2))
            (bSeq [emitMapW R 7 (.load (.add (.reg 6) (.const 3))), .assign 6 (.add (.reg 6) (.const 4))])
            (.assign 6 (.add (.reg 6) (.const 3)))
        ])
    ])])
    (s := st) (N := R) (K := (L + 1) * (40 * V + 260) + 20) (V := V) (M := M) InvOut
    rfl (by simp only [RExpr.maxVal]; omega) (by omega)
    ⟨rfl, by simp [ImpState.setReg], by simp [ImpState.setReg, hr2], by simp [ImpState.setReg, hr3],
      by simp [ImpState.setReg, hr4], by simp [ImpState.setReg, hr5], by simp [ImpState.setReg]⟩
    (fun j hjR s0 ⟨hm0, ho0, hr20, hr30, hr40, hr50, hr70⟩ => by
      have hpos4 : (BImp.assign 6 (.const 4)).Run s0 (s0.setReg 6 4) 2 V M :=
        BImp.Run.assign rfl (by simp only [RExpr.maxVal]; omega)
      let s4 := s0.setReg 6 4
      -- Inner invariant: after `k` gates, `r6 = 4 + flatLen(take k)` and `out = s0.out ++ encode(map (take k))`
      let flatPos : ℕ → ℕ := fun k => 4 + ((C.gates.take k).flatMap fun i => i.gate :: i.wires).length
      let InvIn : ℕ → ImpState → Prop := fun k s =>
        s.mem = st.mem ∧
        s.out = s0.out ++ ((C.gates.take k).map fun i => ⟨i.gate, i.wires.map (mapW j)⟩).flatMap RawEncoding.Instruction.encode ∧
        s.regs 2 = C.proofQubits ∧ s.regs 3 = C.ancillaQubits ∧
        s.regs 4 = C.output ∧ s.regs 5 = C.gates.length ∧ s.regs 7 = j ∧ s.regs 6 = flatPos k
      have hinner := BImp.Run.forLoop (i := 9) (limReg := 10) (lim := .reg 5)
        (body := bSeq [
          .assign 11 (.load (.reg 6)),
          emitUnary (.reg 11),
          emitMapW R 7 (.load (.add (.reg 6) (.const 1))),
          .ifNz (.eq (.reg 11) (.const 0)) (.assign 6 (.add (.reg 6) (.const 2)))
            (bSeq [
              emitMapW R 7 (.load (.add (.reg 6) (.const 2))),
              .ifNz (.eq (.reg 11) (.const 2))
                (bSeq [emitMapW R 7 (.load (.add (.reg 6) (.const 3))), .assign 6 (.add (.reg 6) (.const 4))])
                (.assign 6 (.add (.reg 6) (.const 3)))
            ])
        ])
        (s := s4) (N := C.gates.length) (K := 40 * V + 240) (V := V) (M := M) InvIn
        (by simp [s4, RExpr.eval, ImpState.setReg, hr50])
        (by simp [s4, RExpr.maxVal, ImpState.setReg, hr50]; omega)
        (by omega)
        ⟨hm0, by simp [s4, ImpState.setReg], by simp [s4, ImpState.setReg, hr20],
          by simp [s4, ImpState.setReg, hr30], by simp [s4, ImpState.setReg, hr40],
          by simp [s4, ImpState.setReg, hr50], by simp [s4, ImpState.setReg, hr70],
          by simp [s4, ImpState.setReg, flatPos]⟩
        (fun k hk s ⟨hms, hos, hr2s, hr3s, hr4s, hr5s, hr7s, hr6s⟩ => by
          set inst := C.gates[k]
          set pos := flatPos k
          have htake : C.gates.take (k + 1) = C.gates.take k ++ [inst] := List.take_succ_eq_append_getElem hk
          have hmem_at : ∀ t (ht : t < (inst.gate :: inst.wires).length),
              pos + t < xs.length ∧ memRead s.mem (pos + t) = (inst.gate :: inst.wires)[t] ∧ (inst.gate :: inst.wires)[t] ≤ L := by
            intro t ht
            have hdecomp : C.gates = C.gates.take k ++ inst :: C.gates.drop (k + 1) := by
              conv_lhs => rw [← List.take_append_drop k C.gates, List.drop_eq_getElem_cons hk]
            have hxs_d : xs = [C.proofQubits, C.ancillaQubits, C.output, C.gates.length] ++
                ((C.gates.take k).flatMap fun i => i.gate :: i.wires) ++
                (inst.gate :: inst.wires) ++
                ((C.gates.drop (k + 1)).flatMap fun i => i.gate :: i.wires) := by
              rw [hxs]; unfold circuitFlat
              have hfm : (C.gates.flatMap fun i => i.gate :: i.wires) =
                  ((C.gates.take k).flatMap fun i => i.gate :: i.wires) ++
                  (inst.gate :: inst.wires) ++
                  ((C.gates.drop (k + 1)).flatMap fun i => i.gate :: i.wires) := by
                conv_lhs => rw [hdecomp]
                simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]
              rw [hfm]; simp [List.append_assoc]
            have hlt_xs : pos + t < xs.length := by
              rw [hxs_d]; simp only [List.length_append, List.length_cons, List.length_nil] at ht ⊢
              dsimp only [pos, flatPos]; omega
            have hget_xs : xs[pos + t] = (inst.gate :: inst.wires)[t] := by
              have hlen1 : ([C.proofQubits, C.ancillaQubits, C.output, C.gates.length] ++
                  ((C.gates.take k).flatMap fun i => i.gate :: i.wires)).length = pos := by
                simp only [List.length_append, List.length_cons, List.length_nil, pos, flatPos]
              have heq1 : xs[pos + t] = ((([C.proofQubits, C.ancillaQubits, C.output, C.gates.length] ++
                  ((C.gates.take k).flatMap fun i => i.gate :: i.wires)) ++ (inst.gate :: inst.wires)) ++
                  ((C.gates.drop (k + 1)).flatMap fun i => i.gate :: i.wires))[pos + t]'(by rw [← hxs_d]; exact hlt_xs) := by
                simp only [hxs_d]
              rw [heq1, List.getElem_append_left (by rw [List.length_append, hlen1]; omega),
                List.getElem_append_right (by rw [hlen1]; omega)]
              simp only [hlen1, Nat.add_sub_cancel_left]
            exact ⟨hlt_xs, by rw [hms, hmem (pos + t) hlt_xs, hget_xs], by rw [← hget_xs]; exact hget_le _ hlt_xs⟩
          have h0 := hmem_at 0 (by simp)
          simp only [Nat.add_zero, List.getElem_cons_zero] at h0
          have hpos_le : pos ≤ L := by have := h0.1; omega
          have hA : (BImp.assign 11 (.load (.reg 6))).Run s (s.setReg 11 inst.gate) 3 V M :=
            BImp.Run.assign (by simp [RExpr.eval, hr6s, h0.2.1])
              (by simp only [RExpr.maxVal, RExpr.eval, hr6s, h0.2.1, max_le_iff]; have := h0.2.2; omega)
          let sA := s.setReg 11 inst.gate
          have hE0 := emitUnary_run (M := M) (V := V) (s := sA) (e := .reg 11) (v := inst.gate)
            (by simp [sA, RExpr.eval, ImpState.setReg])
            (by simp only [sA, RExpr.maxVal, ImpState.setReg, Function.update_self]; have := h0.2.2; omega) (by omega)
          let sE0 : ImpState := { (sA.setReg 12 inst.gate).setReg 15 inst.gate with out := sA.out ++ encNat inst.gate }
          rcases hvalid inst (List.getElem_mem hk) with ⟨hg0, hw1⟩ | ⟨hg13, hw2⟩ | ⟨hg2, hw3⟩
          · rcases List.length_eq_one_iff.mp hw1 with ⟨w0, hw0⟩
            have h1 := hmem_at 1 (by simp [hw0])
            simp only [List.getElem_cons_succ, List.getElem_cons_zero, hw0] at h1
            obtain ⟨sM1, hM1, hmM1, hoM1, hregsM1⟩ := emitMapW_run R L V M 7 (by decide) (by decide) (by decide) (by decide) (by decide)
              (.load (.add (.reg 6) (.const 1))) sE0 C.proofQubits C.ancillaQubits j w0
              (by simp [sE0, sA, ImpState.setReg, hr2s]) (by simp [sE0, sA, ImpState.setReg, hr3s])
              (by simp [sE0, sA, ImpState.setReg, hr7s])
              (by simp [sE0, sA, RExpr.eval, ImpState.setReg, hr6s, h1.2.1])
              hmL haL (by omega) h1.2.2
              (by simp only [sE0, sA, RExpr.maxVal, RExpr.eval, ImpState.setReg, hr6s, h1.2.1, max_le_iff,
                    Function.update_of_ne (by decide : (6 : Fin 16) ≠ 15),
                    Function.update_of_ne (by decide : (6 : Fin 16) ≠ 12),
                    Function.update_of_ne (by decide : (6 : Fin 16) ≠ 11)]; have := h1.2.2; omega)
              (by omega)
            have hr11_1 : sM1.regs 11 = 0 := by rw [hregsM1 11 (by decide) (by decide) (by decide)]; simp [sE0, sA, ImpState.setReg, hg0]
            have hr6_1 : sM1.regs 6 = pos := by rw [hregsM1 6 (by decide) (by decide) (by decide)]; simp [sE0, sA, ImpState.setReg, hr6s]
            let elseBr0 : BImp := bSeq [
              emitMapW R 7 (.load (.add (.reg 6) (.const 2))),
              .ifNz (.eq (.reg 11) (.const 2))
                (bSeq [emitMapW R 7 (.load (.add (.reg 6) (.const 3))), .assign 6 (.add (.reg 6) (.const 4))])
                (.assign 6 (.add (.reg 6) (.const 3)))
            ]
            have hIf := BImp.Run.ifNz_true (s := sM1) (c := .eq (.reg 11) (.const 0)) (e := elseBr0)
              (by simp [RExpr.eval, hr11_1])
              (by simp only [RExpr.maxVal, hr11_1, max_le_iff]; omega)
              (BImp.Run.assign (dst := 6) (e := .add (.reg 6) (.const 2)) (v := pos + 2) (M := M) (V := V)
                (by simp [RExpr.eval, hr6_1]) (by simp only [RExpr.maxVal, RExpr.eval, hr6_1, max_le_iff]; omega))
            refine ⟨sM1.setReg 6 (pos + 2),
              (hA.seq (hE0.seq (hM1.seq (hIf.seq (BImp.Run.skip _ V M))))).mono (by simp [RExpr.steps]; omega) le_rfl le_rfl,
              hmM1.trans hms, ?_,
              by simp [ImpState.setReg, hregsM1 2 (by decide) (by decide) (by decide), sE0, sA, hr2s],
              by simp [ImpState.setReg, hregsM1 3 (by decide) (by decide) (by decide), sE0, sA, hr3s],
              by simp [ImpState.setReg, hregsM1 4 (by decide) (by decide) (by decide), sE0, sA, hr4s],
              by simp [ImpState.setReg, hregsM1 5 (by decide) (by decide) (by decide), sE0, sA, hr5s],
              by simp [ImpState.setReg, hregsM1 7 (by decide) (by decide) (by decide), sE0, sA, hr7s],
              by simp only [ImpState.setReg, Function.update_self, Function.update_of_ne (by decide : (6 : Fin 16) ≠ 9),
                pos, flatPos, htake, hw0, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.length_append, List.length_cons, List.length_nil]; omega⟩
            simp only [ImpState.setReg, hoM1, sE0, sA, hos, htake, List.map_append, List.map_singleton,
              List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              RawEncoding.Instruction.encode, hw0, mapW, List.append_assoc]
          · rcases List.length_eq_two.mp hw2 with ⟨w0, w1, hw01⟩
            have h1 := hmem_at 1 (by simp [hw01]); have h2 := hmem_at 2 (by simp [hw01])
            simp only [List.getElem_cons_succ, List.getElem_cons_zero, hw01] at h1 h2
            have hne0 : inst.gate ≠ 0 := by rcases hg13 with h | h <;> omega
            have hne2 : inst.gate ≠ 2 := by rcases hg13 with h | h <;> omega
            obtain ⟨sM1, hM1, hmM1, hoM1, hregsM1⟩ := emitMapW_run R L V M 7 (by decide) (by decide) (by decide) (by decide) (by decide)
              (.load (.add (.reg 6) (.const 1))) sE0 C.proofQubits C.ancillaQubits j w0
              (by simp [sE0, sA, ImpState.setReg, hr2s]) (by simp [sE0, sA, ImpState.setReg, hr3s])
              (by simp [sE0, sA, ImpState.setReg, hr7s])
              (by simp [sE0, sA, RExpr.eval, ImpState.setReg, hr6s, h1.2.1])
              hmL haL (by omega) h1.2.2
              (by simp only [sE0, sA, RExpr.maxVal, RExpr.eval, ImpState.setReg, hr6s, h1.2.1, max_le_iff,
                    Function.update_of_ne (by decide : (6 : Fin 16) ≠ 15),
                    Function.update_of_ne (by decide : (6 : Fin 16) ≠ 12),
                    Function.update_of_ne (by decide : (6 : Fin 16) ≠ 11)]; have := h1.2.2; omega)
              (by omega)
            obtain ⟨sM2, hM2, hmM2, hoM2, hregsM2⟩ := emitMapW_run R L V M 7 (by decide) (by decide) (by decide) (by decide) (by decide)
              (.load (.add (.reg 6) (.const 2))) sM1 C.proofQubits C.ancillaQubits j w1
              (by rw [hregsM1 2 (by decide) (by decide) (by decide)]; simp [sE0, sA, ImpState.setReg, hr2s])
              (by rw [hregsM1 3 (by decide) (by decide) (by decide)]; simp [sE0, sA, ImpState.setReg, hr3s])
              (by rw [hregsM1 7 (by decide) (by decide) (by decide)]; simp [sE0, sA, ImpState.setReg, hr7s])
              (by simp only [RExpr.eval, hmM1, hregsM1 6 (by decide) (by decide) (by decide)]
                  simp [sE0, sA, ImpState.setReg, hr6s, h2.2.1])
              hmL haL (by omega) h2.2.2
              (by simp only [RExpr.maxVal, RExpr.eval, hmM1, hregsM1 6 (by decide) (by decide) (by decide), max_le_iff]
                  simp only [sE0, sA, ImpState.setReg, hr6s, h2.2.1,
                    Function.update_of_ne (by decide : (6 : Fin 16) ≠ 15),
                    Function.update_of_ne (by decide : (6 : Fin 16) ≠ 12),
                    Function.update_of_ne (by decide : (6 : Fin 16) ≠ 11)]; have := h2.2.2; omega)
              (by omega)
            have hr11_1 : sM1.regs 11 = inst.gate := by rw [hregsM1 11 (by decide) (by decide) (by decide)]; simp [sE0, sA, ImpState.setReg]
            have hr11_2 : sM2.regs 11 = inst.gate := by rw [hregsM2 11 (by decide) (by decide) (by decide)]; exact hr11_1
            have hr6_2 : sM2.regs 6 = pos := by
              rw [hregsM2 6 (by decide) (by decide) (by decide), hregsM1 6 (by decide) (by decide) (by decide)]
              simp [sE0, sA, ImpState.setReg, hr6s]
            let thenBr2 : BImp := bSeq [emitMapW R 7 (.load (.add (.reg 6) (.const 3))), .assign 6 (.add (.reg 6) (.const 4))]
            have hIf2 := BImp.Run.ifNz_false (s := sM2) (c := .eq (.reg 11) (.const 2)) (t := thenBr2)
              (by simp [RExpr.eval, hr11_2, hne2]) (by simp only [RExpr.maxVal, hr11_2, max_le_iff]; have := h0.2.2; omega)
              (BImp.Run.assign (dst := 6) (e := .add (.reg 6) (.const 3)) (v := pos + 3) (M := M) (V := V)
                (by simp [RExpr.eval, hr6_2]) (by simp only [RExpr.maxVal, RExpr.eval, hr6_2, max_le_iff]; omega))
            have hIf1 := BImp.Run.ifNz_false (s := sM1) (c := .eq (.reg 11) (.const 0)) (t := .assign 6 (.add (.reg 6) (.const 2)))
              (by simp [RExpr.eval, hr11_1, hne0]) (by simp only [RExpr.maxVal, hr11_1, max_le_iff]; have := h0.2.2; omega)
              (hM2.seq (hIf2.seq (BImp.Run.skip _ V M)))
            refine ⟨sM2.setReg 6 (pos + 3),
              (hA.seq (hE0.seq (hM1.seq (hIf1.seq (BImp.Run.skip _ V M))))).mono (by simp [RExpr.steps]; omega) le_rfl le_rfl,
              (hmM2.trans hmM1).trans hms, ?_,
              by simp [ImpState.setReg, hregsM2 2 (by decide) (by decide) (by decide), hregsM1 2 (by decide) (by decide) (by decide), sE0, sA, hr2s],
              by simp [ImpState.setReg, hregsM2 3 (by decide) (by decide) (by decide), hregsM1 3 (by decide) (by decide) (by decide), sE0, sA, hr3s],
              by simp [ImpState.setReg, hregsM2 4 (by decide) (by decide) (by decide), hregsM1 4 (by decide) (by decide) (by decide), sE0, sA, hr4s],
              by simp [ImpState.setReg, hregsM2 5 (by decide) (by decide) (by decide), hregsM1 5 (by decide) (by decide) (by decide), sE0, sA, hr5s],
              by simp [ImpState.setReg, hregsM2 7 (by decide) (by decide) (by decide), hregsM1 7 (by decide) (by decide) (by decide), sE0, sA, hr7s],
              by simp only [ImpState.setReg, Function.update_self, Function.update_of_ne (by decide : (6 : Fin 16) ≠ 9),
                pos, flatPos, htake, hw01, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.length_append, List.length_cons, List.length_nil]; omega⟩
            simp only [ImpState.setReg, hoM2, hoM1, sE0, sA, hos, htake, List.map_append,
              List.map_cons, List.map_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              RawEncoding.Instruction.encode, hw01, mapW, List.append_assoc]
          · rcases List.length_eq_three.mp hw3 with ⟨w0, w1, w2, hw012⟩
            have h1 := hmem_at 1 (by simp [hw012]); have h2 := hmem_at 2 (by simp [hw012]); have h3 := hmem_at 3 (by simp [hw012])
            simp only [List.getElem_cons_succ, List.getElem_cons_zero, hw012] at h1 h2 h3
            obtain ⟨sM1, hM1, hmM1, hoM1, hregsM1⟩ := emitMapW_run R L V M 7 (by decide) (by decide) (by decide) (by decide) (by decide)
              (.load (.add (.reg 6) (.const 1))) sE0 C.proofQubits C.ancillaQubits j w0
              (by simp [sE0, sA, ImpState.setReg, hr2s]) (by simp [sE0, sA, ImpState.setReg, hr3s])
              (by simp [sE0, sA, ImpState.setReg, hr7s])
              (by simp [sE0, sA, RExpr.eval, ImpState.setReg, hr6s, h1.2.1])
              hmL haL (by omega) h1.2.2
              (by simp only [sE0, sA, RExpr.maxVal, RExpr.eval, ImpState.setReg, hr6s, h1.2.1, max_le_iff,
                    Function.update_of_ne (by decide : (6 : Fin 16) ≠ 15),
                    Function.update_of_ne (by decide : (6 : Fin 16) ≠ 12),
                    Function.update_of_ne (by decide : (6 : Fin 16) ≠ 11)]; have := h1.2.2; omega)
              (by omega)
            obtain ⟨sM2, hM2, hmM2, hoM2, hregsM2⟩ := emitMapW_run R L V M 7 (by decide) (by decide) (by decide) (by decide) (by decide)
              (.load (.add (.reg 6) (.const 2))) sM1 C.proofQubits C.ancillaQubits j w1
              (by rw [hregsM1 2 (by decide) (by decide) (by decide)]; simp [sE0, sA, ImpState.setReg, hr2s])
              (by rw [hregsM1 3 (by decide) (by decide) (by decide)]; simp [sE0, sA, ImpState.setReg, hr3s])
              (by rw [hregsM1 7 (by decide) (by decide) (by decide)]; simp [sE0, sA, ImpState.setReg, hr7s])
              (by simp only [RExpr.eval, hmM1, hregsM1 6 (by decide) (by decide) (by decide)]
                  simp [sE0, sA, ImpState.setReg, hr6s, h2.2.1])
              hmL haL (by omega) h2.2.2
              (by simp only [RExpr.maxVal, RExpr.eval, hmM1, hregsM1 6 (by decide) (by decide) (by decide), max_le_iff]
                  simp only [sE0, sA, ImpState.setReg, hr6s, h2.2.1,
                    Function.update_of_ne (by decide : (6 : Fin 16) ≠ 15),
                    Function.update_of_ne (by decide : (6 : Fin 16) ≠ 12),
                    Function.update_of_ne (by decide : (6 : Fin 16) ≠ 11)]; have := h2.2.2; omega)
              (by omega)
            obtain ⟨sM3, hM3, hmM3, hoM3, hregsM3⟩ := emitMapW_run R L V M 7 (by decide) (by decide) (by decide) (by decide) (by decide)
              (.load (.add (.reg 6) (.const 3))) sM2 C.proofQubits C.ancillaQubits j w2
              (by rw [hregsM2 2 (by decide) (by decide) (by decide), hregsM1 2 (by decide) (by decide) (by decide)]; simp [sE0, sA, ImpState.setReg, hr2s])
              (by rw [hregsM2 3 (by decide) (by decide) (by decide), hregsM1 3 (by decide) (by decide) (by decide)]; simp [sE0, sA, ImpState.setReg, hr3s])
              (by rw [hregsM2 7 (by decide) (by decide) (by decide), hregsM1 7 (by decide) (by decide) (by decide)]; simp [sE0, sA, ImpState.setReg, hr7s])
              (by simp only [RExpr.eval, hmM2, hmM1, hregsM2 6 (by decide) (by decide) (by decide), hregsM1 6 (by decide) (by decide) (by decide)]
                  simp [sE0, sA, ImpState.setReg, hr6s, h3.2.1])
              hmL haL (by omega) h3.2.2
              (by simp only [RExpr.maxVal, RExpr.eval, hmM2, hmM1, hregsM2 6 (by decide) (by decide) (by decide), hregsM1 6 (by decide) (by decide) (by decide), max_le_iff]
                  simp only [sE0, sA, ImpState.setReg, hr6s, h3.2.1,
                    Function.update_of_ne (by decide : (6 : Fin 16) ≠ 15),
                    Function.update_of_ne (by decide : (6 : Fin 16) ≠ 12),
                    Function.update_of_ne (by decide : (6 : Fin 16) ≠ 11)]; have := h3.2.2; omega)
              (by omega)
            have hr11_1 : sM1.regs 11 = 2 := by rw [hregsM1 11 (by decide) (by decide) (by decide)]; simp [sE0, sA, ImpState.setReg, hg2]
            have hr11_2 : sM2.regs 11 = 2 := by rw [hregsM2 11 (by decide) (by decide) (by decide)]; exact hr11_1
            have hr6_3 : sM3.regs 6 = pos := by
              rw [hregsM3 6 (by decide) (by decide) (by decide), hregsM2 6 (by decide) (by decide) (by decide),
                hregsM1 6 (by decide) (by decide) (by decide)]
              simp [sE0, sA, ImpState.setReg, hr6s]
            have hIf2 := BImp.Run.ifNz_true (s := sM2) (c := .eq (.reg 11) (.const 2)) (e := .assign 6 (.add (.reg 6) (.const 3)))
              (by simp [RExpr.eval, hr11_2]) (by simp only [RExpr.maxVal, hr11_2, max_le_iff]; omega)
              (hM3.seq ((BImp.Run.assign (dst := 6) (e := .add (.reg 6) (.const 4)) (v := pos + 4) (M := M) (V := V)
                (by simp [RExpr.eval, hr6_3]) (by simp only [RExpr.maxVal, RExpr.eval, hr6_3, max_le_iff]; omega)).seq (BImp.Run.skip _ V M)))
            have hIf1 := BImp.Run.ifNz_false (s := sM1) (c := .eq (.reg 11) (.const 0)) (t := .assign 6 (.add (.reg 6) (.const 2)))
              (by simp [RExpr.eval, hr11_1]) (by simp only [RExpr.maxVal, hr11_1, max_le_iff]; omega)
              (hM2.seq (hIf2.seq (BImp.Run.skip _ V M)))
            refine ⟨sM3.setReg 6 (pos + 4),
              (hA.seq (hE0.seq (hM1.seq (hIf1.seq (BImp.Run.skip _ V M))))).mono (by simp [RExpr.steps]; omega) le_rfl le_rfl,
              ((hmM3.trans hmM2).trans hmM1).trans hms, ?_,
              by simp [ImpState.setReg, hregsM3 2 (by decide) (by decide) (by decide), hregsM2 2 (by decide) (by decide) (by decide), hregsM1 2 (by decide) (by decide) (by decide), sE0, sA, hr2s],
              by simp [ImpState.setReg, hregsM3 3 (by decide) (by decide) (by decide), hregsM2 3 (by decide) (by decide) (by decide), hregsM1 3 (by decide) (by decide) (by decide), sE0, sA, hr3s],
              by simp [ImpState.setReg, hregsM3 4 (by decide) (by decide) (by decide), hregsM2 4 (by decide) (by decide) (by decide), hregsM1 4 (by decide) (by decide) (by decide), sE0, sA, hr4s],
              by simp [ImpState.setReg, hregsM3 5 (by decide) (by decide) (by decide), hregsM2 5 (by decide) (by decide) (by decide), hregsM1 5 (by decide) (by decide) (by decide), sE0, sA, hr5s],
              by simp [ImpState.setReg, hregsM3 7 (by decide) (by decide) (by decide), hregsM2 7 (by decide) (by decide) (by decide), hregsM1 7 (by decide) (by decide) (by decide), sE0, sA, hr7s],
              by simp only [ImpState.setReg, Function.update_self, Function.update_of_ne (by decide : (6 : Fin 16) ≠ 9),
                pos, flatPos, htake, hw012, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.length_append, List.length_cons, List.length_nil]; omega⟩
            simp only [ImpState.setReg, hoM3, hoM2, hoM1, sE0, sA, hos, htake, List.map_append,
              List.map_cons, List.map_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              RawEncoding.Instruction.encode, hw012, mapW, List.append_assoc])
      obtain ⟨sfIn, ⟨hmIn, hoIn, hr2In, hr3In, hr4In, hr5In, _, _⟩, hInRun⟩ := hinner
      have hmul : C.gates.length * (40 * V + 240 + 8) ≤ L * (40 * V + 260) := Nat.mul_le_mul hgL (by omega)
      have hmul_le : L * (40 * V + 260) ≤ (L + 1) * (40 * V + 260) := Nat.mul_le_mul_right _ (by omega)
      refine ⟨sfIn, (hpos4.seq (hInRun.seq (BImp.Run.skip sfIn V M))).mono (by simp [RExpr.steps]; omega) le_rfl le_rfl,
        hmIn, ?_, by simp [ImpState.setReg, hr2In], by simp [ImpState.setReg, hr3In],
        by simp [ImpState.setReg, hr4In], by simp [ImpState.setReg, hr5In], by simp [ImpState.setReg]⟩
      simp only [ImpState.setReg, hoIn, ho0, List.take_length, List.range_succ, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc])
  obtain ⟨sf, ⟨hmf, hof, hr2f, hr3f, hr4f, hr5f, _⟩, hRun⟩ := houter
  have hmul : R * ((L + 1) * (40 * V + 260) + 20 + 8) ≤ (R + 1) * ((L + 1) * (40 * V + 260) + 30) :=
    Nat.mul_le_mul (by omega) (by omega)
  exact ⟨sf, hRun.mono (by simp [RExpr.steps]; omega) le_rfl le_rfl, hmf, hof, hr2f, hr3f, hr4f, hr5f⟩

/-- `BImp.Run` specification of `ampFlipLayersBImp R`. -/
lemma ampFlipLayersBImp_run (R L V M : ℕ) (m a o : ℕ) (st : ImpState)
    (hmL : m ≤ L) (haL : a ≤ L) (hoL : o ≤ L)
    (hV : 2 * R * L + (R + 2) * (R + 2) + L + 20 ≤ V)
    (hr2 : st.regs 2 = m) (hr3 : st.regs 3 = a) (hr4 : st.regs 4 = o)
    (hr11 : st.regs 11 = R * m + R * a) :
    let dpBase := R * m + R * a
    let mapW := fun j w => if w < m then j * m + w else R * m + j * a + (w - m)
    let dpW := fun i k => dpBase + (i * (R + 1) + k)
    let layerGates : List RawEncoding.Instruction :=
      (List.range R).flatMap fun i =>
        let b := mapW i o
        [⟨1, [dpW i 0, dpW (i + 1) 0]⟩, ⟨2, [b, dpW i 0, dpW (i + 1) 0]⟩] ++
        (List.range R).flatMap fun k =>
          [⟨1, [dpW i (k + 1), dpW (i + 1) (k + 1)]⟩,
           ⟨2, [b, dpW i (k + 1), dpW (i + 1) (k + 1)]⟩,
           ⟨2, [b, dpW i k, dpW (i + 1) (k + 1)]⟩]
    ∃ st' : ImpState,
      (ampFlipLayersBImp R).Run st st' ((R + 1) * ((R + 1) * (120 * V + 220) + 80 * V + 200) + 20) V M ∧
      st'.mem = st.mem ∧ st'.out = st.out ++ layerGates.flatMap RawEncoding.Instruction.encode ∧
      st'.regs 11 = dpBase := by
  set dpBase := R * m + R * a
  let mapW := fun j w => if w < m then j * m + w else R * m + j * a + (w - m)
  let dpW := fun i k => dpBase + (i * (R + 1) + k)
  have h2RL : 2 * R * L = R * L + R * L := by ring
  have hR_sq : R + 2 ≤ (R + 2) * (R + 2) := Nat.le_mul_self (R + 2)
  have hdp_le : dpBase ≤ 2 * R * L := by
    have h1 := Nat.mul_le_mul_left R hmL; have h2 := Nat.mul_le_mul_left R haL; omega
  let InvOut : ℕ → ImpState → Prop := fun i s =>
    s.mem = st.mem ∧
    s.out = st.out ++ (((List.range i).flatMap fun r =>
      let b := mapW r o
      [⟨1, [dpW r 0, dpW (r + 1) 0]⟩, ⟨2, [b, dpW r 0, dpW (r + 1) 0]⟩] ++
      (List.range R).flatMap fun k =>
        [⟨1, [dpW r (k + 1), dpW (r + 1) (k + 1)]⟩,
         ⟨2, [b, dpW r (k + 1), dpW (r + 1) (k + 1)]⟩,
         ⟨2, [b, dpW r k, dpW (r + 1) (k + 1)]⟩]).flatMap RawEncoding.Instruction.encode) ∧
    s.regs 2 = m ∧ s.regs 3 = a ∧ s.regs 4 = o ∧ s.regs 11 = dpBase ∧ s.regs 7 = i
  have houter := BImp.Run.forLoop (i := 7) (limReg := 8) (lim := .const R)
    (body := .seq (ampFlipLayerPreBImp R) (.forLoop 9 10 (.const R) ampFlipLayerKBody))
    (s := st) (N := R) (K := (R + 1) * (120 * V + 220) + 80 * V + 180) (V := V) (M := M) InvOut
    rfl (by simp only [RExpr.maxVal]; omega) (by omega)
    ⟨rfl, by simp [ImpState.setReg], by simp [ImpState.setReg, hr2], by simp [ImpState.setReg, hr3],
      by simp [ImpState.setReg, hr4], by simp [ImpState.setReg, hr11], by simp [ImpState.setReg]⟩
    (fun i hiR s0 ⟨hm0, ho0, hr20, hr30, hr40, hr110, hr70⟩ => by
      set b := mapW i o
      have hb_le : b ≤ 2 * R * L + L := by
        have h1 := Nat.mul_le_mul (by omega : i ≤ R) hmL
        have h2 := Nat.mul_le_mul_left R hmL
        have h3 := Nat.mul_le_mul (by omega : i ≤ R) haL
        dsimp only [b, mapW]; split_ifs <;> omega
      have hrow_le : dpBase + (i + 1) * (R + 1) ≤ 2 * R * L + (R + 2) * (R + 2) := by
        have h1 : (i + 1) * (R + 1) ≤ R * (R + 1) := Nat.mul_le_mul_right _ (by omega)
        have h2 : R * (R + 1) ≤ (R + 2) * (R + 2) := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hrow_eq : dpBase + i * (R + 1) + (R + 1) = dpBase + (i + 1) * (R + 1) := by ring
      have hi1 : i * (R + 1) ≤ (i + 1) * (R + 1) := Nat.mul_le_mul_right _ (by omega)
      -- Setup `r13 := b`, `r6 := dpW i 0`, `r14 := dpW (i + 1) 0`
      have hB13 : (BImp.ifNz (.lt (.reg 4) (.reg 2))
          (.assign 13 (.add (.mul (.reg 7) (.reg 2)) (.reg 4)))
          (.assign 13 (.add (.add (.mul (.const R) (.reg 2)) (.mul (.reg 7) (.reg 3))) (.sub (.reg 4) (.reg 2))))).Run
          s0 (s0.setReg 13 b) 20 V M := by
        have h1 := Nat.mul_le_mul_left R hmL; have h2 := Nat.mul_le_mul (by omega : i ≤ R) haL
        have h3 := Nat.mul_le_mul (by omega : i ≤ R) hmL; have hsub : o - m ≤ L := by omega
        by_cases hom : o < m
        · have hb' : b = i * m + o := if_pos hom
          exact (BImp.Run.ifNz_true (c := .lt (.reg 4) (.reg 2)) (by simp [RExpr.eval, hr40, hr20, hom])
            (by simp only [RExpr.maxVal, hr40, hr20, max_le_iff]; omega)
            (BImp.Run.assign (by simp [RExpr.eval, hr70, hr20, hr40, hb'])
              (by simp only [RExpr.maxVal, RExpr.eval, hr70, hr20, hr40, max_le_iff]; omega))).mono (by simp [RExpr.steps]) le_rfl le_rfl
        · have hb' : b = R * m + i * a + (o - m) := if_neg hom
          exact (BImp.Run.ifNz_false (c := .lt (.reg 4) (.reg 2)) (by simp [RExpr.eval, hr40, hr20, hom])
            (by simp only [RExpr.maxVal, hr40, hr20, max_le_iff]; omega)
            (BImp.Run.assign (by simp [RExpr.eval, hr70, hr20, hr30, hr40, hb'])
              (by simp only [RExpr.maxVal, RExpr.eval, hr70, hr20, hr30, hr40, max_le_iff]; omega))).mono (by simp [RExpr.steps]) le_rfl le_rfl
      let s1 := s0.setReg 13 b
      have hA6 : (BImp.assign 6 (.add (.reg 11) (.mul (.reg 7) (.const (R + 1))))).Run
          s1 (s1.setReg 6 (dpBase + i * (R + 1))) 6 V M :=
        BImp.Run.assign (by simp [s1, RExpr.eval, ImpState.setReg, hr110, hr70])
          (by simp only [s1, RExpr.maxVal, RExpr.eval, ImpState.setReg, max_le_iff,
                Function.update_of_ne (by decide : (11 : Fin 16) ≠ 13),
                Function.update_of_ne (by decide : (7 : Fin 16) ≠ 13), hr110, hr70]; omega)
      let s2 := s1.setReg 6 (dpBase + i * (R + 1))
      have hA14 : (BImp.assign 14 (.add (.reg 6) (.const (R + 1)))).Run
          s2 (s2.setReg 14 (dpBase + (i + 1) * (R + 1))) 4 V M :=
        BImp.Run.assign (by simp [s2, RExpr.eval, ImpState.setReg, hrow_eq])
          (by simp only [s2, RExpr.maxVal, RExpr.eval, ImpState.setReg, Function.update_self, hrow_eq, max_le_iff]; omega)
      let s3 := s2.setReg 14 (dpBase + (i + 1) * (R + 1))
      obtain ⟨sPre, hPreEm, hmPre, hoPre, hregsPre⟩ := emitUnaryList_run
        [.const 1, .reg 6, .reg 14, .const 2, .reg 13, .reg 6, .reg 14] s3 V M
        (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
        (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
        (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (simp [s3, s2, s1, RExpr.maxVal, ImpState.setReg]; omega))
        (by omega)
      have hPreRun : (ampFlipLayerPreBImp R).Run s0 sPre (70 * V + 120) V M :=
        ((hB13.seq (hA6.seq (hA14.seq (BImp.Run.skip s3 V M)))).seq hPreEm).mono
          (by simp [List.sum_cons, RExpr.steps]; omega) le_rfl le_rfl
      -- Inner k-loop
      let InvK : ℕ → ImpState → Prop := fun k s =>
        s.mem = st.mem ∧
        s.out = sPre.out ++ (((List.range k).flatMap fun t =>
          [⟨1, [dpW i (t + 1), dpW (i + 1) (t + 1)]⟩,
           ⟨2, [b, dpW i (t + 1), dpW (i + 1) (t + 1)]⟩,
           ⟨2, [b, dpW i t, dpW (i + 1) (t + 1)]⟩]).flatMap RawEncoding.Instruction.encode) ∧
        s.regs 2 = m ∧ s.regs 3 = a ∧ s.regs 4 = o ∧ s.regs 11 = dpBase ∧
        s.regs 13 = b ∧ s.regs 6 = dpBase + i * (R + 1) ∧ s.regs 14 = dpBase + (i + 1) * (R + 1) ∧ s.regs 9 = k
      have hkloop := BImp.Run.forLoop (i := 9) (limReg := 10) (lim := .const R) (body := ampFlipLayerKBody)
        (s := sPre) (N := R) (K := 120 * V + 200) (V := V) (M := M) InvK
        rfl (by simp only [RExpr.maxVal]; omega) (by omega)
        ⟨hmPre.trans hm0, by simp [ImpState.setReg],
          by simp [ImpState.setReg, hregsPre 2 (by decide) (by decide), s3, s2, s1, hr20],
          by simp [ImpState.setReg, hregsPre 3 (by decide) (by decide), s3, s2, s1, hr30],
          by simp [ImpState.setReg, hregsPre 4 (by decide) (by decide), s3, s2, s1, hr40],
          by simp [ImpState.setReg, hregsPre 11 (by decide) (by decide), s3, s2, s1, hr110],
          by simp [ImpState.setReg, hregsPre 13 (by decide) (by decide), s3, s2, s1],
          by simp [ImpState.setReg, hregsPre 6 (by decide) (by decide), s3, s2, s1],
          by simp [ImpState.setReg, hregsPre 14 (by decide) (by decide), s3, s2, s1],
          by simp [ImpState.setReg]⟩
        (fun k hkR sk ⟨hmk, hok, hr2k, hr3k, hr4k, hr11k, hr13k, hr6k, hr14k, hr9k⟩ => by
          have hbnd : dpBase + (i + 1) * (R + 1) + (k + 1) ≤ V := by
            have h1 : (i + 1) * (R + 1) ≤ R * (R + 1) := Nat.mul_le_mul_right _ (by omega)
            have h2 : R * (R + 1) + (R + 1) = (R + 1) * (R + 1) := by ring
            have h3 : (R + 1) * (R + 1) ≤ (R + 2) * (R + 2) := Nat.mul_le_mul (by omega) (by omega)
            omega
          obtain ⟨sk', hkRun, hmk', hok', hregsk'⟩ := emitUnaryList_run [
              .const 1, .add (.reg 6) (.add (.reg 9) (.const 1)), .add (.reg 14) (.add (.reg 9) (.const 1)),
              .const 2, .reg 13, .add (.reg 6) (.add (.reg 9) (.const 1)), .add (.reg 14) (.add (.reg 9) (.const 1)),
              .const 2, .reg 13, .add (.reg 6) (.reg 9), .add (.reg 14) (.add (.reg 9) (.const 1))
            ] sk V M
            (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
            (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
            (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  (simp only [RExpr.maxVal, RExpr.eval, hr13k, hr6k, hr14k, hr9k, max_le_iff]; omega))
            (by omega)
          refine ⟨sk', hkRun.mono (by simp [List.sum_cons, RExpr.steps]; omega) le_rfl le_rfl,
            hmk'.trans hmk, ?_,
            by simp [ImpState.setReg, hregsk' 2 (by decide) (by decide), hr2k],
            by simp [ImpState.setReg, hregsk' 3 (by decide) (by decide), hr3k],
            by simp [ImpState.setReg, hregsk' 4 (by decide) (by decide), hr4k],
            by simp [ImpState.setReg, hregsk' 11 (by decide) (by decide), hr11k],
            by simp [ImpState.setReg, hregsk' 13 (by decide) (by decide), hr13k],
            by simp [ImpState.setReg, hregsk' 6 (by decide) (by decide), hr6k],
            by simp [ImpState.setReg, hregsk' 14 (by decide) (by decide), hr14k],
            by simp [ImpState.setReg]⟩
          simp only [ImpState.setReg, hok', hok, List.range_succ, List.flatMap_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil, RExpr.eval, hr13k, hr6k,
            hr14k, hr9k, RawEncoding.Instruction.encode, dpW, List.append_assoc, Nat.add_assoc])
      obtain ⟨sfK, ⟨hmK, hoK, hr2K, hr3K, hr4K, hr11K, _, _, _, _⟩, hkRun⟩ := hkloop
      have hmulK : R * (120 * V + 200 + 8) ≤ (R + 1) * (120 * V + 220) := Nat.mul_le_mul (by omega) (by omega)
      refine ⟨sfK, (hPreRun.seq hkRun).mono (by simp [RExpr.steps]; omega) le_rfl le_rfl,
        hmK, ?_, by simp [ImpState.setReg, hr2K], by simp [ImpState.setReg, hr3K],
        by simp [ImpState.setReg, hr4K], by simp [ImpState.setReg, hr11K], by simp [ImpState.setReg]⟩
      simp only [ImpState.setReg, hoK, hoPre, s3, s2, s1, ho0, List.range_succ, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil, RExpr.eval,
        Function.update_self, Function.update_of_ne (by decide : (6 : Fin 16) ≠ 14),
        Function.update_of_ne (by decide : (13 : Fin 16) ≠ 14),
        Function.update_of_ne (by decide : (13 : Fin 16) ≠ 6),
        RawEncoding.Instruction.encode, dpW, b, List.append_assoc, Nat.add_zero])
  obtain ⟨sf, ⟨hmf, hof, _, _, _, hr11f, _⟩, hRun⟩ := houter
  have hmul : R * ((R + 1) * (120 * V + 220) + 80 * V + 180 + 8) ≤
      (R + 1) * ((R + 1) * (120 * V + 220) + 80 * V + 200) := Nat.mul_le_mul (by omega) (by omega)
  exact ⟨sf, hRun.mono (by simp [RExpr.steps]; omega) le_rfl le_rfl, hmf, hof, hr11f⟩

/-- `BImp.Run` specification of `ampFlipReadoutBImp R thresh`. -/
lemma ampFlipReadoutBImp_run (R thresh L V M : ℕ) (dpBase : ℕ) (st : ImpState)
    (hdp_le : dpBase ≤ 2 * R * L)
    (hV : 2 * R * L + (R + 2) * (R + 2) + thresh + 20 ≤ V)
    (hr6 : st.regs 6 = dpBase + R * (R + 1))
    (hr14 : st.regs 14 = dpBase + (R + 1) * (R + 1)) :
    let outW := dpBase + (R + 1) * (R + 1)
    let readoutGates : List RawEncoding.Instruction :=
      ((List.range (R + 1)).filter fun k => decide (thresh ≤ k)).map fun k =>
        ⟨1, [dpBase + (R * (R + 1) + k), outW]⟩
    ∃ st' : ImpState,
      (ampFlipReadoutBImp R thresh).Run st st' ((R + 2) * (35 * V + 80) + 20) V M ∧
      st'.mem = st.mem ∧ st'.out = st.out ++ readoutGates.flatMap RawEncoding.Instruction.encode ∧
      st'.regs 14 = outW := by
  set outW := dpBase + (R + 1) * (R + 1)
  have hR_sq : R + 2 ≤ (R + 2) * (R + 2) := Nat.le_mul_self (R + 2)
  let Inv : ℕ → ImpState → Prop := fun k s =>
    s.mem = st.mem ∧
    s.out = st.out ++ (((List.range k).filter fun t => decide (thresh ≤ t)).map fun t =>
      (⟨1, [dpBase + (R * (R + 1) + t), outW]⟩ : RawEncoding.Instruction)).flatMap RawEncoding.Instruction.encode ∧
    s.regs 6 = dpBase + R * (R + 1) ∧ s.regs 14 = outW ∧ s.regs 7 = k
  have hloop := BImp.Run.forLoop (i := 7) (limReg := 8) (lim := .const (R + 1))
    (body := .ifNz (.lt (.const thresh) (.add (.reg 7) (.const 1)))
      (emitUnaryList [.const 1, .add (.reg 6) (.reg 7), .reg 14]) .skip)
    (s := st) (N := R + 1) (K := 35 * V + 60) (V := V) (M := M) Inv
    rfl (by simp only [RExpr.maxVal]; omega) (by omega)
    ⟨rfl, by simp [ImpState.setReg], by simp [ImpState.setReg, hr6], by simp [ImpState.setReg, hr14], by simp [ImpState.setReg]⟩
    (fun k hk s ⟨hms, hos, hr6s, hr14s, hr7s⟩ => by
      have hbnd : dpBase + R * (R + 1) + k ≤ V := by
        have h1 : R * (R + 1) + (R + 1) = (R + 1) * (R + 1) := by ring
        have h2 : (R + 1) * (R + 1) ≤ (R + 2) * (R + 2) := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hout_le : outW ≤ V := by
        dsimp only [outW]
        have h2 : (R + 1) * (R + 1) ≤ (R + 2) * (R + 2) := Nat.mul_le_mul (by omega) (by omega)
        omega
      by_cases htk : thresh ≤ k
      · obtain ⟨s', hEm, hm', ho', hregs'⟩ := emitUnaryList_run [.const 1, .add (.reg 6) (.reg 7), .reg 14] s V M
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> rfl)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> rfl)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl <;> (simp only [RExpr.maxVal, RExpr.eval, hr6s, hr14s, hr7s, max_le_iff]; omega))
          (by omega)
        have hIf := BImp.Run.ifNz_true (c := .lt (.const thresh) (.add (.reg 7) (.const 1))) (e := .skip)
          (by simp [RExpr.eval, hr7s, show thresh < k + 1 by omega])
          (by simp only [RExpr.maxVal, RExpr.eval, hr7s, max_le_iff]; omega) hEm
        refine ⟨s', hIf.mono (by simp [List.sum_cons, RExpr.steps]; omega) le_rfl le_rfl,
          hm'.trans hms, ?_,
          by simp [ImpState.setReg, hregs' 6 (by decide) (by decide), hr6s],
          by simp [ImpState.setReg, hregs' 14 (by decide) (by decide), hr14s],
          by simp [ImpState.setReg]⟩
        simp only [ImpState.setReg, ho', hos, List.range_succ, List.filter_append, List.filter_cons,
          List.filter_nil, decide_eq_true htk, ↓reduceIte, List.map_append, List.map_cons, List.map_nil,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, RExpr.eval,
          hr6s, hr14s, hr7s, RawEncoding.Instruction.encode, List.append_assoc, Nat.add_assoc]
      · have hIf := BImp.Run.ifNz_false (c := .lt (.const thresh) (.add (.reg 7) (.const 1)))
          (t := emitUnaryList [.const 1, .add (.reg 6) (.reg 7), .reg 14])
          (by simp [RExpr.eval, hr7s, show ¬(thresh < k + 1) by omega])
          (by simp only [RExpr.maxVal, RExpr.eval, hr7s, max_le_iff]; omega)
          (BImp.Run.skip s V M)
        refine ⟨s, hIf.mono (by simp [RExpr.steps]) le_rfl le_rfl,
          hms, ?_, by simp [ImpState.setReg, hr6s], by simp [ImpState.setReg, hr14s], by simp [ImpState.setReg]⟩
        simp [ImpState.setReg, hos, List.range_succ, List.filter_append, decide_eq_false htk])
  obtain ⟨sf, ⟨hmf, hof, _, hr14f, _⟩, hRun⟩ := hloop
  have hmul : (R + 1) * (35 * V + 60 + 8) ≤ (R + 2) * (35 * V + 80) := Nat.mul_le_mul (by omega) (by omega)
  exact ⟨sf, hRun.mono (by simp [RExpr.steps]; omega) le_rfl le_rfl, hmf, hof, hr14f⟩

/-- Standalone arithmetic step bound for `ampFlipFlatSpec_polyTimeComputable` (zero tactic context!). -/
lemma ampFlip_stepBound_le (R thresh L V M_const W C_step : ℕ)
    (hM : M_const = 10 * (R + 2) * (R + 2) + thresh + 100)
    (hW : W = 4 * R + M_const + 20)
    (hV : V = (4 * R + 10) * (L + 1) + M_const)
    (hC : C_step = 600 * (R + 2) ^ 2 * W + 20000) :
    100 * (L + 1) + 80 * V + 200 +
      (R + 1) * ((L + 1) * (40 * V + 260) + 30) +
      (R + 1) * ((R + 1) * (120 * V + 220) + 80 * V + 200) +
      (R + 2) * (35 * V + 80) ≤
    C_step * (L + 1) ^ 2 + C_step := by
  have hW_ge : 100 ≤ W := by omega
  have hV_le : V ≤ W * (L + 1) := by nlinarith only [hV, hW]
  have hWL_ge : 100 ≤ W * (L + 1) := by nlinarith only [hW_ge]
  have hL12 : L + 1 ≤ (L + 1) ^ 2 := by nlinarith only
  have hR1 : R + 1 ≤ R + 2 := by omega
  have hRsq : (R + 1) * (R + 1) ≤ (R + 2) ^ 2 := by nlinarith only
  have hR1sq : R + 1 ≤ (R + 2) ^ 2 := by nlinarith only
  have hR2sq : R + 2 ≤ (R + 2) ^ 2 := by nlinarith only
  set K := (R + 2) ^ 2 * W * (L + 1) ^ 2
  have hK_eq : K = (R + 2) ^ 2 * (W * (L + 1) ^ 2) := by dsimp only [K]; ring
  have hV_K : V ≤ K := by
    have h1 : W * (L + 1) ≤ W * (L + 1) ^ 2 := Nat.mul_le_mul_left W hL12
    have h2 : 1 ≤ (R + 2) ^ 2 := Nat.one_le_pow 2 (R + 2) (by omega)
    have h3 : W * (L + 1) ^ 2 ≤ (R + 2) ^ 2 * (W * (L + 1) ^ 2) := Nat.le_mul_of_pos_left _ h2
    omega
  have hL_K : L + 1 ≤ K := by
    have h1 : 1 ≤ (R + 2) ^ 2 * W := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have h2 : (L + 1) ^ 2 ≤ (R + 2) ^ 2 * W * (L + 1) ^ 2 := Nat.le_mul_of_pos_left _ h1
    omega
  have hq1 : (R + 1) * ((L + 1) * (40 * V + 260) + 30) ≤ 50 * K := by
    have h1 : 40 * V + 260 ≤ 45 * (W * (L + 1)) := by omega
    have h2 : (L + 1) * (40 * V + 260) ≤ 45 * (W * (L + 1) ^ 2) := by
      have := Nat.mul_le_mul_left (L + 1) h1
      have heq : (L + 1) * (45 * (W * (L + 1))) = 45 * (W * (L + 1) ^ 2) := by ring
      omega
    have h3 : (L + 1) * (40 * V + 260) + 30 ≤ 46 * (W * (L + 1) ^ 2) := by
      have h30 : 30 ≤ W * (L + 1) ^ 2 := le_trans (by omega : 30 ≤ W) (Nat.le_mul_of_pos_right W (Nat.pow_pos (by omega)))
      have hsum := Nat.add_le_add h2 h30
      have h46 : 45 * (W * (L + 1) ^ 2) + W * (L + 1) ^ 2 = 46 * (W * (L + 1) ^ 2) := by ring
      exact h46 ▸ hsum
    have h4 := Nat.mul_le_mul hR1sq h3
    have heq : (R + 2) ^ 2 * (46 * (W * (L + 1) ^ 2)) = 46 * K := by rw [hK_eq]; ring
    omega
  have hq2 : (R + 1) * ((R + 1) * (120 * V + 220) + 80 * V + 200) ≤ 210 * K := by
    have h1 : 120 * V + 220 ≤ 123 * (W * (L + 1)) := by omega
    have h2 : 80 * V + 200 ≤ 82 * (W * (L + 1)) := by omega
    have h3 : (R + 1) * (120 * V + 220) + 80 * V + 200 ≤
        (R + 1) * (123 * (W * (L + 1))) + 82 * (W * (L + 1)) := by
      have := Nat.mul_le_mul_left (R + 1) h1; omega
    have h4 := Nat.mul_le_mul_left (R + 1) h3
    have h4e : (R + 1) * ((R + 1) * (123 * (W * (L + 1))) + 82 * (W * (L + 1))) =
        (R + 1) * (R + 1) * (123 * (W * (L + 1))) + (R + 1) * (82 * (W * (L + 1))) := by ring
    have h5 := Nat.mul_le_mul hRsq (Nat.mul_le_mul_left 123 (Nat.mul_le_mul_left W hL12))
    have h5e : (R + 2) ^ 2 * (123 * (W * (L + 1) ^ 2)) = 123 * K := by rw [hK_eq]; ring
    have h6 := Nat.mul_le_mul hR1sq (Nat.mul_le_mul_left 82 (Nat.mul_le_mul_left W hL12))
    have h6e : (R + 2) ^ 2 * (82 * (W * (L + 1) ^ 2)) = 82 * K := by rw [hK_eq]; ring
    omega
  have hq3 : (R + 2) * (35 * V + 80) ≤ 40 * K := by
    have h1 : 35 * V + 80 ≤ 36 * (W * (L + 1)) := by omega
    have h2 := Nat.mul_le_mul hR2sq (le_trans h1 (Nat.mul_le_mul_left 36 (Nat.mul_le_mul_left W hL12)))
    have h2e : (R + 2) ^ 2 * (36 * (W * (L + 1) ^ 2)) = 36 * K := by rw [hK_eq]; ring
    omega
  have hC1 : 600 * K ≤ C_step * (L + 1) ^ 2 := by
    have : 600 * K = 600 * (R + 2) ^ 2 * W * (L + 1) ^ 2 := by dsimp only [K]; ring
    have := Nat.mul_le_mul_right ((L + 1) ^ 2) (by omega : 600 * (R + 2) ^ 2 * W ≤ C_step)
    omega
  have hC0 : 20000 ≤ C_step := by omega
  omega

/-- Exact polynomial-time TM2 computability of `ampFlipCodeG2` (parameterized by any `R, thresh`). -/
theorem ampFlipFlatSpec_polyTimeComputable (R thresh : ℕ) :
    PolyTimeComputable (fun s : Str => match parseAllUnary s with | some xs => ampFlipFlatSpec R thresh xs | none => []) := by
  let M_const : ℕ := 10 * (R + 2) * (R + 2) + thresh + 100
  let valBound : ℕ → ℕ := fun L => (4 * R + 10) * (L + 1) + M_const
  let pMem : Polynomial ℕ := Polynomial.X + Polynomial.C 2
  let pBits : Polynomial ℕ := Polynomial.C (4 * R + 10 + M_const) + (Polynomial.X + 1) + 1
  let C_step : ℕ := 600 * (R + 2) ^ 2 * (4 * R + M_const + 20) + 20000
  let pSteps : Polynomial ℕ := Polynomial.C C_step * (Polynomial.X + 1) ^ 2 + Polynomial.C C_step
  refine bimpUnaryOutStage_run_polyTimeComputable (ampFlipFlatSpec R thresh) (ampFlipBImp R thresh)
    (ampFlipBImp_ok R thresh) pSteps pBits pMem valBound
    (fun L => by dsimp only [valBound, M_const]; nlinarith)
    (fun L => by simp [pMem])
    (fun L v hv => by
      have hle : v ≤ (4 * R + 10 + M_const) * (L + 1) ^ 1 := by
        dsimp only [valBound] at hv; simp only [pow_one]; nlinarith
      have h1 := bitsOfNat_length_le_of_poly hle
      simp only [pBits, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      omega)
    (fun L xs st hxs_len hxs_le hr0 hr1 hout hmem _ => ?_)
  set V := valBound L
  set M := pMem.eval L
  have hVL : L + 10 ≤ V := by dsimp only [V, valBound, M_const]; nlinarith
  have hV_par : (2 * R + 1) * L + R + 20 ≤ V := by dsimp only [V, valBound, M_const]; nlinarith
  have hV_lay : 2 * R * L + (R + 2) * (R + 2) + L + 20 ≤ V := by dsimp only [V, valBound, M_const]; nlinarith
  have hV_ro : 2 * R * L + (R + 2) * (R + 2) + thresh + 20 ≤ V := by dsimp only [V, valBound, M_const]; nlinarith
  have hV1 : 1 ≤ V := by omega
  obtain ⟨st1, hValRun, hm1, ho1, _, hmatch1⟩ := ampFlipValidateBImp_run L V M xs st hxs_len hxs_le hVL hr0 hr1 hout hmem
  unfold ampFlipFlatSpec
  cases hpc : parseFlatCircuitG2 xs with
  | none =>
    rw [hpc] at hmatch1
    have hIf := BImp.Run.ifNz_false (c := .reg 1) (t := ampFlipEmitBImp R thresh)
      (by simp [RExpr.eval, hmatch1]) (by simp [RExpr.maxVal, hmatch1]) (BImp.Run.skip st1 V M)
    refine ⟨st1, (hValRun.seq hIf).mono ?_ le_rfl le_rfl, ho1⟩
    simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, RExpr.steps]
    have hL2 : L + 1 ≤ (L + 1) ^ 2 := by nlinarith only
    have hC : 20000 ≤ C_step := by dsimp only [C_step]; omega
    nlinarith only [hL2, hC]
  | some C =>
    rw [hpc] at hmatch1
    rcases hmatch1 with ⟨hr1_1, hr2_1, hr3_1, hr4_1, hr5_1, hxs_eq⟩
    have hvalid : ∀ i ∈ C.gates, (i.gate = 0 ∧ i.wires.length = 1) ∨
        ((i.gate = 1 ∨ i.gate = 3) ∧ i.wires.length = 2) ∨ (i.gate = 2 ∧ i.wires.length = 3) := by
      rcases xs with _ | ⟨m, _ | ⟨a, _ | ⟨o, _ | ⟨g, rest⟩⟩⟩⟩
      · simp [parseFlatCircuitG2] at hpc
      · simp [parseFlatCircuitG2] at hpc
      · simp [parseFlatCircuitG2] at hpc
      · simp [parseFlatCircuitG2] at hpc
      · simp only [parseFlatCircuitG2] at hpc
        cases hpg : parseFlatGatesG2 g rest with
        | none => rw [hpg] at hpc; simp at hpc
        | some p =>
          rw [hpg] at hpc; rcases p with ⟨gs, tail⟩
          cases tail with
          | nil => simp only [Option.some.injEq] at hpc; subst hpc; exact parseFlatGatesG2_valid g rest gs [] hpg
          | cons _ _ => simp at hpc
    have hmL : C.proofQubits ≤ L := hxs_le _ (by rw [hxs_eq]; simp [circuitFlat])
    have haL : C.ancillaQubits ≤ L := hxs_le _ (by rw [hxs_eq]; simp [circuitFlat])
    have hoL : C.output ≤ L := hxs_le _ (by rw [hxs_eq]; simp [circuitFlat])
    have hgL : C.gates.length ≤ L := hxs_le _ (by rw [hxs_eq]; simp [circuitFlat])
    have hrm_le : R * C.proofQubits ≤ R * L := Nat.mul_le_mul_left R hmL
    have hra_le : R * C.ancillaQubits ≤ R * L := Nat.mul_le_mul_left R haL
    have hrg_le : R * C.gates.length ≤ R * L := Nat.mul_le_mul_left R hgL
    have h2RL : 2 * R * L = R * L + R * L := by ring
    have hdp_le : R * C.proofQubits + R * C.ancillaQubits ≤ 2 * R * L := by omega
    have hrc_le : ((List.range (R + 1)).filter fun k => decide (thresh ≤ k)).length ≤ R + 1 := by
      calc ((List.range (R + 1)).filter _).length ≤ (List.range (R + 1)).length := List.length_filter_le ..
        _ = R + 1 := List.length_range
    have hgates_len : (ampFlipRawG2 R thresh C).gates.length =
        R * C.gates.length + (1 + R * (2 + 3 * R) +
          ((List.range (R + 1)).filter fun k => decide (thresh ≤ k)).length + 1) := by
      simp only [ampFlipRawG2, List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_flatMap]
      have h1 : ((List.range R).map fun _ => C.gates.length).sum = R * C.gates.length := by simp [List.sum_replicate]
      have h2 : ((List.range R).map fun _ => 2 + ((List.range R).map fun _ => 3).sum).sum = R * (2 + 3 * R) := by
        simp [List.sum_replicate, Nat.mul_comm]
      rw [h1, h2]; omega
    -- 1. Header
    let extraGates : ℕ := 1 + R * (2 + 3 * R) + ((List.range (R + 1)).filter fun k => decide (thresh ≤ k)).length + 1
    have hextra_le : extraGates ≤ 4 * (R + 2) * (R + 2) + 10 := by
      dsimp only [extraGates]
      have h1 : R * (2 + 3 * R) ≤ 3 * (R + 2) * (R + 2) := by nlinarith only
      have h2 : R + 1 ≤ (R + 2) * (R + 2) := by nlinarith only
      have h34 : 3 * (R + 2) * (R + 2) + (R + 2) * (R + 2) = 4 * (R + 2) * (R + 2) := by ring
      omega
    have hRsq_le : (R + 1) * (R + 1) ≤ (R + 2) * (R + 2) := Nat.mul_le_mul (by omega) (by omega)
    have hV_hdr : 2 * R * L + 5 * (R + 2) * (R + 2) + L + 20 ≤ V := by
      dsimp only [V, valBound, M_const]; nlinarith only
    have h45 : 4 * (R + 2) * (R + 2) ≤ 5 * (R + 2) * (R + 2) := by nlinarith only
    have h15 : (R + 2) * (R + 2) ≤ 5 * (R + 2) * (R + 2) := by nlinarith only
    have hR_le_V : R ≤ V := by
      have hRsq2 : R ≤ (R + 2) * (R + 2) := by nlinarith only
      omega
    obtain ⟨stH, hHdrRun, hmH, hoH, hregsH⟩ := emitUnaryList_run [
        .mul (.const R) (.reg 2),
        .add (.mul (.const R) (.reg 3)) (.const ((R + 1) * (R + 1) + 1)),
        .add (.add (.mul (.const R) (.reg 2)) (.mul (.const R) (.reg 3))) (.const ((R + 1) * (R + 1))),
        .add (.mul (.const R) (.reg 5)) (.const extraGates)
      ] st1 V M
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> rfl)
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> rfl)
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl <;>
            (simp only [RExpr.maxVal, RExpr.eval, hr2_1, hr3_1, hr5_1, max_le_iff]; omega))
      hV1
    -- 2. Parallel gates
    obtain ⟨stP, hParRun, hmP, hoP, hr2P, hr3P, hr4P, hr5P⟩ := ampFlipParallelBImp_run R L V M C xs stH
      hxs_eq hxs_len hxs_le hV_par hvalid
      (by rw [hregsH 2 (by decide) (by decide)]; exact hr2_1)
      (by rw [hregsH 3 (by decide) (by decide)]; exact hr3_1)
      (by rw [hregsH 4 (by decide) (by decide)]; exact hr4_1)
      (by rw [hregsH 5 (by decide) (by decide)]; exact hr5_1)
      (by rw [hmH, hm1]; exact hmem)
    -- 3. dpBase + init gate
    have hDRun : (BImp.assign 11 (.add (.mul (.const R) (.reg 2)) (.mul (.const R) (.reg 3)))).Run
        stP (stP.setReg 11 (R * C.proofQubits + R * C.ancillaQubits)) 8 V M :=
      BImp.Run.assign (by simp [RExpr.eval, hr2P, hr3P])
        (by simp only [RExpr.maxVal, RExpr.eval, hr2P, hr3P, max_le_iff]; omega)
    let stD := stP.setReg 11 (R * C.proofQubits + R * C.ancillaQubits)
    obtain ⟨stI, hInitRun, hmI, hoI, hregsI⟩ := emitUnaryList_run [.const 0, .reg 11] stD V M
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> rfl)
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> rfl)
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> (simp only [stD, RExpr.maxVal, ImpState.setReg, Function.update_self]; omega))
      hV1
    -- 4. Layer gates
    obtain ⟨stL, hLayRun, hmL', hoL', hr11L⟩ := ampFlipLayersBImp_run R L V M C.proofQubits C.ancillaQubits C.output stI
      hmL haL hoL hV_lay
      (by rw [hregsI 2 (by decide) (by decide)]; simp [stD, ImpState.setReg, hr2P])
      (by rw [hregsI 3 (by decide) (by decide)]; simp [stD, ImpState.setReg, hr3P])
      (by rw [hregsI 4 (by decide) (by decide)]; simp [stD, ImpState.setReg, hr4P])
      (by rw [hregsI 11 (by decide) (by decide)]; simp [stD, ImpState.setReg])
    -- 5. Readout setup + loop
    have hRR1 : R * (R + 1) ≤ (R + 2) * (R + 2) := Nat.mul_le_mul (by omega) (by omega)
    have hR6 : (BImp.assign 6 (.add (.reg 11) (.const (R * (R + 1))))).Run
        stL (stL.setReg 6 (R * C.proofQubits + R * C.ancillaQubits + R * (R + 1))) 4 V M :=
      BImp.Run.assign (by simp [RExpr.eval, hr11L])
        (by simp only [RExpr.maxVal, RExpr.eval, hr11L, max_le_iff]; omega)
    let stR1 := stL.setReg 6 (R * C.proofQubits + R * C.ancillaQubits + R * (R + 1))
    have hR14 : (BImp.assign 14 (.add (.reg 11) (.const ((R + 1) * (R + 1))))).Run
        stR1 (stR1.setReg 14 (R * C.proofQubits + R * C.ancillaQubits + (R + 1) * (R + 1))) 4 V M :=
      BImp.Run.assign (by simp [stR1, RExpr.eval, ImpState.setReg, hr11L])
        (by simp only [stR1, RExpr.maxVal, RExpr.eval, ImpState.setReg, max_le_iff,
              Function.update_of_ne (by decide : (11 : Fin 16) ≠ 6), hr11L]; omega)
    let stR0 := stR1.setReg 14 (R * C.proofQubits + R * C.ancillaQubits + (R + 1) * (R + 1))
    obtain ⟨stRO, hRoRun, hmRO, hoRO, hr14RO⟩ := ampFlipReadoutBImp_run R thresh L V M
      (R * C.proofQubits + R * C.ancillaQubits) stR0 hdp_le hV_ro
      (by simp [stR0, stR1, ImpState.setReg]) (by simp [stR0, ImpState.setReg])
    -- 6. Final flip gate
    obtain ⟨stF, hFinRun, _, hoF, _⟩ := emitUnaryList_run [.const 0, .reg 14] stRO V M
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> rfl)
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> rfl)
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> (simp only [RExpr.maxVal, hr14RO]; omega))
      hV1
    -- Compose the whole emission pass via `.seq`!
    have hEmitRun := hHdrRun.seq (hParRun.seq (hDRun.seq (hInitRun.seq (hLayRun.seq (hR6.seq (hR14.seq (hRoRun.seq hFinRun)))))))
    have hIfRun := BImp.Run.ifNz_true (c := .reg 1) (e := .skip) (by simp [RExpr.eval, hr1_1])
      (by simp only [RExpr.maxVal, hr1_1]; omega) hEmitRun
    have hFullRun := hValRun.seq hIfRun
    refine ⟨stF, hFullRun.mono ?_ le_rfl le_rfl, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, RExpr.steps,
        pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      refine le_trans ?_ (ampFlip_stepBound_le R thresh L V M_const (4 * R + M_const + 20) C_step rfl rfl rfl rfl)
      clear * -
      omega
    · have hOut_hdr : stH.out =
          encNat (R * C.proofQubits) ++ encNat (R * C.ancillaQubits + ((R + 1) * (R + 1) + 1)) ++
          encNat (R * C.proofQubits + R * C.ancillaQubits + (R + 1) * (R + 1)) ++
          encNat (R * C.gates.length + extraGates) := by
        rw [hoH, ho1]
        simp only [List.nil_append, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, RExpr.eval, hr2_1, hr3_1, hr5_1, List.append_assoc]
      have hOut_init : stI.out = stP.out ++ RawEncoding.Instruction.encode ⟨0, [R * C.proofQubits + R * C.ancillaQubits]⟩ := by
        rw [hoI]; simp only [stD, ImpState.setReg, List.map_cons, List.map_nil, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, RExpr.eval, Function.update_self,
          RawEncoding.Instruction.encode]
      have hOut_fin : stF.out = stRO.out ++ RawEncoding.Instruction.encode ⟨0, [R * C.proofQubits + R * C.ancillaQubits + (R + 1) * (R + 1)]⟩ := by
        rw [hoF]; simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, RExpr.eval, hr14RO, RawEncoding.Instruction.encode]
      rw [hOut_fin, hoRO]
      dsimp only [stR0, stR1, ImpState.setReg]
      rw [hoL', hOut_init, hoP, hOut_hdr]
      unfold RawEncoding.Circuit.encode
      rw [hgates_len]
      unfold ampFlipRawG2
      simp only [extraGates, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc, Nat.zero_mul, Nat.add_zero]
      simp only [Nat.add_assoc]

theorem ampFlipCodeG2_polyTimeComputable : PolyTimeComputable ampFlipCodeG2 :=
  ampFlipFlatSpec_polyTimeComputable R_amp thresh_amp

/-- Complete Stage 0 string-level compiler: `ampFlipCodeG2` followed by `htCompileCode` and `unaryToNatList`. -/
def stage0Code (s : Str) : Str :=
  unaryToNatList (htCompileCode (ampFlipCodeG2 s))

theorem stage0Code_encode (V : Verifier gatesG2) :
    stage0Code V.encode = encNatList (circuitFlat (RawEncoding.eraseVerifier (htCompileVerifier (ampFlipVerifierG2 V)))) := by
  unfold stage0Code
  rw [ampFlipCodeG2_encode, htCompileCode_encode, ← RawEncoding.eraseVerifier_encode,
    ← circuitFlat_encode, unaryToNatList_flatMap_encNat]

theorem stage0Code_uniform : UniformOnVerifierCodes gatesG2 stage0Code := by
  intro gen V hgen hVenc
  have h1 : PolyTimeComputable (fun x => ampFlipCodeG2 (gen x)) :=
    polyTimeComputable_comp hgen ampFlipCodeG2_polyTimeComputable
  have h2 : PolyTimeComputable (fun x => htCompileCode (ampFlipCodeG2 (gen x))) :=
    htCompileCode_uniform (fun x => ampFlipCodeG2 (gen x)) (fun x => ampFlipVerifierG2 (V x)) h1
      (fun x => by rw [hVenc x, ampFlipCodeG2_encode])
  exact polyTimeComputable_comp h2 unaryToNatList_polyTimeComputable

end Stage0

/-! ## Section 3: Stage 1 — Constructive Snake-to-`GridPauliInt` Integer Compiler -/

section Stage1

open Matrix BigOperators
open QAlgorithms.Complexity QMAPerfectCompleteness.Main QMC.QMA.GateCompilers
open QMC.Spin QMC.Routing QMC.Reduction
open QMC.Preconditions.BDL QMC.Preconditions.Tensor QMC.Preconditions.CMP
open QMC.Preconditions.CMPGlobal QMC.Preconditions.Mediator QMC.Preconditions.KSV
open QMC.Preconditions.RealCircuit QMC.Preconditions.SnakeCircuit
open QMC.Preconditions.SingletDimer QMC.Preconditions.SignedToPosTri
open QMC.Preconditions.SubdivideGrid QMC.Preconditions.GridToSignedTri
open QMC.Preconditions.GridPauliToHeis QMC.Preconditions.PiddockFull

/-! ### 3A. Reusable `pushOutList`, `liftNatListFn` Composition, Scaling, and `GridPauliInt` -/

/-- `e.noLoad = true` iff `e` performs no memory loads. -/
def RExpr.noLoad : RExpr → Bool
  | .const _ => true
  | .reg _ => true
  | .load _ => false
  | .add a b => a.noLoad && b.noLoad
  | .sub a b => a.noLoad && b.noLoad
  | .mul a b => a.noLoad && b.noLoad
  | .div a b => a.noLoad && b.noLoad
  | .mod a b => a.noLoad && b.noLoad
  | .eq a b => a.noLoad && b.noLoad
  | .lt a b => a.noLoad && b.noLoad

lemma RExpr.noLoad_eval : ∀ (e : RExpr), e.noLoad = true →
    ∀ (regs : Fin 16 → ℕ) (m1 m2 : List ℕ), e.eval regs m1 = e.eval regs m2
  | .const _, _, _, _, _ => rfl
  | .reg _, _, _, _, _ => rfl
  | .load _, h, _, _, _ => by simp [RExpr.noLoad] at h
  | .add a b, h, regs, m1, m2 => by
      simp only [RExpr.noLoad, Bool.and_eq_true] at h
      simp [RExpr.eval, a.noLoad_eval h.1 regs m1 m2, b.noLoad_eval h.2 regs m1 m2]
  | .sub a b, h, regs, m1, m2 => by
      simp only [RExpr.noLoad, Bool.and_eq_true] at h
      simp [RExpr.eval, a.noLoad_eval h.1 regs m1 m2, b.noLoad_eval h.2 regs m1 m2]
  | .mul a b, h, regs, m1, m2 => by
      simp only [RExpr.noLoad, Bool.and_eq_true] at h
      simp [RExpr.eval, a.noLoad_eval h.1 regs m1 m2, b.noLoad_eval h.2 regs m1 m2]
  | .div a b, h, regs, m1, m2 => by
      simp only [RExpr.noLoad, Bool.and_eq_true] at h
      simp [RExpr.eval, a.noLoad_eval h.1 regs m1 m2, b.noLoad_eval h.2 regs m1 m2]
  | .mod a b, h, regs, m1, m2 => by
      simp only [RExpr.noLoad, Bool.and_eq_true] at h
      simp [RExpr.eval, a.noLoad_eval h.1 regs m1 m2, b.noLoad_eval h.2 regs m1 m2]
  | .eq a b, h, regs, m1, m2 => by
      simp only [RExpr.noLoad, Bool.and_eq_true] at h
      simp [RExpr.eval, a.noLoad_eval h.1 regs m1 m2, b.noLoad_eval h.2 regs m1 m2]
  | .lt a b, h, regs, m1, m2 => by
      simp only [RExpr.noLoad, Bool.and_eq_true] at h
      simp [RExpr.eval, a.noLoad_eval h.1 regs m1 m2, b.noLoad_eval h.2 regs m1 m2]

lemma RExpr.noLoad_maxVal : ∀ (e : RExpr), e.noLoad = true →
    ∀ (regs : Fin 16 → ℕ) (m1 m2 : List ℕ), e.maxVal regs m1 = e.maxVal regs m2
  | .const _, _, _, _, _ => rfl
  | .reg _, _, _, _, _ => rfl
  | .load _, h, _, _, _ => by simp [RExpr.noLoad] at h
  | .add a b, h, regs, m1, m2 => by
      simp only [RExpr.noLoad, Bool.and_eq_true] at h
      simp [RExpr.maxVal, a.noLoad_eval h.1 regs m1 m2, b.noLoad_eval h.2 regs m1 m2,
        a.noLoad_maxVal h.1 regs m1 m2, b.noLoad_maxVal h.2 regs m1 m2]
  | .sub a b, h, regs, m1, m2 => by
      simp only [RExpr.noLoad, Bool.and_eq_true] at h
      simp [RExpr.maxVal, a.noLoad_eval h.1 regs m1 m2, b.noLoad_eval h.2 regs m1 m2,
        a.noLoad_maxVal h.1 regs m1 m2, b.noLoad_maxVal h.2 regs m1 m2]
  | .mul a b, h, regs, m1, m2 => by
      simp only [RExpr.noLoad, Bool.and_eq_true] at h
      simp [RExpr.maxVal, a.noLoad_eval h.1 regs m1 m2, b.noLoad_eval h.2 regs m1 m2,
        a.noLoad_maxVal h.1 regs m1 m2, b.noLoad_maxVal h.2 regs m1 m2]
  | .div a b, h, regs, m1, m2 => by
      simp only [RExpr.noLoad, Bool.and_eq_true] at h
      simp [RExpr.maxVal, a.noLoad_eval h.1 regs m1 m2, b.noLoad_eval h.2 regs m1 m2,
        a.noLoad_maxVal h.1 regs m1 m2, b.noLoad_maxVal h.2 regs m1 m2]
  | .mod a b, h, regs, m1, m2 => by
      simp only [RExpr.noLoad, Bool.and_eq_true] at h
      simp [RExpr.maxVal, a.noLoad_eval h.1 regs m1 m2, b.noLoad_eval h.2 regs m1 m2,
        a.noLoad_maxVal h.1 regs m1 m2, b.noLoad_maxVal h.2 regs m1 m2]
  | .eq a b, h, regs, m1, m2 => by
      simp only [RExpr.noLoad, Bool.and_eq_true] at h
      simp [RExpr.maxVal, a.noLoad_maxVal h.1 regs m1 m2, b.noLoad_maxVal h.2 regs m1 m2]
  | .lt a b, h, regs, m1, m2 => by
      simp only [RExpr.noLoad, Bool.and_eq_true] at h
      simp [RExpr.maxVal, a.noLoad_maxVal h.1 regs m1 m2, b.noLoad_maxVal h.2 regs m1 m2]

/-- Push a list of expressions to output buffer `mem[r13 + r14 ..]`, incrementing `r14`. -/
def pushOutList (es : List RExpr) : BImp := bSeq (es.map pushOut)

lemma pushOutList_ok (es : List RExpr) (hd : ∀ e ∈ es, e.depth ≤ 7) :
    (pushOutList es).ok = true := by
  induction es with
  | nil => rfl
  | cons e tl ih =>
      simp only [pushOutList, List.map_cons, bSeq, BImp.ok, Bool.and_eq_true]
      exact ⟨pushOut_ok e (hd e (List.mem_cons_self ..)), ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))⟩

lemma pushOutList_writesReg (es : List RExpr) (r : Fin 16) (hr : r ≠ 14) :
    (pushOutList es).writesReg r = false := by
  induction es with
  | nil => rfl
  | cons e tl ih =>
      simp only [pushOutList, List.map_cons, bSeq, BImp.writesReg, Bool.or_eq_false_iff]
      exact ⟨by rw [pushOut_writesReg]; exact beq_false_of_ne hr.symm, ih⟩

lemma pushOutList_run (es : List RExpr) (s : ImpState) (base len V M : ℕ)
    (hr13 : s.regs 13 = base) (hr14 : s.regs 14 = len)
    (h14 : ∀ e ∈ es, e.noReg 14 = true)
    (hnl : ∀ e ∈ es, e.noLoad = true)
    (hV : ∀ e ∈ es, e.maxVal s.regs s.mem ≤ V)
    (hblV : base + len + es.length ≤ V) (hblM : base + len + es.length ≤ M) :
    ∃ s' : ImpState,
      (pushOutList es).Run s s' ((es.map fun e => e.steps + 8).sum + 1) V M ∧
      s'.out = s.out ∧
      s'.regs 14 = len + es.length ∧
      (∀ r, r ≠ 14 → s'.regs r = s.regs r) ∧
      (∀ j, j < base + len → memRead s'.mem j = memRead s.mem j) ∧
      (∀ j (hj : j < es.length), memRead s'.mem (base + len + j) = (es[j]).eval s.regs s.mem) := by
  induction es generalizing s len with
  | nil =>
    exact ⟨s, BImp.Run.skip s V M, rfl, by simp [hr14], fun _ _ => rfl, fun _ _ => rfl, fun _ h => nomatch h⟩
  | cons e tl ih =>
    have h1 := pushOut_run (e := e) (s := s) (base := base) (len := len) (val := e.eval s.regs s.mem)
      (V := V) (M := M) hr13 hr14 rfl (hV e (List.mem_cons_self ..)) (by simp at hblV; omega) (by simp at hblM; omega)
    let s1 : ImpState := ({ s with mem := memWrite s.mem (base + len) (e.eval s.regs s.mem) }).setReg 14 (len + 1)
    have hs1_r13 : s1.regs 13 = base := by simp [s1, ImpState.setReg, hr13]
    have hs1_r14 : s1.regs 14 = len + 1 := by simp [s1, ImpState.setReg]
    have hs1_eval : ∀ x ∈ tl, x.eval s1.regs s1.mem = x.eval s.regs s.mem := by
      intro x hx
      have h14x := h14 x (List.mem_cons_of_mem _ hx)
      have hnlx := hnl x (List.mem_cons_of_mem _ hx)
      change x.eval (Function.update s.regs 14 (len + 1)) (memWrite s.mem (base + len) _) = x.eval s.regs s.mem
      rw [x.noReg_eval 14 h14x, x.noLoad_eval hnlx s.regs _ s.mem]
    have hs1_max : ∀ x ∈ tl, x.maxVal s1.regs s1.mem = x.maxVal s.regs s.mem := by
      intro x hx
      have h14x := h14 x (List.mem_cons_of_mem _ hx)
      have hnlx := hnl x (List.mem_cons_of_mem _ hx)
      change x.maxVal (Function.update s.regs 14 (len + 1)) (memWrite s.mem (base + len) _) = x.maxVal s.regs s.mem
      rw [x.noReg_maxVal 14 h14x, x.noLoad_maxVal hnlx s.regs _ s.mem]
    obtain ⟨s', hr', ho', hr14', hregs', hlo', hhi'⟩ := ih s1 (len + 1) hs1_r13 hs1_r14
      (fun x hx => h14 x (List.mem_cons_of_mem _ hx))
      (fun x hx => hnl x (List.mem_cons_of_mem _ hx))
      (fun x hx => by rw [hs1_max x hx]; exact hV x (List.mem_cons_of_mem _ hx))
      (by simp at hblV ⊢; omega) (by simp at hblM ⊢; omega)
    refine ⟨s', (h1.seq hr').mono (by simp [List.sum_cons]; omega) le_rfl le_rfl,
      ho', by simp [hr14']; omega,
      fun r hr => by rw [hregs' r hr]; simp [s1, ImpState.setReg, Function.update_of_ne hr],
      fun j hj => by
        rw [hlo' j (by omega)]
        exact memRead_memWrite_ne s.mem (by omega) (e.eval s.regs s.mem),
      fun j hj => ?_⟩
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      rw [hlo' (base + len) (by omega)]
      exact memRead_memWrite_self s.mem (base + len) (e.eval s.regs s.mem)
    | succ k =>
      simp only [List.getElem_cons_succ]
      have hidx : base + len + (k + 1) = base + (len + 1) + k := by omega
      rw [hidx, hhi' k (by simp at hj; omega)]
      exact hs1_eval (tl[k]'(by simp at hj; omega)) (List.getElem_mem _)

lemma decNatList_nil : decNatList [] = none := rfl

lemma liftNatListFn_comp (f g : List ℕ → List ℕ) :
    (liftNatListFn g) ∘ (liftNatListFn f) = liftNatListFn (g ∘ f) := by
  funext s
  simp only [Function.comp_apply, liftNatListFn]
  cases decNatList s with
  | none => simp [decNatList_nil]
  | some xs => simp [decNatList_encNatList]

theorem liftNatListFn_comp_polyTimeComputable {f g : List ℕ → List ℕ}
    (hf : PolyTimeComputable (liftNatListFn f))
    (hg : PolyTimeComputable (liftNatListFn g)) :
    PolyTimeComputable (liftNatListFn (g ∘ f)) := by
  rw [← liftNatListFn_comp]
  exact polyTimeComputable_comp hf hg

lemma liftNatListFn_iterate (f : List ℕ → List ℕ) (k : ℕ) :
    (liftNatListFn f)^[k] = if k = 0 then id else liftNatListFn (f^[k]) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      cases k with
      | zero => simp
      | succ k =>
          rw [Function.iterate_succ', ih]
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          rw [liftNatListFn_comp, ← Function.iterate_succ']

theorem liftNatListFn_iterate_polyTimeComputable {f : List ℕ → List ℕ}
    (hf : PolyTimeComputable (liftNatListFn f)) (k : ℕ) (hk : 0 < k) :
    PolyTimeComputable (liftNatListFn (f^[k])) := by
  have h := polyTimeComputable_iterate hf k
  rw [liftNatListFn_iterate, ite_eq_right_iff.mpr (fun h0 => absurd h0 hk.ne')] at h
  exact h

/-- Scaling a Hermitian matrix by a positive real `c > 0` scales `groundEnergy` by `c`. -/
theorem groundEnergy_smul_pos {d : ℕ} (hd : 0 < d)
    (H : Matrix (Fin d) (Fin d) ℂ) {c : ℝ} (hc : 0 < c) :
    QMC.Reduction.groundEnergy ((c : ℂ) • H) = c * QMC.Reduction.groundEnergy H := by
  have hray : ∀ v : Fin d → ℂ, QMC.Reduction.rayleigh ((c : ℂ) • H) v = c * QMC.Reduction.rayleigh H v := fun v => by
    unfold QMC.Reduction.rayleigh
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  unfold QMC.Reduction.groundEnergy
  have hne : { r : ℝ | ∃ v : Fin d → ℂ, QMC.Reduction.normSq v = 1 ∧ QMC.Reduction.rayleigh H v = r }.Nonempty := by
    obtain ⟨v0, hv0⟩ := QMC.Reduction.exists_unit_vec hd
    exact ⟨QMC.Reduction.rayleigh H v0, v0, hv0, rfl⟩
  have hset : { r : ℝ | ∃ v : Fin d → ℂ, QMC.Reduction.normSq v = 1 ∧
      QMC.Reduction.rayleigh ((c : ℂ) • H) v = r } =
      (fun x => c * x) '' { r : ℝ | ∃ v : Fin d → ℂ, QMC.Reduction.normSq v = 1 ∧ QMC.Reduction.rayleigh H v = r } := by
    ext r; constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨QMC.Reduction.rayleigh H v, ⟨v, hv, rfl⟩, (hray v).symm⟩
    · rintro ⟨x, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, hray v⟩
  rw [hset]
  have hbdd : BddBelow { r : ℝ | ∃ v : Fin d → ℂ, QMC.Reduction.normSq v = 1 ∧ QMC.Reduction.rayleigh H v = r } := by
    let B : ℝ := ∑ i : Fin d, ∑ j : Fin d, ‖H i j‖ + 1
    refine ⟨-B, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    have hvle : ∀ i : Fin d, ‖v i‖ ≤ 1 := fun i => by
      have hsq : ‖v i‖ ^ 2 ≤ 1 := by
        have hns : Complex.normSq (v i) ≤ QMC.Reduction.normSq v :=
          Finset.single_le_sum (f := fun j => Complex.normSq (v j))
            (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
        rw [hv, Complex.normSq_eq_norm_sq] at hns; exact hns
      nlinarith [norm_nonneg (v i)]
    have hnorm : |QMC.Reduction.rayleigh H v| ≤ B := by
      unfold QMC.Reduction.rayleigh
      calc |(star v ⬝ᵥ (H *ᵥ v)).re| ≤ ‖star v ⬝ᵥ (H *ᵥ v)‖ := Complex.abs_re_le_norm _
        _ = ‖∑ i : Fin d, star (v i) * ∑ j : Fin d, H i j * v j‖ := by simp [dotProduct, mulVec]
        _ ≤ ∑ i : Fin d, ‖star (v i) * ∑ j : Fin d, H i j * v j‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖H i j‖ := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [norm_mul, norm_star]
              calc ‖v i‖ * ‖∑ j : Fin d, H i j * v j‖
                  ≤ 1 * ‖∑ j : Fin d, H i j * v j‖ := mul_le_mul_of_nonneg_right (hvle i) (norm_nonneg _)
                _ = ‖∑ j : Fin d, H i j * v j‖ := one_mul _
                _ ≤ ∑ j : Fin d, ‖H i j * v j‖ := norm_sum_le _ _
                _ ≤ ∑ j : Fin d, ‖H i j‖ := by
                      refine Finset.sum_le_sum fun j _ => ?_
                      rw [norm_mul]
                      calc ‖H i j‖ * ‖v j‖ ≤ ‖H i j‖ * 1 := mul_le_mul_of_nonneg_left (hvle j) (norm_nonneg _)
                        _ = ‖H i j‖ := mul_one _
        _ ≤ B := by dsimp [B]; linarith
    linarith [(abs_le.mp hnorm).1]
  have hbdd' : BddBelow ((fun x => c * x) '' { r : ℝ | ∃ v : Fin d → ℂ, QMC.Reduction.normSq v = 1 ∧ QMC.Reduction.rayleigh H v = r }) := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨c * m, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hm hx) hc.le
  apply le_antisymm
  · rw [← div_le_iff₀' hc]
    refine le_csInf hne fun x hx => ?_
    rw [div_le_iff₀' hc]
    exact csInf_le hbdd' ⟨x, hx, rfl⟩
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hbdd hx) hc.le

/-- Exact integer-sqrt approximation error for `√(P^2 / d)` (`d ∈ {2, 3}`, or any `d ≥ 1`):
    `|(Nat.sqrt (P^2 / d) : ℝ) - (P : ℝ) / √d| ≤ 2`! -/
lemma nat_sqrt_div_approx (P d : ℕ) (hd : 1 ≤ d) :
    |((Nat.sqrt (P * P / d) : ℕ) : ℝ) - (P : ℝ) / Real.sqrt (d : ℝ)| ≤ 2 := by
  set a := Nat.sqrt (P * P / d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsqd_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hlo : a * a ≤ P * P / d := Nat.sqrt_le (P * P / d)
  have hhi : P * P / d < (a + 1) * (a + 1) := Nat.lt_succ_sqrt (P * P / d)
  have h1 : d * (a * a) ≤ P * P := by
    have := Nat.mul_le_mul_left d hlo
    have := Nat.mul_div_le (P * P) d
    omega
  have h2 : P * P < d * ((a + 1) * (a + 1)) + d := by
    have hdiv := Nat.div_add_mod (P * P) d
    have hmod := Nat.mod_lt (P * P) (by omega : 0 < d)
    have hmul : d * (P * P / d) + d ≤ d * ((a + 1) * (a + 1)) := by
      have : P * P / d + 1 ≤ (a + 1) * (a + 1) := by omega
      have := Nat.mul_le_mul_left d this
      linarith
    omega
  have h1R : (d : ℝ) * (a : ℝ) ^ 2 ≤ (P : ℝ) ^ 2 := by
    have : ((d * (a * a) : ℕ) : ℝ) ≤ ((P * P : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this; nlinarith
  have h2R : (P : ℝ) ^ 2 ≤ (d : ℝ) * ((a : ℝ) + 2) ^ 2 := by
    have h2' : P * P ≤ d * ((a + 2) * (a + 2)) := by
      have : (a + 1) * (a + 1) + 1 ≤ (a + 2) * (a + 2) := by nlinarith only
      have := Nat.mul_le_mul_left d this
      nlinarith only [h2, this]
    have : ((P * P : ℕ) : ℝ) ≤ ((d * ((a + 2) * (a + 2)) : ℕ) : ℝ) := by exact_mod_cast h2'
    push_cast at this; nlinarith
  have ha_le : (a : ℝ) ≤ (P : ℝ) / Real.sqrt (d : ℝ) := by
    rw [le_div_iff₀ hsqd_pos]
    have hsq : ((a : ℝ) * Real.sqrt (d : ℝ)) ^ 2 ≤ (P : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hd_pos.le]; linarith
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hsqd_pos.le, Nat.cast_nonneg (α := ℝ) P]
  have hle_a2 : (P : ℝ) / Real.sqrt (d : ℝ) ≤ (a : ℝ) + 2 := by
    rw [div_le_iff₀ hsqd_pos]
    have hsq : (P : ℝ) ^ 2 ≤ (((a : ℝ) + 2) * Real.sqrt (d : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hd_pos.le]; linarith
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (a : ℝ) + 2) hsqd_pos.le, Nat.cast_nonneg (α := ℝ) P]
  rw [abs_le]; constructor <;> linarith

/-- Exact-square rational approximation error:
    `|(Nat.sqrt (c * P * P) : ℝ)^2 / P^2 - (c : ℝ)| ≤ (2 * √c + 1) / P ≤ (2 * c + 2) / P`! -/
lemma nat_sqrt_mul_sq_approx (c P : ℕ) (hP : 0 < P) :
    |(((Nat.sqrt (c * P * P) : ℕ) : ℝ) / (P : ℝ)) ^ 2 - (c : ℝ)| ≤ (2 * (c : ℝ) + 2) / (P : ℝ) := by
  set a := Nat.sqrt (c * P * P)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hP2_pos : (0 : ℝ) < (P : ℝ) ^ 2 := by positivity
  have hlo : a * a ≤ c * P * P := Nat.sqrt_le (c * P * P)
  have hhi : c * P * P < (a + 1) * (a + 1) := Nat.lt_succ_sqrt (c * P * P)
  have ha_le : a ≤ c * P + P := by
    by_contra hlt
    have hgt : c * P + P + 1 ≤ a := by omega
    have hsq1 : (c * P + P + 1) * (c * P + P + 1) ≤ a * a := Nat.mul_le_mul hgt hgt
    have hsq2 : c * P * P < (c * P + P + 1) * (c * P + P + 1) := by nlinarith only [hP]
    omega
  have hdiff : c * P * P - a * a ≤ 2 * a + 1 := by
    have : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by ring
    omega
  have hloR : (a : ℝ) ^ 2 ≤ (c : ℝ) * (P : ℝ) ^ 2 := by
    have : ((a * a : ℕ) : ℝ) ≤ ((c * P * P : ℕ) : ℝ) := by exact_mod_cast hlo
    push_cast at this; linarith
  have hdiffR : (c : ℝ) * (P : ℝ) ^ 2 - (a : ℝ) ^ 2 ≤ (2 * (c : ℝ) + 2) * (P : ℝ) := by
    have h1 : ((c * P * P - a * a : ℕ) : ℝ) ≤ ((2 * a + 1 : ℕ) : ℝ) := by exact_mod_cast hdiff
    rw [Nat.cast_sub hlo] at h1
    have h2 : (a : ℝ) ≤ (c : ℝ) * (P : ℝ) + (P : ℝ) := by exact_mod_cast ha_le
    push_cast at h1; nlinarith only [h1, h2, hP_pos]
  rw [div_pow, abs_le]
  constructor
  · have hdiv : ((c : ℝ) * (P : ℝ) ^ 2 - (a : ℝ) ^ 2) / (P : ℝ) ^ 2 ≤ (2 * (c : ℝ) + 2) / (P : ℝ) := by
      rw [div_le_div_iff₀ hP2_pos hP_pos]
      nlinarith only [hdiffR, hP_pos]
    have heq : (c : ℝ) - (a : ℝ) ^ 2 / (P : ℝ) ^ 2 = ((c : ℝ) * (P : ℝ) ^ 2 - (a : ℝ) ^ 2) / (P : ℝ) ^ 2 := by
      field_simp [hP_pos.ne']
    linarith only [hdiv, heq]
  · have hle0 : (a : ℝ) ^ 2 / (P : ℝ) ^ 2 - (c : ℝ) ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ hP2_pos]; linarith
    have hnn : 0 ≤ (2 * (c : ℝ) + 2) / (P : ℝ) := by positivity
    linarith only [hle0, hnn]

/-- Fixed global grid radius and total round budget across the entire Piddock pipeline!
    Kept opaque in all proofs (never unfolded with `decide`). -/
def R_fin_piddock : ℕ := pauli6GridRadius 22 6000
def R1_deg3_piddock : ℕ := deg3Radius R_fin_piddock
def R_total_piddock : ℕ := deg3Rounds R_fin_piddock + routeSubdivRounds R1_deg3_piddock + 30

lemma thirty_le_R_total_piddock : 30 ≤ R_total_piddock := by
  unfold R_total_piddock; omega

/-- Integer-coefficient `{I, X, Z}` Pauli term (`isX = false ↦ Z`, `isX = true ↦ X`). -/
structure PauliXZTermInt where
  coeff : ℤ
  ops : List (ℕ × Bool)
deriving DecidableEq

/-- Integer-coefficient grid-embedded `{I, X, Z}` Pauli Hamiltonian with exact integer thresholds. -/
structure GridPauliInt where
  N : ℕ
  sites : List Point
  terms : List PauliXZTermInt
  alpha : ℤ
  beta : ℤ
deriving DecidableEq

/-- Fixed-width 14-nat serialization of a `≤ 6`-local `PauliXZTermInt`:
    `[encZ coeff, ops.length, q0, b0, ..., q5, b5]`. -/
def pauliTermIntToNats (t : PauliXZTermInt) : List ℕ :=
  let getQ (i : ℕ) : ℕ := match t.ops[i]? with | some (q, _) => q | none => 0
  let getB (i : ℕ) : ℕ := match t.ops[i]? with | some (_, true) => 1 | _ => 0
  [ encZ t.coeff, t.ops.length,
    getQ 0, getB 0, getQ 1, getB 1, getQ 2, getB 2,
    getQ 3, getB 3, getQ 4, getB 4, getQ 5, getB 5 ]

/-- Flat `List ℕ` serialization of `GridPauliInt`:
    `[N, terms.length, encZ alpha, encZ beta] ++ sites(2*N) ++ terms(14*M)`. -/
def gridPauliIntToNatList (G : GridPauliInt) : List ℕ :=
  [G.N, G.terms.length, encZ G.alpha, encZ G.beta] ++
  (G.sites.flatMap fun p => [encZ p.1, encZ p.2]) ++
  (G.terms.flatMap pauliTermIntToNats)

/-- Well-formedness of a `GridPauliInt`: valid qubit indices, distinct qubits per term, locality `≤ 6`. -/
def GridPauliInt.WellFormed (G : GridPauliInt) : Prop :=
  G.sites.length = G.N ∧
  G.sites.Nodup ∧
  ∀ t ∈ G.terms, t.ops.length ≤ 6 ∧ (t.ops.map Prod.fst).Nodup ∧ ∀ qp ∈ t.ops, qp.1 < G.N

/-- Convert a well-formed `GridPauliInt` to a `PauliXZHam G.N`. -/
def GridPauliInt.toPauliXZHam (G : GridPauliInt) (hwf : G.WellFormed) : PauliXZHam G.N :=
  G.terms.attach.map fun ⟨t, ht⟩ =>
    { coeff := (t.coeff : ℝ)
      ops := t.ops.attach.map fun ⟨qp, hqp⟩ =>
        (⟨qp.1, (hwf.2.2 t ht).2.2 qp hqp⟩, if qp.2 then PauliXZ.X else PauliXZ.Z)
      nodup := by
        have hnd := (hwf.2.2 t ht).2.1
        rw [List.map_map]
        have hcomp : (Prod.fst ∘ fun x : { qp // qp ∈ t.ops } =>
            ((⟨x.1.1, (hwf.2.2 t ht).2.2 x.1 x.2⟩ : Fin G.N), if x.1.2 then PauliXZ.X else PauliXZ.Z)) =
            (fun x : { qp // qp ∈ t.ops } => (⟨x.1.1, (hwf.2.2 t ht).2.2 x.1 x.2⟩ : Fin G.N)) := rfl
        rw [hcomp]
        have hmap_val : ((t.ops.attach.map fun x : { qp // qp ∈ t.ops } =>
            (⟨x.1.1, (hwf.2.2 t ht).2.2 x.1 x.2⟩ : Fin G.N)).map Fin.val) = t.ops.map Prod.fst := by
          rw [List.map_map]; simp [Function.comp_def, List.map_attach_eq_pmap]
        exact List.Nodup.of_map Fin.val (by rwa [hmap_val]) }

/-- Position map `Fin G.N → Point` for a well-formed `GridPauliInt`. -/
def GridPauliInt.posFn (G : GridPauliInt) (hwf : G.WellFormed) : Fin G.N → Point :=
  fun q => G.sites[q.val]'(by rw [hwf.1]; exact q.isLt)

lemma GridPauliInt.posFn_inj (G : GridPauliInt) (hwf : G.WellFormed) :
    Function.Injective (G.posFn hwf) := by
  intro q1 q2 h
  unfold GridPauliInt.posFn at h
  have hidx := (List.Nodup.getElem_inj_iff hwf.2.1).mp h
  exact Fin.ext hidx

lemma GridPauliInt.toPauliXZHam_ops_le_six (G : GridPauliInt) (hwf : G.WellFormed) :
    ∀ t ∈ G.toPauliXZHam hwf, t.ops.length ≤ 6 := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨⟨ti, hti⟩, _, rfl⟩
  simpa [List.length_map, List.length_attach] using (hwf.2.2 ti hti).1

/-! ### 3B. Stage 1 Constructive Integer Snake-to-`GridPauliInt` Compiler & Spectral Soundness -/

/-- Exact integer Pauli terms for a `SnakeGate` multiplied by `16 * P_0` with `(Real.sqrt 2)⁻¹ ≈ a_2 / P_0`:
    returns `(coeff_int, ops)` pairs matching `SnakeGate.pauliTerms` scaled by `16 * P_0`! -/
def realGatePauliInt (P_0 a_2 : ℕ) (tag q0 q1 q2 : ℕ) : List PauliXZTermInt :=
  match tag with
  | 0 => [⟨16 * (P_0 : ℤ), []⟩] -- Id
  | 1 => [⟨16 * (a_2 : ℤ), [(q0, true)]⟩, ⟨16 * (a_2 : ℤ), [(q0, false)]⟩] -- H q0
  | 2 => [⟨8 * (P_0 : ℤ), []⟩, ⟨8 * (P_0 : ℤ), [(q0, false)]⟩,
          ⟨8 * (P_0 : ℤ), [(q1, false)]⟩, ⟨-(8 * (P_0 : ℤ)), [(q0, false), (q1, false)]⟩] -- CZ q0 q1
  | _ => [⟨12 * (P_0 : ℤ), []⟩, ⟨4 * (P_0 : ℤ), [(q0, false)]⟩,
          ⟨4 * (P_0 : ℤ), [(q1, false)]⟩, ⟨4 * (P_0 : ℤ), [(q2, false)]⟩,
          ⟨-(4 * (P_0 : ℤ)), [(q0, false), (q1, false)]⟩,
          ⟨-(4 * (P_0 : ℤ)), [(q0, false), (q2, false)]⟩,
          ⟨-(4 * (P_0 : ℤ)), [(q1, false), (q2, false)]⟩,
          ⟨4 * (P_0 : ℤ), [(q0, false), (q1, false), (q2, false)]⟩] -- CCZ q0 q1 q2

/-- Integer `mulClockProj` on `PauliXZTermInt` (divides integer coefficients by `2` via `Int.tdiv`!).
    When all input coefficients are even, this is EXACT division by `2`! -/
def mulClockProjInt (q : ℕ) (bit : Bool) (ts : List PauliXZTermInt) : List PauliXZTermInt :=
  let sgn : ℤ := if bit then -1 else 1
  (ts.map fun t => ⟨t.coeff / 2, t.ops⟩) ++
  (ts.map fun t => ⟨sgn * (t.coeff / 2), (q, false) :: t.ops⟩)

/-- Integer `snakeJitStepPauli` multiplied by `16 * P_0` (EXACT integer coefficients!). -/
def snakeJitStepPauliInt (P_0 M _T_s q s : ℕ) : List PauliXZTermInt :=
  let base : List PauliXZTermInt := [⟨8 * (P_0 : ℤ), []⟩, ⟨-(8 * (P_0 : ℤ)), [(q, false)]⟩]
  let step1 := if 0 < s then mulClockProjInt (M + s - 1) true base else base
  mulClockProjInt (M + s) false step1

/-- Integer `snakePropStepPauli` multiplied by `16 * P_0 * 2 * (T_s + 1)^2` (EXACT integer coefficients!). -/
def snakePropStepPauliInt (P_0 a_2 M T_s t tag q0 q1 q2 : ℕ) : List PauliXZTermInt :=
  let W : ℤ := ((T_s + 1 : ℕ) : ℤ) ^ 2
  let gTerms := realGatePauliInt P_0 a_2 tag q0 q1 q2
  let base : List PauliXZTermInt :=
    ⟨16 * (P_0 : ℤ) * W, []⟩ ::
    (gTerms.map fun tm => ⟨-(tm.coeff * W), (M + t, true) :: tm.ops⟩)
  let step1 := if 0 < t then mulClockProjInt (M + t - 1) true base else base
  if t + 1 < T_s then mulClockProjInt (M + t + 1) false step1 else step1

/-- Integer `snakeOutPauli` multiplied by `16 * P_0`. -/
def snakeOutPauliInt (P_0 M T_s outData : ℕ) : List PauliXZTermInt :=
  let qLast := M + T_s - 1
  [ ⟨4 * (P_0 : ℤ), []⟩,
    ⟨-(4 * (P_0 : ℤ)), [(qLast, false)]⟩,
    ⟨-(4 * (P_0 : ℤ)), [(outData, false)]⟩,
    ⟨4 * (P_0 : ℤ), [(qLast, false), (outData, false)]⟩ ]

/-- Integer `clockPenaltyPauli` multiplied by `4 * Δ_q` (every term has coefficient `± Δ_q`). -/
def clockPenaltyPauliInt (Δ_q M T_s : ℕ) : List PauliXZTermInt :=
  (List.range (T_s - 1)).flatMap fun k =>
    let q0 := M + k
    let q1 := M + k + 1
    [ ⟨(Δ_q : ℤ), []⟩,
      ⟨(Δ_q : ℤ), [(q0, false)]⟩,
      ⟨-((Δ_q : ℤ)), [(q1, false)]⟩,
      ⟨-((Δ_q : ℤ)), [(q0, false), (q1, false)]⟩ ]

/-- Stage 1 integer scaling parameter `P_0(T_s) = 144000 * R_total_piddock * (T_s + 1)^4`. -/
def stage1P0 (T_s : ℕ) : ℕ :=
  144000 * R_total_piddock * (T_s + 1) ^ 4

/-- Stage 1 integer clock penalty quarter-weight `Δ_q(T_s)` so `Δ_clock = 4 * Δ_q`. -/
def stage1DeltaQ (T_s : ℕ) : ℕ :=
  let P_0 := stage1P0 T_s
  let K_int := 16 * P_0 * (6 * (T_s + 1) ^ 3 + 2)
  36 * K_int ^ 2 + 10 * K_int + 2

/-- Stage 1a1: flat `gatesHT` circuit (`circuitFlat`, read from unary `parseAllUnary`)
    → flat 4-nat `RealGate` records `[m, a, o, T, ...]` with `2 * n` identity-padding `[H q, H q]` gates
    prepended so `n ≤ T` and `n ≤ out.length` ALWAYS hold downstream! -/
def padHRealGates (n : ℕ) : List (RealGate n) :=
  (List.finRange n).flatMap fun q => [RealGate.H q, RealGate.H q]

lemma padHRealGates_length (n : ℕ) : (padHRealGates n).length = 2 * n := by
  unfold padHRealGates
  have hgen : ∀ l : List (Fin n), (l.flatMap fun q => [RealGate.H q, RealGate.H q]).length = 2 * l.length := by
    intro l; induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
  rw [hgen]; simp

lemma gateListMat_padHRealGates (n : ℕ) : gateListMat (padHRealGates n) = 1 := by
  unfold padHRealGates
  have hgen : ∀ l : List (Fin n), gateListMat (l.flatMap fun q => [RealGate.H q, RealGate.H q]) = 1 := by
    intro l; induction l with
    | nil => rfl
    | cons q tl ih =>
      rw [List.flatMap_cons, gateListMat_append, ih, Matrix.one_mul]
      change ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) * (RealGate.H q).mat) * (RealGate.H q).mat = 1
      rw [Matrix.one_mul]
      have hH := (RealGate.H q).mat_unitary.1
      rw [(RealGate.H q).mat_isHermitian.eq] at hH
      exact hH
  exact hgen (List.finRange n)

def htGatesToRealGatesPadded {n : ℕ} (gs : List (Instr gatesHT n)) : List (RealGate n) :=
  padHRealGates n ++ gs.flatMap htInstrToRealGates

lemma htGatesToRealGatesPadded_length {n : ℕ} (gs : List (Instr gatesHT n)) :
    2 * n ≤ (htGatesToRealGatesPadded gs).length ∧ (htGatesToRealGatesPadded gs).length ≤ 2 * n + 3 * gs.length := by
  unfold htGatesToRealGatesPadded
  rw [List.length_append, padHRealGates_length]
  have hflat : ∀ l : List (Instr gatesHT n), (l.flatMap htInstrToRealGates).length ≤ 3 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons hd tl ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have hhd : (htInstrToRealGates hd).length ≤ 3 := by
        rcases hd with ⟨⟨g, hg⟩, t⟩
        match g, hg with
        | 0, _ => simp [htInstrToRealGates]
        | 1, _ => simp [htInstrToRealGates]
        | _ + 2, hlt => exact absurd hlt (by simp [gatesHT])
      omega
  have := hflat gs; omega

lemma htGatesToRealGatesPadded_mat {n : ℕ} (out : Fin n) (gs : List (Instr gatesHT n)) :
    gateListMat (htGatesToRealGatesPadded gs) = gateListMat (htGatesToRealGates out gs) := by
  have hpad : gateListMat (htGatesToRealGatesPadded gs) = gateListMat (gs.flatMap htInstrToRealGates) := by
    unfold htGatesToRealGatesPadded
    rw [gateListMat_append, gateListMat_padHRealGates, Matrix.mul_one]
  rw [hpad]
  unfold htGatesToRealGates; dsimp only
  split_ifs with h
  · rw [h]
    change (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = ((1 : _) * (RealGate.H out).mat) * (RealGate.H out).mat
    rw [Matrix.one_mul]
    have hH := (RealGate.H out).mat_unitary.1
    rw [(RealGate.H out).mat_isHermitian.eq] at hH
    exact hH.symm
  · rfl

def htFlatToRealFlatAux (n : ℕ) : ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, rest => some ([], rest)
  | k + 1, 0 :: w0 :: rest =>
      if w0 < n then
        (htFlatToRealFlatAux n k rest).map fun (gs, tl) => ([0, w0, 0, 0] ++ gs, tl)
      else none
  | k + 1, 1 :: a :: b :: c :: rest =>
      if a < n ∧ b < n ∧ c < n then
        (htFlatToRealFlatAux n k rest).map fun (gs, tl) =>
          ([0, c, 0, 0, 2, a, b, c, 0, c, 0, 0] ++ gs, tl)
      else none
  | _ + 1, _ => none

def padHFlat (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun q => [0, q, 0, 0, 0, q, 0, 0]

def htFlatToRealFlat (xs : List ℕ) : List ℕ :=
  match xs with
  | m :: a :: o :: g :: rest =>
      let n := m + a
      if 0 < n ∧ o < n ∧ g ≤ xs.length then
        match htFlatToRealFlatAux n g rest with
        | some (rgs, []) => [m, a, o, 2 * n + rgs.length / 4] ++ padHFlat n ++ rgs
        | _ => []
      else []
  | _ => []

/-- Stage 1a1 string-level compiler directly from unary `RawEncoding.Circuit.encode` to binary `encNatList`! -/
def htUnaryToRealCode (s : Str) : Str :=
  match parseAllUnary s with
  | some xs => encNatList (htFlatToRealFlat xs)
  | none => []

/-- Emit the 9-gate `{H, CZ}` SWAP sequence `(u, u + 1)` as 5-nat 1D records anchored at `col = u`. -/
def swap1DRecords (u : ℕ) : List ℕ :=
  let v := u + 1
  [ 0, v, 0, 0, u,  1, u, v, 0, u,  0, v, 0, 0, u,
    0, u, 0, 0, u,  1, u, v, 0, u,  0, u, 0, 0, u,
    0, v, 0, 0, u,  1, u, v, 0, u,  0, v, 0, 0, u ]

/-- Compile one 4-nat `RealGate` record `(tag, q0, q1, q2)` into 5-nat 1D nearest-neighbor records,
    matching `SnakeCircuit.compile1DGate` identically! -/
def compile1DGateRec (tag q0 q1 q2 : ℕ) : List ℕ :=
  match tag with
  | 0 => [0, q0, 0, 0, q0]
  | 1 =>
      let a := if q0 ≤ q1 then q0 else q1
      let b := if q0 ≤ q1 then q1 else q0
      let pL := (List.range (b - 1 - a)).map fun j => a + j
      let fwd := pL.flatMap swap1DRecords
      let bwd := pL.reverse.flatMap swap1DRecords
      fwd ++ [1, b - 1, b, 0, b] ++ bwd
  | _ =>
      let (x, y) := if q0 ≤ q1 then (q0, q1) else (q1, q0)
      let (a, b, c) :=
        if q2 ≤ x then (q2, x, y)
        else if q2 ≤ y then (x, q2, y)
        else (x, y, q2)
      let pL := (List.range (b - 1 - a)).map fun j => a + j
      let pR := ((List.range (c - (b + 1))).map fun j => b + 1 + j).reverse
      let pairs := pL ++ pR
      let fwd := pairs.flatMap swap1DRecords
      let bwd := pairs.reverse.flatMap swap1DRecords
      fwd ++ [2, b - 1, b, b + 1, b] ++ bwd

/-- Stage 1a2: flat 4-nat `RealGate` records → flat 5-nat 1D records `[m, a, o, L₁, ...]`. -/
def realFlatTo1DFlatAux (n : ℕ) : ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, rest => some ([], rest)
  | k + 1, tag :: q0 :: q1 :: q2 :: rest =>
      if q0 < n ∧ q1 < n ∧ q2 < n then
        (realFlatTo1DFlatAux n k rest).map fun (gs, tl) => (compile1DGateRec tag q0 q1 q2 ++ gs, tl)
      else none
  | _ + 1, _ => none

def realFlatTo1DFlat (xs : List ℕ) : List ℕ :=
  match xs with
  | m :: a :: o :: T :: rest =>
      let n := m + a
      if 0 < n ∧ o < n ∧ 1 ≤ T ∧ n ≤ xs.length ∧ 4 + 4 * T = xs.length then
        match realFlatTo1DFlatAux n T rest with
        | some (gs1D, []) => [m, a, o, gs1D.length / 5] ++ gs1D
        | _ => []
      else []
  | _ => []

/-- Emit the 9-gate `{H, CZ}` SWAP steps `(u, v)` at cell `(r, i)` slots `3..11` as 9-nat snake records. -/
def swapSnakeRecords (r i u v : ℕ) : List ℕ :=
  [ r, i, 3, 0, 0, 1, v, 0, 0,
    r, i, 4, 0, 0, 2, u, v, 0,
    r, i, 5, 0, 0, 1, v, 0, 0,
    r, i, 6, 0, 0, 1, u, 0, 0,
    r, i, 7, 0, 0, 2, u, v, 0,
    r, i, 8, 0, 0, 1, u, 0, 0,
    r, i, 9, 0, 0, 1, v, 0, 0,
    r, i, 10, 0, 0, 2, u, v, 0,
    r, i, 11, 0, 0, 1, v, 0, 0 ]

/-- Stage 1b: flat 5-nat 1D records → flat 9-nat `SnakeStep` records `[n, L₁, M, T_s, o_data, ...]`. -/
def real1DFlatToSnakeFlat (xs : List ℕ) : List ℕ :=
  match xs with
  | m :: a :: o :: L₁ :: rest =>
      let n := m + a
      if 0 < n ∧ o < n ∧ 1 ≤ L₁ ∧ n ≤ xs.length ∧ 4 + 5 * L₁ = xs.length then
        let M := n * (L₁ + 1)
        let T_s := n + 11 * n * L₁ + (o + 1)
        let oData := L₁ * n + o
        let phase0 := (List.range n).flatMap fun k =>
          let i := n - 1 - k
          if m ≤ i then [0, i, 0, 1, i, 0, 0, 0, 0] else [0, i, 0, 0, 0, 0, 0, 0, 0]
        let layers := (List.range L₁).flatMap fun r =>
          let tag := rest[5 * r]?.getD 0
          let q0 := rest[5 * r + 1]?.getD 0
          let q1 := rest[5 * r + 2]?.getD 0
          let q2 := rest[5 * r + 3]?.getD 0
          let col := rest[5 * r + 4]?.getD 0
          let fwd := (List.range n).flatMap fun i =>
            if i = col then
              [r, i, 1, 0, 0, tag + 1, r * n + q0,
                if tag = 0 then 0 else r * n + q1,
                if tag = 2 then r * n + q2 else 0]
            else [r, i, 1, 0, 0, 0, 0, 0, 0]
          let bwd := (List.range n).flatMap fun k =>
            let i := n - 1 - k
            let u := r * n + i
            let v := (r + 1) * n + i
            [r, i, 2, 1, v, 0, 0, 0, 0] ++ swapSnakeRecords r i u v
          fwd ++ bwd
        let fin := (List.range (o + 1)).flatMap fun k => [L₁, k, 12, 0, 0, 0, 0, 0, 0]
        [n, L₁, M, T_s, oData] ++ phase0 ++ layers ++ fin
      else []
  | _ => []

/-- Stage 1c: flat 9-nat `SnakeStep` records → `GridPauliInt` (flat `List ℕ`). -/
def snakeFlatToGridPauliInt (xs : List ℕ) : Option GridPauliInt :=
  match xs with
  | n :: L₁ :: M :: T_s :: oData :: rest =>
      if 0 < n ∧ 1 ≤ L₁ ∧ M = n * (L₁ + 1) ∧ M ≤ T_s ∧ 1 ≤ T_s ∧ oData < M ∧ 5 + 9 * T_s = xs.length then
        let P_0 := stage1P0 T_s
        let a_2 := Nat.sqrt (P_0 * P_0 / 2)
        let Δ_q := stage1DeltaQ T_s
        let dataSites : List Point :=
          (List.range M).map fun q => ((4 * (q % n) : ℕ), (4 * (q / n) : ℕ))
        let clockSites : List Point :=
          (List.range T_s).map fun k =>
            let row := rest[9 * k]?.getD 0
            let col := rest[9 * k + 1]?.getD 0
            let slot := rest[9 * k + 2]?.getD 0
            (((4 * col + (slot + 1) % 4 : ℕ) : ℤ), ((4 * row + (slot + 1) / 4 : ℕ) : ℤ))
        let hClk := clockPenaltyPauliInt Δ_q M T_s
        let hJit := (List.range T_s).flatMap fun s =>
          let hasJit := rest[9 * s + 3]?.getD 0
          let jitQ := rest[9 * s + 4]?.getD 0
          if hasJit = 1 then snakeJitStepPauliInt P_0 M T_s jitQ s else []
        let hProp := (List.range T_s).flatMap fun t =>
          let gTag := rest[9 * t + 5]?.getD 0
          let q0 := rest[9 * t + 6]?.getD 0
          let q1 := rest[9 * t + 7]?.getD 0
          let q2 := rest[9 * t + 8]?.getD 0
          snakePropStepPauliInt P_0 a_2 M T_s t gTag q0 q1 q2
        let hOut := snakeOutPauliInt P_0 M T_s oData
        let alpha1 : ℤ := (17000 * R_total_piddock * (T_s + 1) ^ 3 : ℕ)
        let beta1 : ℤ := (191000 * R_total_piddock * (T_s + 1) ^ 3 : ℕ)
        some {
          N := M + T_s
          sites := dataSites ++ clockSites
          terms := hClk ++ hJit ++ hProp ++ hOut
          alpha := alpha1
          beta := beta1
        }
      else none
  | _ => none

def snakeFlatToPauli6Int (xs : List ℕ) : List ℕ :=
  match snakeFlatToGridPauliInt xs with
  | some G => gridPauliIntToNatList G
  | none => []

/-- Full Stage 1 flat pipeline: `gatesHT` circuit flat list → `GridPauliInt` flat list. -/
def stage1Flat (xs : List ℕ) : List ℕ :=
  snakeFlatToPauli6Int (real1DFlatToSnakeFlat (realFlatTo1DFlat (htFlatToRealFlat xs)))

/-! ### 3C. Stage 1 Exact Flat Correspondence & Spectral Soundness (`stage1_spec`) -/

def realGateToNats {n : ℕ} : RealGate n → List ℕ
  | .H q => [0, q.val, 0, 0]
  | .CZ q0 q1 _ => [1, q0.val, q1.val, 0]
  | .CCZ q0 q1 q2 _ _ _ => [2, q0.val, q1.val, q2.val]

def gate1DToNats {n : ℕ} (gc : RealGate n × Fin n) : List ℕ :=
  realGateToNats gc.1 ++ [gc.2.val]

def snakeGateToNats {M : ℕ} : SnakeGate M → List ℕ
  | .Id => [0, 0, 0, 0]
  | .Real (.H q) => [1, q.val, 0, 0]
  | .Real (.CZ q0 q1 _) => [2, q0.val, q1.val, 0]
  | .Real (.CCZ q0 q1 q2 _ _ _) => [3, q0.val, q1.val, q2.val]

def snakeStepToNats {n L₁ : ℕ} (s : SnakeStep n L₁) : List ℕ :=
  [s.cell.1.val, s.cell.2.val, s.slot.val,
   if s.jitAnc.isSome then 1 else 0,
   match s.jitAnc with | some q => q.val | none => 0] ++
  snakeGateToNats s.gate

lemma realGateToNats_length {n : ℕ} (g : RealGate n) : (realGateToNats g).length = 4 := by
  cases g <;> rfl

lemma gate1DToNats_length {n : ℕ} (gc : RealGate n × Fin n) : (gate1DToNats gc).length = 5 := by
  rcases gc with ⟨g, c⟩; cases g <;> rfl

lemma snakeStepToNats_length {n L₁ : ℕ} (s : SnakeStep n L₁) : (snakeStepToNats s).length = 9 := by
  rcases s with ⟨c, sl, g, j⟩
  cases g with
  | Id => rfl
  | Real rg => cases rg <;> rfl

lemma list_flatMap_flatMap {α β γ : Type*} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun a => (f a).flatMap g) := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [List.flatMap_cons, List.flatMap_append, ih]

lemma padHFlat_eq (n : ℕ) : padHFlat n = (padHRealGates n).flatMap realGateToNats := by
  unfold padHFlat padHRealGates
  rw [list_flatMap_flatMap]
  have hgen : ∀ l : List (Fin n),
      (l.map Fin.val).flatMap (fun q => [0, q, 0, 0, 0, q, 0, 0]) =
      l.flatMap (fun q => [RealGate.H q, RealGate.H q].flatMap realGateToNats) := by
    intro l; induction l with
    | nil => simp
    | cons a tl ih => simp [List.flatMap_cons, realGateToNats, ih]
  have hrange : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem (by simp)
    intro i hi _; simp
  rw [hrange, hgen]

lemma htFlatToRealFlatAux_erase {n : ℕ} (gs : List (Instr gatesHT n)) (tail : List ℕ) :
    htFlatToRealFlatAux n gs.length ((gs.map RawEncoding.eraseInstr).flatMap (fun i => i.gate :: i.wires) ++ tail) =
      some ((gs.flatMap htInstrToRealGates).flatMap realGateToNats, tail) := by
  induction gs with
  | nil => simp [htFlatToRealFlatAux]
  | cons hd tl ih =>
    rcases hd with ⟨⟨g, hg⟩, t⟩
    match g, hg with
    | 0, _ =>
      have hlen : (gatesHT.get ⟨0, by simp [gatesHT]⟩).arity = 1 := rfl
      have hw : (RawEncoding.eraseInstr (⟨⟨0, by simp [gatesHT]⟩, t⟩ : Instr gatesHT n)).wires =
          [(t ⟨0, by simp [gatesHT, gateH]⟩).val] := by
        simp [RawEncoding.eraseInstr, List.ofFn_succ]
      simp only [List.length_cons, List.map_cons, List.flatMap_cons, List.cons_append,
        RawEncoding.eraseInstr, List.append_assoc] at ih ⊢
      have hw' : List.ofFn (fun i : Fin (gatesHT.get ⟨0, by simp [gatesHT]⟩).arity => (t i).val) =
          [(t ⟨0, by simp [gatesHT, gateH]⟩).val] := hw
      rw [hw']
      simp only [List.cons_append, List.nil_append, htFlatToRealFlatAux, Fin.isLt, ↓reduceIte,
        htInstrToRealGates, realGateToNats, List.flatMap_append]
      rw [ih]
      simp [List.flatMap_cons, realGateToNats]
    | 1, _ =>
      have hw : List.ofFn (fun i : Fin (gatesHT.get ⟨1, by simp [gatesHT]⟩).arity => (t i).val) =
          [(t ⟨0, by simp [gatesHT, gateToffoli]⟩).val,
           (t ⟨1, by simp [gatesHT, gateToffoli]⟩).val,
           (t ⟨2, by simp [gatesHT, gateToffoli]⟩).val] := by
        simp [gatesHT, gateToffoli, List.ofFn_succ]
      simp only [List.length_cons, List.map_cons, List.flatMap_cons, List.cons_append,
        RawEncoding.eraseInstr, List.append_assoc] at ih ⊢
      rw [hw]
      simp only [List.cons_append, List.nil_append, htFlatToRealFlatAux, Fin.isLt, and_self, ↓reduceIte,
        htInstrToRealGates, List.flatMap_append]
      rw [ih]
      simp [List.flatMap_cons, realGateToNats]
    | _ + 2, hlt => exact absurd hlt (by simp [gatesHT])

lemma htFlatToRealFlat_circuitFlat (W : Verifier gatesHT) :
    let m := W.proofQubits
    let a := W.ancillaQubits
    let rgs := htGatesToRealGatesPadded W.gates
    htFlatToRealFlat (circuitFlat (RawEncoding.eraseVerifier W)) =
      [m, a, W.output.val, rgs.length] ++ rgs.flatMap realGateToNats := by
  dsimp only
  have hn : 0 < W.proofQubits + W.ancillaQubits := Nat.pos_of_ne_zero (Fin.pos W.output).ne'
  have hg_le : W.gates.length ≤ (circuitFlat (RawEncoding.eraseVerifier W)).length := by
    unfold circuitFlat RawEncoding.eraseVerifier
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hge : ∀ l : List RawEncoding.Instruction, l.length ≤ (l.flatMap fun i => i.gate :: i.wires).length := by
      intro l; induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons]; omega
    have h1 := hge (W.gates.map RawEncoding.eraseInstr)
    rw [List.length_map] at h1; omega
  have haux := htFlatToRealFlatAux_erase W.gates []
  simp only [List.append_nil] at haux
  have hlen4 : ∀ l : List (RealGate (W.proofQubits + W.ancillaQubits)), (l.flatMap realGateToNats).length = 4 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons x tl ih => simp [List.flatMap_cons, realGateToNats_length, ih]; omega
  unfold htFlatToRealFlat circuitFlat RawEncoding.eraseVerifier
  simp only [List.cons_append, List.nil_append, List.length_map]
  have hg_le' : W.gates.length ≤ (W.proofQubits :: W.ancillaQubits :: W.output.val :: W.gates.length ::
      (W.gates.map RawEncoding.eraseInstr).flatMap fun i => i.gate :: i.wires).length := hg_le
  rw [if_pos ⟨hn, W.output.isLt, hg_le'⟩, haux]
  dsimp only [htGatesToRealGatesPadded]
  rw [hlen4, Nat.mul_div_cancel_left _ (by decide : 0 < 4), padHFlat_eq,
      List.length_append, padHRealGates_length, List.flatMap_append]

lemma swapGate9_reverse {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (swapGate9 a b hab).reverse = swapGate9 a b hab := rfl

lemma compileSwapPairs_flatMap_eq {n : ℕ} (pairs : List (Fin n × Fin n))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2) (hadj : ∀ p ∈ pairs, p.2.val = p.1.val + 1) :
    (compileSwapPairs pairs hne).flatMap gate1DToNats =
      (pairs.map fun p => p.1.val).flatMap swap1DRecords ∧
    (compileSwapPairs pairs hne).reverse.flatMap gate1DToNats =
      (pairs.map fun p => p.1.val).reverse.flatMap swap1DRecords := by
  have h1 : ∀ (a b : Fin n) (hab : a ≠ b) (hb : b.val = a.val + 1),
      ((swapGate9 a b hab).map fun g => (g, a)).flatMap gate1DToNats = swap1DRecords a.val := by
    intro a b hab hb
    simp [swapGate9, gate1DToNats, realGateToNats, swap1DRecords, hb]
  induction pairs with
  | nil => simp [compileSwapPairs]
  | cons p tl ih =>
    have htl_ne : ∀ q ∈ tl, q.1 ≠ q.2 := fun q hq => hne q (List.mem_cons_of_mem _ hq)
    have htl_adj : ∀ q ∈ tl, q.2.val = q.1.val + 1 := fun q hq => hadj q (List.mem_cons_of_mem _ hq)
    obtain ⟨ih1, ih2⟩ := ih htl_ne htl_adj
    have hsplit : compileSwapPairs (p :: tl) hne =
        ((swapGate9 p.1 p.2 (hne p (List.mem_cons_self ..))).map fun g => (g, p.1)) ++
        compileSwapPairs tl htl_ne := by
      unfold compileSwapPairs
      simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    have hrev_p : ((swapGate9 p.1 p.2 (hne p (List.mem_cons_self ..))).map fun g => (g, p.1)).reverse =
        (swapGate9 p.1 p.2 (hne p (List.mem_cons_self ..))).map fun g => (g, p.1) := by
      rw [← List.map_reverse, swapGate9_reverse]
    constructor
    · rw [hsplit, List.flatMap_append, h1 p.1 p.2 _ (hadj p (List.mem_cons_self ..)), ih1]
      simp [List.flatMap_cons]
    · rw [hsplit, List.reverse_append, List.flatMap_append, ih2, hrev_p,
        h1 p.1 p.2 _ (hadj p (List.mem_cons_self ..))]
      simp [List.reverse_cons, List.flatMap_append]

lemma compile1DGate_flatMap_eq {n : ℕ} (g : RealGate n) :
    (compile1DGate g).flatMap gate1DToNats =
      match g with
      | .H q => compile1DGateRec 0 q.val 0 0
      | .CZ q0 q1 _ => compile1DGateRec 1 q0.val q1.val 0
      | .CCZ q0 q1 q2 _ _ _ => compile1DGateRec 2 q0.val q1.val q2.val := by
  have hchain_map : ∀ (k d : ℕ) (hkd : k + d < n),
      (adjSwapChain n k d hkd).map (fun p => p.1.val) = (List.range d).map (fun j => k + j) := by
    intro k d hkd
    unfold adjSwapChain
    rw [List.map_map]
    apply List.ext_getElem (by simp)
    intro i hi _; simp
  cases g with
  | H q => simp [compile1DGate, compile1DGateRec, gate1DToNats, realGateToNats]
  | CZ q0 q1 h01 =>
    unfold compile1DGate compile1DGateRec conjBySwaps
    dsimp only
    have hle_iff : (q0.val ≤ q1.val) ↔ (q0.val ≤ q1.val) := Iff.rfl
    set a : Fin n := if q0.val ≤ q1.val then q0 else q1
    set b : Fin n := if q0.val ≤ q1.val then q1 else q0
    have ha_val : a.val = if q0.val ≤ q1.val then q0.val else q1.val := by
      dsimp only [a]; split_ifs <;> rfl
    have hb_val : b.val = if q0.val ≤ q1.val then q1.val else q0.val := by
      dsimp only [b]; split_ifs <;> rfl
    have hne01 : q0.val ≠ q1.val := Fin.val_ne_of_ne h01
    have hab : a.val < b.val := by dsimp only [a, b]; split_ifs <;> omega
    have hprops := adjSwapChain_props n a.val (b.val - 1 - a.val) (by have := b.isLt; omega)
    obtain ⟨hf, hb⟩ := compileSwapPairs_flatMap_eq _ (fun p hp => (hprops.2.1 p hp).1) (fun p hp => (hprops.2.1 p hp).2)
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      gate1DToNats, realGateToNats]
    rw [hf, hb, hchain_map, ha_val, hb_val]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  | CCZ q0 q1 q2 h01 h02 h12 =>
    unfold compile1DGate compile1DGateRec conjBySwaps
    dsimp only
    set abc := sort3 q0 q1 q2
    have hord := sort3_spec h01 h02 h12
    have hvals : (abc.1.val, abc.2.1.val, abc.2.2.val) =
        (let (x, y) := if q0.val ≤ q1.val then (q0.val, q1.val) else (q1.val, q0.val)
         if q2.val ≤ x then (q2.val, x, y) else if q2.val ≤ y then (x, q2.val, y) else (x, y, q2.val)) := by
      dsimp only [abc, sort3]
      by_cases h1 : q0.val ≤ q1.val
      · simp only [h1, ↓reduceIte]
        by_cases h2 : q2.val ≤ q0.val <;> simp only [h2, ↓reduceIte]
        by_cases h3 : q2.val ≤ q1.val <;> simp only [h3, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : q2.val ≤ q1.val <;> simp only [h2, ↓reduceIte]
        by_cases h3 : q2.val ≤ q0.val <;> simp only [h3, ↓reduceIte]
    have ha_eq : abc.1.val = (let (x, y) := if q0.val ≤ q1.val then (q0.val, q1.val) else (q1.val, q0.val)
        if q2.val ≤ x then (q2.val, x, y) else if q2.val ≤ y then (x, q2.val, y) else (x, y, q2.val)).1 := congrArg Prod.fst hvals
    have hb_eq : abc.2.1.val = (let (x, y) := if q0.val ≤ q1.val then (q0.val, q1.val) else (q1.val, q0.val)
        if q2.val ≤ x then (q2.val, x, y) else if q2.val ≤ y then (x, q2.val, y) else (x, y, q2.val)).2.1 :=
      congrArg (fun p => p.2.1) hvals
    have hc_eq : abc.2.2.val = (let (x, y) := if q0.val ≤ q1.val then (q0.val, q1.val) else (q1.val, q0.val)
        if q2.val ≤ x then (q2.val, x, y) else if q2.val ≤ y then (x, q2.val, y) else (x, y, q2.val)).2.2 :=
      congrArg (fun p => p.2.2) hvals
    have hab : abc.1.val < abc.2.1.val := hord.1
    have hbc : abc.2.1.val < abc.2.2.val := hord.2.1
    have hpL := adjSwapChain_props n abc.1.val (abc.2.1.val - 1 - abc.1.val) (by have := abc.2.1.isLt; omega)
    have hpR := adjSwapChainRev_props n (abc.2.1.val + 1) (abc.2.2.val - (abc.2.1.val + 1)) (by have := abc.2.2.isLt; omega)
    obtain ⟨hf, hb⟩ := compileSwapPairs_flatMap_eq _
      (fun p hp => by rcases List.mem_append.mp hp with h1 | h2; exact (hpL.2.1 p h1).1; exact (hpR.2.1 p h2).1)
      (fun p hp => by rcases List.mem_append.mp hp with h1 | h2; exact (hpL.2.1 p h1).2; exact (hpR.2.1 p h2).2)
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      gate1DToNats, realGateToNats]
    rw [hf, hb, List.map_append, hchain_map, adjSwapChainRev, List.map_reverse, hchain_map]
    rw [ha_eq, hb_eq, hc_eq]
    simp only [List.flatMap_append, List.cons_append, List.nil_append, List.append_assoc]

lemma realFlatTo1DFlat_eq {m a : ℕ} (o : Fin (m + a)) (rgs : List (RealGate (m + a)))
    (hrgs_pos : 1 ≤ rgs.length) (hn_le : m + a ≤ rgs.length) :
    let gs1D := compile1DCircuit (fun i : Fin rgs.length => rgs[i.val])
    realFlatTo1DFlat ([m, a, o.val, rgs.length] ++ rgs.flatMap realGateToNats) =
      [m, a, o.val, gs1D.length] ++ gs1D.flatMap gate1DToNats := by
  dsimp only
  set gs1D := compile1DCircuit (fun i : Fin rgs.length => rgs[i.val])
  have hn : 0 < m + a := Nat.pos_of_ne_zero (Fin.pos o).ne'
  have hlen4 : ∀ l : List (RealGate (m + a)), (l.flatMap realGateToNats).length = 4 * l.length := by
    intro l; induction l with | nil => simp | cons x tl ih => simp [List.flatMap_cons, realGateToNats_length, ih]; omega
  have hlen5 : ∀ l : List (RealGate (m + a) × Fin (m + a)), (l.flatMap gate1DToNats).length = 5 * l.length := by
    intro l; induction l with | nil => simp | cons x tl ih => simp [List.flatMap_cons, gate1DToNats_length, ih]; omega
  have haux : ∀ l : List (RealGate (m + a)),
      realFlatTo1DFlatAux (m + a) l.length (l.flatMap realGateToNats) =
        some ((l.flatMap compile1DGate).flatMap gate1DToNats, []) := by
    intro l; induction l with
    | nil => rfl
    | cons g tl ih =>
      simp only [List.length_cons, List.flatMap_cons]
      have hcg := compile1DGate_flatMap_eq g
      cases g with
      | H q =>
        simp only [realGateToNats, List.cons_append, List.nil_append, realFlatTo1DFlatAux,
          q.isLt, hn, and_self, ↓reduceIte, ih, Option.map_some, List.flatMap_append]
        rw [hcg]
      | CZ q0 q1 h01 =>
        simp only [realGateToNats, List.cons_append, List.nil_append, realFlatTo1DFlatAux,
          q0.isLt, q1.isLt, hn, and_self, ↓reduceIte, ih, Option.map_some, List.flatMap_append]
        rw [hcg]
      | CCZ q0 q1 q2 h01 h02 h12 =>
        simp only [realGateToNats, List.cons_append, List.nil_append, realFlatTo1DFlatAux,
          q0.isLt, q1.isLt, q2.isLt, and_self, ↓reduceIte, ih, Option.map_some, List.flatMap_append]
        rw [hcg]
  have hgs_eq : gs1D = rgs.flatMap compile1DGate := by
    dsimp only [gs1D, compile1DCircuit]
    have hgen : ∀ l : List (RealGate (m + a)),
        (List.finRange l.length).flatMap (fun i => compile1DGate l[i.val]) = l.flatMap compile1DGate := by
      intro l
      have hmap : l = (List.finRange l.length).map (fun i => l[i.val]) := by
        apply List.ext_getElem (by simp)
        intro i hi _; simp
      conv_rhs => rw [hmap]
      rw [List.flatMap_map]
    exact hgen rgs
  unfold realFlatTo1DFlat
  simp only [List.cons_append, List.nil_append, List.length_cons, hlen4]
  rw [if_pos ⟨hn, o.isLt, hrgs_pos, by omega, by omega⟩, haux rgs]
  dsimp only
  rw [← hgs_eq, hlen5, Nat.mul_div_cancel_left _ (by decide : 0 < 5)]

lemma real1DFlatToSnakeFlat_eq {m a : ℕ} (o : Fin (m + a)) (gs1D : List (RealGate (m + a) × Fin (m + a)))
    (hL : 1 ≤ gs1D.length) (hn_le : m + a ≤ gs1D.length) :
    let n := m + a
    let L₁ := gs1D.length
    let M := n * (L₁ + 1)
    let gates1D : Fin L₁ → RealGate n × Fin n := fun r => gs1D[r.val]
    let anc : List (Fin n) := (List.finRange a).map (Fin.natAdd m)
    let steps := buildSnakeSteps gates1D anc o
    real1DFlatToSnakeFlat ([m, a, o.val, L₁] ++ gs1D.flatMap gate1DToNats) =
      [n, L₁, M, steps.length, (dataIdx (⟨L₁, Nat.lt_succ_self L₁⟩ : Fin (L₁ + 1)) o).val] ++ steps.flatMap snakeStepToNats := by
  dsimp only
  let n := m + a
  let L₁ := gs1D.length
  let M := n * (L₁ + 1)
  let gates1D : Fin L₁ → RealGate n × Fin n := fun r => gs1D[r.val]
  let anc : List (Fin n) := (List.finRange a).map (Fin.natAdd m)
  let steps := buildSnakeSteps gates1D anc o
  have hn : 0 < n := Nat.pos_of_ne_zero (Fin.pos o).ne'
  have ho_lt : o.val < n := o.isLt
  have hlen5 : ∀ l : List (RealGate n × Fin n), (l.flatMap gate1DToNats).length = 5 * l.length := by
    intro l; induction l with | nil => simp | cons x tl ih => simp [List.flatMap_cons, gate1DToNats_length, ih]; omega
  have hanc_iff : ∀ i : Fin n, i ∈ anc ↔ m ≤ i.val := by
    intro i; constructor
    · intro hi; rcases List.mem_map.mp hi with ⟨j, _, rfl⟩; simp [Fin.natAdd]
    · intro hmi; refine List.mem_map.mpr ⟨⟨i.val - m, by have := i.isLt; omega⟩, List.mem_finRange _, ?_⟩
      apply Fin.ext; simp [Fin.natAdd]; omega
  have hrest_get : ∀ (r : Fin L₁) (k : ℕ) (hk : k < 5),
      ((gs1D.flatMap gate1DToNats)[5 * r.val + k]?).getD 0 = (gate1DToNats (gates1D r))[k]'(by rw [gate1DToNats_length]; exact hk) := by
    intro r k hk
    have hr_lt : r.val < L₁ := r.isLt
    have hlen_pre : ((gs1D.take r.val).flatMap gate1DToNats).length = 5 * r.val := by
      rw [hlen5, List.length_take, Nat.min_eq_left (by omega)]
    have hdecomp : gs1D.flatMap gate1DToNats =
        (gs1D.take r.val).flatMap gate1DToNats ++ gate1DToNats (gates1D r) ++ (gs1D.drop (r.val + 1)).flatMap gate1DToNats := by
      have h1 : gs1D = gs1D.take r.val ++ gates1D r :: gs1D.drop (r.val + 1) := by
        conv_lhs => rw [← List.take_append_drop r.val gs1D, List.drop_eq_getElem_cons r.isLt]; rfl
      conv_lhs => rw [h1]
      simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]
    have hlt : 5 * r.val + k < (gs1D.flatMap gate1DToNats).length := by rw [hlen5]; omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    have hget : (gs1D.flatMap gate1DToNats)[5 * r.val + k]'hlt =
        ((gs1D.take r.val).flatMap gate1DToNats ++ gate1DToNats (gates1D r) ++
          (gs1D.drop (r.val + 1)).flatMap gate1DToNats)[5 * r.val + k]'(by rw [← hdecomp]; exact hlt) := by
      simp only [hdecomp]
    rw [hget, List.getElem_append_left (by rw [List.length_append, hlen_pre, gate1DToNats_length]; omega),
      List.getElem_append_right (by rw [hlen_pre]; omega)]
    simp only [hlen_pre, Nat.add_sub_cancel_left]
  -- Match each of the 3 phases!
  have hP0 : ((List.range n).flatMap fun k =>
      let i := n - 1 - k
      if m ≤ i then [0, i, 0, 1, i, 0, 0, 0, 0] else [0, i, 0, 0, 0, 0, 0, 0, 0]) =
      (snakePhase0 n L₁ anc).flatMap snakeStepToNats := by
    unfold snakePhase0
    rw [List.flatMap_map]
    have hrev : (List.finRange n).reverse = (List.range n).attach.map (fun ⟨k, hk⟩ => (⟨n - 1 - k, by have := List.mem_range.mp hk; omega⟩ : Fin n)) := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.getElem_reverse, List.getElem_finRange, List.length_finRange, List.getElem_map,
        List.getElem_attach, List.getElem_range]
      apply Fin.ext; simp
    rw [hrev, List.flatMap_map]
    have hgen : ∀ l : List ℕ, (hl : ∀ k ∈ l, k < n) →
        l.flatMap (fun k => let i := n - 1 - k; if m ≤ i then [0, i, 0, 1, i, 0, 0, 0, 0] else [0, i, 0, 0, 0, 0, 0, 0, 0]) =
        l.attach.flatMap (fun ⟨k, hk⟩ => snakeStepToNats ({
          cell := ((0 : Fin (L₁ + 1)), (⟨n - 1 - k, by have := hl k hk; omega⟩ : Fin n)), slot := 0, gate := .Id,
          jitAnc := if (⟨n - 1 - k, by have := hl k hk; omega⟩ : Fin n) ∈ anc then
            some (dataIdx (0 : Fin (L₁ + 1)) ⟨n - 1 - k, by have := hl k hk; omega⟩) else none } : SnakeStep n L₁)) := by
      intro l hl; induction l with
      | nil => simp
      | cons k tl ih =>
        simp only [List.flatMap_cons, List.attach_cons, List.flatMap_map]
        congr 1
        · have hmem := hanc_iff ⟨n - 1 - k, by have := hl k (List.mem_cons_self ..); omega⟩
          by_cases hmi : m ≤ n - 1 - k
          · rw [if_pos hmi, if_pos (hmem.mpr hmi)]; simp [snakeStepToNats, snakeGateToNats, dataIdx]
          · rw [if_neg hmi, if_neg (mt hmem.mp hmi)]; simp [snakeStepToNats, snakeGateToNats]
        · exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact hgen (List.range n) (fun k hk => List.mem_range.mp hk)
  have hFin : ((List.range (o.val + 1)).flatMap fun k => [L₁, k, 12, 0, 0, 0, 0, 0, 0]) =
      (snakeFinal n L₁ o).flatMap snakeStepToNats := by
    unfold snakeFinal; rw [List.flatMap_map]
    have hfr : List.finRange (o.val + 1) = (List.range (o.val + 1)).attach.map (fun ⟨k, hk⟩ => ⟨k, List.mem_range.mp hk⟩) := by
      apply List.ext_getElem (by simp); intro i hi _; simp
    rw [hfr, List.flatMap_map]
    have hgen : ∀ l : List ℕ, (hl : ∀ k ∈ l, k < o.val + 1) →
        l.flatMap (fun k => [L₁, k, 12, 0, 0, 0, 0, 0, 0]) =
        l.attach.flatMap (fun ⟨k, hk⟩ => snakeStepToNats {
          cell := ((⟨L₁, Nat.lt_succ_self L₁⟩ : Fin (L₁ + 1)), ⟨k, by have := hl k hk; omega⟩), slot := 12, gate := .Id, jitAnc := none }) := by
      intro l hl; induction l with
      | nil => simp
      | cons k tl ih =>
        simp only [List.flatMap_cons, List.attach_cons, List.flatMap_map]
        exact congrArg₂ (· ++ ·) (by simp [snakeStepToNats, snakeGateToNats])
          (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
    exact hgen (List.range (o.val + 1)) (fun k hk => List.mem_range.mp hk)
  have hLayers : ((List.range L₁).flatMap fun r =>
      let rest := gs1D.flatMap gate1DToNats
      let tag := rest[5 * r]?.getD 0
      let q0 := rest[5 * r + 1]?.getD 0
      let q1 := rest[5 * r + 2]?.getD 0
      let q2 := rest[5 * r + 3]?.getD 0
      let col := rest[5 * r + 4]?.getD 0
      ((List.range n).flatMap fun i =>
        if i = col then [r, i, 1, 0, 0, tag + 1, r * n + q0,
          if tag = 0 then 0 else r * n + q1,
          if tag = 2 then r * n + q2 else 0]
        else [r, i, 1, 0, 0, 0, 0, 0, 0]) ++
      ((List.range n).flatMap fun k =>
        let i := n - 1 - k
        let u := r * n + i
        let v := (r + 1) * n + i
        [r, i, 2, 1, v, 0, 0, 0, 0] ++ swapSnakeRecords r i u v)) =
      ((List.finRange L₁).flatMap fun r => snakeForward gates1D r ++ snakeBackward n L₁ r).flatMap snakeStepToNats := by
    rw [list_flatMap_flatMap]
    have hfrL : List.finRange L₁ = (List.range L₁).attach.map (fun ⟨r, hr⟩ => ⟨r, List.mem_range.mp hr⟩) := by
      apply List.ext_getElem (by simp); intro i hi _; simp
    rw [hfrL, List.flatMap_map]
    have hperR : ∀ r : Fin L₁,
        (let rest := gs1D.flatMap gate1DToNats
         let tag := rest[5 * r.val]?.getD 0
         let q0 := rest[5 * r.val + 1]?.getD 0
         let q1 := rest[5 * r.val + 2]?.getD 0
         let q2 := rest[5 * r.val + 3]?.getD 0
         let col := rest[5 * r.val + 4]?.getD 0
         ((List.range n).flatMap fun i =>
           if i = col then [r.val, i, 1, 0, 0, tag + 1, r.val * n + q0,
             if tag = 0 then 0 else r.val * n + q1,
             if tag = 2 then r.val * n + q2 else 0]
           else [r.val, i, 1, 0, 0, 0, 0, 0, 0]) ++
         ((List.range n).flatMap fun k =>
           let i := n - 1 - k
           let u := r.val * n + i
           let v := (r.val + 1) * n + i
           [r.val, i, 2, 1, v, 0, 0, 0, 0] ++ swapSnakeRecords r.val i u v)) =
        (snakeForward gates1D r ++ snakeBackward n L₁ r).flatMap snakeStepToNats := by
      intro r
      dsimp only
      rw [List.flatMap_append]
      congr 1
      · -- Forward pass
        have h0 := hrest_get r 0 (by omega)
        have h1 := hrest_get r 1 (by omega)
        have h2 := hrest_get r 2 (by omega)
        have h3 := hrest_get r 3 (by omega)
        have h4 := hrest_get r 4 (by omega)
        simp only [Nat.add_zero] at h0
        unfold snakeForward; rw [List.flatMap_map]
        have hfrn : List.finRange n = (List.range n).attach.map (fun ⟨i, hi⟩ => ⟨i, List.mem_range.mp hi⟩) := by
          apply List.ext_getElem (by simp); intro j hj _; simp
        rw [hfrn, List.flatMap_map]
        have hgen : ∀ l : List ℕ, (hl : ∀ i ∈ l, i < n) →
            l.flatMap (fun i =>
              let rest := gs1D.flatMap gate1DToNats
              let tag := rest[5 * r.val]?.getD 0
              if i = rest[5 * r.val + 4]?.getD 0 then
                [r.val, i, 1, 0, 0, tag + 1,
                 r.val * n + rest[5 * r.val + 1]?.getD 0,
                 if tag = 0 then 0 else r.val * n + rest[5 * r.val + 2]?.getD 0,
                 if tag = 2 then r.val * n + rest[5 * r.val + 3]?.getD 0 else 0]
              else [r.val, i, 1, 0, 0, 0, 0, 0, 0]) =
            l.attach.flatMap (fun ⟨i, hi⟩ => snakeStepToNats {
              cell := ((⟨r.val, by have := r.isLt; omega⟩ : Fin (L₁ + 1)), ⟨i, hl i hi⟩), slot := 1,
              gate := if (⟨i, hl i hi⟩ : Fin n) = (gates1D r).2 then
                .Real (liftRowGate ⟨r.val, by have := r.isLt; omega⟩ (gates1D r).1) else .Id,
              jitAnc := none }) := by
          intro l hl; induction l with
          | nil => simp
          | cons i tl ih =>
            simp only [List.flatMap_cons, List.attach_cons, List.flatMap_map]
            congr 1
            · rw [h0, h1, h2, h3, h4]
              rcases hgr : gates1D r with ⟨g, c⟩
              have hcol_eq : (gate1DToNats (g, c))[4]'(by rw [gate1DToNats_length]; omega) = c.val := by cases g <;> rfl
              rw [hcol_eq]
              by_cases hic : i = c.val
              · have hfin : (⟨i, hl i (List.mem_cons_self ..)⟩ : Fin n) = c := Fin.ext hic
                rw [if_pos hic, if_pos hfin]
                cases g <;> simp [gate1DToNats, realGateToNats, snakeStepToNats, snakeGateToNats, liftRowGate, dataIdx]
              · have hfin : (⟨i, hl i (List.mem_cons_self ..)⟩ : Fin n) ≠ c := fun h => hic (congrArg Fin.val h)
                rw [if_neg hic, if_neg hfin]
                simp [snakeStepToNats, snakeGateToNats]
            · exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        exact hgen (List.range n) (fun i hi => List.mem_range.mp hi)
      · -- Backward pass
        unfold snakeBackward; rw [list_flatMap_flatMap]
        have hrev : (List.finRange n).reverse = (List.range n).attach.map (fun ⟨k, hk⟩ => (⟨n - 1 - k, by have := List.mem_range.mp hk; omega⟩ : Fin n)) := by
          apply List.ext_getElem (by simp); intro j hj _
          simp only [List.getElem_reverse, List.getElem_finRange, List.length_finRange, List.getElem_map,
            List.getElem_attach, List.getElem_range]
          apply Fin.ext; simp
        rw [hrev, List.flatMap_map]
        have hgen : ∀ l : List ℕ, (hl : ∀ k ∈ l, k < n) →
            l.flatMap (fun k =>
              let i := n - 1 - k
              let u := r.val * n + i
              let v := (r.val + 1) * n + i
              [r.val, i, 2, 1, v, 0, 0, 0, 0] ++ swapSnakeRecords r.val i u v) =
            l.attach.flatMap (fun ⟨k, hk⟩ =>
              let i : Fin n := ⟨n - 1 - k, by have := hl k hk; omega⟩
              let r0 : Fin (L₁ + 1) := ⟨r.val, by have := r.isLt; omega⟩
              let r1 : Fin (L₁ + 1) := ⟨r.val + 1, by have := r.isLt; omega⟩
              let u := dataIdx r0 i
              let v := dataIdx r1 i
              have huv : u ≠ v := fun h => by have := (dataIdx_inj h).1; simp [r0, r1] at this
              let sg := swapGate9 u v huv
              ({ cell := (r0, i), slot := 2, gate := .Id, jitAnc := some v } ::
                (List.finRange 9).map fun m =>
                  { cell := (r0, i), slot := ⟨3 + m.val, by omega⟩,
                    gate := .Real (sg[m.val]'(by simp [sg, swapGate9_length])), jitAnc := none }).flatMap snakeStepToNats) := by
          intro l hl; induction l with
          | nil => simp
          | cons k tl ih =>
            simp only [List.flatMap_cons, List.attach_cons, List.flatMap_map]
            refine congrArg₂ (· ++ ·) ?_ (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
            simp only [List.finRange, List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, swapGate9,
              snakeStepToNats, snakeGateToNats, swapSnakeRecords, dataIdx, Fin.isValue]
            rfl
        exact hgen (List.range n) (fun k hk => List.mem_range.mp hk)
    have hgenL : ∀ l : List ℕ, (hl : ∀ r ∈ l, r < L₁) →
        l.flatMap (fun r =>
          let rest := gs1D.flatMap gate1DToNats
          let tag := rest[5 * r]?.getD 0
          let q0 := rest[5 * r + 1]?.getD 0
          let q1 := rest[5 * r + 2]?.getD 0
          let q2 := rest[5 * r + 3]?.getD 0
          let col := rest[5 * r + 4]?.getD 0
          ((List.range n).flatMap fun i =>
            if i = col then [r, i, 1, 0, 0, tag + 1, r * n + q0,
              if tag = 0 then 0 else r * n + q1,
              if tag = 2 then r * n + q2 else 0]
            else [r, i, 1, 0, 0, 0, 0, 0, 0]) ++
          ((List.range n).flatMap fun k =>
            let i := n - 1 - k
            let u := r * n + i
            let v := (r + 1) * n + i
            [r, i, 2, 1, v, 0, 0, 0, 0] ++ swapSnakeRecords r i u v)) =
        l.attach.flatMap (fun ⟨r, hr⟩ =>
          (snakeForward gates1D ⟨r, hl r hr⟩ ++ snakeBackward n L₁ ⟨r, hl r hr⟩).flatMap snakeStepToNats) := by
      intro l hl; induction l with
      | nil => simp
      | cons r tl ih =>
        simp only [List.flatMap_cons, List.attach_cons, List.flatMap_map]
        exact congrArg₂ (· ++ ·) (hperR ⟨r, hl r (List.mem_cons_self ..)⟩) (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
    exact hgenL (List.range L₁) (fun r hr => List.mem_range.mp hr)
  have hsteps_len : steps.length = n + 11 * n * L₁ + (o.val + 1) := buildSnakeSteps_length gates1D anc o
  unfold real1DFlatToSnakeFlat
  simp only [List.cons_append, List.nil_append, List.length_cons, hlen5]
  rw [if_pos ⟨hn, o.isLt, hL, by omega, by omega⟩]
  rw [hsteps_len]
  dsimp only [steps, buildSnakeSteps]
  rw [List.flatMap_append, List.flatMap_append]
  have hP0' : ((List.range n).flatMap fun k =>
      let i := n - 1 - k
      if m ≤ i then [0, i, 0, 1, i, 0, 0, 0, 0] else [0, i, 0, 0, 0, 0, 0, 0, 0]) =
      (snakePhase0 n L₁ anc).flatMap snakeStepToNats := hP0
  have hLayers' : ((List.range L₁).flatMap fun r =>
      let rest := gs1D.flatMap gate1DToNats
      let tag := rest[5 * r]?.getD 0
      let q0 := rest[5 * r + 1]?.getD 0
      let q1 := rest[5 * r + 2]?.getD 0
      let q2 := rest[5 * r + 3]?.getD 0
      let col := rest[5 * r + 4]?.getD 0
      ((List.range n).flatMap fun i =>
        if i = col then [r, i, 1, 0, 0, tag + 1, r * n + q0,
          if tag = 0 then 0 else r * n + q1,
          if tag = 2 then r * n + q2 else 0]
        else [r, i, 1, 0, 0, 0, 0, 0, 0]) ++
      ((List.range n).flatMap fun k =>
        let i := n - 1 - k
        let u := r * n + i
        let v := (r + 1) * n + i
        [r, i, 2, 1, v, 0, 0, 0, 0] ++ swapSnakeRecords r i u v)) =
      ((List.finRange L₁).flatMap fun r => snakeForward gates1D r ++ snakeBackward n L₁ r).flatMap snakeStepToNats := hLayers
  have hFin' : ((List.range (o.val + 1)).flatMap fun k => [L₁, k, 12, 0, 0, 0, 0, 0, 0]) =
      (snakeFinal n L₁ o).flatMap snakeStepToNats := hFin
  dsimp only [n, L₁, M, gates1D, anc, dataIdx] at hP0' hLayers' hFin' ⊢
  simp only [List.cons_append, List.nil_append] at hLayers'
  simp only [List.append_assoc, hP0', hLayers', hFin']

/-- Helper: `PauliXZTermInt` matching a `PauliXZTerm N` with identical `(qubit, PauliXZ)` ops list! -/
def termMatchesInt {N : ℕ} (ti : PauliXZTermInt) (tr : PauliXZTerm N) : Prop :=
  ti.ops.map (fun p => (p.1, if p.2 then PauliXZ.X else PauliXZ.Z)) =
    tr.ops.map (fun p => (p.1.val, p.2))

lemma termMatchesInt_wf {N : ℕ} {ti : PauliXZTermInt} {tr : PauliXZTerm N}
    (hm : termMatchesInt ti tr) (h6 : tr.ops.length ≤ 6) :
    ti.ops.length ≤ 6 ∧ (ti.ops.map Prod.fst).Nodup ∧ ∀ qp ∈ ti.ops, qp.1 < N := by
  have hlen : ti.ops.length = tr.ops.length := by
    have := congrArg List.length hm; simpa using this
  have hfst : ti.ops.map Prod.fst = tr.ops.map (fun x => x.1.val) := by
    have := congrArg (List.map Prod.fst) hm
    simpa [List.map_map, Function.comp_def] using this
  refine ⟨by omega, ?_, ?_⟩
  · rw [hfst]
    have hcomp : tr.ops.map (fun x => x.1.val) = (tr.ops.map Prod.fst).map Fin.val := by
      rw [List.map_map]; rfl
    rw [hcomp]
    exact List.Nodup.map Fin.val_injective tr.nodup
  · intro qp hqp
    have hmem : qp.1 ∈ tr.ops.map (fun x => x.1.val) := by
      rw [← hfst]; exact List.mem_map.mpr ⟨qp, hqp, rfl⟩
    rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
    rw [← hx]; exact x.1.isLt

lemma termMatchesInt_ops_eq {G : GridPauliInt} (hwf : G.WellFormed)
    (ti : PauliXZTermInt) (hti : ti ∈ G.terms) (tr : PauliXZTerm G.N) (hm : termMatchesInt ti tr) :
    (ti.ops.attach.map fun x : { qp // qp ∈ ti.ops } =>
      ((⟨x.1.1, (hwf.2.2 ti hti).2.2 x.1 x.2⟩ : Fin G.N), if x.1.2 then PauliXZ.X else PauliXZ.Z)) = tr.ops := by
  have hinj : Function.Injective (fun p : Fin G.N × PauliXZ => (p.1.val, p.2)) := by
    intro a b h; simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) h.2
  apply List.map_injective_iff.mpr hinj
  have hl : ((ti.ops.attach.map fun x : { qp // qp ∈ ti.ops } =>
        ((⟨x.1.1, (hwf.2.2 ti hti).2.2 x.1 x.2⟩ : Fin G.N), if x.1.2 then PauliXZ.X else PauliXZ.Z)).map
        fun p => (p.1.val, p.2)) =
      ti.ops.map (fun p => (p.1, if p.2 then PauliXZ.X else PauliXZ.Z)) := by
    apply List.ext_getElem (by simp)
    intro k hk _; simp
  exact hl.trans hm

lemma forall₂_append {α β : Type*} {R : α → β → Prop} {l1 l2 : List α} {r1 r2 : List β}
    (h1 : List.Forall₂ R l1 r1) (h2 : List.Forall₂ R l2 r2) :
    List.Forall₂ R (l1 ++ l2) (r1 ++ r2) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact List.Forall₂.cons ha ih

lemma forall₂_getElem {α β : Type*} {R : α → β → Prop} {l : List α} {r : List β}
    (h : List.Forall₂ R l r) :
    ∀ k (hk1 : k < l.length) (hk2 : k < r.length), R (l[k]'hk1) (r[k]'hk2) := by
  induction h with
  | nil => intro k hk1; simp at hk1
  | cons ha _ ih =>
    intro k hk1 hk2
    cases k with
    | zero => exact ha
    | succ k' => exact ih k' (by simp at hk1; omega) (by simp at hk2; omega)

lemma forall₂_of_getElem {α β : Type*} {R : α → β → Prop} {l : List α} {r : List β}
    (hlen : l.length = r.length)
    (h : ∀ k (hk1 : k < l.length) (hk2 : k < r.length), R (l[k]'hk1) (r[k]'hk2)) :
    List.Forall₂ R l r := by
  induction l generalizing r with
  | nil => cases r with | nil => exact List.Forall₂.nil | cons _ _ => simp at hlen
  | cons a tl ih =>
    cases r with
    | nil => simp at hlen
    | cons b rl =>
      exact List.Forall₂.cons (h 0 (by simp) (by simp))
        (ih (by simp at hlen; omega) (fun k hk1 hk2 => h (k + 1) (by simp; omega) (by simp; omega)))

/-- Recursive L1 coefficient discrepancy between `List PauliXZTermInt` and `PauliXZHam N`. -/
def hamCoeffErr {N : ℕ} : List PauliXZTermInt → PauliXZHam N → ℝ
  | ti :: tis, tr :: trs => |(ti.coeff : ℝ) - tr.coeff| + hamCoeffErr tis trs
  | _, _ => 0

lemma hamCoeffErr_append {N : ℕ} (ti1 ti2 : List PauliXZTermInt) (tr1 tr2 : PauliXZHam N)
    (hlen : ti1.length = tr1.length) :
    hamCoeffErr (ti1 ++ ti2) (tr1 ++ tr2) = hamCoeffErr ti1 tr1 + hamCoeffErr ti2 tr2 := by
  induction ti1 generalizing tr1 with
  | nil => cases tr1 with | nil => simp [hamCoeffErr] | cons _ _ => simp at hlen
  | cons a1 tl1 ih =>
    cases tr1 with
    | nil => simp at hlen
    | cons b1 rl1 =>
      simp only [List.cons_append, hamCoeffErr]
      rw [ih rl1 (by simp at hlen; omega)]; ring

def hamMatchesInt {N : ℕ} (tis : List PauliXZTermInt) (trs : PauliXZHam N) (err : ℝ) : Prop :=
  List.Forall₂ termMatchesInt tis trs ∧ hamCoeffErr tis trs ≤ err

lemma hamMatchesInt_length {N : ℕ} {tis : List PauliXZTermInt} {trs : PauliXZHam N} {err : ℝ}
    (hm : hamMatchesInt tis trs err) : tis.length = trs.length :=
  hm.1.length_eq

lemma hamMatchesInt_nil {N : ℕ} {err : ℝ} (herr : 0 ≤ err) :
    hamMatchesInt ([] : List PauliXZTermInt) ([] : PauliXZHam N) err :=
  ⟨List.Forall₂.nil, by simpa [hamCoeffErr] using herr⟩

lemma hamMatchesInt_cons {N : ℕ} {ti : PauliXZTermInt} {tr : PauliXZTerm N}
    {tis : List PauliXZTermInt} {trs : PauliXZHam N} {e1 e2 : ℝ}
    (ht : termMatchesInt ti tr) (hc : |(ti.coeff : ℝ) - tr.coeff| ≤ e1)
    (hm : hamMatchesInt tis trs e2) :
    hamMatchesInt (ti :: tis) (tr :: trs) (e1 + e2) :=
  ⟨List.Forall₂.cons ht hm.1, by simp only [hamCoeffErr]; linarith [hm.2]⟩

lemma hamMatchesInt_append {N : ℕ} {ti1 ti2 : List PauliXZTermInt} {tr1 tr2 : PauliXZHam N} {e1 e2 : ℝ}
    (h1 : hamMatchesInt ti1 tr1 e1) (h2 : hamMatchesInt ti2 tr2 e2) :
    hamMatchesInt (ti1 ++ ti2) (tr1 ++ tr2) (e1 + e2) := by
  refine ⟨forall₂_append h1.1 h2.1, ?_⟩
  rw [hamCoeffErr_append _ _ _ _ h1.1.length_eq]
  linarith [h1.2, h2.2]

lemma scalePauliHam_append {N : ℕ} (c : ℝ) (H1 H2 : PauliXZHam N) :
    scalePauliHam c (H1 ++ H2) = scalePauliHam c H1 ++ scalePauliHam c H2 :=
  List.map_append ..

lemma scalePauliHam_cons {N : ℕ} (c : ℝ) (t : PauliXZTerm N) (H : PauliXZHam N) :
    scalePauliHam c (t :: H) = { coeff := c * t.coeff, ops := t.ops, nodup := t.nodup } :: scalePauliHam c H :=
  rfl

lemma prependClockPauli_cons {N : ℕ} (q : Fin N) (p : PauliXZ) (t : PauliXZTerm N) (H : PauliXZHam N)
    (hd : ∀ tm ∈ t :: H, q ∉ tm.ops.map Prod.fst) :
    prependClockPauli q p (t :: H) hd =
      ⟨t.coeff, (q, p) :: t.ops, by simp [t.nodup, hd t (List.mem_cons_self ..)]⟩ ::
      prependClockPauli q p H (fun tm htm => hd tm (List.mem_cons_of_mem _ htm)) := by
  unfold prependClockPauli
  simp only [List.attach_cons, List.map_cons, List.map_map]; rfl

lemma hamMatchesInt_mono {N : ℕ} {tis : List PauliXZTermInt} {trs : PauliXZHam N} {e1 e2 : ℝ}
    (hm : hamMatchesInt tis trs e1) (hle : e1 ≤ e2) : hamMatchesInt tis trs e2 :=
  ⟨hm.1, le_trans hm.2 hle⟩

lemma hamMatchesInt_mulClockProj {N : ℕ} (q : Fin N) (bit : Bool)
    (tis : List PauliXZTermInt) (trs : PauliXZHam N) (hd : ∀ t ∈ trs, q ∉ t.ops.map Prod.fst)
    (heven : ∀ t ∈ tis, 2 ∣ t.coeff) {err : ℝ} (hm : hamMatchesInt tis trs err) :
    hamMatchesInt (mulClockProjInt q.val bit tis) (mulClockProj q bit trs hd) err := by
  have hdiv2 : ∀ c : ℤ, 2 ∣ c → ((c / 2 : ℤ) : ℝ) = (1 / 2 : ℝ) * (c : ℝ) := by
    rintro c ⟨k, rfl⟩
    have : 2 * k / 2 = k := Int.mul_ediv_cancel_left k (by decide)
    rw [this]; push_cast; ring
  have h1 : ∀ (l1 : List PauliXZTermInt) (l2 : PauliXZHam N),
      List.Forall₂ termMatchesInt l1 l2 → (∀ t ∈ l1, 2 ∣ t.coeff) →
      List.Forall₂ termMatchesInt (l1.map fun t => ⟨t.coeff / 2, t.ops⟩) (scalePauliHam (1 / 2) l2) ∧
      hamCoeffErr (l1.map fun t => ⟨t.coeff / 2, t.ops⟩) (scalePauliHam (1 / 2) l2) = (1 / 2) * hamCoeffErr l1 l2 := by
    intro l1 l2 hf hev
    induction hf with
    | nil => simp [scalePauliHam, hamCoeffErr]
    | @cons a b l1' l2' hhd _ ih =>
      obtain ⟨ihf, ihe⟩ := ih (fun t ht => hev t (List.mem_cons_of_mem _ ht))
      refine ⟨List.Forall₂.cons hhd ihf, ?_⟩
      simp only [List.map_cons, scalePauliHam, hamCoeffErr] at ihe ⊢
      rw [ihe, hdiv2 _ (hev a (List.mem_cons_self ..)), ← mul_sub, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
  have h2 : ∀ (l1 : List PauliXZTermInt) (l2 : PauliXZHam N) (hd' : ∀ t ∈ l2, q ∉ t.ops.map Prod.fst),
      List.Forall₂ termMatchesInt l1 l2 → (∀ t ∈ l1, 2 ∣ t.coeff) →
      List.Forall₂ termMatchesInt
        (l1.map fun t => ⟨(if bit then -1 else 1) * (t.coeff / 2), (q.val, false) :: t.ops⟩)
        (scalePauliHam (if bit then -(1 / 2) else 1 / 2) (prependClockPauli q PauliXZ.Z l2 hd')) ∧
      hamCoeffErr
        (l1.map fun t => ⟨(if bit then -1 else 1) * (t.coeff / 2), (q.val, false) :: t.ops⟩)
        (scalePauliHam (if bit then -(1 / 2) else 1 / 2) (prependClockPauli q PauliXZ.Z l2 hd')) =
        (1 / 2) * hamCoeffErr l1 l2 := by
    intro l1 l2 hd' hf hev
    induction hf with
    | nil => simp [scalePauliHam, prependClockPauli, hamCoeffErr]
    | @cons a b l1' l2' hhd _ ih =>
      obtain ⟨ihf, ihe⟩ := ih (fun t ht => hd' t (List.mem_cons_of_mem _ ht))
        (fun t ht => hev t (List.mem_cons_of_mem _ ht))
      rw [prependClockPauli_cons]
      have hterm : termMatchesInt ⟨(if bit then -1 else 1) * (a.coeff / 2), (q.val, false) :: a.ops⟩
          ⟨(if bit then -(1 / 2) else 1 / 2) * b.coeff, (q, PauliXZ.Z) :: b.ops,
            by simp [b.nodup, hd' b (List.mem_cons_self ..)]⟩ := by
        unfold termMatchesInt at hhd ⊢
        simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, hhd]
      refine ⟨List.Forall₂.cons hterm ihf, ?_⟩
      simp only [List.map_cons, scalePauliHam, hamCoeffErr] at ihe ⊢
      rw [ihe]
      cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        rw [hdiv2 _ (hev a (List.mem_cons_self ..)), ← mul_sub, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        ring
      · simp only [↓reduceIte, Int.cast_neg, neg_mul, one_mul]
        rw [hdiv2 _ (hev a (List.mem_cons_self ..))]
        have heq : -(1 / 2 * (a.coeff : ℝ)) - -(1 / 2 * b.coeff) =
            -(1 / 2 * ((a.coeff : ℝ) - b.coeff)) := by ring
        rw [heq, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        ring
  obtain ⟨hf1, he1⟩ := h1 tis trs hm.1 heven
  obtain ⟨hf2, he2⟩ := h2 tis trs hd hm.1 heven
  have hm1 : hamMatchesInt _ _ ((1 / 2) * err) := ⟨hf1, by rw [he1]; linarith [hm.2]⟩
  have hm2 : hamMatchesInt _ _ ((1 / 2) * err) := ⟨hf2, by rw [he2]; linarith [hm.2]⟩
  have hcomb := hamMatchesInt_append hm1 hm2
  have hhalf : (1 / 2 : ℝ) * err + (1 / 2 : ℝ) * err = err := by ring
  rw [hhalf] at hcomb
  exact hcomb

lemma pauliXZHamMat_sub_opNormBound {G : GridPauliInt} (hwf : G.WellFormed)
    (H : PauliXZHam G.N) {err : ℝ} (hm : hamMatchesInt G.terms H err) :
    opNormBound (pauliXZHamMat (G.toPauliXZHam hwf) - pauliXZHamMat H) err := by
  have hop_norm : ∀ os : List (Fin G.N × PauliXZ), opNormBound (pauliOpsMat os) 1 := by
    intro os; induction os with
    | nil => simpa [pauliOpsMat] using opNormBound_one (d := 2 ^ G.N)
    | cons p rest ihr =>
      simp only [pauliOpsMat]
      have hp1 : opNormBound (embedOp (singleEmb G.N p.1) (pauliXZMat p.2)) 1 := by
        apply embedOp_opNormBound
        cases p.2 with
        | X => exact opNormBound_invol matX2_isHermitian (by ext r c; fin_cases r <;> fin_cases c <;> simp [pauliXZMat, matX2])
        | Z => exact opNormBound_invol matZ2_isHermitian (by ext r c; fin_cases r <;> fin_cases c <;> simp [pauliXZMat, matZ2])
      simpa using opNormBound_mul hp1 ihr
  have hdiff : ∀ (l1 l2 : PauliXZHam G.N) (l0 : List PauliXZTermInt),
      List.Forall₂ (fun (a : PauliXZTerm G.N) (b : PauliXZTerm G.N) => a.ops = b.ops) l1 l2 →
      List.Forall₂ (fun (a : PauliXZTerm G.N) (c : PauliXZTermInt) => a.coeff = (c.coeff : ℝ)) l1 l0 →
      opNormBound (pauliXZHamMat l1 - pauliXZHamMat l2) (hamCoeffErr l0 l2) := by
    intro l1 l2 l0 hf1 hf2
    induction hf1 generalizing l0 with
    | nil => cases hf2; simp [pauliXZHamMat, hamCoeffErr]; exact opNormBound_zero
    | @cons a1 a2 tl1 tl2 hops _ ih =>
      cases hf2 with
      | @cons _ c0 _ rl0 hc htl2 =>
        have hih := ih rl0 htl2
        have hmat_sub : pauliXZHamMat (a1 :: tl1) - pauliXZHamMat (a2 :: tl2) =
            ((a1.coeff - a2.coeff : ℝ) : ℂ) • pauliOpsMat a1.ops + (pauliXZHamMat tl1 - pauliXZHamMat tl2) := by
          simp only [pauliXZHamMat, List.map_cons, List.sum_cons, PauliXZTerm.toMatrix, ← hops]
          rw [Complex.ofReal_sub, sub_smul]; abel
        have hterm := opNormBound_csmul_real (a1.coeff - a2.coeff) (hop_norm a1.ops)
        simp only [mul_one] at hterm
        rw [hmat_sub, show hamCoeffErr (c0 :: rl0) (a2 :: tl2) = |(c0.coeff : ℝ) - a2.coeff| + hamCoeffErr rl0 tl2 from rfl]
        rw [← hc]
        exact opNormBound_add hterm hih
  have hF_ops : List.Forall₂ (fun (a b : PauliXZTerm G.N) => a.ops = b.ops) (G.toPauliXZHam hwf) H := by
    refine forall₂_of_getElem (by simp [GridPauliInt.toPauliXZHam, hm.1.length_eq]) (fun k hk1 hk2 => ?_)
    have hk' : k < G.terms.length := by simpa [GridPauliInt.toPauliXZHam] using hk1
    simp only [GridPauliInt.toPauliXZHam]
    rw [List.getElem_map, List.getElem_attach]
    exact termMatchesInt_ops_eq hwf _ (List.getElem_mem hk') _ (forall₂_getElem hm.1 k hk' hk2)
  have hF_coeff : List.Forall₂ (fun (a : PauliXZTerm G.N) (c : PauliXZTermInt) => a.coeff = (c.coeff : ℝ))
      (G.toPauliXZHam hwf) G.terms := by
    refine forall₂_of_getElem (by simp [GridPauliInt.toPauliXZHam]) (fun k hk1 hk2 => ?_)
    simp [GridPauliInt.toPauliXZHam]
  exact QMC.Preconditions.BDL.opNormBound_mono (hdiff (G.toPauliXZHam hwf) H G.terms hF_ops hF_coeff) hm.2

lemma hamMatchesInt_ops_transfer {G : GridPauliInt} (hwf : G.WellFormed)
    (H : PauliXZHam G.N) {err : ℝ} (hm : hamMatchesInt G.terms H err) :
    (G.toPauliXZHam hwf).map (fun t => t.ops) = H.map (fun t => t.ops) := by
  apply List.ext_getElem (by simp [GridPauliInt.toPauliXZHam, hm.1.length_eq])
  intro k hk _
  have hk' : k < G.terms.length := by simpa [GridPauliInt.toPauliXZHam] using hk
  simp only [List.getElem_map, GridPauliInt.toPauliXZHam]
  rw [List.getElem_attach]
  exact termMatchesInt_ops_eq hwf _ (List.getElem_mem hk') _
    (forall₂_getElem hm.1 k hk' (by rw [← hm.1.length_eq]; exact hk'))

lemma pauliHamNorm_le_of_hamMatchesInt {G : GridPauliInt} (hwf : G.WellFormed)
    (H : PauliXZHam G.N) {err : ℝ} (hm : hamMatchesInt G.terms H err) :
    pauliHamNorm (G.toPauliXZHam hwf) ≤ pauliHamNorm H + err := by
  have htri : ∀ (l1 : List PauliXZTermInt) (l2 : PauliXZHam G.N),
      l1.length = l2.length →
      (l1.map fun t => |(t.coeff : ℝ)|).sum ≤ pauliHamNorm l2 + hamCoeffErr l1 l2 := by
    intro l1; induction l1 with
    | nil => intro l2 hlen; cases l2 with | nil => simp [pauliHamNorm, hamCoeffErr] | cons _ _ => simp at hlen
    | cons a1 tl1 ih =>
      intro l2 hlen; cases l2 with
      | nil => simp at hlen
      | cons a2 tl2 =>
        have hih := ih tl2 (by simp at hlen; omega)
        unfold pauliHamNorm at hih ⊢
        simp only [List.map_cons, List.sum_cons, hamCoeffErr]
        have habs : |(a1.coeff : ℝ)| ≤ |a2.coeff| + |(a1.coeff : ℝ) - a2.coeff| := by
          have := abs_add_le a2.coeff ((a1.coeff : ℝ) - a2.coeff); simp at this; linarith
        linarith
  have heq : pauliHamNorm (G.toPauliXZHam hwf) = (G.terms.map fun t => |(t.coeff : ℝ)|).sum := by
    unfold pauliHamNorm GridPauliInt.toPauliXZHam
    rw [List.map_map]; simp [Function.comp_def, List.map_attach_eq_pmap]
  rw [heq]
  linarith [htri G.terms H hm.1.length_eq, hm.2]

lemma snake_size_norm_bounds {n L₁ : ℕ} (steps : List (SnakeStep n L₁))
    (out : Fin n) (hT : 1 ≤ steps.length) :
    let M := n * (L₁ + 1)
    let T_s := steps.length
    let H_loc := snakeLocalPauliHam steps hT out
    (clockPenaltyPauli M T_s).length = 4 * (T_s - 1) ∧
    H_loc.length ≤ 44 * T_s + 4 ∧
    (∀ t ∈ clockPenaltyPauli M T_s, t.ops.length ≤ 6) ∧
    (∀ t ∈ H_loc, t.ops.length ≤ 6) ∧
    pauliHamNorm H_loc ≤ 6 * ((T_s : ℝ) + 1) ^ 3 := by
  intro M T_s H_loc
  have hCP_len : (clockPenaltyPauli M T_s).length = 4 * (T_s - 1) := by
    unfold clockPenaltyPauli
    have hgen : ∀ l : List (Fin (T_s - 1)), (l.flatMap fun k =>
        let c0 : Fin (M + T_s) := ⟨M + k.val, by omega⟩
        let c1 : Fin (M + T_s) := ⟨M + k.val + 1, by omega⟩
        have hne : c0 ≠ c1 := fun h => by have := congrArg Fin.val h; simp [c0, c1] at this
        ([⟨1 / 4, [], by simp⟩, ⟨1 / 4, [(c0, PauliXZ.Z)], by simp⟩,
          ⟨-(1 / 4), [(c1, PauliXZ.Z)], by simp⟩,
          ⟨-(1 / 4), [(c0, PauliXZ.Z), (c1, PauliXZ.Z)], by simp [hne]⟩] : PauliXZHam (M + T_s))).length = 4 * l.length := by
      intro l; induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    rw [hgen]; simp
  have hCP_ops : ∀ t ∈ clockPenaltyPauli M T_s, t.ops.length ≤ 6 := by
    intro t ht; rcases List.mem_flatMap.mp ht with ⟨k, _, htk⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htk
    rcases htk with rfl | rfl | rfl | rfl <;> simp
  have hJit_len : ((List.finRange T_s).flatMap fun s =>
      match (steps[s.val]).jitAnc with
      | some q => snakeJitStepPauli M T_s q ⟨s.val, by omega⟩ s.isLt | none => []).length ≤ 8 * T_s := by
    have hgen : ∀ l : List (Fin T_s),
        (l.flatMap fun s => match (steps[s.val]).jitAnc with
          | some q => snakeJitStepPauli M T_s q ⟨s.val, by omega⟩ s.isLt | none => []).length ≤ 8 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons s tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        cases h : (steps[s.val]).jitAnc with
        | none => simp only [List.length_nil, zero_add]; omega
        | some q =>
          have hle := (snakeJitStepPauli_props M T_s q ⟨s.val, by omega⟩ s.isLt).1
          change (snakeJitStepPauli M T_s q ⟨s.val, by omega⟩ s.isLt).length + _ ≤ _; omega
    simpa using hgen (List.finRange T_s)
  have hProp_len : ((List.finRange T_s).flatMap fun t => snakePropStepPauli (steps[t.val]).gate t).length ≤ 36 * T_s := by
    have hgen : ∀ l : List (Fin T_s),
        (l.flatMap fun t => snakePropStepPauli (steps[t.val]).gate t).length ≤ 36 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons t tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have := (snakePropStepPauli_props (steps[t.val]).gate t).1; omega
    simpa using hgen (List.finRange T_s)
  have hLoc_len : H_loc.length ≤ 44 * T_s + 4 := by
    unfold H_loc snakeLocalPauliHam; dsimp only
    rw [List.length_append, List.length_append, show (scalePauliHam _ _).length = _ from List.length_map ..]
    have hOut_l : (snakeOutPauli M T_s hT (dataIdx ⟨L₁, by omega⟩ out)).length = 4 := rfl
    calc _ + _ + _ ≤ 8 * T_s + 36 * T_s + 4 :=
        Nat.add_le_add (Nat.add_le_add hJit_len hProp_len) (le_of_eq hOut_l)
      _ = 44 * T_s + 4 := by ring
  have hLoc_ops : ∀ t ∈ H_loc, t.ops.length ≤ 6 := by
    intro t ht; unfold H_loc snakeLocalPauliHam at ht; dsimp only at ht
    simp only [List.mem_append] at ht
    rcases ht with (h1 | h2) | h3
    · rcases List.mem_flatMap.mp h1 with ⟨s, _, hs⟩
      cases h : (steps[s.val]).jitAnc with
      | none => simp [h] at hs
      | some q => simp only [h] at hs; exact le_trans ((snakeJitStepPauli_props M T_s q ⟨s.val, by omega⟩ s.isLt).2.1 t hs) (by omega)
    · rcases List.mem_map.mp h2 with ⟨t0, ht0, rfl⟩
      rcases List.mem_flatMap.mp ht0 with ⟨idx, _, hidx⟩
      exact (snakePropStepPauli_props (steps[idx.val]).gate idx).2.1 t0 hidx
    · unfold snakeOutPauli at h3; simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl | rfl | rfl <;> simp
  have hLoc_norm : pauliHamNorm H_loc ≤ 6 * ((T_s : ℝ) + 1) ^ 3 := by
    have hJit_n : pauliHamNorm ((List.finRange T_s).flatMap fun s =>
        match (steps[s.val]).jitAnc with
        | some q => snakeJitStepPauli M T_s q ⟨s.val, by omega⟩ s.isLt | none => []) ≤ (T_s : ℝ) := by
      have hgen : ∀ l : List (Fin T_s),
          pauliHamNorm (l.flatMap fun s => match (steps[s.val]).jitAnc with
            | some q => snakeJitStepPauli M T_s q ⟨s.val, by omega⟩ s.isLt | none => []) ≤ (l.length : ℝ) := by
        intro l; induction l with
        | nil => simp [pauliHamNorm]
        | cons s tl ih =>
          rw [List.flatMap_cons, pauliHamNorm_append]
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          cases h : (steps[s.val]).jitAnc with
          | none =>
            have h0 : pauliHamNorm ([] : PauliXZHam (M + T_s)) = 0 := by simp [pauliHamNorm]
            change pauliHamNorm ([] : PauliXZHam (M + T_s)) + _ ≤ _; rw [h0, zero_add]; linarith
          | some q =>
            have h1 := (snakeJitStepPauli_props M T_s q ⟨s.val, by omega⟩ s.isLt).2.2.1
            change pauliHamNorm (snakeJitStepPauli M T_s q ⟨s.val, by omega⟩ s.isLt) + _ ≤ _; rw [h1]; linarith
      simpa using hgen (List.finRange T_s)
    have hProp_n : pauliHamNorm ((List.finRange T_s).flatMap fun t => snakePropStepPauli (steps[t.val]).gate t) ≤ 2 * (T_s : ℝ) := by
      have hgen : ∀ l : List (Fin T_s),
          pauliHamNorm (l.flatMap fun t => snakePropStepPauli (steps[t.val]).gate t) ≤ 2 * (l.length : ℝ) := by
        intro l; induction l with
        | nil => simp [pauliHamNorm]
        | cons t tl ih =>
          rw [List.flatMap_cons, pauliHamNorm_append]
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          have := (snakePropStepPauli_props (steps[t.val]).gate t).2.2.1; linarith
      simpa using hgen (List.finRange T_s)
    have hOut_n : pauliHamNorm (snakeOutPauli M T_s hT (dataIdx ⟨L₁, by omega⟩ out)) = 1 := by
      norm_num [pauliHamNorm, snakeOutPauli]
    unfold H_loc snakeLocalPauliHam; dsimp only
    rw [pauliHamNorm_append, pauliHamNorm_append, pauliHamNorm_scale, hOut_n]
    have hW_pos : (0 : ℝ) ≤ 2 * ((T_s : ℝ) + 1) ^ 2 := by positivity
    rw [abs_of_nonneg hW_pos]
    have hT_nn : (0 : ℝ) ≤ (T_s : ℝ) := Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hProp_n hW_pos
    have hpoly : ∀ x : ℝ, 0 ≤ x → x + 2 * (x + 1) ^ 2 * (2 * x) + 1 ≤ 6 * (x + 1) ^ 3 := fun x hx => by
      nlinarith [sq_nonneg x]
    exact le_trans (add_le_add (add_le_add hJit_n h1) (le_refl 1)) (hpoly (T_s : ℝ) hT_nn)
  exact ⟨hCP_len, hLoc_len, hCP_ops, hLoc_ops, hLoc_norm⟩

set_option maxHeartbeats 400000 in
lemma snake_rad_deg_bounds {n L₁ : ℕ} (hn : 0 < n) (hL : 1 ≤ L₁)
    (gates1D : Fin L₁ → RealGate n × Fin n)
    (h1D : ∀ r : Fin L₁, ∀ q ∈ (gates1D r).1.qubits,
      q.val ≤ (gates1D r).2.val + 1 ∧ (gates1D r).2.val ≤ q.val + 1)
    (anc : List (Fin n)) (out : Fin n)
    (hT : 1 ≤ (buildSnakeSteps gates1D anc out).length) :
    let steps := buildSnakeSteps gates1D anc out
    let M := n * (L₁ + 1)
    let T_s := steps.length
    let H_loc := snakeLocalPauliHam steps hT out
    HasTermRadius (clockPenaltyPauli M T_s) (snakeGridPos hn steps) 22 ∧
    HasTermRadius H_loc (snakeGridPos hn steps) 22 ∧
    (∀ q : Fin (M + T_s), pauliTermDeg (clockPenaltyPauli M T_s) q ≤ 8) ∧
    (∀ q : Fin (M + T_s), pauliTermDeg H_loc q ≤ 5950) := by
  intro steps M T_s H_loc
  classical
  -- Radius & degree bounds via `buildSnakeSteps` geometry!
  have hnd_cs := buildSnakeSteps_unique_cell_slot gates1D anc out
  have ⟨hAdj, hLast⟩ := buildSnakeSteps_consec_adj_and_last hn hL gates1D anc out
  have ⟨hGateLoc, hJitLoc⟩ := buildSnakeSteps_gate_and_jit_local hn gates1D h1D anc out
  have htri_to_rad : ∀ {p q : Point}, triDist p q ≤ 22 →
      |p.1 - q.1| ≤ (22 : ℤ) ∧ |p.2 - q.2| ≤ (22 : ℤ) := by
    intro p q h; unfold triDist at h
    have hx : |q.1 - p.1| ≤ 22 := le_trans (le_max_left _ _) h
    have hy : |q.2 - p.2| ≤ 22 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h
    rw [abs_sub_comm] at hx hy; exact ⟨hx, hy⟩
  have hcell_dist2 : ∀ (c₀ : Fin (L₁ + 1) × Fin n) (q₁ q₂ : Fin (M + T_s)),
      cellAdj (qubitCell hn steps q₁) c₀ → cellAdj (qubitCell hn steps q₂) c₀ →
      |(snakeGridPos hn steps q₁).1 - (snakeGridPos hn steps q₂).1| ≤ (22 : ℤ) ∧
      |(snakeGridPos hn steps q₁).2 - (snakeGridPos hn steps q₂).2| ≤ (22 : ℤ) := by
    intro c₀ q₁ q₂ h1 h2
    refine htri_to_rad (triDist_le_22_of_cell_le_two hn steps ?_ ?_)
    · have a1 := abs_le.mp h1.1; have a2 := abs_le.mp h2.1; rw [abs_le]; constructor <;> omega
    · have a1 := abs_le.mp h1.2; have a2 := abs_le.mp h2.2; rw [abs_le]; constructor <;> omega
  have hqCell_orig : ∀ q : Fin M, qubitCell hn steps (origEmb M T_s q) = dataCell hn q := fun q => by
    unfold qubitCell; dsimp only [M] at q ⊢; simp only [origEmb_val, q.isLt, ↓reduceDIte]
  have hqCell_clk : ∀ (k : ℕ) (hk : k < T_s),
      qubitCell hn steps ⟨M + k, by omega⟩ = (steps[k]'hk).cell := fun k hk => by
    unfold qubitCell
    have hnot : ¬(M + k < n * (L₁ + 1)) := by dsimp only [M]; omega
    simp only [hnot, ↓reduceDIte]
    have hsub : M + k - n * (L₁ + 1) = k := by dsimp only [M]; omega
    simp only [hsub]
  have hCP_rad : HasTermRadius (clockPenaltyPauli M T_s) (snakeGridPos hn steps) 22 := by
    intro term hterm q₁ hq1 q₂ hq2
    rcases List.mem_flatMap.mp hterm with ⟨k, _, htk⟩
    let c0 : Fin (M + T_s) := ⟨M + k.val, by omega⟩
    let c1 : Fin (M + T_s) := ⟨M + k.val + 1, by omega⟩
    have hmem : ∀ q ∈ term.ops.map Prod.fst, q = c0 ∨ q = c1 := by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at htk
      rcases htk with rfl | rfl | rfl | rfl
      · simp at hq
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq; exact Or.inl hq
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq; exact Or.inr hq
      · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq
    have hk_lt : k.val + 1 < T_s := by have := k.isLt; omega
    have hc1_eq : c1 = ⟨M + (k.val + 1), by omega⟩ := Fin.ext (by dsimp only [c1]; omega)
    have hadj_k : cellAdj (qubitCell hn steps c0) (qubitCell hn steps c1) := by
      rw [hqCell_clk k.val (by omega), hc1_eq, hqCell_clk (k.val + 1) hk_lt]; exact hAdj k.val hk_lt
    rcases hmem q₁ hq1 with rfl | rfl <;> rcases hmem q₂ hq2 with rfl | rfl
    · simp
    · exact htri_to_rad (le_trans (triDist_le_14_of_cellAdj hn steps hadj_k) (by omega))
    · exact htri_to_rad (le_trans (triDist_le_14_of_cellAdj hn steps (cellAdj_symm hadj_k)) (by omega))
    · simp
  have hLoc_rad : HasTermRadius H_loc (snakeGridPos hn steps) 22 := by
    intro term hterm q₁ hq1 q₂ hq2
    unfold H_loc snakeLocalPauliHam at hterm; dsimp only at hterm
    simp only [List.mem_append] at hterm
    rcases hterm with (h1 | h2) | h3
    · rcases List.mem_flatMap.mp h1 with ⟨s, _, hs⟩
      cases h : (steps[s.val]).jitAnc with
      | none => simp [h] at hs
      | some q =>
        simp only [h] at hs
        have hsub := (snakeJitStepPauli_props M T_s q ⟨s.val, by omega⟩ s.isLt).2.2.2 term hs
        have hto_s : ∀ q' ∈ term.ops.map Prod.fst, cellAdj (qubitCell hn steps q') (steps[s.val]).cell := by
          intro q' hq'
          rcases hsub q' hq' with rfl | rfl | ⟨h0, rfl⟩
          · rw [hqCell_orig]; exact hJitLoc _ (List.getElem_mem _) q h
          · rw [hqCell_clk s.val s.isLt]; exact cellAdj_refl _
          · have hs0 : 0 < s.val := h0
            have hfin : (⟨M + s.val - 1, by have := s.isLt; omega⟩ : Fin (M + T_s)) = ⟨M + (s.val - 1), by have := s.isLt; omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hfin, hqCell_clk (s.val - 1) (by have := s.isLt; omega)]
            have ha := hAdj (s.val - 1) (by change s.val - 1 + 1 < T_s; have := s.isLt; omega)
            have hidx : s.val - 1 + 1 = s.val := by omega
            simpa only [hidx] using ha
        exact hcell_dist2 (steps[s.val]).cell q₁ q₂ (hto_s q₁ hq1) (hto_s q₂ hq2)
    · rcases List.mem_map.mp h2 with ⟨t0, ht0, rfl⟩
      rcases List.mem_flatMap.mp ht0 with ⟨idx, _, hidx⟩
      have hsub := (snakePropStepPauli_props (steps[idx.val]).gate idx).2.2.2 t0 hidx
      have hto_t : ∀ q' ∈ t0.ops.map Prod.fst, cellAdj (qubitCell hn steps q') (steps[idx.val]).cell := by
        intro q' hq'
        rcases hsub q' hq' with ⟨q, hqg, rfl⟩ | rfl | ⟨h0, rfl⟩ | ⟨h1, rfl⟩
        · rw [hqCell_orig]; exact hGateLoc _ (List.getElem_mem _) q hqg
        · rw [hqCell_clk idx.val idx.isLt]; exact cellAdj_refl _
        · have hfin : (⟨M + idx.val - 1, by omega⟩ : Fin (M + T_s)) = ⟨M + (idx.val - 1), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hfin, hqCell_clk (idx.val - 1) (by omega)]
          have ha := hAdj (idx.val - 1) (by change idx.val - 1 + 1 < T_s; omega)
          have hidx' : idx.val - 1 + 1 = idx.val := by omega
          simpa only [hidx'] using ha
        · have hfin : (⟨M + idx.val + 1, by omega⟩ : Fin (M + T_s)) = ⟨M + (idx.val + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hfin, hqCell_clk (idx.val + 1) h1]; exact cellAdj_symm (hAdj idx.val h1)
      exact hcell_dist2 (steps[idx.val]).cell q₁ q₂ (hto_t q₁ hq1) (hto_t q₂ hq2)
    · unfold snakeOutPauli at h3
      have hne_s : steps ≠ [] := List.ne_nil_of_length_pos (by dsimp only [steps]; omega)
      have hTm1 : T_s - 1 < T_s := by dsimp only [T_s, steps]; omega
      have hlast_c : (steps[T_s - 1]'hTm1).cell = (⟨L₁, by omega⟩, out) := by
        have := hLast hne_s; rwa [List.getLast_eq_getElem] at this
      have hfin_last : (⟨M + T_s - 1, by dsimp only [T_s, steps]; omega⟩ : Fin (M + T_s)) = ⟨M + (T_s - 1), by dsimp only [T_s, steps]; omega⟩ :=
        Fin.ext (by dsimp only [T_s, steps]; omega)
      have hto_out : ∀ q' ∈ term.ops.map Prod.fst, qubitCell hn steps q' = (⟨L₁, by omega⟩, out) := by
        intro q' hq'; simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with rfl | rfl | rfl | rfl
        · simp at hq'
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq'; subst hq'
          rw [hfin_last, hqCell_clk (T_s - 1) hTm1, hlast_c]
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq'; subst hq'
          rw [hqCell_orig, dataCell_dataIdx]
        · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl
          · rw [hfin_last, hqCell_clk (T_s - 1) hTm1, hlast_c]
          · rw [hqCell_orig, dataCell_dataIdx]
      exact hcell_dist2 (⟨L₁, by omega⟩, out) q₁ q₂
        (by rw [hto_out q₁ hq1]; exact cellAdj_refl _) (by rw [hto_out q₂ hq2]; exact cellAdj_refl _)
  have hdeg_flatMap : ∀ {α : Type} (l : List α) (f : α → PauliXZHam (M + T_s)) (q : Fin (M + T_s))
      (B : ℕ) (hlen : ∀ a ∈ l, (f a).length ≤ B),
      pauliTermDeg (l.flatMap f) q ≤ B * (l.countP fun a => decide (∃ t ∈ f a, q ∈ t.ops.map Prod.fst)) := by
    intro α l f q B hlen; induction l with
    | nil => simp [pauliTermDeg]
    | cons a tl ih =>
      rw [List.flatMap_cons, pauliTermDeg_append, List.countP_cons]
      have ihtl := ih (fun x hx => hlen x (List.mem_cons_of_mem _ hx))
      by_cases hex : ∃ t ∈ f a, q ∈ t.ops.map Prod.fst
      · simp only [hex, decide_true, ↓reduceIte]
        have h1 : pauliTermDeg (f a) q ≤ B := le_trans (pauliTermDeg_le_length _ _) (hlen a (List.mem_cons_self ..))
        rw [Nat.mul_add, Nat.mul_one]; omega
      · simp only [hex, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        have h0 : pauliTermDeg (f a) q = 0 := pauliTermDeg_eq_zero _ _ fun t ht hq => hex ⟨t, ht, hq⟩
        omega
  have hcell_count_le : ∀ c₀ : Fin (L₁ + 1) × Fin n,
      ((List.finRange T_s).countP fun s : Fin T_s => decide (cellAdj (steps[s.val]).cell c₀)) ≤ 135 := by
    intro c₀
    let S : Finset (Fin T_s) := Finset.univ.filter fun s : Fin T_s => cellAdj (steps[s.val]).cell c₀
    have hcount_eq : ((List.finRange T_s).countP fun s : Fin T_s => decide (cellAdj (steps[s.val]).cell c₀)) = S.card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange T_s).filter _)]
      congr 1; ext s; simp [S]
    rw [hcount_eq]
    let emb : Fin T_s → ℤ × ℤ × Fin 15 := fun s =>
      (((steps[s.val]).cell.1.val : ℤ) - (c₀.1.val : ℤ), ((steps[s.val]).cell.2.val : ℤ) - (c₀.2.val : ℤ), (steps[s.val]).slot)
    let box : Finset (ℤ × ℤ × Fin 15) := ({-1, 0, 1} : Finset ℤ) ×ˢ (({-1, 0, 1} : Finset ℤ) ×ˢ Finset.univ)
    have hsub : S.image emb ⊆ box := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      have hadj : cellAdj (steps[s.val]).cell c₀ := (Finset.mem_filter.mp hs).2
      have h1 := abs_le.mp hadj.1; have h2 := abs_le.mp hadj.2
      simp only [box, emb, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true]
      exact ⟨by omega, by omega⟩
    have hinj : Set.InjOn emb S := by
      intro s₁ _ s₂ _ heq; simp only [emb, Prod.mk.injEq] at heq
      have hc : (steps[s₁.val]).cell = (steps[s₂.val]).cell := by apply Prod.ext <;> apply Fin.ext <;> omega
      have hp : ((steps.map fun s => (s.cell, s.slot))[s₁.val]'(by simp; exact s₁.isLt)) =
          ((steps.map fun s => (s.cell, s.slot))[s₂.val]'(by simp; exact s₂.isLt)) := by simp [hc, heq.2.2]
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_cs).mp hp)
    calc S.card = (S.image emb).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ box.card := Finset.card_le_card hsub
      _ = 135 := by simp [box]
  have hCP_deg : ∀ q : Fin (M + T_s), pauliTermDeg (clockPenaltyPauli M T_s) q ≤ 8 := by
    intro q; unfold clockPenaltyPauli
    refine le_trans (hdeg_flatMap (List.finRange (T_s - 1)) _ q 4 (fun _ _ => le_refl 4)) ?_
    refine le_trans (Nat.mul_le_mul_left 4 (List.countP_mono_left (q := fun k : Fin (T_s - 1) =>
        decide (M + k.val = q.val ∨ M + k.val + 1 = q.val)) fun k _ hk => ?_)) ?_
    · simp only [decide_eq_true_eq] at hk ⊢; rcases hk with ⟨t, ht, hqt⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · simp at hqt
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hqt; left; exact (congrArg Fin.val hqt).symm
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hqt; right; exact (congrArg Fin.val hqt).symm
      · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hqt
        rcases hqt with rfl | rfl <;> [left; right] <;> rfl
    · have hcnt : ((List.finRange (T_s - 1)).countP fun k : Fin (T_s - 1) =>
          decide (M + k.val = q.val ∨ M + k.val + 1 = q.val)) ≤ 2 := by
        rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        have hsub : ((List.finRange (T_s - 1)).filter fun k : Fin (T_s - 1) =>
            decide (M + k.val = q.val ∨ M + k.val + 1 = q.val)).toFinset.image Fin.val ⊆
            ({q.val - M, q.val - M - 1} : Finset ℕ) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hk
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        calc _ = (((List.finRange (T_s - 1)).filter _).toFinset.image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ ({q.val - M, q.val - M - 1} : Finset ℕ).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      omega
  have hLoc_deg : ∀ q : Fin (M + T_s), pauliTermDeg H_loc q ≤ 5950 := by
    intro q; unfold H_loc snakeLocalPauliHam; dsimp only
    rw [pauliTermDeg_append, pauliTermDeg_append, pauliTermDeg_scale]
    have hOut_d : pauliTermDeg (snakeOutPauli M T_s hT (dataIdx ⟨L₁, by omega⟩ out)) q ≤ 4 :=
      le_trans (pauliTermDeg_le_length _ _) (by rfl)
    have hJit_d : pauliTermDeg ((List.finRange T_s).flatMap fun s =>
        match (steps[s.val]).jitAnc with
        | some q0 => snakeJitStepPauli M T_s q0 ⟨s.val, by omega⟩ s.isLt | none => []) q ≤ 8 * 135 := by
      refine le_trans (hdeg_flatMap (List.finRange T_s) _ q 8 fun s _ => ?_) ?_
      · cases h : (steps[s.val]).jitAnc with
        | none => simp
        | some q0 => exact (snakeJitStepPauli_props M T_s q0 ⟨s.val, by omega⟩ s.isLt).1
      · refine Nat.mul_le_mul_left 8 (le_trans (List.countP_mono_left fun s _ hs => ?_) (hcell_count_le (qubitCell hn steps q)))
        simp only [decide_eq_true_eq] at hs ⊢; rcases hs with ⟨t, ht, hqt⟩
        cases h : (steps[s.val]).jitAnc with
        | none => simp [h] at ht
        | some q0 =>
          simp only [h] at ht
          rcases (snakeJitStepPauli_props M T_s q0 ⟨s.val, by omega⟩ s.isLt).2.2.2 t ht q hqt with hq_eq | hq_eq | ⟨h0, hq_eq⟩
          · rw [hq_eq, hqCell_orig]; exact cellAdj_symm (hJitLoc _ (List.getElem_mem _) q0 h)
          · rw [hq_eq, hqCell_clk s.val s.isLt]; exact cellAdj_refl _
          · have hs0 : 0 < s.val := h0
            have hfin : (⟨M + s.val - 1, by have := s.isLt; omega⟩ : Fin (M + T_s)) = ⟨M + (s.val - 1), by have := s.isLt; omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hq_eq, hfin, hqCell_clk (s.val - 1) (by have := s.isLt; omega)]
            have ha := hAdj (s.val - 1) (by change s.val - 1 + 1 < T_s; have := s.isLt; omega)
            have hidx : s.val - 1 + 1 = s.val := by omega
            exact cellAdj_symm (by simpa only [hidx] using ha)
    have hProp_d : pauliTermDeg ((List.finRange T_s).flatMap fun t => snakePropStepPauli (steps[t.val]).gate t) q ≤ 36 * 135 := by
      refine le_trans (hdeg_flatMap (List.finRange T_s) _ q 36 fun t _ =>
          (snakePropStepPauli_props (steps[t.val]).gate t).1) ?_
      refine Nat.mul_le_mul_left 36 (le_trans (List.countP_mono_left fun t _ ht => ?_) (hcell_count_le (qubitCell hn steps q)))
      simp only [decide_eq_true_eq] at ht ⊢; rcases ht with ⟨tm, htm, hqt⟩
      rcases (snakePropStepPauli_props (steps[t.val]).gate t).2.2.2 tm htm q hqt with ⟨q0, hq0, hq_eq⟩ | hq_eq | ⟨h0, hq_eq⟩ | ⟨h1, hq_eq⟩
      · rw [hq_eq, hqCell_orig]; exact cellAdj_symm (hGateLoc _ (List.getElem_mem _) q0 hq0)
      · rw [hq_eq, hqCell_clk t.val t.isLt]; exact cellAdj_refl _
      · have hfin : (⟨M + t.val - 1, by have := t.isLt; omega⟩ : Fin (M + T_s)) = ⟨M + (t.val - 1), by have := t.isLt; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hq_eq, hfin, hqCell_clk (t.val - 1) (by have := t.isLt; omega)]
        have ha := hAdj (t.val - 1) (by change t.val - 1 + 1 < T_s; have := t.isLt; omega)
        have hidx : t.val - 1 + 1 = t.val := by omega
        exact cellAdj_symm (by simpa only [hidx] using ha)
      · have hfin : (⟨M + t.val + 1, by omega⟩ : Fin (M + T_s)) = ⟨M + (t.val + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hq_eq, hfin, hqCell_clk (t.val + 1) h1]; exact hAdj t.val h1
    calc pauliTermDeg _ q + pauliTermDeg _ q + pauliTermDeg _ q
        ≤ 8 * 135 + 36 * 135 + 4 := Nat.add_le_add (Nat.add_le_add hJit_d hProp_d) hOut_d
      _ ≤ 5950 := by omega
  exact ⟨hCP_rad, hLoc_rad, hCP_deg, hLoc_deg⟩

lemma scalePauliHam_mulClockProj {N : ℕ} (c : ℝ) (q : Fin N) (bit : Bool) (H : PauliXZHam N)
    (hd : ∀ t ∈ H, q ∉ t.ops.map Prod.fst) :
    scalePauliHam c (mulClockProj q bit H hd) =
      mulClockProj q bit (scalePauliHam c H) (fun t ht => by
        rcases List.mem_map.mp ht with ⟨t0, ht0, rfl⟩; exact hd t0 ht0) := by
  unfold mulClockProj scalePauliHam prependClockPauli
  rw [List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
  congr 1
  · apply List.ext_getElem (by simp); intro i hi _
    simp only [List.getElem_map, Function.comp_apply]; congr 1; ring
  · apply List.ext_getElem (by simp); intro i hi _
    simp only [List.getElem_map, List.getElem_attach, Function.comp_apply]; congr 1; ring

lemma hamMatchesInt_scale_mulClockProj {N : ℕ} (c : ℝ) (q : Fin N) (bit : Bool)
    (tis : List PauliXZTermInt) (trs : PauliXZHam N) (hd : ∀ t ∈ trs, q ∉ t.ops.map Prod.fst)
    (heven : ∀ t ∈ tis, 2 ∣ t.coeff) {err : ℝ}
    (hm : hamMatchesInt tis (scalePauliHam c trs) err) :
    hamMatchesInt (mulClockProjInt q.val bit tis) (scalePauliHam c (mulClockProj q bit trs hd)) err := by
  rw [scalePauliHam_mulClockProj]
  exact hamMatchesInt_mulClockProj q bit tis (scalePauliHam c trs)
    (fun t ht => by rcases List.mem_map.mp ht with ⟨t0, ht0, rfl⟩; exact hd t0 ht0) heven hm

lemma snakeFlat_match_clk (Δ_q M T_s : ℕ) :
    hamMatchesInt (clockPenaltyPauliInt Δ_q M T_s)
      (scalePauliHam ((4 * Δ_q : ℕ) : ℝ) (clockPenaltyPauli M T_s)) 0 := by
  have hgen : ∀ l : List (Fin (T_s - 1)),
      hamMatchesInt ((l.map Fin.val).flatMap fun k =>
          [⟨(Δ_q : ℤ), []⟩, ⟨(Δ_q : ℤ), [(M + k, false)]⟩, ⟨-((Δ_q : ℤ)), [(M + k + 1, false)]⟩,
           ⟨-((Δ_q : ℤ)), [(M + k, false), (M + k + 1, false)]⟩])
        (scalePauliHam ((4 * Δ_q : ℕ) : ℝ) (l.flatMap fun k =>
          let c0 : Fin (M + T_s) := ⟨M + k.val, by omega⟩
          let c1 : Fin (M + T_s) := ⟨M + k.val + 1, by omega⟩
          have hne : c0 ≠ c1 := fun h => by have := congrArg Fin.val h; simp [c0, c1] at this
          [⟨1 / 4, [], by simp⟩, ⟨1 / 4, [(c0, PauliXZ.Z)], by simp⟩,
           ⟨-(1 / 4), [(c1, PauliXZ.Z)], by simp⟩,
           ⟨-(1 / 4), [(c0, PauliXZ.Z), (c1, PauliXZ.Z)], by simp [hne]⟩])) 0 := by
    intro l; induction l with
    | nil => exact hamMatchesInt_nil (le_refl 0)
    | cons k tl ih =>
      simp only [List.map_cons, List.flatMap_cons, scalePauliHam_append]
      have h1 : |((Δ_q : ℤ) : ℝ) - ((4 * Δ_q : ℕ) : ℝ) * (1 / 4)| = 0 := by push_cast; ring_nf; simp
      have h2 : |((-(Δ_q : ℤ) : ℤ) : ℝ) - ((4 * Δ_q : ℕ) : ℝ) * -(1 / 4)| = 0 := by push_cast; ring_nf; simp
      have hne_k : (⟨M + k.val, by omega⟩ : Fin (M + T_s)) ≠ ⟨M + k.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hstep : hamMatchesInt
          [⟨(Δ_q : ℤ), []⟩, ⟨(Δ_q : ℤ), [(M + k.val, false)]⟩, ⟨-((Δ_q : ℤ)), [(M + k.val + 1, false)]⟩,
           ⟨-((Δ_q : ℤ)), [(M + k.val, false), (M + k.val + 1, false)]⟩]
          (scalePauliHam ((4 * Δ_q : ℕ) : ℝ)
            ([⟨1 / 4, [], by simp⟩, ⟨1 / 4, [(⟨M + k.val, by omega⟩, PauliXZ.Z)], by simp⟩,
              ⟨-(1 / 4), [(⟨M + k.val + 1, by omega⟩, PauliXZ.Z)], by simp⟩,
              ⟨-(1 / 4), [(⟨M + k.val, by omega⟩, PauliXZ.Z), (⟨M + k.val + 1, by omega⟩, PauliXZ.Z)],
                by
                  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
                    List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, and_true]
                  exact hne_k⟩] : PauliXZHam (M + T_s))) 0 := by
        refine ⟨List.Forall₂.cons rfl (List.Forall₂.cons rfl (List.Forall₂.cons rfl (List.Forall₂.cons rfl List.Forall₂.nil))), ?_⟩
        simp only [scalePauliHam, List.map_cons, List.map_nil, hamCoeffErr, h1, h2]; norm_num
      simpa only [add_zero] using hamMatchesInt_append hstep ih
  have hrange : List.range (T_s - 1) = (List.finRange (T_s - 1)).map Fin.val := by
    apply List.ext_getElem (by simp); intro i hi _; simp
  unfold clockPenaltyPauliInt clockPenaltyPauli
  rw [hrange]; exact hgen (List.finRange (T_s - 1))

lemma snakeFlat_match_jit {n L₁ : ℕ} (P_0 : ℕ) (steps : List (SnakeStep n L₁))
    (rest : List ℕ)
    (hrest_get : ∀ (k : Fin steps.length) (j : ℕ) (hj : j < 9),
      (rest[9 * k.val + j]?).getD 0 = (snakeStepToNats steps[k.val])[j]'(by rw [snakeStepToNats_length]; exact hj)) :
    let M := n * (L₁ + 1)
    let T_s := steps.length
    hamMatchesInt
      ((List.range T_s).flatMap fun s =>
        let hasJit := rest[9 * s + 3]?.getD 0
        let jitQ := rest[9 * s + 4]?.getD 0
        if hasJit = 1 then snakeJitStepPauliInt P_0 M T_s jitQ s else [])
      (scalePauliHam ((16 * P_0 : ℕ) : ℝ)
        ((List.finRange T_s).flatMap fun s =>
          match (steps[s.val]).jitAnc with
          | some q => snakeJitStepPauli M T_s q ⟨s.val, by omega⟩ s.isLt | none => [])) 0 := by
  intro M T_s
  have hper : ∀ s : Fin T_s,
      hamMatchesInt
        (let hasJit := rest[9 * s.val + 3]?.getD 0
         let jitQ := rest[9 * s.val + 4]?.getD 0
         if hasJit = 1 then snakeJitStepPauliInt P_0 M T_s jitQ s.val else [])
        (scalePauliHam ((16 * P_0 : ℕ) : ℝ) (match (steps[s.val]).jitAnc with
          | some q => snakeJitStepPauli M T_s q ⟨s.val, by omega⟩ s.isLt | none => [])) 0 := by
    intro s
    have h3 := hrest_get s 3 (by omega)
    have h4 := hrest_get s 4 (by omega)
    simp only [snakeStepToNats, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at h3 h4
    rw [h3, h4]
    cases hj : (steps[s.val]).jitAnc with
    | none => simp [scalePauliHam]; exact hamMatchesInt_nil (le_refl 0)
    | some q =>
      simp only [Option.isSome_some, ↓reduceIte]
      unfold snakeJitStepPauliInt snakeJitStepPauli; dsimp only
      have h1 : |((8 * (P_0 : ℤ) : ℤ) : ℝ) - ((16 * P_0 : ℕ) : ℝ) * (1 / 2)| = 0 := by push_cast; ring_nf; simp
      have h2 : |((-(8 * (P_0 : ℤ)) : ℤ) : ℝ) - ((16 * P_0 : ℕ) : ℝ) * -(1 / 2)| = 0 := by push_cast; ring_nf; simp
      have hbase_m : hamMatchesInt [⟨8 * (P_0 : ℤ), []⟩, ⟨-(8 * (P_0 : ℤ)), [(q.val, false)]⟩]
          (scalePauliHam ((16 * P_0 : ℕ) : ℝ) [⟨1 / 2, [], by simp⟩, ⟨-(1 / 2), [(origEmb M T_s q, PauliXZ.Z)], by simp⟩]) 0 := by
        refine ⟨List.Forall₂.cons rfl (List.Forall₂.cons rfl List.Forall₂.nil), ?_⟩
        simp only [scalePauliHam, List.map_cons, List.map_nil, hamCoeffErr, h1, h2]; norm_num
      have hbase_ev4 : ∀ t ∈ ([⟨8 * (P_0 : ℤ), []⟩, ⟨-(8 * (P_0 : ℤ)), [(q.val, false)]⟩] : List PauliXZTermInt), 4 ∣ t.coeff := by
        intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact ⟨2 * (P_0 : ℤ), by ring⟩
        · exact ⟨-(2 * (P_0 : ℤ)), by ring⟩
      by_cases h0 : 0 < s.val
      · simp only [h0, ↓reduceIte, ↓reduceDIte]
        have hstep1 := hamMatchesInt_scale_mulClockProj ((16 * P_0 : ℕ) : ℝ) ⟨M + s.val - 1, by omega⟩ true _ _
          (by intro tm htm; simp only [List.mem_cons, List.not_mem_nil, or_false] at htm
              rcases htm with rfl | rfl
              · simp
              · simp only [List.map_cons, List.map_nil, List.mem_singleton, Fin.ext_iff, origEmb_val]; have := q.isLt; omega)
          (fun t ht => by obtain ⟨k, hk⟩ := hbase_ev4 t ht; exact ⟨2 * k, by omega⟩) hbase_m
        have hev1 : ∀ t ∈ mulClockProjInt (M + s.val - 1) true [⟨8 * (P_0 : ℤ), []⟩, ⟨-(8 * (P_0 : ℤ)), [(q.val, false)]⟩], 2 ∣ t.coeff := by
          intro t ht; unfold mulClockProjInt at ht; simp only [List.mem_append, List.mem_map] at ht
          rcases ht with ⟨t0, ht0, rfl⟩ | ⟨t0, ht0, rfl⟩ <;>
          · obtain ⟨k, hk⟩ := hbase_ev4 t0 ht0
            have : t0.coeff / 2 = 2 * k := by rw [hk]; omega
            simp [this]
        exact hamMatchesInt_scale_mulClockProj ((16 * P_0 : ℕ) : ℝ) ⟨M + s.val, by omega⟩ false _ _ _ hev1 hstep1
      · simp only [h0, ↓reduceIte, ↓reduceDIte]
        exact hamMatchesInt_scale_mulClockProj ((16 * P_0 : ℕ) : ℝ) ⟨M + s.val, by omega⟩ false _ _ _
          (fun t ht => by obtain ⟨k, hk⟩ := hbase_ev4 t ht; exact ⟨2 * k, by omega⟩) hbase_m
  have hgen : ∀ l : List (Fin T_s),
      hamMatchesInt ((l.map Fin.val).flatMap fun s =>
          let hasJit := rest[9 * s + 3]?.getD 0
          let jitQ := rest[9 * s + 4]?.getD 0
          if hasJit = 1 then snakeJitStepPauliInt P_0 M T_s jitQ s else [])
        (scalePauliHam ((16 * P_0 : ℕ) : ℝ) (l.flatMap fun s =>
          match (steps[s.val]).jitAnc with
          | some q => snakeJitStepPauli M T_s q ⟨s.val, by omega⟩ s.isLt | none => [])) 0 := by
    intro l; induction l with
    | nil => exact hamMatchesInt_nil (le_refl 0)
    | cons s tl ih =>
      simp only [List.map_cons, List.flatMap_cons, scalePauliHam_append]
      simpa only [add_zero] using hamMatchesInt_append (hper s) ih
  have hrange : List.range T_s = (List.finRange T_s).map Fin.val := by
    apply List.ext_getElem (by simp); intro i hi _; simp
  rw [hrange]; exact hgen (List.finRange T_s)

lemma snakeFlat_match_realGate {M T_s : ℕ} (P_0 a_2 : ℕ)
    (ha2_err : |(a_2 : ℝ) - (P_0 : ℝ) / Real.sqrt 2| ≤ 2) (g : SnakeGate M) :
    hamMatchesInt
      (realGatePauliInt P_0 a_2 ((snakeGateToNats g)[0]?.getD 0) ((snakeGateToNats g)[1]?.getD 0)
        ((snakeGateToNats g)[2]?.getD 0) ((snakeGateToNats g)[3]?.getD 0))
      (scalePauliHam ((16 * P_0 : ℕ) : ℝ) (liftSnakeGatePauli M T_s g)) 64 ∧
    ∀ tm ∈ realGatePauliInt P_0 a_2 ((snakeGateToNats g)[0]?.getD 0) ((snakeGateToNats g)[1]?.getD 0)
      ((snakeGateToNats g)[2]?.getD 0) ((snakeGateToNats g)[3]?.getD 0), 4 ∣ tm.coeff := by
  cases g with
  | Id =>
    refine ⟨⟨List.Forall₂.cons rfl List.Forall₂.nil, ?_⟩, ?_⟩
    · simp [snakeGateToNats, realGatePauliInt, scalePauliHam, liftSnakeGatePauli, SnakeGate.pauliTerms,
        PauliXZTerm.liftOrig, hamCoeffErr]
    · intro tm htm
      simp only [snakeGateToNats, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        realGatePauliInt, List.mem_singleton] at htm; subst htm
      exact ⟨4 * (P_0 : ℤ), by ring⟩
  | Real rg =>
    cases rg with
    | H q =>
      refine ⟨⟨List.Forall₂.cons rfl (List.Forall₂.cons rfl List.Forall₂.nil), ?_⟩, ?_⟩
      · simp only [snakeGateToNats, realGatePauliInt, scalePauliHam, liftSnakeGatePauli,
          SnakeGate.pauliTerms, RealGate.pauliTerms, PauliXZTerm.liftOrig, List.map_cons, List.map_nil, hamCoeffErr,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, add_zero]
        have herr1 : |((16 * (a_2 : ℤ) : ℤ) : ℝ) - ((16 * P_0 : ℕ) : ℝ) * (Real.sqrt 2)⁻¹| ≤ 32 := by
          have : ((16 * (a_2 : ℤ) : ℤ) : ℝ) - ((16 * P_0 : ℕ) : ℝ) * (Real.sqrt 2)⁻¹ =
              16 * ((a_2 : ℝ) - (P_0 : ℝ) / Real.sqrt 2) := by push_cast; rw [div_eq_mul_inv]; ring
          rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; linarith
        linarith
      · intro tm htm
        simp only [snakeGateToNats, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          realGatePauliInt, List.mem_cons, List.not_mem_nil, or_false] at htm
        rcases htm with rfl | rfl <;> exact ⟨4 * (a_2 : ℤ), by ring⟩
    | CZ q0 q1 h01 =>
      refine ⟨⟨List.Forall₂.cons rfl (List.Forall₂.cons rfl (List.Forall₂.cons rfl (List.Forall₂.cons rfl List.Forall₂.nil))), ?_⟩, ?_⟩
      · have h1 : |((8 * (P_0 : ℤ) : ℤ) : ℝ) - ((16 * P_0 : ℕ) : ℝ) * (1 / 2)| = 0 := by push_cast; ring_nf; simp
        have h2 : |((-(8 * (P_0 : ℤ)) : ℤ) : ℝ) - ((16 * P_0 : ℕ) : ℝ) * -(1 / 2)| = 0 := by push_cast; ring_nf; simp
        simp only [snakeGateToNats, realGatePauliInt, scalePauliHam, liftSnakeGatePauli,
          SnakeGate.pauliTerms, RealGate.pauliTerms, PauliXZTerm.liftOrig, List.map_cons, List.map_nil, hamCoeffErr,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, h1, h2]
        norm_num
      · intro tm htm
        simp only [snakeGateToNats, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          realGatePauliInt, List.mem_cons, List.not_mem_nil, or_false] at htm
        rcases htm with rfl | rfl | rfl | rfl
        · exact ⟨2 * (P_0 : ℤ), by ring⟩
        · exact ⟨2 * (P_0 : ℤ), by ring⟩
        · exact ⟨2 * (P_0 : ℤ), by ring⟩
        · exact ⟨-(2 * (P_0 : ℤ)), by ring⟩
    | CCZ q0 q1 q2 h01 h02 h12 =>
      refine ⟨⟨List.Forall₂.cons rfl (List.Forall₂.cons rfl (List.Forall₂.cons rfl (List.Forall₂.cons rfl
          (List.Forall₂.cons rfl (List.Forall₂.cons rfl (List.Forall₂.cons rfl (List.Forall₂.cons rfl List.Forall₂.nil))))))), ?_⟩, ?_⟩
      · have h1 : |((12 * (P_0 : ℤ) : ℤ) : ℝ) - ((16 * P_0 : ℕ) : ℝ) * (3 / 4)| = 0 := by push_cast; ring_nf; simp
        have h2 : |((4 * (P_0 : ℤ) : ℤ) : ℝ) - ((16 * P_0 : ℕ) : ℝ) * (1 / 4)| = 0 := by push_cast; ring_nf; simp
        have h3 : |((-(4 * (P_0 : ℤ)) : ℤ) : ℝ) - ((16 * P_0 : ℕ) : ℝ) * -(1 / 4)| = 0 := by push_cast; ring_nf; simp
        simp only [snakeGateToNats, realGatePauliInt, scalePauliHam, liftSnakeGatePauli,
          SnakeGate.pauliTerms, RealGate.pauliTerms, PauliXZTerm.liftOrig, List.map_cons, List.map_nil, hamCoeffErr,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, h1, h2, h3]
        norm_num
      · intro tm htm
        simp only [snakeGateToNats, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          realGatePauliInt, List.mem_cons, List.not_mem_nil, or_false] at htm
        rcases htm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨3 * (P_0 : ℤ), by ring⟩
        · exact ⟨(P_0 : ℤ), by ring⟩
        · exact ⟨(P_0 : ℤ), by ring⟩
        · exact ⟨(P_0 : ℤ), by ring⟩
        · exact ⟨-(P_0 : ℤ), by ring⟩
        · exact ⟨-(P_0 : ℤ), by ring⟩
        · exact ⟨-(P_0 : ℤ), by ring⟩
        · exact ⟨(P_0 : ℤ), by ring⟩

lemma snakeFlat_match_prop {n L₁ : ℕ} (P_0 a_2 : ℕ)
    (ha2_err : |(a_2 : ℝ) - (P_0 : ℝ) / Real.sqrt 2| ≤ 2)
    (steps : List (SnakeStep n L₁)) (rest : List ℕ)
    (hrest_get : ∀ (k : Fin steps.length) (j : ℕ) (hj : j < 9),
      (rest[9 * k.val + j]?).getD 0 = (snakeStepToNats steps[k.val])[j]'(by rw [snakeStepToNats_length]; exact hj)) :
    let M := n * (L₁ + 1)
    let T_s := steps.length
    hamMatchesInt
      ((List.range T_s).flatMap fun t =>
        snakePropStepPauliInt P_0 a_2 M T_s t
          (rest[9 * t + 5]?.getD 0) (rest[9 * t + 6]?.getD 0)
          (rest[9 * t + 7]?.getD 0) (rest[9 * t + 8]?.getD 0))
      (scalePauliHam ((16 * P_0 : ℕ) : ℝ)
        (scalePauliHam (2 * ((T_s : ℝ) + 1) ^ 2)
          ((List.finRange T_s).flatMap fun t => snakePropStepPauli (steps[t.val]).gate t)))
      (64 * (T_s : ℝ) * ((T_s : ℝ) + 1) ^ 2) := by
  intro M T_s
  have hper : ∀ t : Fin T_s,
      hamMatchesInt
        (snakePropStepPauliInt P_0 a_2 M T_s t.val
          (rest[9 * t.val + 5]?.getD 0) (rest[9 * t.val + 6]?.getD 0)
          (rest[9 * t.val + 7]?.getD 0) (rest[9 * t.val + 8]?.getD 0))
        (scalePauliHam (((16 * P_0 : ℕ) : ℝ) * (2 * ((T_s : ℝ) + 1) ^ 2))
          (snakePropStepPauli (steps[t.val]).gate t))
        (64 * ((T_s : ℝ) + 1) ^ 2) := by
    intro t
    have h5 := hrest_get t 5 (by omega)
    have h6 := hrest_get t 6 (by omega)
    have h7 := hrest_get t 7 (by omega)
    have h8 := hrest_get t 8 (by omega)
    simp only [snakeStepToNats, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at h5 h6 h7 h8
    rw [h5, h6, h7, h8]
    set W : ℤ := ((T_s + 1 : ℕ) : ℤ) ^ 2
    have hWR : (W : ℝ) = ((T_s : ℝ) + 1) ^ 2 := by dsimp only [W]; push_cast; rfl
    set g := (steps[t.val]).gate
    have hgetD_eq : ∀ k (hk : k < 4), (snakeGateToNats g)[k]?.getD 0 =
        (snakeGateToNats g)[k]'(by cases g with | Id => simp [snakeGateToNats]; omega | Real rg => cases rg <;> (simp [snakeGateToNats]; omega)) := by
      intro k hk
      match k, hk with
      | 0, _ => cases g with | Id => rfl | Real rg => cases rg <;> rfl
      | 1, _ => cases g with | Id => rfl | Real rg => cases rg <;> rfl
      | 2, _ => cases g with | Id => rfl | Real rg => cases rg <;> rfl
      | 3, _ => cases g with | Id => rfl | Real rg => cases rg <;> rfl
      | _ + 4, h => omega
    obtain ⟨hg_m, hg_ev4⟩ := snakeFlat_match_realGate (M := M) (T_s := T_s) P_0 a_2 ha2_err g
    simp only [hgetD_eq 0 (by omega), hgetD_eq 1 (by omega), hgetD_eq 2 (by omega), hgetD_eq 3 (by omega)] at hg_m hg_ev4
    set gt := realGatePauliInt P_0 a_2
      ((snakeGateToNats g)[0]'(by cases g with | Id => simp [snakeGateToNats] | Real rg => cases rg <;> simp [snakeGateToNats]))
      ((snakeGateToNats g)[1]'(by cases g with | Id => simp [snakeGateToNats] | Real rg => cases rg <;> simp [snakeGateToNats]))
      ((snakeGateToNats g)[2]'(by cases g with | Id => simp [snakeGateToNats] | Real rg => cases rg <;> simp [snakeGateToNats]))
      ((snakeGateToNats g)[3]'(by cases g with | Id => simp [snakeGateToNats] | Real rg => cases rg <;> simp [snakeGateToNats]))
    have htl_lift : ∀ (l1 : List PauliXZTermInt) (l2 : PauliXZHam (M + T_s))
        (hd' : ∀ tm ∈ l2, (⟨M + t.val, by omega⟩ : Fin (M + T_s)) ∉ tm.ops.map Prod.fst),
        List.Forall₂ termMatchesInt l1 (scalePauliHam ((16 * P_0 : ℕ) : ℝ) l2) →
        List.Forall₂ termMatchesInt
          (l1.map fun tm => ⟨-(tm.coeff * W), (M + t.val, true) :: tm.ops⟩)
          (scalePauliHam (((16 * P_0 : ℕ) : ℝ) * (2 * ((T_s : ℝ) + 1) ^ 2))
            (scalePauliHam (-(1 / 2)) (prependClockPauli ⟨M + t.val, by omega⟩ PauliXZ.X l2 hd'))) ∧
        hamCoeffErr
          (l1.map fun tm => ⟨-(tm.coeff * W), (M + t.val, true) :: tm.ops⟩)
          (scalePauliHam (((16 * P_0 : ℕ) : ℝ) * (2 * ((T_s : ℝ) + 1) ^ 2))
            (scalePauliHam (-(1 / 2)) (prependClockPauli ⟨M + t.val, by omega⟩ PauliXZ.X l2 hd'))) =
          ((T_s : ℝ) + 1) ^ 2 * hamCoeffErr l1 (scalePauliHam ((16 * P_0 : ℕ) : ℝ) l2) := by
      intro l1 l2 hd' hf
      induction l1 generalizing l2 with
      | nil =>
        cases l2 with
        | nil => simp [scalePauliHam, prependClockPauli, hamCoeffErr]
        | cons _ _ => simp [scalePauliHam] at hf
      | cons a1 tl1 ih =>
        cases l2 with
        | nil => simp [scalePauliHam] at hf
        | cons b1 rl2 =>
          simp only [scalePauliHam, List.map_cons] at hf
          cases hf with
          | cons hhd htl =>
            obtain ⟨ihf, ihe⟩ := ih rl2 (fun tm htm => hd' tm (List.mem_cons_of_mem _ htm)) htl
            rw [prependClockPauli_cons]
            have hterm : termMatchesInt ⟨-(a1.coeff * W), (M + t.val, true) :: a1.ops⟩
                ⟨((16 * P_0 : ℕ) : ℝ) * (2 * ((T_s : ℝ) + 1) ^ 2) * (-(1 / 2) * b1.coeff),
                  (⟨M + t.val, by omega⟩, PauliXZ.X) :: b1.ops,
                  by simp [b1.nodup, hd' b1 (List.mem_cons_self ..)]⟩ := by
              unfold termMatchesInt at hhd ⊢
              simp only [List.map_cons, ↓reduceIte, hhd]
            refine ⟨List.Forall₂.cons hterm ihf, ?_⟩
            simp only [List.map_cons, scalePauliHam_cons, hamCoeffErr] at ihe ⊢
            rw [ihe, Int.cast_neg, Int.cast_mul, hWR]
            have heq : -((a1.coeff : ℝ) * ((T_s : ℝ) + 1) ^ 2) -
                ((16 * P_0 : ℕ) : ℝ) * (2 * ((T_s : ℝ) + 1) ^ 2) * (-(1 / 2) * b1.coeff) =
                -(((T_s : ℝ) + 1) ^ 2 * ((a1.coeff : ℝ) - ((16 * P_0 : ℕ) : ℝ) * b1.coeff)) := by ring
            rw [heq, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _)]; ring
    obtain ⟨htl_f, htl_e⟩ := htl_lift gt (liftSnakeGatePauli M T_s g)
      (liftSnakeGatePauli_disjoint M T_s g ⟨M + t.val, by omega⟩ (by simp)) hg_m.1
    have hbase_m : hamMatchesInt
        ((⟨16 * (P_0 : ℤ) * W, []⟩ : PauliXZTermInt) :: gt.map fun tm => ⟨-(tm.coeff * W), (M + t.val, true) :: tm.ops⟩)
        (scalePauliHam (((16 * P_0 : ℕ) : ℝ) * (2 * ((T_s : ℝ) + 1) ^ 2))
          (⟨1 / 2, [], by simp⟩ :: scalePauliHam (-(1 / 2))
            (prependClockPauli ⟨M + t.val, by omega⟩ PauliXZ.X (liftSnakeGatePauli M T_s g)
              (liftSnakeGatePauli_disjoint M T_s g ⟨M + t.val, by omega⟩ (by simp)))))
        (64 * ((T_s : ℝ) + 1) ^ 2) := by
      have hhd_c : |((16 * (P_0 : ℤ) * W : ℤ) : ℝ) - ((16 * P_0 : ℕ) : ℝ) * (2 * ((T_s : ℝ) + 1) ^ 2) * (1 / 2)| = 0 := by
        simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hWR]; push_cast; ring_nf; simp
      refine ⟨List.Forall₂.cons rfl htl_f, ?_⟩
      rw [scalePauliHam_cons]
      simp only [hamCoeffErr, hhd_c, zero_add, htl_e]
      have hnn : (0 : ℝ) ≤ ((T_s : ℝ) + 1) ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hg_m.2 hnn]
    have hbase_ev4 : ∀ tm ∈ ((⟨16 * (P_0 : ℤ) * W, []⟩ : PauliXZTermInt) :: gt.map fun tm => ⟨-(tm.coeff * W), (M + t.val, true) :: tm.ops⟩),
        4 ∣ tm.coeff := by
      intro tm htm; simp only [List.mem_cons, List.mem_map] at htm
      rcases htm with rfl | ⟨t0, ht0, rfl⟩
      · exact ⟨4 * (P_0 : ℤ) * W, by ring⟩
      · obtain ⟨k, hk⟩ := hg_ev4 t0 ht0; exact ⟨-(k * W), by rw [hk]; ring⟩
    unfold snakePropStepPauliInt snakePropStepPauli; dsimp only
    have hstep1 : hamMatchesInt
        (if 0 < t.val then mulClockProjInt (M + t.val - 1) true
          ((⟨16 * (P_0 : ℤ) * W, []⟩ : PauliXZTermInt) :: gt.map fun tm => ⟨-(tm.coeff * W), (M + t.val, true) :: tm.ops⟩)
         else ((⟨16 * (P_0 : ℤ) * W, []⟩ : PauliXZTermInt) :: gt.map fun tm => ⟨-(tm.coeff * W), (M + t.val, true) :: tm.ops⟩))
        (scalePauliHam (((16 * P_0 : ℕ) : ℝ) * (2 * ((T_s : ℝ) + 1) ^ 2))
          (if h0 : 0 < t.val then
            mulClockProj ⟨M + t.val - 1, by omega⟩ true
              (⟨1 / 2, [], by simp⟩ :: scalePauliHam (-(1 / 2))
                (prependClockPauli ⟨M + t.val, by omega⟩ PauliXZ.X (liftSnakeGatePauli M T_s g)
                  (liftSnakeGatePauli_disjoint M T_s g ⟨M + t.val, by omega⟩ (by simp))))
              (by
                intro tm htm; simp only [List.mem_cons, scalePauliHam, prependClockPauli, List.mem_map, List.mem_attach, true_and] at htm
                rcases htm with rfl | ⟨t1, ⟨⟨t0, ht0⟩, rfl⟩, rfl⟩
                · simp
                · simp only [List.map_cons, List.mem_cons, not_or]
                  exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
                    liftSnakeGatePauli_disjoint M T_s g ⟨M + t.val - 1, by omega⟩ (by dsimp; omega) t0 ht0⟩)
           else (⟨1 / 2, [], by simp⟩ :: scalePauliHam (-(1 / 2))
                (prependClockPauli ⟨M + t.val, by omega⟩ PauliXZ.X (liftSnakeGatePauli M T_s g)
                  (liftSnakeGatePauli_disjoint M T_s g ⟨M + t.val, by omega⟩ (by simp))))))
        (64 * ((T_s : ℝ) + 1) ^ 2) := by
      by_cases h0 : 0 < t.val
      · simp only [h0, ↓reduceIte, ↓reduceDIte]
        exact hamMatchesInt_scale_mulClockProj (((16 * P_0 : ℕ) : ℝ) * (2 * ((T_s : ℝ) + 1) ^ 2))
          ⟨M + t.val - 1, by omega⟩ true _ _ _
          (fun tm htm => by obtain ⟨k, hk⟩ := hbase_ev4 tm htm; exact ⟨2 * k, by omega⟩) hbase_m
      · simp only [h0, ↓reduceIte, ↓reduceDIte]; exact hbase_m
    have hev1 : ∀ tm ∈ (if 0 < t.val then mulClockProjInt (M + t.val - 1) true
          ((⟨16 * (P_0 : ℤ) * W, []⟩ : PauliXZTermInt) :: gt.map fun tm => ⟨-(tm.coeff * W), (M + t.val, true) :: tm.ops⟩)
         else ((⟨16 * (P_0 : ℤ) * W, []⟩ : PauliXZTermInt) :: gt.map fun tm => ⟨-(tm.coeff * W), (M + t.val, true) :: tm.ops⟩)), 2 ∣ tm.coeff := by
      intro tm htm; by_cases h0 : 0 < t.val
      · simp only [h0, ↓reduceIte] at htm
        unfold mulClockProjInt at htm; simp only [List.mem_append, List.mem_map] at htm
        rcases htm with ⟨t0, ht0, rfl⟩ | ⟨t0, ht0, rfl⟩ <;>
        · obtain ⟨k, hk⟩ := hbase_ev4 t0 ht0
          have : t0.coeff / 2 = 2 * k := by rw [hk]; omega
          simp [this]
      · simp only [h0, ↓reduceIte] at htm
        obtain ⟨k, hk⟩ := hbase_ev4 tm htm; exact ⟨2 * k, by omega⟩
    by_cases h1 : t.val + 1 < T_s
    · simp only [h1, ↓reduceIte, ↓reduceDIte]
      exact hamMatchesInt_scale_mulClockProj (((16 * P_0 : ℕ) : ℝ) * (2 * ((T_s : ℝ) + 1) ^ 2))
        ⟨M + t.val + 1, by omega⟩ false _ _ _ hev1 hstep1
    · simp only [h1, ↓reduceIte, ↓reduceDIte]; exact hstep1
  have hscale_comp : ∀ (c1 c2 : ℝ) (H : PauliXZHam (M + T_s)),
      scalePauliHam c1 (scalePauliHam c2 H) = scalePauliHam (c1 * c2) H := by
    intro c1 c2 H; unfold scalePauliHam; rw [List.map_map]; congr 1; funext t; simp [mul_assoc]
  rw [hscale_comp]
  have hgen : ∀ l : List (Fin T_s),
      hamMatchesInt ((l.map Fin.val).flatMap fun t =>
          snakePropStepPauliInt P_0 a_2 M T_s t
            (rest[9 * t + 5]?.getD 0) (rest[9 * t + 6]?.getD 0)
            (rest[9 * t + 7]?.getD 0) (rest[9 * t + 8]?.getD 0))
        (scalePauliHam (((16 * P_0 : ℕ) : ℝ) * (2 * ((T_s : ℝ) + 1) ^ 2))
          (l.flatMap fun t => snakePropStepPauli (steps[t.val]).gate t))
        (64 * (l.length : ℝ) * ((T_s : ℝ) + 1) ^ 2) := by
    intro l; induction l with
    | nil => exact hamMatchesInt_nil (by positivity)
    | cons t tl ih =>
      simp only [List.map_cons, List.flatMap_cons, scalePauliHam_append, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hcomb := hamMatchesInt_append (hper t) ih
      have heq : 64 * ((T_s : ℝ) + 1) ^ 2 + 64 * (tl.length : ℝ) * ((T_s : ℝ) + 1) ^ 2 =
          64 * ((tl.length : ℝ) + 1) * ((T_s : ℝ) + 1) ^ 2 := by ring
      rwa [heq] at hcomb
  have hrange : List.range T_s = (List.finRange T_s).map Fin.val := by
    apply List.ext_getElem (by simp); intro i hi _; simp
  rw [hrange]
  simpa only [List.length_finRange] using hgen (List.finRange T_s)

lemma snakeFlat_match_out (P_0 M T_s : ℕ) (hT : 1 ≤ T_s) (q_out : Fin M) :
    hamMatchesInt (snakeOutPauliInt P_0 M T_s q_out.val)
      (scalePauliHam ((16 * P_0 : ℕ) : ℝ) (snakeOutPauli M T_s hT q_out)) 0 := by
  have h1 : |((4 * (P_0 : ℤ) : ℤ) : ℝ) - ((16 * P_0 : ℕ) : ℝ) * (1 / 4)| = 0 := by push_cast; ring_nf; simp
  have h2 : |((-(4 * (P_0 : ℤ)) : ℤ) : ℝ) - ((16 * P_0 : ℕ) : ℝ) * -(1 / 4)| = 0 := by push_cast; ring_nf; simp
  unfold snakeOutPauliInt snakeOutPauli scalePauliHam
  refine ⟨List.Forall₂.cons rfl (List.Forall₂.cons rfl (List.Forall₂.cons rfl (List.Forall₂.cons rfl List.Forall₂.nil))), ?_⟩
  simp only [List.map_cons, List.map_nil, hamCoeffErr, h1, h2]; norm_num

/-- Standalone opaque BDL + scaling lemma for Stage 1 (avoids unfolding `stage1P0` / `stage1DeltaQ`). -/
lemma stage1_bdl_and_scale (M T_s P0_val Δq_val K_val : ℕ)
    (H_loc : PauliXZHam (M + T_s))
    (hP0_pos : 0 < P0_val)
    (hLoc_norm : pauliHamNorm H_loc ≤ 6 * ((T_s : ℝ) + 1) ^ 3)
    (hK_ge : ((16 * P0_val : ℕ) : ℝ) * (6 * ((T_s : ℝ) + 1) ^ 3) ≤ (K_val : ℝ))
    (hΔ_nat : 36 * K_val ^ 2 + 10 * K_val + 2 ≤ 4 * Δq_val) :
    |QMC.Reduction.groundEnergy
        (pauliXZHamMat (scalePauliHam ((4 * Δq_val : ℕ) : ℝ) (clockPenaltyPauli M T_s) ++
          scalePauliHam ((16 * P0_val : ℕ) : ℝ) H_loc)) -
      (16 * (P0_val : ℝ)) *
        QMC.Reduction.groundEnergy ((clockEnc M T_s)ᴴ * pauliXZHamMat H_loc * clockEnc M T_s)| ≤ 1 := by
  let V_int := pauliXZHamMat (scalePauliHam ((16 * P0_val : ℕ) : ℝ) H_loc)
  have hK_nn : (0 : ℝ) ≤ (K_val : ℝ) := Nat.cast_nonneg _
  have hVint_norm : opNormBound V_int (K_val : ℝ) := by
    have h0 := pauliXZHamMat_opNormBound (scalePauliHam ((16 * P0_val : ℕ) : ℝ) H_loc)
    have hpn : pauliHamNorm (scalePauliHam ((16 * P0_val : ℕ) : ℝ) H_loc) ≤ (K_val : ℝ) := by
      rw [pauliHamNorm_scale, abs_of_nonneg (Nat.cast_nonneg _)]
      have hP_nn : (0 : ℝ) ≤ ((16 * P0_val : ℕ) : ℝ) := Nat.cast_nonneg _
      exact le_trans (mul_le_mul_of_nonneg_left hLoc_norm hP_nn) hK_ge
    exact QMC.Preconditions.BDL.opNormBound_mono h0 hpn
  have hΔ_ge : 36 * (K_val : ℝ) ^ 2 + 10 * (K_val : ℝ) + 2 ≤ ((4 * Δq_val : ℕ) : ℝ) := by exact_mod_cast hΔ_nat
  have hΔ_pos : (0 : ℝ) < ((4 * Δq_val : ℕ) : ℝ) := by nlinarith only [hΔ_ge, hK_nn]
  let H0 := (((4 * Δq_val : ℕ) : ℝ) : ℂ) • pauliXZHamMat (clockPenaltyPauli M T_s)
  have hH6_eq : pauliXZHamMat (scalePauliHam ((4 * Δq_val : ℕ) : ℝ) (clockPenaltyPauli M T_s) ++
      scalePauliHam ((16 * P0_val : ℕ) : ℝ) H_loc) = H0 + V_int := by
    rw [pauliXZHamMat, List.map_append, List.sum_append]
    change pauliXZHamMat (scalePauliHam _ _) + V_int = H0 + V_int
    rw [scalePauliHam_mat]
  have hH0_herm : H0.IsHermitian := isHermitian_real_smul (pauliXZHamMat_isHermitian _) _
  have hH0_P : (clockEnc M T_s * (clockEnc M T_s)ᴴ) * H0 = 0 := by
    dsimp only [H0]; rw [Matrix.mul_smul, (clockPenalty_ground_and_gap M T_s).1, smul_zero]
  have hH0_gap : ∀ w : Fin (2 ^ (M + T_s)) → ℂ,
      ((4 * Δq_val : ℕ) : ℝ) * vNormSq ((1 - clockEnc M T_s * (clockEnc M T_s)ᴴ) *ᵥ w) ≤
      (star ((1 - clockEnc M T_s * (clockEnc M T_s)ᴴ) *ᵥ w) ⬝ᵥ
        (H0 *ᵥ ((1 - clockEnc M T_s * (clockEnc M T_s)ᴴ) *ᵥ w))).re := fun w => by
    dsimp only [H0]; rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left ((clockPenalty_ground_and_gap M T_s).2 w) hΔ_pos.le
  have hd_tgt : 0 < (T_s + 1) * 2 ^ M := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  have hE_le : QMC.Reduction.groundEnergy ((clockEnc M T_s)ᴴ * V_int * clockEnc M T_s) ≤ (K_val : ℝ) := by
    have hray := (rayleighBound_of_opNormBound hVint_norm).2
    obtain ⟨u0, hu0⟩ := QMC.Reduction.exists_unit_vec hd_tgt
    have hWu : QMC.Reduction.normSq (clockEnc M T_s *ᵥ u0) = 1 := by
      rw [QMC.Reduction.normSq_isometry (clockEnc_isometry M T_s) u0, hu0]
    have hle := QMC.Reduction.groundEnergy_le_rayleigh ((clockEnc M T_s)ᴴ * V_int * clockEnc M T_s) hu0
    have hray_eq : QMC.Reduction.rayleigh ((clockEnc M T_s)ᴴ * V_int * clockEnc M T_s) u0 =
        QMC.Reduction.rayleigh V_int (clockEnc M T_s *ᵥ u0) := by
      unfold QMC.Reduction.rayleigh
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    rw [hray_eq] at hle
    have h1 := hray (clockEnc M T_s *ᵥ u0)
    rw [show vNormSq (clockEnc M T_s *ᵥ u0) = 1 from hWu, mul_one] at h1
    exact le_trans hle ((abs_le.mp h1).2)
  have herr1 : 36 * (K_val : ℝ) ^ 2 / ((4 * Δq_val : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hΔ_pos]; nlinarith only [hΔ_ge, hK_nn]
  have hexc : QMC.Reduction.groundEnergy ((clockEnc M T_s)ᴴ * V_int * clockEnc M T_s) +
      36 * (K_val : ℝ) ^ 2 / ((4 * Δq_val : ℕ) : ℝ) ≤ ((4 * Δq_val : ℕ) : ℝ) - 2 * (K_val : ℝ) := by
    nlinarith only [hΔ_ge, hK_nn, hE_le, herr1]
  have hK_bd : 8 * (K_val : ℝ) < ((4 * Δq_val : ℕ) : ℝ) := by nlinarith only [hΔ_ge, hK_nn]
  have hbdl := bdl_first_order_groundEnergy (Nat.two_pow_pos (M + T_s)) hd_tgt
    hH0_herm (pauliXZHamMat_isHermitian _) (clockEnc M T_s) (clockEnc_isometry M T_s)
    hΔ_pos hK_bd hH0_P hH0_gap hVint_norm hexc
  have hscale_E : QMC.Reduction.groundEnergy ((clockEnc M T_s)ᴴ * V_int * clockEnc M T_s) =
      (16 * (P0_val : ℝ)) * QMC.Reduction.groundEnergy ((clockEnc M T_s)ᴴ * pauliXZHamMat H_loc * clockEnc M T_s) := by
    have hmat : (clockEnc M T_s)ᴴ * V_int * clockEnc M T_s =
        (((16 * (P0_val : ℝ)) : ℝ) : ℂ) • ((clockEnc M T_s)ᴴ * pauliXZHamMat H_loc * clockEnc M T_s) := by
      dsimp only [V_int]; rw [scalePauliHam_mat, Matrix.mul_smul, Matrix.smul_mul]; push_cast; rfl
    rw [hmat]
    exact groundEnergy_smul_pos hd_tgt _ (by positivity)
  rw [hH6_eq, ← hscale_E]
  exact le_trans hbdl herr1

lemma clockPenaltyPauli_norm_le (M T_s : ℕ) :
    pauliHamNorm (clockPenaltyPauli M T_s) ≤ (T_s : ℝ) := by
  unfold clockPenaltyPauli
  have hgen : ∀ l : List (Fin (T_s - 1)), pauliHamNorm (l.flatMap fun k =>
      let c0 : Fin (M + T_s) := ⟨M + k.val, by omega⟩
      let c1 : Fin (M + T_s) := ⟨M + k.val + 1, by omega⟩
      have hne : c0 ≠ c1 := fun h => by have := congrArg Fin.val h; simp [c0, c1] at this
      ([⟨1 / 4, [], by simp⟩, ⟨1 / 4, [(c0, PauliXZ.Z)], by simp⟩,
        ⟨-(1 / 4), [(c1, PauliXZ.Z)], by simp⟩,
        ⟨-(1 / 4), [(c0, PauliXZ.Z), (c1, PauliXZ.Z)], by simp [hne]⟩] : PauliXZHam (M + T_s))) = (l.length : ℝ) := by
    intro l; induction l with
    | nil => simp [pauliHamNorm]
    | cons k tl ih =>
      rw [List.flatMap_cons, pauliHamNorm_append, ih]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      let c0 : Fin (M + T_s) := ⟨M + k.val, by omega⟩
      let c1 : Fin (M + T_s) := ⟨M + k.val + 1, by omega⟩
      have hne : c0 ≠ c1 := fun h => by have := congrArg Fin.val h; simp [c0, c1] at this
      have h1 : pauliHamNorm ([⟨1 / 4, [], by simp⟩, ⟨1 / 4, [(c0, PauliXZ.Z)], by simp⟩,
          ⟨-(1 / 4), [(c1, PauliXZ.Z)], by simp⟩,
          ⟨-(1 / 4), [(c0, PauliXZ.Z), (c1, PauliXZ.Z)], by simp [hne]⟩] : PauliXZHam (M + T_s)) = 1 := by
        norm_num [pauliHamNorm]
      change pauliHamNorm ([⟨1 / 4, [], by simp⟩, ⟨1 / 4, [(c0, PauliXZ.Z)], by simp⟩,
          ⟨-(1 / 4), [(c1, PauliXZ.Z)], by simp⟩,
          ⟨-(1 / 4), [(c0, PauliXZ.Z), (c1, PauliXZ.Z)], by simp [hne]⟩] : PauliXZHam (M + T_s)) + _ = _
      linarith
  rw [hgen]; simp only [List.length_finRange]; exact_mod_cast Nat.sub_le T_s 1

lemma stage1_norm_poly_bound (T_s R_nat P_0 Δ_q K_int : ℕ)
    (hR30 : 30 ≤ R_nat)
    (hP0 : P_0 = 144000 * R_nat * (T_s + 1) ^ 4)
    (hK : K_int = 16 * P_0 * (6 * (T_s + 1) ^ 3 + 2))
    (hΔ : Δ_q = 36 * K_int ^ 2 + 10 * K_int + 2) :
    ((4 * Δ_q : ℕ) : ℝ) * (T_s : ℝ) + ((16 * P_0 : ℕ) : ℝ) * (6 * ((T_s : ℝ) + 1) ^ 3) +
      64 * (T_s : ℝ) * ((T_s : ℝ) + 1) ^ 2 ≤ (10 ^ 20 : ℝ) * (R_nat : ℝ) ^ 2 * ((T_s : ℝ) + 1) ^ 16 := by
  set R := (R_nat : ℝ)
  set U := (T_s : ℝ) + 1
  have hR1 : 1 ≤ R := by dsimp only [R]; exact_mod_cast (by omega : 1 ≤ R_nat)
  have hU1 : 1 ≤ U := by dsimp only [U]; linarith [Nat.cast_nonneg (α := ℝ) T_s]
  have hU_pow : ∀ a b : ℕ, a ≤ b → U ^ a ≤ U ^ b := fun a b hab => pow_le_pow_right₀ hU1 hab
  have hP0_eq : (P_0 : ℝ) = 144000 * R * U ^ 4 := by rw [hP0]; dsimp only [R, U]; push_cast; ring
  have hK_le : (K_int : ℝ) ≤ 2 * 10 ^ 7 * R * U ^ 7 := by
    have hU3 : 6 * U ^ 3 + 2 ≤ 8 * U ^ 3 := by have := hU_pow 0 3 (by decide); simp at this; linarith
    have hK_eq : (K_int : ℝ) = 16 * (P_0 : ℝ) * (6 * U ^ 3 + 2) := by rw [hK]; dsimp only [U]; push_cast; ring
    rw [hK_eq, hP0_eq]
    have hnn : 0 ≤ 16 * (144000 * R * U ^ 4) := by positivity
    calc 16 * (144000 * R * U ^ 4) * (6 * U ^ 3 + 2)
        ≤ 16 * (144000 * R * U ^ 4) * (8 * U ^ 3) := mul_le_mul_of_nonneg_left hU3 hnn
      _ = 18432000 * R * U ^ 7 := by ring
      _ ≤ 2 * 10 ^ 7 * R * U ^ 7 := by
        have hRU7 : 0 ≤ R * U ^ 7 := by positivity
        linarith
  have hΔ_le : ((4 * Δ_q : ℕ) : ℝ) ≤ 10 ^ 17 * R ^ 2 * U ^ 14 := by
    have hK1 : 1 ≤ (K_int : ℝ) := by
      have hR_pos : 0 < R_nat := by omega
      have hP0_ge : 1 ≤ P_0 := by
        rw [hP0]; exact Nat.mul_pos (Nat.mul_pos (by decide) hR_pos) (Nat.pow_pos (Nat.succ_pos _))
      have hK_ge : 1 ≤ K_int := by
        rw [hK]; exact Nat.mul_pos (Nat.mul_pos (by decide) hP0_ge) (by omega)
      exact_mod_cast hK_ge
    have hΔ_eq : ((4 * Δ_q : ℕ) : ℝ) = 4 * (36 * (K_int : ℝ) ^ 2 + 10 * (K_int : ℝ) + 2) := by
      rw [hΔ]; push_cast; ring
    rw [hΔ_eq]
    have h1 : 4 * (36 * (K_int : ℝ) ^ 2 + 10 * (K_int : ℝ) + 2) ≤ 200 * (K_int : ℝ) ^ 2 := by nlinarith
    have h2 : (K_int : ℝ) ^ 2 ≤ (2 * 10 ^ 7 * R * U ^ 7) ^ 2 := pow_le_pow_left₀ (by linarith) hK_le 2
    have h3 : 200 * (2 * 10 ^ 7 * R * U ^ 7) ^ 2 = 8 * 10 ^ 16 * R ^ 2 * U ^ 14 := by ring
    have h4 : 0 ≤ R ^ 2 * U ^ 14 := by positivity
    nlinarith
  have hT_le_U : (T_s : ℝ) ≤ U := by dsimp only [U]; linarith
  have hterm1 : ((4 * Δ_q : ℕ) : ℝ) * (T_s : ℝ) ≤ 10 ^ 17 * R ^ 2 * U ^ 16 := by
    calc ((4 * Δ_q : ℕ) : ℝ) * (T_s : ℝ)
        ≤ (10 ^ 17 * R ^ 2 * U ^ 14) * U := mul_le_mul hΔ_le hT_le_U (Nat.cast_nonneg _) (by positivity)
      _ = 10 ^ 17 * R ^ 2 * U ^ 15 := by ring
      _ ≤ 10 ^ 17 * R ^ 2 * U ^ 16 := mul_le_mul_of_nonneg_left (hU_pow 15 16 (by decide)) (by positivity)
  have hterm2 : ((16 * P_0 : ℕ) : ℝ) * (6 * U ^ 3) ≤ 10 ^ 17 * R ^ 2 * U ^ 16 := by
    have hR12 : R ≤ R ^ 2 := by nlinarith
    have heq : ((16 * P_0 : ℕ) : ℝ) * (6 * U ^ 3) = 13824000 * R * U ^ 7 := by push_cast; rw [hP0_eq]; ring
    rw [heq]
    calc 13824000 * R * U ^ 7
        ≤ 10 ^ 17 * R ^ 2 * U ^ 7 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 10 ^ 17 * R ^ 2 * U ^ 16 := mul_le_mul_of_nonneg_left (hU_pow 7 16 (by decide)) (by positivity)
  have hterm3 : 64 * (T_s : ℝ) * U ^ 2 ≤ 10 ^ 17 * R ^ 2 * U ^ 16 := by
    have hR2 : 1 ≤ R ^ 2 := by nlinarith
    calc 64 * (T_s : ℝ) * U ^ 2 ≤ 64 * U * U ^ 2 := by nlinarith [sq_nonneg U]
      _ = 64 * U ^ 3 := by ring
      _ ≤ 10 ^ 17 * R ^ 2 * U ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 10 ^ 17 * R ^ 2 * U ^ 16 := mul_le_mul_of_nonneg_left (hU_pow 3 16 (by decide)) (by positivity)
  have hR2U16 : 0 ≤ R ^ 2 * U ^ 16 := by positivity
  linarith

set_option maxHeartbeats 400000 in
lemma snakeFlatToGridPauliInt_spec {n L₁ : ℕ} (hn : 0 < n) (hL : 1 ≤ L₁)
    (gates1D : Fin L₁ → RealGate n × Fin n)
    (h1D : ∀ r : Fin L₁, ∀ q ∈ (gates1D r).1.qubits,
      q.val ≤ (gates1D r).2.val + 1 ∧ (gates1D r).2.val ≤ q.val + 1)
    (anc : List (Fin n)) (out : Fin n) :
    let steps := buildSnakeSteps gates1D anc out
    let M := n * (L₁ + 1)
    let T_s := steps.length
    let hT : 1 ≤ T_s := by dsimp only [T_s, steps]; rw [buildSnakeSteps_length]; omega
    ∃ (G1 : GridPauliInt) (hwf : G1.WellFormed),
      snakeFlatToGridPauliInt ([n, L₁, M, T_s, (dataIdx (⟨L₁, Nat.lt_succ_self L₁⟩ : Fin (L₁ + 1)) out).val] ++ steps.flatMap snakeStepToNats) = some G1 ∧
      G1.N = M + T_s ∧
      G1.terms.length ≤ 48 * T_s + 4 ∧
      (∀ t ∈ G1.toPauliXZHam hwf, t.ops.length ≤ 6) ∧
      HasTermRadius (G1.toPauliXZHam hwf) (G1.posFn hwf) 22 ∧
      (∀ q, pauliTermDeg (G1.toPauliXZHam hwf) q ≤ 6000) ∧
      pauliHamNorm (G1.toPauliXZHam hwf) ≤ (10 ^ 20 : ℝ) * (R_total_piddock : ℝ) ^ 2 * ((T_s : ℝ) + 1) ^ 16 ∧
      G1.alpha = (17000 * R_total_piddock * (T_s + 1) ^ 3 : ℕ) ∧
      G1.beta = (191000 * R_total_piddock * (T_s + 1) ^ 3 : ℕ) ∧
      |QMC.Reduction.groundEnergy (pauliXZHamMat (G1.toPauliXZHam hwf)) -
        (16 * (stage1P0 T_s : ℝ)) *
          QMC.Reduction.groundEnergy
            ((clockEnc M T_s)ᴴ * pauliXZHamMat (snakeLocalPauliHam steps hT out) * clockEnc M T_s)| ≤
        64 * ((T_s : ℝ) + 1) ^ 3 + 1 := by
  intro steps M T_s hT
  have hT_eq : T_s = n + 11 * n * L₁ + (out.val + 1) := buildSnakeSteps_length gates1D anc out
  have hMT : M ≤ T_s := by dsimp only [M]; rw [hT_eq]; nlinarith only [hn, hL]
  have hlen9 : ∀ l : List (SnakeStep n L₁), (l.flatMap snakeStepToNats).length = 9 * l.length := by
    intro l; induction l with | nil => simp | cons x tl ih => simp [List.flatMap_cons, snakeStepToNats_length, ih]; omega
  set rest := steps.flatMap snakeStepToNats
  have hrest_get : ∀ (k : Fin T_s) (j : ℕ) (hj : j < 9),
      (rest[9 * k.val + j]?).getD 0 = (snakeStepToNats steps[k.val])[j]'(by rw [snakeStepToNats_length]; exact hj) := by
    intro k j hj
    have hlen_pre : ((steps.take k.val).flatMap snakeStepToNats).length = 9 * k.val := by
      rw [hlen9, List.length_take, Nat.min_eq_left (by omega)]
    have hdecomp : rest = (steps.take k.val).flatMap snakeStepToNats ++ snakeStepToNats steps[k.val] ++
        (steps.drop (k.val + 1)).flatMap snakeStepToNats := by
      have h1 : steps = steps.take k.val ++ steps[k.val] :: steps.drop (k.val + 1) := by
        conv_lhs => rw [← List.take_append_drop k.val steps, List.drop_eq_getElem_cons k.isLt]
      calc rest = (steps.take k.val ++ steps[k.val] :: steps.drop (k.val + 1)).flatMap snakeStepToNats :=
            congrArg (List.flatMap snakeStepToNats) h1
        _ = (steps.take k.val).flatMap snakeStepToNats ++ snakeStepToNats steps[k.val] ++
            (steps.drop (k.val + 1)).flatMap snakeStepToNats := by
          rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]
    have hlt : 9 * k.val + j < rest.length := by dsimp only [rest]; rw [hlen9]; omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    have hget : rest[9 * k.val + j]'hlt =
        ((steps.take k.val).flatMap snakeStepToNats ++ snakeStepToNats steps[k.val] ++
          (steps.drop (k.val + 1)).flatMap snakeStepToNats)[9 * k.val + j]'(by rw [← hdecomp]; exact hlt) := by
      simp only [hdecomp]
    rw [hget, List.getElem_append_left (by rw [List.length_append, hlen_pre, snakeStepToNats_length]; omega),
      List.getElem_append_right (by rw [hlen_pre]; omega)]
    simp only [hlen_pre, Nat.add_sub_cancel_left]
  let P_0 := stage1P0 T_s
  let a_2 := Nat.sqrt (P_0 * P_0 / 2)
  let Δ_q := stage1DeltaQ T_s
  let dataSites : List Point := (List.range M).map fun q => ((4 * (q % n) : ℕ), (4 * (q / n) : ℕ))
  let clockSites : List Point := (List.range T_s).map fun k =>
    let row := rest[9 * k]?.getD 0
    let col := rest[9 * k + 1]?.getD 0
    let slot := rest[9 * k + 2]?.getD 0
    (((4 * col + (slot + 1) % 4 : ℕ) : ℤ), ((4 * row + (slot + 1) / 4 : ℕ) : ℤ))
  let hClk := clockPenaltyPauliInt Δ_q M T_s
  let hJit := (List.range T_s).flatMap fun s =>
    let hasJit := rest[9 * s + 3]?.getD 0
    let jitQ := rest[9 * s + 4]?.getD 0
    if hasJit = 1 then snakeJitStepPauliInt P_0 M T_s jitQ s else []
  let hProp := (List.range T_s).flatMap fun t =>
    let gTag := rest[9 * t + 5]?.getD 0
    let q0 := rest[9 * t + 6]?.getD 0
    let q1 := rest[9 * t + 7]?.getD 0
    let q2 := rest[9 * t + 8]?.getD 0
    snakePropStepPauliInt P_0 a_2 M T_s t gTag q0 q1 q2
  let hOut := snakeOutPauliInt P_0 M T_s (dataIdx (⟨L₁, Nat.lt_succ_self L₁⟩ : Fin (L₁ + 1)) out).val
  let G1 : GridPauliInt := {
    N := M + T_s
    sites := dataSites ++ clockSites
    terms := hClk ++ hJit ++ hProp ++ hOut
    alpha := (17000 * R_total_piddock * (T_s + 1) ^ 3 : ℕ)
    beta := (191000 * R_total_piddock * (T_s + 1) ^ 3 : ℕ)
  }
  have hsome : snakeFlatToGridPauliInt ([n, L₁, M, T_s, (dataIdx (⟨L₁, Nat.lt_succ_self L₁⟩ : Fin (L₁ + 1)) out).val] ++ rest) = some G1 := by
    unfold snakeFlatToGridPauliInt
    simp only [List.cons_append, List.nil_append, List.length_cons]
    rw [if_pos ⟨hn, hL, rfl, hMT, hT, (dataIdx (⟨L₁, Nat.lt_succ_self L₁⟩ : Fin (L₁ + 1)) out).isLt, by rw [hlen9]; omega⟩]
  -- 1. Sites exact equality with `snakeGridPos hn steps`!
  have hsites_len : G1.sites.length = M + T_s := by simp [G1, dataSites, clockSites]
  have hsites_get : ∀ q : Fin (M + T_s), G1.sites[q.val]'(by rw [hsites_len]; exact q.isLt) = snakeGridPos hn steps q := by
    intro q
    unfold snakeGridPos; dsimp only [G1]
    by_cases hq : q.val < M
    · have hq' : q.val < n * (L₁ + 1) := hq
      simp only [hq', ↓reduceDIte]
      rw [List.getElem_append_left (by simp [dataSites]; exact hq)]
      simp only [dataSites, List.getElem_map, List.getElem_range, dataCell]
      apply Prod.ext <;> push_cast <;> rfl
    · have hq' : ¬(q.val < n * (L₁ + 1)) := hq
      simp only [hq', ↓reduceDIte]
      rw [List.getElem_append_right (by simp [dataSites]; omega)]
      simp only [dataSites, clockSites, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      let k : Fin T_s := ⟨q.val - M, by omega⟩
      have h0 := hrest_get k 0 (by omega)
      have h1 := hrest_get k 1 (by omega)
      have h2 := hrest_get k 2 (by omega)
      simp only [Nat.add_zero, snakeStepToNats, List.cons_append, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
      rw [h0, h1, h2]
      apply Prod.ext <;> simp [slotOffset, k, M]
  have hsites_nd : G1.sites.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hi' : i < M + T_s := by rwa [hsites_len] at hi
    have hj' : j < M + T_s := by rwa [hsites_len] at hj
    have h1 := hsites_get ⟨i, hi'⟩
    have h2 := hsites_get ⟨j, hj'⟩
    have hpos : snakeGridPos hn steps ⟨i, hi'⟩ = snakeGridPos hn steps ⟨j, hj'⟩ := by rw [← h1, ← h2]; exact heq
    have hfin := snakeGridPos_inj hn steps (buildSnakeSteps_unique_cell_slot gates1D anc out) hpos
    exact Fin.ext (show i = j from congrArg Fin.val hfin)
  -- 2. Exact `hamMatchesInt` with `H6_exact := (4*Δ_q)•H_clock ++ (16*P_0)•H_loc`!
  let H_loc := snakeLocalPauliHam steps hT out
  let H6_exact : PauliXZHam (M + T_s) :=
    scalePauliHam ((4 * Δ_q : ℕ) : ℝ) (clockPenaltyPauli M T_s) ++
    scalePauliHam ((16 * P_0 : ℕ) : ℝ) H_loc
  have hmatch_clk : hamMatchesInt hClk (scalePauliHam ((4 * Δ_q : ℕ) : ℝ) (clockPenaltyPauli M T_s)) 0 :=
    snakeFlat_match_clk Δ_q M T_s
  have hmatch_jit : hamMatchesInt hJit (scalePauliHam ((16 * P_0 : ℕ) : ℝ)
      ((List.finRange T_s).flatMap fun s =>
        match (steps[s.val]).jitAnc with
        | some q => snakeJitStepPauli M T_s q ⟨s.val, by omega⟩ s.isLt | none => [])) 0 :=
    snakeFlat_match_jit P_0 steps rest hrest_get
  have ha2_err : |(a_2 : ℝ) - (P_0 : ℝ) / Real.sqrt 2| ≤ 2 :=
    nat_sqrt_div_approx P_0 2 (by decide)
  have hmatch_prop : hamMatchesInt hProp (scalePauliHam ((16 * P_0 : ℕ) : ℝ)
      (scalePauliHam (2 * ((T_s : ℝ) + 1) ^ 2)
        ((List.finRange T_s).flatMap fun t => snakePropStepPauli (steps[t.val]).gate t)))
      (64 * (T_s : ℝ) * ((T_s : ℝ) + 1) ^ 2) :=
    snakeFlat_match_prop P_0 a_2 ha2_err steps rest hrest_get
  have hmatch_out : hamMatchesInt hOut (scalePauliHam ((16 * P_0 : ℕ) : ℝ)
      (snakeOutPauli M T_s hT (dataIdx (⟨L₁, Nat.lt_succ_self L₁⟩ : Fin (L₁ + 1)) out))) 0 :=
    snakeFlat_match_out P_0 M T_s hT (dataIdx (⟨L₁, Nat.lt_succ_self L₁⟩ : Fin (L₁ + 1)) out)
  have hmatch_loc : hamMatchesInt (hJit ++ hProp ++ hOut) (scalePauliHam ((16 * P_0 : ℕ) : ℝ) H_loc)
      (64 * (T_s : ℝ) * ((T_s : ℝ) + 1) ^ 2) := by
    have h1 := hamMatchesInt_append (hamMatchesInt_append hmatch_jit hmatch_prop) hmatch_out
    have h1' : hamMatchesInt (hJit ++ hProp ++ hOut) (scalePauliHam ((16 * P_0 : ℕ) : ℝ) H_loc)
        (0 + 64 * (T_s : ℝ) * ((T_s : ℝ) + 1) ^ 2 + 0) := by
      unfold H_loc snakeLocalPauliHam; dsimp only
      rw [scalePauliHam_append, scalePauliHam_append]
      exact h1
    exact hamMatchesInt_mono h1' (by linarith)
  have hmatch_all : hamMatchesInt G1.terms H6_exact (64 * (T_s : ℝ) * ((T_s : ℝ) + 1) ^ 2) := by
    have h1 := hamMatchesInt_append hmatch_clk hmatch_loc
    simpa only [G1, H6_exact, zero_add, List.append_assoc] using h1
  -- 3. Structural bounds transferred from `H6_exact`!
  obtain ⟨hCP_len, hLoc_len, hCP_ops, hLoc_ops, hLoc_norm⟩ := snake_size_norm_bounds steps out hT
  obtain ⟨hCP_rad, hLoc_rad, hCP_deg, hLoc_deg⟩ := snake_rad_deg_bounds hn hL gates1D h1D anc out hT
  have hH6_ops : ∀ t ∈ H6_exact, t.ops.length ≤ 6 := by
    intro t ht; simp only [H6_exact, List.mem_append, scalePauliHam, List.mem_map] at ht
    rcases ht with ⟨t0, ht0, rfl⟩ | ⟨t0, ht0, rfl⟩
    · exact hCP_ops t0 ht0
    · exact hLoc_ops t0 ht0
  have hwf : G1.WellFormed := by
    refine ⟨hsites_len, hsites_nd, fun t ht => ?_⟩
    rcases List.mem_iff_getElem.mp ht with ⟨k, hk, rfl⟩
    have hk2 : k < H6_exact.length := by rw [← hmatch_all.1.length_eq]; exact hk
    exact termMatchesInt_wf (forall₂_getElem hmatch_all.1 k hk hk2) (hH6_ops _ (List.getElem_mem hk2))
  have hpos_eq : G1.posFn hwf = snakeGridPos hn steps := by
    funext q; exact hsites_get q
  have hops_eq : (G1.toPauliXZHam hwf).map (fun t => t.ops) = H6_exact.map (fun t => t.ops) :=
    hamMatchesInt_ops_transfer hwf H6_exact hmatch_all
  have hG1_len : G1.terms.length ≤ 48 * T_s + 4 := by
    rw [hmatch_all.1.length_eq]; dsimp only [H6_exact]
    rw [List.length_append, show (scalePauliHam _ _).length = _ from List.length_map ..,
      show (scalePauliHam _ _).length = _ from List.length_map ..]
    change (clockPenaltyPauli M T_s).length + H_loc.length ≤ 48 * T_s + 4
    dsimp only [H_loc, M, T_s, steps] at hCP_len hLoc_len ⊢; omega
  have hG1_rad : HasTermRadius (G1.toPauliXZHam hwf) (G1.posFn hwf) 22 := by
    rw [hpos_eq]; intro t ht u hu v hv
    have hmem_ops : t.ops ∈ H6_exact.map (fun x => x.ops) := by
      rw [← hops_eq]; exact List.mem_map.mpr ⟨t, ht, rfl⟩
    rcases List.mem_map.mp hmem_ops with ⟨t', ht', ht'_ops⟩
    rw [← ht'_ops] at hu hv
    simp only [H6_exact, List.mem_append, scalePauliHam, List.mem_map] at ht'
    rcases ht' with ⟨t0, ht0, rfl⟩ | ⟨t0, ht0, rfl⟩
    · exact hCP_rad t0 ht0 u hu v hv
    · exact hLoc_rad t0 ht0 u hu v hv
  have hG1_deg : ∀ q : Fin (M + T_s), pauliTermDeg (G1.toPauliXZHam hwf) q ≤ 6000 := by
    intro q
    have hdeg_eq : pauliTermDeg (G1.toPauliXZHam hwf) q = pauliTermDeg H6_exact q := by
      unfold pauliTermDeg
      have h1 : ∀ H : PauliXZHam (M + T_s),
          H.countP (fun t => decide (q ∈ t.ops.map Prod.fst)) =
          (H.map fun t => t.ops).countP (fun os => decide (q ∈ os.map Prod.fst)) := fun H => by
        rw [List.countP_map]; rfl
      rw [h1, h1, hops_eq]
    rw [hdeg_eq]; dsimp only [H6_exact]
    rw [pauliTermDeg_append, pauliTermDeg_scale, pauliTermDeg_scale]
    have h1 := hCP_deg q; have h2 := hLoc_deg q
    dsimp only [H_loc, M, T_s, steps] at h1 h2 ⊢; omega
  -- 4. Weyl + 1st-order BDL ground energy approximation!
  have hweyl_err : |QMC.Reduction.groundEnergy (pauliXZHamMat (G1.toPauliXZHam hwf)) -
      QMC.Reduction.groundEnergy (pauliXZHamMat H6_exact)| ≤ 64 * ((T_s : ℝ) + 1) ^ 3 := by
    have hop := pauliXZHamMat_sub_opNormBound hwf H6_exact hmatch_all
    have hle : 64 * (T_s : ℝ) * ((T_s : ℝ) + 1) ^ 2 ≤ 64 * ((T_s : ℝ) + 1) ^ 3 := by
      have : (0 : ℝ) ≤ ((T_s : ℝ) + 1) ^ 2 := sq_nonneg _; nlinarith
    exact QMC.Preconditions.SingletDimer.weyl_groundEnergy_le (Nat.two_pow_pos (M + T_s))
      (QMC.Preconditions.BDL.opNormBound_mono hop hle)
  let K_int : ℕ := 16 * P_0 * (6 * (T_s + 1) ^ 3 + 2)
  have hbdl_err : |QMC.Reduction.groundEnergy (pauliXZHamMat H6_exact) -
      (16 * (P_0 : ℝ)) *
        QMC.Reduction.groundEnergy ((clockEnc M T_s)ᴴ * pauliXZHamMat H_loc * clockEnc M T_s)| ≤ 1 := by
    refine stage1_bdl_and_scale M T_s P_0 Δ_q K_int H_loc ?_ hLoc_norm ?_ ?_
    · have := thirty_le_R_total_piddock; dsimp only [P_0, stage1P0]; positivity
    · have hK_eq : (K_int : ℝ) = ((16 * P_0 : ℕ) : ℝ) * (6 * ((T_s : ℝ) + 1) ^ 3 + 2) := by
        dsimp only [K_int]; push_cast; ring
      rw [hK_eq]; have : (0 : ℝ) ≤ ((16 * P_0 : ℕ) : ℝ) := Nat.cast_nonneg _; nlinarith only [this]
    · have hΔ_def : Δ_q = 36 * K_int ^ 2 + 10 * K_int + 2 := rfl
      rw [hΔ_def]; omega
  have hnorm_G1 : pauliHamNorm (G1.toPauliXZHam hwf) ≤ (10 ^ 20 : ℝ) * (R_total_piddock : ℝ) ^ 2 * ((T_s : ℝ) + 1) ^ 16 := by
    have hH6_norm : pauliHamNorm H6_exact ≤ ((4 * Δ_q : ℕ) : ℝ) * (T_s : ℝ) + ((16 * P_0 : ℕ) : ℝ) * (6 * ((T_s : ℝ) + 1) ^ 3) := by
      dsimp only [H6_exact]
      rw [pauliHamNorm_append, pauliHamNorm_scale, pauliHamNorm_scale, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
      have h1 := mul_le_mul_of_nonneg_left (clockPenaltyPauli_norm_le M T_s) (Nat.cast_nonneg (α := ℝ) (4 * Δ_q))
      have h2 := mul_le_mul_of_nonneg_left hLoc_norm (Nat.cast_nonneg (α := ℝ) (16 * P_0))
      exact add_le_add h1 h2
    have hG1_vs_H6 : pauliHamNorm (G1.toPauliXZHam hwf) ≤ pauliHamNorm H6_exact + 64 * (T_s : ℝ) * ((T_s : ℝ) + 1) ^ 2 :=
      pauliHamNorm_le_of_hamMatchesInt hwf H6_exact hmatch_all
    have hpoly := stage1_norm_poly_bound T_s R_total_piddock P_0 Δ_q K_int thirty_le_R_total_piddock rfl rfl rfl
    exact le_trans hG1_vs_H6 (le_trans (add_le_add hH6_norm (le_refl _)) hpoly)
  refine ⟨G1, hwf, hsome, rfl, hG1_len, G1.toPauliXZHam_ops_le_six hwf,
    hG1_rad, hG1_deg, hnorm_G1, rfl, rfl, ?_⟩
  have htri := abs_sub_le (QMC.Reduction.groundEnergy (pauliXZHamMat (G1.toPauliXZHam hwf)))
    (QMC.Reduction.groundEnergy (pauliXZHamMat H6_exact))
    ((16 * (P_0 : ℝ)) * QMC.Reduction.groundEnergy ((clockEnc M T_s)ᴴ * pauliXZHamMat H_loc * clockEnc M T_s))
  exact le_trans htri (add_le_add hweyl_err hbdl_err)

/-- Standalone opaque YES/NO spectral bridge for `snakeLocalPauliHam` (avoids `whnf` unfolding `gs1D`). -/
lemma stage1_snake_yes_no {n L₁ : ℕ} (hn : 0 < n)
    (gates1D : Fin L₁ → RealGate n × Fin n) (anc : List (Fin n)) (out : Fin n)
    (U_circ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hU_eq : circuitPrefix (fun r : Fin L₁ => (gates1D r).1.mat) L₁ (le_refl _) = U_circ)
    (hT : 1 ≤ (buildSnakeSteps gates1D anc out).length) :
    let steps := buildSnakeSteps gates1D anc out
    let M := n * (L₁ + 1)
    let T_s := steps.length
    ((∃ ψ : Fin (2 ^ n) → ℂ, vNormSq ψ = 1 ∧ ancProjector anc *ᵥ ψ = 0 ∧
        (star (U_circ *ᵥ ψ) ⬝ᵥ (outProjector out *ᵥ (U_circ *ᵥ ψ))).re ≤ 1 / 144) →
      QMC.Reduction.groundEnergy
        ((clockEnc M T_s)ᴴ * pauliXZHamMat (snakeLocalPauliHam steps hT out) * clockEnc M T_s) ≤
        (1 / 144) / ((T_s : ℝ) + 1)) ∧
    ((∀ ψ : Fin (2 ^ n) → ℂ, ancProjector anc *ᵥ ψ = 0 →
        (1 / 2 : ℝ) * vNormSq ψ ≤ (star (U_circ *ᵥ ψ) ⬝ᵥ (outProjector out *ᵥ (U_circ *ᵥ ψ))).re) →
      1 / (12 * ((T_s : ℝ) + 1)) ≤
        QMC.Reduction.groundEnergy
          ((clockEnc M T_s)ᴴ * pauliXZHamMat (snakeLocalPauliHam steps hT out) * clockEnc M T_s)) := by
  intro steps M T_s
  have hU_sim : circuitPrefix (fun t : Fin T_s => (steps[t.val]).gate.mat) T_s (le_refl _) * rowEmb n L₁ 0 =
      rowEmb n L₁ ⟨L₁, by omega⟩ * U_circ := by
    rw [snakeStepsMat_eq_circuitPrefix steps, snake_circuit_simulates_1D gates1D anc out, hU_eq]
  have hsnake_mat : ∀ ψ : Fin (2 ^ n) → ℂ,
      circuitPrefix (fun t : Fin T_s => (steps[t.val]).gate.mat) T_s (le_refl _) *ᵥ (rowEmb n L₁ 0 *ᵥ ψ) =
        rowEmb n L₁ ⟨L₁, by omega⟩ *ᵥ (U_circ *ᵥ ψ) := fun ψ => by
    rw [mulVec_mulVec, hU_sim, ← mulVec_mulVec]
  have ⟨hchk_lt, hchk_nd, _, hchk_fwd, hchk_bwd⟩ := buildSnakeSteps_jit_anc_spec hn gates1D anc out
  have hchk_comm : ∀ qs ∈ snakeJitChecks steps, ∀ k : Fin T_s, k.val < qs.2.val →
      (steps[k.val]).gate.mat * embedOp (singleEmb M qs.1) matP1 =
      embedOp (singleEmb M qs.1) matP1 * (steps[k.val]).gate.mat := by
    intro qs hqs k hk
    rcases List.mem_filterMap.mp hqs with ⟨s, _, hs⟩
    cases h : (steps[s.val]).jitAnc with
    | none => simp [h] at hs
    | some q =>
      simp only [h, Option.some.injEq] at hs; subst hs
      exact (steps[k.val]).gate.comm_P1_of_not_mem
        (buildSnakeSteps_jit_untouched hn gates1D anc out k s hk q h)
  have hU_unit : ∀ t : Fin T_s, (steps[t.val]).gate.matᴴ * (steps[t.val]).gate.mat = 1 ∧
      (steps[t.val]).gate.mat * (steps[t.val]).gate.matᴴ = 1 := fun t => (steps[t.val]).gate.mat_unitary
  have hrow_out : ∀ ψ : Fin (2 ^ n) → ℂ,
      (star (rowEmb n L₁ ⟨L₁, by omega⟩ *ᵥ ψ) ⬝ᵥ
        (outProjector (dataIdx ⟨L₁, by omega⟩ out) *ᵥ (rowEmb n L₁ ⟨L₁, by omega⟩ *ᵥ ψ))).re =
      (star ψ ⬝ᵥ (outProjector out *ᵥ ψ)).re := fun ψ => by
    have hP : (rowEmb n L₁ ⟨L₁, by omega⟩)ᴴ * outProjector (dataIdx ⟨L₁, by omega⟩ out) *
        rowEmb n L₁ ⟨L₁, by omega⟩ = outProjector out := by
      ext r c
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      have hmul_out : ∀ x : Fin (2 ^ M),
          (outProjector (dataIdx (⟨L₁, Nat.lt_succ_self L₁⟩ : Fin (L₁ + 1)) out) * rowEmb n L₁ (⟨L₁, Nat.lt_succ_self L₁⟩ : Fin (L₁ + 1))) x c =
          (if x.val.testBit (dataIdx (⟨L₁, Nat.lt_succ_self L₁⟩ : Fin (L₁ + 1)) out).val = true then (1 : ℂ) else 0) *
            rowEmb n L₁ (⟨L₁, Nat.lt_succ_self L₁⟩ : Fin (L₁ + 1)) x c := fun x => by
        rw [Matrix.mul_apply, Finset.sum_eq_single x]
        · simp [outProjector, embedOp_singleEmb_matP1_apply]
        · intro k _ hk; simp [outProjector, embedOp_singleEmb_matP1_apply, Ne.symm hk]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      let hcode_c : Fin (2 ^ M) := ⟨c.val * 2 ^ (L₁ * n), rowEmb_code_lt ⟨L₁, by omega⟩ c⟩
      rw [Finset.sum_eq_single hcode_c]
      · rw [hmul_out hcode_c]
        have htb := rowEmb_testBit (n := n) (L₁ := L₁) ⟨L₁, by omega⟩ ⟨L₁, by omega⟩ out c
        simp only [↓reduceIte] at htb
        simp only [conjTranspose_apply, rowEmb, Matrix.of_apply, hcode_c, ↓reduceIte, mul_one,
          outProjector, embedOp_singleEmb_matP1_apply, htb]
        by_cases hrc : r = c
        · subst hrc; simp
        · have hne : c.val * 2 ^ (L₁ * n) ≠ r.val * 2 ^ (L₁ * n) := by
            intro h; exact hrc (Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h).symm)
          simp [hrc, hne]
      · intro x _ hx
        rw [hmul_out x]
        have hne : x.val ≠ c.val * 2 ^ (L₁ * n) := fun h => hx (Fin.ext h)
        simp [rowEmb, hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hquad : star (rowEmb n L₁ ⟨L₁, by omega⟩ *ᵥ ψ) ⬝ᵥ
        (outProjector (dataIdx ⟨L₁, by omega⟩ out) *ᵥ (rowEmb n L₁ ⟨L₁, by omega⟩ *ᵥ ψ)) =
        star ψ ⬝ᵥ (outProjector out *ᵥ ψ) := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hP]
    rw [hquad]
  constructor
  · rintro ⟨ψ, hψ1, hψanc, hψout⟩
    have hrow_norm : vNormSq (rowEmb n L₁ 0 *ᵥ ψ) = 1 := by
      simpa [vNormSq, QMC.Reduction.normSq] using (QMC.Reduction.normSq_isometry (rowEmb_isometry n L₁ 0) ψ).trans hψ1
    obtain ⟨Φ, hΦ1, hΦle⟩ := snake_jit_completeness (fun t : Fin T_s => (steps[t.val]).gate.mat)
      hU_unit (snakeJitChecks steps) hchk_comm (dataIdx (⟨L₁, Nat.lt_succ_self L₁⟩ : Fin (L₁ + 1)) out)
      hrow_norm (hchk_fwd ψ hψanc) (ε_acc := 1 / 144) (by
        rw [hsnake_mat ψ, hrow_out]; exact hψout)
    let v : Fin ((T_s + 1) * 2 ^ M) → ℂ := flattenHist Φ
    have hv1 : QMC.Reduction.normSq v = 1 := by
      simpa [v, fkNormSq, vNormSq, QMC.Reduction.normSq] using (vNormSq_flattenHist Φ).trans hΦ1
    have hle := QMC.Reduction.groundEnergy_le_rayleigh
      ((clockEnc M T_s)ᴴ * pauliXZHamMat (snakeLocalPauliHam steps hT out) * clockEnc M T_s) hv1
    rw [clockEnc_snakeLocalPauliHam_rayleigh steps hT out v, unflatten_flatten] at hle
    exact le_trans hle hΦle
  · intro hN
    have hno_w : ∀ w : Fin (2 ^ M) → ℂ, ancProjector ((snakeJitChecks steps).map Prod.fst) *ᵥ w = 0 →
        (1 / 2 : ℝ) * vNormSq w ≤
          (star (circuitPrefix (fun t : Fin T_s => (steps[t.val]).gate.mat) T_s (le_refl _) *ᵥ w) ⬝ᵥ
            (outProjector (dataIdx ⟨L₁, by omega⟩ out) *ᵥ
              (circuitPrefix (fun t : Fin T_s => (steps[t.val]).gate.mat) T_s (le_refl _) *ᵥ w))).re := by
      intro w hw
      obtain ⟨ψ, rfl, hψanc⟩ := hchk_bwd w hw
      have hnorm : vNormSq (rowEmb n L₁ 0 *ᵥ ψ) = vNormSq ψ := by
        simpa [vNormSq, QMC.Reduction.normSq] using QMC.Reduction.normSq_isometry (rowEmb_isometry n L₁ 0) ψ
      rw [hnorm, hsnake_mat ψ, hrow_out]
      exact hN ψ hψanc
    have hd_tgt : 0 < (T_s + 1) * 2 ^ M := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
    obtain ⟨v0, hv0⟩ := QMC.Reduction.exists_unit_vec hd_tgt
    unfold QMC.Reduction.groundEnergy
    refine le_csInf ⟨_, v0, hv0, rfl⟩ ?_
    rintro r ⟨v, hv1, rfl⟩
    rw [clockEnc_snakeLocalPauliHam_rayleigh steps hT out v]
    have hfk1 : fkNormSq (unflattenHist v) = 1 := by
      have h1 := vNormSq_flattenHist (unflattenHist v)
      rw [flatten_unflatten] at h1
      simpa [vNormSq, QMC.Reduction.normSq] using h1.symm.trans hv1
    have hs := snake_jit_soundness hT (fun t : Fin T_s => (steps[t.val]).gate.mat)
      hU_unit (snakeJitChecks steps) hchk_lt hchk_nd hchk_comm (dataIdx ⟨L₁, by omega⟩ out) hno_w (unflattenHist v)
    rwa [hfk1, mul_one] at hs

/-- Opaque-`W` helper for `stage1_spec` (prevents `whnf` unfolding `ampFlipVerifierG2` with `R_amp = 2304`). -/
theorem stage1_spec_of_ht (W : Verifier gatesHT)
    (hn : 0 < W.proofQubits + W.ancillaQubits)
    {Pyes Pno : Prop}
    (hY_real : Pyes → ∃ ψ : Fin (2 ^ (W.proofQubits + W.ancillaQubits)) → ℂ,
      vNormSq ψ = 1 ∧ ancProjector (verifierAncList W) *ᵥ ψ = 0 ∧
      (star (gateListMat (htGatesToRealGates W.output W.gates) *ᵥ ψ) ⬝ᵥ
        (outProjector W.output *ᵥ (gateListMat (htGatesToRealGates W.output W.gates) *ᵥ ψ))).re ≤ 1 / 144)
    (hN_real : Pno → ∀ ψ : Fin (2 ^ (W.proofQubits + W.ancillaQubits)) → ℂ,
      ancProjector (verifierAncList W) *ᵥ ψ = 0 →
      (1 / 2 : ℝ) * vNormSq ψ ≤
        (star (gateListMat (htGatesToRealGates W.output W.gates) *ᵥ ψ) ⬝ᵥ
          (outProjector W.output *ᵥ (gateListMat (htGatesToRealGates W.output W.gates) *ᵥ ψ))).re) :
    ∃ (G1 : GridPauliInt) (hwf : G1.WellFormed),
      stage1Flat (circuitFlat (RawEncoding.eraseVerifier W)) = gridPauliIntToNatList G1 ∧
      G1.N ≤ 300 * (W.proofQubits + W.ancillaQubits + 1) ^ 2 * (2 * (W.proofQubits + W.ancillaQubits) + 3 * W.gates.length + 1) + 10 ∧
      G1.terms.length ≤ 48 * G1.N + 4 ∧
      (∀ t ∈ G1.toPauliXZHam hwf, t.ops.length ≤ 6) ∧
      HasTermRadius (G1.toPauliXZHam hwf) (G1.posFn hwf) 22 ∧
      (∀ q, pauliTermDeg (G1.toPauliXZHam hwf) q ≤ 6000) ∧
      pauliHamNorm (G1.toPauliXZHam hwf) ≤ (10 ^ 20 : ℝ) * (R_total_piddock : ℝ) ^ 2 * ((G1.N : ℝ) + 1) ^ 16 ∧
      0 ≤ G1.alpha ∧
      G1.alpha + (174000 * R_total_piddock : ℕ) ≤ G1.beta ∧
      G1.beta ≤ (191000 * R_total_piddock * (G1.N + 1) ^ 3 : ℕ) ∧
      (Pyes → QMC.Reduction.groundEnergy (pauliXZHamMat (G1.toPauliXZHam hwf)) ≤ (G1.alpha : ℝ)) ∧
      (Pno → (G1.beta : ℝ) ≤ QMC.Reduction.groundEnergy (pauliXZHamMat (G1.toPauliXZHam hwf))) := by
  let n := W.proofQubits + W.ancillaQubits
  let anc : List (Fin n) := (List.finRange W.ancillaQubits).map (Fin.natAdd W.proofQubits)
  have hanc_eq : verifierAncList W = anc := rfl
  let rgs := htGatesToRealGatesPadded W.gates
  have ⟨hrgs_lo, hrgs_hi⟩ := htGatesToRealGatesPadded_length W.gates
  have hrgs_pos : 1 ≤ rgs.length := by dsimp only [rgs]; omega
  have hrgs_mat : gateListMat rgs = gateListMat (htGatesToRealGates W.output W.gates) :=
    htGatesToRealGatesPadded_mat W.output W.gates
  let gs1D := compile1DCircuit (fun i : Fin rgs.length => rgs[i.val])
  have ⟨hL1_pos, hL1_hi, h1D_loc, h1D_mat⟩ := compile1DCircuit_spec hrgs_pos (fun i : Fin rgs.length => rgs[i.val])
  have hn_le_L1 : n ≤ gs1D.length := by
    have hgen : ∀ l : List (Fin rgs.length), l.length ≤ (l.flatMap fun i => compile1DGate rgs[i.val]).length := by
      intro l; induction l with
      | nil => simp
      | cons i tl ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        have := (compile1DGate_spec rgs[i.val]).1; omega
    have h1 := hgen (List.finRange rgs.length)
    rw [List.length_finRange] at h1
    change n ≤ ((List.finRange rgs.length).flatMap fun i => compile1DGate rgs[i.val]).length
    dsimp only [n, rgs] at h1 hrgs_lo ⊢; omega
  let L₁ := gs1D.length
  let gates1D : Fin L₁ → RealGate n × Fin n := fun r => gs1D[r.val]
  have h1D_all : ∀ r : Fin L₁, ∀ q ∈ (gates1D r).1.qubits,
      q.val ≤ (gates1D r).2.val + 1 ∧ (gates1D r).2.val ≤ q.val + 1 :=
    fun r => h1D_loc (gates1D r) (List.getElem_mem r.isLt)
  let steps := buildSnakeSteps gates1D anc W.output
  let M := n * (L₁ + 1)
  let T_s := steps.length
  have hT_eq : T_s = n + 11 * n * L₁ + (W.output.val + 1) := buildSnakeSteps_length gates1D anc W.output
  have hT : 1 ≤ T_s := by omega
  obtain ⟨G1, hwf, hsome, hN_eq, hlen_le, h6_le, hrad, hdeg, hnorm, halpha_eq, hbeta_eq, hE_approx⟩ :=
    snakeFlatToGridPauliInt_spec hn hL1_pos gates1D h1D_all anc W.output
  have hstage1_eq : stage1Flat (circuitFlat (RawEncoding.eraseVerifier W)) = gridPauliIntToNatList G1 := by
    unfold stage1Flat snakeFlatToPauli6Int
    rw [htFlatToRealFlat_circuitFlat W, realFlatTo1DFlat_eq W.output rgs hrgs_pos (by dsimp only [rgs]; omega),
      real1DFlatToSnakeFlat_eq W.output gs1D hL1_pos hn_le_L1]
    exact congrArg (fun o => match o with | some G => gridPauliIntToNatList G | none => []) hsome
  -- Exact polynomial bound on `G1.N = M + T_s`
  have hT_le_N : T_s ≤ G1.N := by dsimp only [T_s, M, steps] at hN_eq ⊢; omega
  have hN_bound : G1.N ≤ 300 * (n + 1) ^ 2 * (2 * n + 3 * W.gates.length + 1) + 10 := by
    have hL1_le' : L₁ ≤ 19 * (n + 1) * (2 * n + 3 * W.gates.length + 1) := by
      have h1 : 18 * n + 1 ≤ 19 * (n + 1) := by omega
      have h2 := Nat.mul_le_mul h1 (by dsimp only [rgs, n]; omega : rgs.length ≤ 2 * n + 3 * W.gates.length + 1)
      exact le_trans hL1_hi h2
    have hM_le : M ≤ (n + 1) * (L₁ + 1) := Nat.mul_le_mul_right _ (by omega)
    have hTs_le : T_s ≤ 12 * (n + 1) * (L₁ + 1) + 2 * (n + 1) := by
      have ho : W.output.val + 1 ≤ n := W.output.isLt
      have h11 : 11 * n * L₁ ≤ 11 * (n + 1) * (L₁ + 1) :=
        Nat.mul_le_mul (by omega : 11 * n ≤ 11 * (n + 1)) (by omega : L₁ ≤ L₁ + 1)
      rw [hT_eq]; nlinarith only [ho, h11]
    have hpos : 1 ≤ (n + 1) * (2 * n + 3 * W.gates.length + 1) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have h13 : 13 * (n + 1) * (L₁ + 1) + 2 * (n + 1) ≤ 300 * (n + 1) ^ 2 * (2 * n + 3 * W.gates.length + 1) + 10 := by
      have hL1p : L₁ + 1 ≤ 20 * (n + 1) * (2 * n + 3 * W.gates.length + 1) := by
        nlinarith only [hL1_le', hpos]
      have hmul := Nat.mul_le_mul_left (13 * (n + 1)) hL1p
      have heq : 13 * (n + 1) * (20 * (n + 1) * (2 * n + 3 * W.gates.length + 1)) =
          260 * (n + 1) ^ 2 * (2 * n + 3 * W.gates.length + 1) := by ring
      have h2n : 2 * (n + 1) ≤ 40 * (n + 1) ^ 2 * (2 * n + 3 * W.gates.length + 1) := by
        nlinarith only [hpos]
      nlinarith only [hmul, heq, h2n]
    have hN_eq' : G1.N = M + T_s := hN_eq
    nlinarith only [hN_eq', hM_le, hTs_le, h13]
  have h1D_eq_rgs : circuitPrefix (fun r : Fin L₁ => (gates1D r).1.mat) L₁ (le_refl _) =
      gateListMat (htGatesToRealGates W.output W.gates) := by
    have ha : circuitPrefix (fun r : Fin L₁ => (gates1D r).1.mat) L₁ (le_refl _) =
        gateListMat (gs1D.map Prod.fst) := by
      have hb := gateListMat_eq_circuitPrefix (gs1D.map Prod.fst)
      have hlen_m : (gs1D.map Prod.fst).length = L₁ := by simp [L₁]
      rw [← hb]
      have hgen : ∀ (k : ℕ) (hk1 : k ≤ L₁) (hk2 : k ≤ (gs1D.map Prod.fst).length),
          circuitPrefix (fun r : Fin L₁ => (gates1D r).1.mat) k hk1 =
          circuitPrefix (fun i : Fin (gs1D.map Prod.fst).length => ((gs1D.map Prod.fst)[i.val]).mat) k hk2 := by
        intro k; induction k with
        | zero => intro _ _; simp [circuitPrefix]
        | succ k ih =>
          intro hk1 hk2; simp only [circuitPrefix, ih (by omega) (by omega), gates1D, List.getElem_map]
      exact (hgen L₁ (le_refl L₁) (by omega)).trans (by congr 1; exact hlen_m.symm)
    rw [ha, h1D_mat, gateListMat_eq_circuitPrefix, hrgs_mat]
  obtain ⟨hYes_loc, hNo_loc⟩ := stage1_snake_yes_no hn gates1D anc W.output _ h1D_eq_rgs hT
  have hR_ge30 := thirty_le_R_total_piddock
  have hT1_ge1 : 1 ≤ (T_s + 1) ^ 3 := Nat.one_le_pow 3 (T_s + 1) (by omega)
  have hR_pos : (0 : ℝ) < (R_total_piddock : ℝ) := by exact_mod_cast (by omega : 0 < R_total_piddock)
  have hP0_pos : (0 : ℝ) < 16 * (stage1P0 T_s : ℝ) := by dsimp only [stage1P0]; push_cast; positivity
  refine ⟨G1, hwf, hstage1_eq, hN_bound, by omega, h6_le, hrad, hdeg,
    le_trans hnorm (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : T_s + 1 ≤ G1.N + 1)) 16) (by positivity)),
    by rw [halpha_eq]; exact Nat.cast_nonneg _,
    by rw [halpha_eq, hbeta_eq]; exact_mod_cast (by nlinarith only [hT1_ge1] : 17000 * R_total_piddock * (T_s + 1) ^ 3 + 174000 * R_total_piddock ≤ 191000 * R_total_piddock * (T_s + 1) ^ 3),
    by rw [hbeta_eq]; exact_mod_cast Nat.mul_le_mul_left (191000 * R_total_piddock) (Nat.pow_le_pow_left (by omega : T_s + 1 ≤ G1.N + 1) 3),
    ?_, ?_⟩
  · -- YES case: `groundEnergy ≤ G1.alpha`!
    intro hY
    have hE_loc := hYes_loc (by rw [← hanc_eq]; exact hY_real hY)
    have hmul : 16 * (stage1P0 T_s : ℝ) *
        QMC.Reduction.groundEnergy ((clockEnc M T_s)ᴴ * pauliXZHamMat (snakeLocalPauliHam steps hT W.output) * clockEnc M T_s) ≤
        16000 * (R_total_piddock : ℝ) * ((T_s : ℝ) + 1) ^ 3 := by
      calc 16 * (stage1P0 T_s : ℝ) * _
          ≤ 16 * (stage1P0 T_s : ℝ) * ((1 / 144) / ((T_s : ℝ) + 1)) := mul_le_mul_of_nonneg_left hE_loc hP0_pos.le
        _ = 16000 * (R_total_piddock : ℝ) * ((T_s : ℝ) + 1) ^ 3 := by
            dsimp only [stage1P0]; push_cast; field_simp [show (T_s : ℝ) + 1 ≠ 0 by positivity]; ring
    have habs := (abs_le.mp hE_approx).2
    rw [halpha_eq]; push_cast
    have hT1_ge1R : (1 : ℝ) ≤ ((T_s : ℝ) + 1) ^ 3 := by exact_mod_cast hT1_ge1
    have hR30R : (30 : ℝ) ≤ (R_total_piddock : ℝ) := by exact_mod_cast hR_ge30
    nlinarith only [habs, hmul, hT1_ge1R, hR30R]
  · -- NO case: `G1.beta ≤ groundEnergy`!
    intro hN
    have hE_loc := hNo_loc (by rw [← hanc_eq]; exact hN_real hN)
    have hmul : 192000 * (R_total_piddock : ℝ) * ((T_s : ℝ) + 1) ^ 3 ≤
        16 * (stage1P0 T_s : ℝ) *
          QMC.Reduction.groundEnergy ((clockEnc M T_s)ᴴ * pauliXZHamMat (snakeLocalPauliHam steps hT W.output) * clockEnc M T_s) := by
      calc 192000 * (R_total_piddock : ℝ) * ((T_s : ℝ) + 1) ^ 3
          = 16 * (stage1P0 T_s : ℝ) * (1 / (12 * ((T_s : ℝ) + 1))) := by
            dsimp only [stage1P0]; push_cast; field_simp [show (T_s : ℝ) + 1 ≠ 0 by positivity]; ring
        _ ≤ 16 * (stage1P0 T_s : ℝ) * _ := mul_le_mul_of_nonneg_left hE_loc hP0_pos.le
    have habs := (abs_le.mp hE_approx).1
    rw [hbeta_eq]; push_cast
    have hT1_ge1R : (1 : ℝ) ≤ ((T_s : ℝ) + 1) ^ 3 := by exact_mod_cast hT1_ge1
    have hR30R : (30 : ℝ) ≤ (R_total_piddock : ℝ) := by exact_mod_cast hR_ge30
    nlinarith only [habs, hmul, hT1_ge1R, hR30R]

/-- **MASTER STAGE 1 SPECTRAL SOUNDNESS THEOREM (`stage1_spec`)**:
    For ANY `V : Verifier gatesG2`, running our 100% constructive integer compiler `stage1Flat`
    on `circuitFlat (RawEncoding.eraseVerifier (htCompileVerifier (ampFlipVerifierG2 V)))`
    produces `gridPauliIntToNatList G1` for a well-formed `≤ 6`-local `GridPauliInt` with:
    - radius `≤ 22`, degree `≤ 6000`, `terms.length ≤ 48 * G1.N + 4`, polynomial `pauliHamNorm`,
    - exact integer thresholds `0 ≤ G1.alpha < G1.beta` with `G1.beta - G1.alpha ≥ 174000 * R_total_piddock`,
    - exact YES (`≤ G1.alpha`) and NO (`≥ G1.beta`) ground-energy soundness! -/
theorem stage1_spec (V : Verifier gatesG2) :
    let W := htCompileVerifier (ampFlipVerifierG2 V)
    ∃ (G1 : GridPauliInt) (hwf : G1.WellFormed),
      stage1Flat (circuitFlat (RawEncoding.eraseVerifier W)) = gridPauliIntToNatList G1 ∧
      G1.N ≤ 300 * (W.proofQubits + W.ancillaQubits + 1) ^ 2 * (2 * (W.proofQubits + W.ancillaQubits) + 3 * W.gates.length + 1) + 10 ∧
      G1.terms.length ≤ 48 * G1.N + 4 ∧
      (∀ t ∈ G1.toPauliXZHam hwf, t.ops.length ≤ 6) ∧
      HasTermRadius (G1.toPauliXZHam hwf) (G1.posFn hwf) 22 ∧
      (∀ q, pauliTermDeg (G1.toPauliXZHam hwf) q ≤ 6000) ∧
      pauliHamNorm (G1.toPauliXZHam hwf) ≤ (10 ^ 20 : ℝ) * (R_total_piddock : ℝ) ^ 2 * ((G1.N : ℝ) + 1) ^ 16 ∧
      0 ≤ G1.alpha ∧
      G1.alpha + (174000 * R_total_piddock : ℕ) ≤ G1.beta ∧
      G1.beta ≤ (191000 * R_total_piddock * (G1.N + 1) ^ 3 : ℕ) ∧
      (V.AcceptsSomeProof (2 / 3) →
        QMC.Reduction.groundEnergy (pauliXZHamMat (G1.toPauliXZHam hwf)) ≤ (G1.alpha : ℝ)) ∧
      (V.AcceptsAllProofsAtMost (1 / 3) →
        (G1.beta : ℝ) ≤ QMC.Reduction.groundEnergy (pauliXZHamMat (G1.toPauliXZHam hwf))) := by
  obtain ⟨hn, _, hY_real, hN_real⟩ := htCompiled_to_realGates_yes_no V
  exact stage1_spec_of_ht (htCompileVerifier (ampFlipVerifierG2 V)) hn hY_real hN_real

/-! ### 3D. Stage 1 `BImp.Run` TM2 Computability (`stage1Code_polyTimeComputable`, `stage01Code_uniform`) -/

@[simp] lemma ImpState.setReg_mem (s : ImpState) (r : Fin 16) (v : ℕ) : (s.setReg r v).mem = s.mem := rfl
@[simp] lemma ImpState.setReg_out (s : ImpState) (r : Fin 16) (v : ℕ) : (s.setReg r v).out = s.out := rfl

@[simp] lemma encZ_ofNat (m : ℕ) : encZ (m : ℤ) = 2 * m := by
  unfold encZ; simp

lemma encZ_neg_pos {m : ℕ} (hm : 0 < m) : encZ (-(m : ℤ)) = 2 * m + 1 := by
  unfold encZ
  have hlt : -(m : ℤ) < 0 := by omega
  simp [hlt, hm.ne']

lemma nat_log2_le_exp_poly {v L C D E K : ℕ}
    (hv : v ≤ C * 2 ^ (D * (L + 1)) * (L + 1) ^ E + K) :
    Nat.log 2 v ≤ (D + E + 1) * L + (D + E + C + K + 10) := by
  have hL : (L + 1) ^ E ≤ 2 ^ (E * (L + 1)) := by
    rw [Nat.mul_comm E (L + 1), Nat.pow_mul]; exact Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) E
  have hC : C ≤ 2 ^ C := le_of_lt Nat.lt_two_pow_self
  have hprod : C * 2 ^ (D * (L + 1)) * (L + 1) ^ E ≤ 2 ^ (C + D * (L + 1) + E * (L + 1)) := by
    calc C * 2 ^ (D * (L + 1)) * (L + 1) ^ E
        ≤ 2 ^ C * 2 ^ (D * (L + 1)) * 2 ^ (E * (L + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) hL
      _ = 2 ^ (C + D * (L + 1) + E * (L + 1)) := by rw [← Nat.pow_add, ← Nat.pow_add]
  have ha : C + D * (L + 1) + E * (L + 1) ≤ (D + E + 1) * L + (D + E + C + K + 8) := by
    have h1 : D * (L + 1) + E * (L + 1) = (D + E) * L + (D + E) := by ring
    have h2 : (D + E) * L ≤ (D + E + 1) * L := Nat.mul_le_mul_right L (by omega)
    omega
  have hb : K ≤ (D + E + 1) * L + (D + E + C + K + 8) := by omega
  have h2a := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha
  have h2b := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hb
  have hsum : v < 2 ^ ((D + E + 1) * L + (D + E + C + K + 9)) := by
    rw [show (D + E + 1) * L + (D + E + C + K + 9) = ((D + E + 1) * L + (D + E + C + K + 8)) + 1 by omega, pow_succ']
    have hK : K < 2 ^ K := Nat.lt_two_pow_self
    omega
  by_cases hv0 : v = 0
  · subst hv0; simp
  · have hlog : Nat.log 2 v < (D + E + 1) * L + (D + E + C + K + 9) :=
      (Nat.log_lt_iff_lt_pow (by decide) hv0).mpr hsum
    omega

lemma bitsOfNat_length_le_exp_poly {v L C D E K : ℕ}
    (hv : v ≤ C * 2 ^ (D * (L + 1)) * (L + 1) ^ E + K) :
    (bitsOfNat v).length ≤ (D + E + 1) * L + (D + E + C + K + 11) := by
  have h1 := bitsOfNat_length_le_log v
  have h2 := nat_log2_le_exp_poly hv
  omega

/-- Generic `List.flatMap` reversal helper for `List.range`. -/
lemma range_reverse_flatMap {α : Type*} (len : ℕ) (f : ℕ → List α) :
    (List.range len).reverse.flatMap f =
      (List.range len).flatMap (fun j => f (len - 1 - j)) := by
  induction len with
  | zero => simp
  | succ k ih =>
      conv_lhs => rw [List.range_succ]
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.flatMap_cons, ih]
      conv_rhs => rw [List.range_succ_eq_map, List.flatMap_cons]
      have h0 : k + 1 - 1 - 0 = k := by omega
      rw [h0]
      congr 1
      rw [List.flatMap_map]
      refine List.flatMap_congr fun j hj => ?_
      simp only [List.mem_range] at hj
      simp only [Function.comp_apply, show k + 1 - 1 - (j + 1) = k - 1 - j by omega]

lemma memRead_append_buf {mem : List ℕ} {base : ℕ} {acc seg : List ℕ}
    (h1 : ∀ j (hj : j < acc.length), memRead mem (base + j) = acc[j])
    (h2 : ∀ j (hj : j < seg.length), memRead mem (base + acc.length + j) = seg[j]) :
    ∀ j (hj : j < (acc ++ seg).length), memRead mem (base + j) = (acc ++ seg)[j] := by
  intro j hj
  by_cases hlt : j < acc.length
  · rw [List.getElem_append_left hlt]; exact h1 j hlt
  · rw [List.getElem_append_right (by omega)]
    have hidx : base + j = base + acc.length + (j - acc.length) := by omega
    rw [hidx]; exact h2 (j - acc.length) (by simp only [List.length_append] at hj; omega)

/-- Reusable buffer-append specialization of `pushOutList_run`: directly proves `mem[base + j] = (acc ++ seg)[j]`! -/
lemma pushOutList_run_append (es : List RExpr) (s : ImpState) (base : ℕ) (acc seg : List ℕ) (V M : ℕ)
    (hr13 : s.regs 13 = base) (hr14 : s.regs 14 = acc.length)
    (h14 : ∀ e ∈ es, e.noReg 14 = true) (hnl : ∀ e ∈ es, e.noLoad = true)
    (hV : ∀ e ∈ es, e.maxVal s.regs s.mem ≤ V)
    (hseg : es.map (fun e => e.eval s.regs s.mem) = seg)
    (hblV : base + acc.length + es.length ≤ V) (hblM : base + acc.length + es.length ≤ M)
    (hmo : ∀ j (hj : j < acc.length), memRead s.mem (base + j) = acc[j]) :
    ∃ s' : ImpState,
      (pushOutList es).Run s s' ((es.map fun e => e.steps + 8).sum + 1) V M ∧
      s'.out = s.out ∧
      s'.regs 14 = (acc ++ seg).length ∧
      (∀ r, r ≠ 14 → s'.regs r = s.regs r) ∧
      (∀ j, j < base → memRead s'.mem j = memRead s.mem j) ∧
      (∀ j (hj : j < (acc ++ seg).length), memRead s'.mem (base + j) = (acc ++ seg)[j]) := by
  obtain ⟨s', hrun, ho, hr14', hregs, hlo, hhi⟩ := pushOutList_run es s base acc.length V M
    hr13 hr14 h14 hnl hV hblV hblM
  have hseg_len : seg.length = es.length := by rw [← hseg, List.length_map]
  refine ⟨s', hrun, ho, by rw [List.length_append, hseg_len]; exact hr14', hregs,
    fun j hj => hlo j (by omega),
    memRead_append_buf (fun j hj => by rw [hlo (base + j) (by omega)]; exact hmo j hj)
      (fun j hj => by
        rw [hhi j (by omega)]
        have hj' : j < (es.map fun e => e.eval s.regs s.mem).length := by rw [hseg]; exact hj
        have hget : seg[j]'hj = (es.map fun e => e.eval s.regs s.mem)[j]'hj' := by
          subst hseg; rfl
        rw [hget, List.getElem_map])⟩

/-! #### 3D.1: `htUnaryToRealCode_polyTimeComputable` -/

def htFlatToRealLoopBody : BImp :=
  .ifNz (.reg 1)
    (.ifNz (.lt (.reg 9) (.reg 0))
      (bSeq [
        .assign 10 (.load (.reg 9)),
        .ifNz (.eq (.reg 10) (.const 0))
          (.ifNz (.lt (.add (.reg 9) (.const 1)) (.reg 0))
            (bSeq [
              .assign 11 (.load (.add (.reg 9) (.const 1))),
              .ifNz (.lt (.reg 11) (.reg 6))
                (bSeq [
                  pushOutList [.const 0, .reg 11, .const 0, .const 0],
                  .assign 9 (.add (.reg 9) (.const 2))
                ])
                (.assign 1 (.const 0))
            ])
            (.assign 1 (.const 0)))
          (.ifNz (.eq (.reg 10) (.const 1))
            (.ifNz (.lt (.add (.reg 9) (.const 3)) (.reg 0))
              (bSeq [
                .assign 11 (.load (.add (.reg 9) (.const 1))),
                .assign 12 (.load (.add (.reg 9) (.const 2))),
                .assign 15 (.load (.add (.reg 9) (.const 3))),
                .assign 10 (.mul (.lt (.reg 11) (.reg 6)) (.mul (.lt (.reg 12) (.reg 6)) (.lt (.reg 15) (.reg 6)))),
                .ifNz (.reg 10)
                  (bSeq [
                    pushOutList [.const 0, .reg 15, .const 0, .const 0,
                                 .const 2, .reg 11, .reg 12, .reg 15,
                                 .const 0, .reg 15, .const 0, .const 0],
                    .assign 9 (.add (.reg 9) (.const 4))
                  ])
                  (.assign 1 (.const 0))
              ])
              (.assign 1 (.const 0)))
            (.assign 1 (.const 0)))
      ])
      (.assign 1 (.const 0)))
    .skip

def htFlatToRealBImp : BImp :=
  bSeq [
    .assign 13 (.reg 0),
    .assign 14 (.const 0),
    .ifNz (.lt (.const 3) (.reg 0))
      (bSeq [
        .assign 2 (.load (.const 0)),
        .assign 3 (.load (.const 1)),
        .assign 4 (.load (.const 2)),
        .assign 5 (.load (.const 3)),
        .assign 6 (.add (.reg 2) (.reg 3)),
        .assign 1 (.lt (.const 0) (.reg 6)),
        .assign 1 (.mul (.reg 1) (.lt (.reg 4) (.reg 6))),
        .assign 1 (.mul (.reg 1) (.lt (.reg 5) (.add (.reg 0) (.const 1)))),
        .ifNz (.reg 1)
          (bSeq [
            pushOutList [.reg 2, .reg 3, .reg 4, .const 0],
            .forLoop 7 8 (.reg 6)
              (pushOutList [.const 0, .reg 7, .const 0, .const 0, .const 0, .reg 7, .const 0, .const 0]),
            .assign 9 (.const 4),
            .forLoop 7 8 (.reg 5) htFlatToRealLoopBody,
            .assign 10 (.mul (.reg 1) (.eq (.reg 9) (.reg 0))),
            .ifNz (.reg 10)
              (.store (.add (.reg 13) (.const 3)) (.div (.sub (.reg 14) (.const 4)) (.const 4)))
              (.assign 14 (.const 0))
          ])
          .skip
      ])
      .skip
  ]

lemma htFlatToRealBImp_ok : htFlatToRealBImp.ok = true := by decide

set_option maxHeartbeats 800000 in
lemma htFlatToRealLoop_run (L V M : ℕ) (xs : List ℕ) (n g : ℕ)
    (h4xs : 4 ≤ xs.length) (hxs_len : xs.length ≤ L) (hxs_le : ∀ x ∈ xs, x ≤ L)
    (hn_le : n ≤ 2 * L) (hg_le : g ≤ L)
    (hV : 40 * L + 40 ≤ V) (hM : 40 * L + 40 ≤ M)
    (st0 : ImpState) (pref : List ℕ)
    (hr0 : st0.regs 0 = xs.length) (hr1 : st0.regs 1 = 1) (hr5 : st0.regs 5 = g)
    (hr6 : st0.regs 6 = n) (hr9 : st0.regs 9 = 4) (hr13 : st0.regs 13 = xs.length)
    (hr14 : st0.regs 14 = pref.length) (hpref_len : pref.length ≤ 4 + 16 * L)
    (hout : st0.out = [])
    (hmem_in : ∀ j (hj : j < xs.length), memRead st0.mem j = xs[j])
    (hmem_out : ∀ j (hj : j < pref.length), memRead st0.mem (xs.length + j) = pref[j]) :
    ∃ sf : ImpState,
      (BImp.forLoop 7 8 (.reg 5) htFlatToRealLoopBody).Run st0 sf (1 + 1 + (2 + g * (300 + 8) + 4)) V M ∧
      sf.out = [] ∧ sf.regs 0 = xs.length ∧ sf.regs 9 ≤ xs.length ∧ sf.regs 13 = xs.length ∧
      match htFlatToRealFlatAux n g (xs.drop 4) with
      | some (rgs, tail) =>
          sf.regs 1 = 1 ∧ sf.regs 9 + tail.length = xs.length ∧
          sf.regs 14 = pref.length + rgs.length ∧ rgs.length ≤ 12 * g ∧
          (∀ j (hj : j < (pref ++ rgs).length), memRead sf.mem (xs.length + j) = (pref ++ rgs)[j])
      | none => sf.regs 1 = 0 := by
  let Inv : ℕ → ImpState → Prop := fun k st =>
    st.out = [] ∧ st.regs 0 = xs.length ∧ st.regs 6 = n ∧ st.regs 9 ≤ xs.length ∧ st.regs 13 = xs.length ∧
    (∀ j (hj : j < xs.length), memRead st.mem j = xs[j]) ∧
    match htFlatToRealFlatAux n k (xs.drop 4) with
    | some (rgs, tail) =>
        st.regs 1 = 1 ∧ st.regs 9 + tail.length = xs.length ∧ 4 ≤ st.regs 9 ∧
        st.regs 14 = pref.length + rgs.length ∧ rgs.length ≤ 12 * k ∧
        tail = xs.drop (st.regs 9) ∧
        (∀ j (hj : j < (pref ++ rgs).length), memRead st.mem (xs.length + j) = (pref ++ rgs)[j])
    | none => st.regs 1 = 0
  have haux_step : ∀ k (rest : List ℕ),
      htFlatToRealFlatAux n (k + 1) rest =
      match htFlatToRealFlatAux n k rest with
      | none => none
      | some (rgs, tail) =>
          match htFlatToRealFlatAux n 1 tail with
          | none => none
          | some (one, tail') => some (rgs ++ one, tail') := by
    intro k
    induction k with
    | zero =>
        intro rest
        simp only [htFlatToRealFlatAux]
        cases h1 : htFlatToRealFlatAux n 1 rest with
        | none => rfl
        | some p => rcases p with ⟨one, tail'⟩; simp
    | succ k ih =>
        intro rest
        cases rest with
        | nil => simp [htFlatToRealFlatAux]
        | cons t tl =>
            cases t with
            | zero =>
                cases tl with
                | nil => simp [htFlatToRealFlatAux]
                | cons w0 tl' =>
                    simp only [htFlatToRealFlatAux]
                    split_ifs with hw
                    · rw [ih tl']
                      cases htFlatToRealFlatAux n k tl' with
                      | none => simp
                      | some p =>
                          rcases p with ⟨rgs, tail⟩
                          simp only [Option.map_some]
                          cases htFlatToRealFlatAux n 1 tail with
                          | none => simp
                          | some q => rcases q with ⟨one, tail'⟩; simp [List.append_assoc]
                    · simp
            | succ t' =>
                cases t' with
                | zero =>
                    cases tl with
                    | nil => simp [htFlatToRealFlatAux]
                    | cons a tl1 =>
                      cases tl1 with
                      | nil => simp [htFlatToRealFlatAux]
                      | cons b tl2 =>
                        cases tl2 with
                        | nil => simp [htFlatToRealFlatAux]
                        | cons c tl3 =>
                            change htFlatToRealFlatAux n (k + 1 + 1) (1 :: a :: b :: c :: tl3) =
                              match htFlatToRealFlatAux n (k + 1) (1 :: a :: b :: c :: tl3) with
                              | none => none
                              | some (rgs, tail) =>
                                  match htFlatToRealFlatAux n 1 tail with
                                  | none => none
                                  | some (one, tail') => some (rgs ++ one, tail')
                            simp only [htFlatToRealFlatAux]
                            split_ifs with hw
                            · rw [ih tl3]
                              cases htFlatToRealFlatAux n k tl3 with
                              | none => simp
                              | some p =>
                                  rcases p with ⟨rgs, tail⟩
                                  simp only [Option.map_some]
                                  cases htFlatToRealFlatAux n 1 tail with
                                  | none => simp
                                  | some q => rcases q with ⟨one, tail'⟩; simp [List.append_assoc]
                            · simp
                | succ _ => simp [htFlatToRealFlatAux]
  obtain ⟨sf, hInvF, hRunF⟩ := BImp.Run.forLoop (i := 7) (limReg := 8) (lim := .reg 5)
    (body := htFlatToRealLoopBody) (s := st0) (N := g) (K := 300) (V := V) (M := M) Inv
    (by simp [RExpr.eval, hr5]) (by simp [RExpr.maxVal, hr5]; omega) (by omega)
    (by
      refine ⟨hout, by simp [ImpState.setReg, hr0], by simp [ImpState.setReg, hr6],
        by simp [ImpState.setReg, hr9, h4xs],
        by simp [ImpState.setReg, hr13], hmem_in, ?_⟩
      simp only [htFlatToRealFlatAux, ImpState.setReg,
        Function.update_of_ne (by decide : (1 : Fin 16) ≠ 7),
        Function.update_of_ne (by decide : (1 : Fin 16) ≠ 8),
        Function.update_of_ne (by decide : (9 : Fin 16) ≠ 7),
        Function.update_of_ne (by decide : (9 : Fin 16) ≠ 8),
        Function.update_of_ne (by decide : (14 : Fin 16) ≠ 7),
        Function.update_of_ne (by decide : (14 : Fin 16) ≠ 8),
        hr1, hr9, hr14, List.length_drop, List.length_nil, add_zero, Nat.mul_zero, List.append_nil]
      exact ⟨by simp, by omega, le_rfl, by simp, le_rfl, by simp, hmem_out⟩)
    (fun k hk st hinv => by
      rcases hinv with ⟨ho, h0, h6, h9le, h13, hmi, hmatch⟩
      dsimp only [Inv]
      cases hprev : htFlatToRealFlatAux n k (xs.drop 4) with
      | none =>
          rw [hprev] at hmatch
          refine ⟨st, (BImp.Run.ifNz_false (c := .reg 1) (e := .skip)
            (by simp [RExpr.eval, hmatch]) (by simp [RExpr.maxVal, hmatch]) (BImp.Run.skip st V M)).mono
            (by simp [RExpr.steps]) le_rfl le_rfl,
            ho, by simp [ImpState.setReg, h0], by simp [ImpState.setReg, h6],
            by simp [ImpState.setReg, h9le], by simp [ImpState.setReg, h13],
            hmi, by rw [haux_step, hprev]; simp [ImpState.setReg, hmatch]⟩
      | some p =>
          rcases p with ⟨rgs, tail⟩
          rw [hprev] at hmatch
          rcases hmatch with ⟨h1, hpos_tail, h4pos, h14, hrgs_len, htail_eq, hmo⟩
          set pos := st.regs 9
          have hpos_le : pos ≤ xs.length := by omega
          have h14_le : st.regs 14 ≤ 4 + 16 * L + 12 * k := by omega
          have hmem_pos : ∀ (d : ℕ) (hd : pos + d < xs.length), memRead st.mem (pos + d) = xs[pos + d] :=
            fun d hd => hmi (pos + d) hd
          have hxs_elem : ∀ (i : ℕ) (hi : i < xs.length), xs[i] ≤ L := fun i hi => hxs_le _ (List.getElem_mem hi)
          cases htail_c : tail with
          | nil =>
              have hpos_eq : pos = xs.length := by rw [htail_c, List.length_nil] at hpos_tail; omega
              have hlt0 : (RExpr.lt (.reg 9) (.reg 0)).eval st.regs st.mem = 0 := by simp [RExpr.eval, h0, pos, hpos_eq]
              have hltV : (RExpr.lt (.reg 9) (.reg 0)).maxVal st.regs st.mem ≤ V := by
                simp only [RExpr.maxVal, h0, pos, hpos_eq, max_le_iff]; omega
              have hass0 : (BImp.assign 1 (.const 0)).Run st (st.setReg 1 0) 2 V M :=
                BImp.Run.assign rfl (by simp [RExpr.maxVal])
              refine ⟨st.setReg 1 0, ?_,
                ho, by simp [ImpState.setReg, h0], by simp [ImpState.setReg, h6],
                by simp only [ImpState.setReg, Function.update_of_ne (by decide : (9 : Fin 16) ≠ 1)]; exact h9le,
                by simp [ImpState.setReg, h13],
                hmi, ?_⟩
              · exact BImp.Run.of_exists_le ⟨_,
                  BImp.Run.ifNz_true (c := .reg 1) (by simp [RExpr.eval, h1])
                    (by simp [RExpr.maxVal, h1]; omega)
                    (BImp.Run.ifNz_false (c := .lt (.reg 9) (.reg 0)) hlt0 hltV hass0),
                  by simp [RExpr.steps]⟩
              · rw [haux_step, hprev, htail_c]; simp [htFlatToRealFlatAux, ImpState.setReg]
          | cons tag tl =>
              have hpos_lt : pos < xs.length := by rw [htail_c, List.length_cons] at hpos_tail; omega
              have htag_eq : xs[pos]'hpos_lt = tag := by
                have h0' := congrArg List.head? (htail_eq.symm.trans htail_c)
                rw [List.head?_drop, List.getElem?_eq_getElem hpos_lt] at h0'
                simpa using h0'
              have htag_le : tag ≤ L := htag_eq ▸ hxs_elem pos hpos_lt
              have hlt1 : (RExpr.lt (.reg 9) (.reg 0)).eval st.regs st.mem = 1 := by simp [RExpr.eval, h0, pos, hpos_lt]
              have hltV : (RExpr.lt (.reg 9) (.reg 0)).maxVal st.regs st.mem ≤ V := by
                simp only [RExpr.maxVal, h0, pos, max_le_iff]; omega
              have hr10_run : (BImp.assign 10 (.load (.reg 9))).Run st (st.setReg 10 tag) 3 V M :=
                BImp.Run.assign (by simp [RExpr.eval, hmi pos hpos_lt, pos, htag_eq])
                  (by simp only [RExpr.maxVal, RExpr.eval, hmi pos hpos_lt, pos, htag_eq, max_le_iff]; omega)
              let st1 := st.setReg 10 tag
              have hst1_r : st1.regs 0 = xs.length ∧ st1.regs 1 = 1 ∧ st1.regs 6 = n ∧ st1.regs 9 = pos ∧
                  st1.regs 10 = tag ∧ st1.regs 13 = xs.length ∧ st1.regs 14 = pref.length + rgs.length := by
                simp [st1, ImpState.setReg, h0, h1, h6, pos, h13, h14]
              by_cases htag0 : tag = 0
              · -- H gate branch
                subst htag0
                cases htl_c : tl with
                | nil =>
                    have hpos1 : ¬(pos + 1 < xs.length) := by
                      rw [htail_c, htl_c, List.length_cons, List.length_nil] at hpos_tail; omega
                    have hass0 : (BImp.assign 1 (.const 0)).Run st1 (st1.setReg 1 0) 2 V M :=
                      BImp.Run.assign rfl (by simp [RExpr.maxVal])
                    refine ⟨st1.setReg 1 0, ?_,
                      ho, by simp [st1, ImpState.setReg, h0], by simp [st1, ImpState.setReg, h6],
                      by simp only [st1, ImpState.setReg, Function.update_of_ne (by decide : (9 : Fin 16) ≠ 1), Function.update_of_ne (by decide : (9 : Fin 16) ≠ 10)]; exact h9le,
                      by simp [st1, ImpState.setReg, h13], hmi, ?_⟩
                    · dsimp only [htFlatToRealLoopBody, bSeq]
                      exact BImp.Run.of_exists_le ⟨_,
                        BImp.Run.ifNz_true (c := .reg 1) (by simp [RExpr.eval, h1])
                          (by simp [RExpr.maxVal, h1]; omega)
                          (BImp.Run.ifNz_true (c := .lt (.reg 9) (.reg 0)) (by simp [hlt1]) hltV
                            (hr10_run.seq ((BImp.Run.ifNz_true (c := .eq (.reg 10) (.const 0))
                              (by simp [RExpr.eval, hst1_r.2.2.2.2.1])
                              (by simp [RExpr.maxVal, hst1_r.2.2.2.2.1]; omega)
                              (BImp.Run.ifNz_false (c := .lt (.add (.reg 9) (.const 1)) (.reg 0))
                                (by simp [RExpr.eval, hst1_r.1, hst1_r.2.2.2.1, hpos1])
                                (by simp only [RExpr.maxVal, RExpr.eval, hst1_r.1, hst1_r.2.2.2.1, max_le_iff]; omega) hass0)).seq (BImp.Run.skip _ V M)))),
                        by simp [RExpr.steps]⟩
                    · rw [haux_step, hprev, htail_c, htl_c]; simp [htFlatToRealFlatAux, st1, ImpState.setReg]
                | cons w0 tl' =>
                    have hpos1 : pos + 1 < xs.length := by
                      rw [htail_c, htl_c, List.length_cons, List.length_cons] at hpos_tail; omega
                    have hw0_eq : xs[pos + 1]'hpos1 = w0 := by
                      have hdrop : xs.drop (pos + 1) = w0 :: tl' := by
                        rw [← List.drop_drop, ← htail_eq, htail_c, htl_c]; rfl
                      have h0' := congrArg List.head? hdrop
                      rw [List.head?_drop, List.getElem?_eq_getElem hpos1] at h0'
                      simpa using h0'
                    have hw0_le : w0 ≤ L := hw0_eq ▸ hxs_elem (pos + 1) hpos1
                    have hr11_run : (BImp.assign 11 (.load (.add (.reg 9) (.const 1)))).Run st1 (st1.setReg 11 w0) 5 V M :=
                      BImp.Run.assign (by simp [RExpr.eval, st1, ImpState.setReg, pos, hmi (pos + 1) hpos1, hw0_eq])
                        (by simp [RExpr.maxVal, RExpr.eval, st1, ImpState.setReg, pos, hmi (pos + 1) hpos1, hw0_eq]; omega)
                    let st2 := st1.setReg 11 w0
                    by_cases hw0_lt : w0 < n
                    · obtain ⟨st3, hpush, ho3, hr14_3, hregs3, hlo3, hhi3⟩ := pushOutList_run
                        [.const 0, .reg 11, .const 0, .const 0] st2 xs.length (pref.length + rgs.length) V M
                        (by simp [st2, ImpState.setReg, hst1_r.2.2.2.2.2.1])
                        (by simp [st2, ImpState.setReg, hst1_r.2.2.2.2.2.2])
                        (by decide)
                        (by decide)
                        (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                            rcases he with rfl | rfl | rfl | rfl <;> (simp [RExpr.maxVal, st2, ImpState.setReg]; try omega))
                        (by simp only [List.length_cons, List.length_nil]; omega)
                        (by simp only [List.length_cons, List.length_nil]; omega)
                      have hpos_upd : (BImp.assign 9 (.add (.reg 9) (.const 2))).Run st3 (st3.setReg 9 (pos + 2)) 4 V M :=
                        BImp.Run.assign (by simp [RExpr.eval, hregs3 9 (by decide), st2, ImpState.setReg, hst1_r.2.2.2.1])
                          (by simp [RExpr.maxVal, RExpr.eval, hregs3 9 (by decide), st2, ImpState.setReg, hst1_r.2.2.2.1]; omega)
                      let st4 := st3.setReg 9 (pos + 2)
                      have hmi4 : ∀ j (hj : j < xs.length), memRead st4.mem j = xs[j] := fun j hj => by
                        change memRead st3.mem j = xs[j]
                        rw [hlo3 j (by omega)]; exact hmi j hj
                      have hmo4 : ∀ j (hj : j < (pref ++ (rgs ++ [0, w0, 0, 0])).length),
                          memRead st4.mem (xs.length + j) = (pref ++ (rgs ++ [0, w0, 0, 0]))[j] := by
                        rw [← List.append_assoc]
                        refine memRead_append_buf (fun j hj => by
                          change memRead st3.mem (xs.length + j) = (pref ++ rgs)[j]
                          rw [hlo3 (xs.length + j) (by simp only [List.length_append] at hj; omega)]
                          exact hmo j hj) (fun j hj => by
                          change memRead st3.mem (xs.length + (pref ++ rgs).length + j) = _
                          have hidx : xs.length + (pref ++ rgs).length + j = xs.length + (pref.length + rgs.length) + j := by
                            simp only [List.length_append]
                          rw [hidx, hhi3 j (by simpa using hj)]
                          rcases j with _ | _ | _ | _ | _
                          · simp [RExpr.eval, st2, ImpState.setReg]
                          · simp [RExpr.eval, st2, ImpState.setReg]
                          · simp [RExpr.eval, st2, ImpState.setReg]
                          · simp [RExpr.eval, st2, ImpState.setReg]
                          · simp only [List.length_cons, List.length_nil] at hj; omega)
                      refine ⟨st4, ?_,
                        ho3.trans ho,
                        by simp [st4, ImpState.setReg, hregs3 0 (by decide), st2, hst1_r.1],
                        by simp [st4, ImpState.setReg, hregs3 6 (by decide), st2, hst1_r.2.2.1],
                        by simp [st4, ImpState.setReg]; omega,
                        by simp [st4, ImpState.setReg, hregs3 13 (by decide), st2, hst1_r.2.2.2.2.2.1],
                        hmi4, ?_⟩
                      · dsimp only [htFlatToRealLoopBody, bSeq]
                        exact BImp.Run.of_exists_le ⟨_,
                          BImp.Run.ifNz_true (c := .reg 1) (by simp [RExpr.eval, h1])
                            (by simp [RExpr.maxVal, h1]; omega)
                            (BImp.Run.ifNz_true (c := .lt (.reg 9) (.reg 0)) (by simp [hlt1]) hltV
                              (hr10_run.seq ((BImp.Run.ifNz_true (c := .eq (.reg 10) (.const 0))
                                (by simp [RExpr.eval, hst1_r.2.2.2.2.1])
                                (by simp [RExpr.maxVal, hst1_r.2.2.2.2.1]; omega)
                                (BImp.Run.ifNz_true (c := .lt (.add (.reg 9) (.const 1)) (.reg 0))
                                  (by simp [RExpr.eval, hst1_r.1, hst1_r.2.2.2.1, hpos1])
                                  (by simp only [RExpr.maxVal, RExpr.eval, hst1_r.1, hst1_r.2.2.2.1, max_le_iff]; omega)
                                  (hr11_run.seq ((BImp.Run.ifNz_true (c := .lt (.reg 11) (.reg 6))
                                    (by simp [RExpr.eval, st2, ImpState.setReg, hst1_r.2.2.1, hw0_lt])
                                    (by simp [RExpr.maxVal, st2, ImpState.setReg, hst1_r.2.2.1]; omega)
                                    (hpush.seq (hpos_upd.seq (BImp.Run.skip st4 V M)))).seq (BImp.Run.skip st4 V M))))).seq (BImp.Run.skip st4 V M)))),
                          by simp [RExpr.steps]⟩
                      · rw [haux_step, hprev, htail_c, htl_c]
                        simp only [htFlatToRealFlatAux, hw0_lt, ↓reduceIte, Option.map_some, List.append_nil]
                        refine ⟨by simp [st4, ImpState.setReg, hregs3 1 (by decide), st2, hst1_r.2.1],
                          by simp [st4, ImpState.setReg]; rw [htail_c, htl_c, List.length_cons, List.length_cons] at hpos_tail; omega,
                          by simp [st4, ImpState.setReg]; omega,
                          by simp [st4, ImpState.setReg, hr14_3, List.length_append]; omega,
                          by simp [List.length_append]; omega,
                          by simp only [st4, ImpState.setReg, Function.update_of_ne (by decide : (9 : Fin 16) ≠ 7), Function.update_self]
                             rw [← List.drop_drop, ← htail_eq, htail_c, htl_c]; rfl,
                          hmo4⟩
                    · -- w0 ≥ n failure
                      have hass0 : (BImp.assign 1 (.const 0)).Run st2 (st2.setReg 1 0) 2 V M :=
                        BImp.Run.assign rfl (by simp [RExpr.maxVal])
                      refine ⟨st2.setReg 1 0, ?_,
                        ho, by simp [st2, st1, ImpState.setReg, h0], by simp [st2, st1, ImpState.setReg, h6],
                        by simp only [st2, st1, ImpState.setReg, Function.update_of_ne (by decide : (9 : Fin 16) ≠ 1), Function.update_of_ne (by decide : (9 : Fin 16) ≠ 11), Function.update_of_ne (by decide : (9 : Fin 16) ≠ 10)]; exact h9le,
                        by simp [st2, st1, ImpState.setReg, h13], hmi, ?_⟩
                      · dsimp only [htFlatToRealLoopBody, bSeq]
                        exact BImp.Run.of_exists_le ⟨_,
                          BImp.Run.ifNz_true (c := .reg 1) (by simp [RExpr.eval, h1])
                            (by simp [RExpr.maxVal, h1]; omega)
                            (BImp.Run.ifNz_true (c := .lt (.reg 9) (.reg 0)) (by simp [hlt1]) hltV
                              (hr10_run.seq ((BImp.Run.ifNz_true (c := .eq (.reg 10) (.const 0))
                                (by simp [RExpr.eval, hst1_r.2.2.2.2.1])
                                (by simp [RExpr.maxVal, hst1_r.2.2.2.2.1]; omega)
                                (BImp.Run.ifNz_true (c := .lt (.add (.reg 9) (.const 1)) (.reg 0))
                                  (by simp [RExpr.eval, hst1_r.1, hst1_r.2.2.2.1, hpos1])
                                  (by simp only [RExpr.maxVal, RExpr.eval, hst1_r.1, hst1_r.2.2.2.1, max_le_iff]; omega)
                                  (hr11_run.seq ((BImp.Run.ifNz_false (c := .lt (.reg 11) (.reg 6))
                                    (by simp [RExpr.eval, st2, ImpState.setReg, hst1_r.2.2.1, hw0_lt])
                                    (by simp [RExpr.maxVal, st2, ImpState.setReg, hst1_r.2.2.1]; omega) hass0).seq (BImp.Run.skip _ V M))))).seq (BImp.Run.skip _ V M)))),
                          by simp [RExpr.steps]⟩
                      · rw [haux_step, hprev, htail_c, htl_c]; simp [htFlatToRealFlatAux, hw0_lt, st2, st1, ImpState.setReg]
              · by_cases htag1 : tag = 1
                · -- Toffoli gate branch
                  subst htag1
                  have hif_t0_c : (RExpr.eq (.reg 10) (.const 0)).eval st1.regs st1.mem = 0 := by simp [RExpr.eval, hst1_r.2.2.2.2.1]
                  have hif_t0_V : (RExpr.eq (.reg 10) (.const 0)).maxVal st1.regs st1.mem ≤ V := by
                    simp [RExpr.maxVal, hst1_r.2.2.2.2.1]; omega
                  by_cases hpos3 : pos + 3 < xs.length
                  · -- Enough words: `tl = a :: b :: c :: tl'`
                    have htl_len : 3 ≤ tl.length := by rw [htail_c, List.length_cons] at hpos_tail; omega
                    rcases tl with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl'⟩⟩⟩
                    · simp at htl_len
                    · simp at htl_len
                    · simp at htl_len
                    · have ha_eq : xs[pos + 1]'(by omega) = a := by
                        have h : (xs.drop (pos + 1)).head? = some a := by
                          rw [← List.drop_drop, ← htail_eq, htail_c]; rfl
                        rw [List.head?_drop, List.getElem?_eq_getElem (by omega)] at h
                        simpa using h
                      have hb_eq : xs[pos + 2]'(by omega) = b := by
                        have h : (xs.drop (pos + 2)).head? = some b := by
                          rw [← List.drop_drop, ← htail_eq, htail_c]; rfl
                        rw [List.head?_drop, List.getElem?_eq_getElem (by omega)] at h
                        simpa using h
                      have hc_eq : xs[pos + 3]'hpos3 = c := by
                        have h : (xs.drop (pos + 3)).head? = some c := by
                          rw [← List.drop_drop, ← htail_eq, htail_c]; rfl
                        rw [List.head?_drop, List.getElem?_eq_getElem hpos3] at h
                        simpa using h
                      have ha_le : a ≤ L := ha_eq ▸ hxs_elem (pos + 1) (by omega)
                      have hb_le : b ≤ L := hb_eq ▸ hxs_elem (pos + 2) (by omega)
                      have hc_le : c ≤ L := hc_eq ▸ hxs_elem (pos + 3) hpos3
                      have hr11 := BImp.Run.assign (dst := 11) (e := .load (.add (.reg 9) (.const 1))) (s := st1) (v := a) (V := V) (M := M)
                        (by simp [RExpr.eval, st1, ImpState.setReg, pos, hmi (pos + 1) (by omega), ha_eq])
                        (by simp [RExpr.maxVal, RExpr.eval, st1, ImpState.setReg, pos, hmi (pos + 1) (by omega), ha_eq]; omega)
                      let st2 := st1.setReg 11 a
                      have hr12 := BImp.Run.assign (dst := 12) (e := .load (.add (.reg 9) (.const 2))) (s := st2) (v := b) (V := V) (M := M)
                        (by simp [RExpr.eval, st2, st1, ImpState.setReg, pos, hmi (pos + 2) (by omega), hb_eq])
                        (by simp [RExpr.maxVal, RExpr.eval, st2, st1, ImpState.setReg, pos, hmi (pos + 2) (by omega), hb_eq]; omega)
                      let st3 := st2.setReg 12 b
                      have hr15 := BImp.Run.assign (dst := 15) (e := .load (.add (.reg 9) (.const 3))) (s := st3) (v := c) (V := V) (M := M)
                        (by simp [RExpr.eval, st3, st2, st1, ImpState.setReg, pos, hmi (pos + 3) hpos3, hc_eq])
                        (by simp [RExpr.maxVal, RExpr.eval, st3, st2, st1, ImpState.setReg, pos, hmi (pos + 3) hpos3, hc_eq]; omega)
                      let st4 := st3.setReg 15 c
                      let chk := (if a < n then 1 else 0) * ((if b < n then 1 else 0) * (if c < n then 1 else 0))
                      have hr10_chk := BImp.Run.assign (dst := 10)
                        (e := .mul (.lt (.reg 11) (.reg 6)) (.mul (.lt (.reg 12) (.reg 6)) (.lt (.reg 15) (.reg 6))))
                        (s := st4) (v := chk) (V := V) (M := M)
                        (by simp [RExpr.eval, st4, st3, st2, st1, ImpState.setReg, h6, chk]; split_ifs <;> rfl)
                        (by simp [RExpr.maxVal, RExpr.eval, st4, st3, st2, st1, ImpState.setReg, h6]
                            split_ifs <;> omega)
                      let st5 := st4.setReg 10 chk
                      by_cases habc : a < n ∧ b < n ∧ c < n
                      · have hchk1 : chk = 1 := by simp [chk, habc.1, habc.2.1, habc.2.2]
                        obtain ⟨st6, hpush, ho6, hr14_6, hregs6, hlo6, hhi6⟩ := pushOutList_run
                          [.const 0, .reg 15, .const 0, .const 0,
                           .const 2, .reg 11, .reg 12, .reg 15,
                           .const 0, .reg 15, .const 0, .const 0] st5 xs.length (pref.length + rgs.length) V M
                          (by simp [st5, st4, st3, st2, ImpState.setReg, hst1_r.2.2.2.2.2.1])
                          (by simp [st5, st4, st3, st2, ImpState.setReg, hst1_r.2.2.2.2.2.2])
                          (by decide)
                          (by decide)
                          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                              repeat (rcases he with rfl | he; · (simp [RExpr.maxVal, st5, st4, st3, st2, ImpState.setReg]; try omega))
                              try (subst he; simp [RExpr.maxVal, st5, st4, st3, st2, ImpState.setReg]; try omega))
                          (by simp only [List.length_cons, List.length_nil]; omega)
                          (by simp only [List.length_cons, List.length_nil]; omega)
                        have hpos_upd : (BImp.assign 9 (.add (.reg 9) (.const 4))).Run st6 (st6.setReg 9 (pos + 4)) 4 V M :=
                          BImp.Run.assign (by simp [RExpr.eval, hregs6 9 (by decide), st5, st4, st3, st2, ImpState.setReg, hst1_r.2.2.2.1])
                            (by simp [RExpr.maxVal, RExpr.eval, hregs6 9 (by decide), st5, st4, st3, st2, ImpState.setReg, hst1_r.2.2.2.1]; omega)
                        let st7 := st6.setReg 9 (pos + 4)
                        have hmi7 : ∀ j (hj : j < xs.length), memRead st7.mem j = xs[j] := fun j hj => by
                          change memRead st6.mem j = xs[j]
                          rw [hlo6 j (by omega)]; exact hmi j hj
                        have hmo7 : ∀ j (hj : j < (pref ++ (rgs ++ [0, c, 0, 0, 2, a, b, c, 0, c, 0, 0])).length),
                            memRead st7.mem (xs.length + j) = (pref ++ (rgs ++ [0, c, 0, 0, 2, a, b, c, 0, c, 0, 0]))[j] := by
                          rw [← List.append_assoc]
                          refine memRead_append_buf (fun j hj => by
                            change memRead st6.mem (xs.length + j) = (pref ++ rgs)[j]
                            rw [hlo6 (xs.length + j) (by simp only [List.length_append] at hj; omega)]
                            exact hmo j hj) (fun j hj => by
                            change memRead st6.mem (xs.length + (pref ++ rgs).length + j) = _
                            have hidx : xs.length + (pref ++ rgs).length + j = xs.length + (pref.length + rgs.length) + j := by
                              simp only [List.length_append]
                            rw [hidx, hhi6 j (by simpa using hj)]
                            rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
                            · simp [RExpr.eval, st5, st4, st3, st2, ImpState.setReg]
                            · simp [RExpr.eval, st5, st4, st3, st2, ImpState.setReg]
                            · simp [RExpr.eval, st5, st4, st3, st2, ImpState.setReg]
                            · simp [RExpr.eval, st5, st4, st3, st2, ImpState.setReg]
                            · simp [RExpr.eval, st5, st4, st3, st2, ImpState.setReg]
                            · simp [RExpr.eval, st5, st4, st3, st2, ImpState.setReg]
                            · simp [RExpr.eval, st5, st4, st3, st2, ImpState.setReg]
                            · simp [RExpr.eval, st5, st4, st3, st2, ImpState.setReg]
                            · simp [RExpr.eval, st5, st4, st3, st2, ImpState.setReg]
                            · simp [RExpr.eval, st5, st4, st3, st2, ImpState.setReg]
                            · simp [RExpr.eval, st5, st4, st3, st2, ImpState.setReg]
                            · simp [RExpr.eval, st5, st4, st3, st2, ImpState.setReg]
                            · simp only [List.length_cons, List.length_nil] at hj; omega)
                        refine ⟨st7, ?_,
                          ho6.trans ho,
                          by simp [st7, ImpState.setReg, hregs6 0 (by decide), st5, st4, st3, st2, hst1_r.1],
                          by simp [st7, ImpState.setReg, hregs6 6 (by decide), st5, st4, st3, st2, hst1_r.2.2.1],
                          by simp [st7, ImpState.setReg]; omega,
                          by simp [st7, ImpState.setReg, hregs6 13 (by decide), st5, st4, st3, st2, hst1_r.2.2.2.2.2.1],
                          hmi7, ?_⟩
                        · dsimp only [htFlatToRealLoopBody, bSeq]
                          exact BImp.Run.of_exists_le ⟨_,
                            BImp.Run.ifNz_true (c := .reg 1) (by simp [RExpr.eval, h1])
                              (by simp [RExpr.maxVal, h1]; omega)
                              (BImp.Run.ifNz_true (c := .lt (.reg 9) (.reg 0)) (by simp [hlt1]) hltV
                                (hr10_run.seq ((BImp.Run.ifNz_false (c := .eq (.reg 10) (.const 0)) hif_t0_c hif_t0_V
                                  (BImp.Run.ifNz_true (c := .eq (.reg 10) (.const 1))
                                    (by simp [RExpr.eval, hst1_r.2.2.2.2.1])
                                    (by simp [RExpr.maxVal, hst1_r.2.2.2.2.1]; omega)
                                    (BImp.Run.ifNz_true (c := .lt (.add (.reg 9) (.const 3)) (.reg 0))
                                      (by simp [RExpr.eval, hst1_r.1, hst1_r.2.2.2.1, hpos3])
                                      (by simp only [RExpr.maxVal, RExpr.eval, hst1_r.1, hst1_r.2.2.2.1, max_le_iff]; omega)
                                      (hr11.seq (hr12.seq (hr15.seq (hr10_chk.seq ((BImp.Run.ifNz_true (c := .reg 10)
                                        (by simp [RExpr.eval, st5, ImpState.setReg, hchk1])
                                        (by simp [RExpr.maxVal, st5, ImpState.setReg, hchk1]; omega)
                                        (hpush.seq (hpos_upd.seq (BImp.Run.skip st7 V M)))).seq (BImp.Run.skip st7 V M))))))))).seq (BImp.Run.skip st7 V M)))),
                            by simp [RExpr.steps]⟩
                        · rw [haux_step, hprev, htail_c]
                          simp only [htFlatToRealFlatAux, habc, and_self, ↓reduceIte, Option.map_some, List.append_nil]
                          refine ⟨by simp [st7, ImpState.setReg, hregs6 1 (by decide), st5, st4, st3, st2, hst1_r.2.1],
                            by simp [st7, ImpState.setReg]; rw [htail_c] at hpos_tail; simp only [List.length_cons] at hpos_tail; omega,
                            by simp [st7, ImpState.setReg]; try omega,
                            by simp [st7, ImpState.setReg, hr14_6, List.length_append]; omega,
                            by simp [List.length_append]; try omega,
                            by simp only [st7, ImpState.setReg, Function.update_of_ne (by decide : (9 : Fin 16) ≠ 7), Function.update_self]
                               rw [← List.drop_drop, ← htail_eq, htail_c]; rfl,
                            hmo7⟩
                      · -- ¬(a < n ∧ b < n ∧ c < n)
                        have hchk0 : chk = 0 := by
                          dsimp only [chk]; by_cases ha : a < n <;> by_cases hb : b < n <;> by_cases hc : c < n
                          · exact absurd ⟨ha, hb, hc⟩ habc
                          all_goals simp [ha, hb, hc]
                        have hass0 : (BImp.assign 1 (.const 0)).Run st5 (st5.setReg 1 0) 2 V M :=
                          BImp.Run.assign rfl (by simp [RExpr.maxVal])
                        refine ⟨st5.setReg 1 0, ?_,
                          ho, by simp [st5, st4, st3, st2, st1, ImpState.setReg, h0],
                          by simp [st5, st4, st3, st2, st1, ImpState.setReg, h6],
                          by simp only [st5, st4, st3, st2, st1, ImpState.setReg,
                               Function.update_of_ne (by decide : (9 : Fin 16) ≠ 1),
                               Function.update_of_ne (by decide : (9 : Fin 16) ≠ 10),
                               Function.update_of_ne (by decide : (9 : Fin 16) ≠ 15),
                               Function.update_of_ne (by decide : (9 : Fin 16) ≠ 12),
                               Function.update_of_ne (by decide : (9 : Fin 16) ≠ 11)]; exact h9le,
                          by simp [st5, st4, st3, st2, st1, ImpState.setReg, h13], hmi, ?_⟩
                        · dsimp only [htFlatToRealLoopBody, bSeq]
                          exact BImp.Run.of_exists_le ⟨_,
                            BImp.Run.ifNz_true (c := .reg 1) (by simp [RExpr.eval, h1])
                              (by simp [RExpr.maxVal, h1]; omega)
                              (BImp.Run.ifNz_true (c := .lt (.reg 9) (.reg 0)) (by simp [hlt1]) hltV
                                (hr10_run.seq ((BImp.Run.ifNz_false (c := .eq (.reg 10) (.const 0)) hif_t0_c hif_t0_V
                                  (BImp.Run.ifNz_true (c := .eq (.reg 10) (.const 1))
                                    (by simp [RExpr.eval, hst1_r.2.2.2.2.1])
                                    (by simp [RExpr.maxVal, hst1_r.2.2.2.2.1]; omega)
                                    (BImp.Run.ifNz_true (c := .lt (.add (.reg 9) (.const 3)) (.reg 0))
                                      (by simp [RExpr.eval, hst1_r.1, hst1_r.2.2.2.1, hpos3])
                                      (by simp only [RExpr.maxVal, RExpr.eval, hst1_r.1, hst1_r.2.2.2.1, max_le_iff]; omega)
                                      (hr11.seq (hr12.seq (hr15.seq (hr10_chk.seq ((BImp.Run.ifNz_false (c := .reg 10)
                                        (by simp [RExpr.eval, st5, ImpState.setReg, hchk0])
                                        (by simp [RExpr.maxVal, st5, ImpState.setReg, hchk0]) hass0).seq (BImp.Run.skip _ V M))))))))).seq (BImp.Run.skip _ V M)))),
                            by simp [RExpr.steps]⟩
                        · rw [haux_step, hprev, htail_c]; simp [htFlatToRealFlatAux, habc, st5, st4, st3, st2, st1, ImpState.setReg]
                  · -- ¬(pos + 3 < xs.length), so tl.length < 3
                    have htl_lt : tl.length < 3 := by rw [htail_c, List.length_cons] at hpos_tail; omega
                    have hass0 : (BImp.assign 1 (.const 0)).Run st1 (st1.setReg 1 0) 2 V M :=
                      BImp.Run.assign rfl (by simp [RExpr.maxVal])
                    refine ⟨st1.setReg 1 0, ?_,
                      ho, by simp [st1, ImpState.setReg, h0], by simp [st1, ImpState.setReg, h6],
                      by simp only [st1, ImpState.setReg, Function.update_of_ne (by decide : (9 : Fin 16) ≠ 1), Function.update_of_ne (by decide : (9 : Fin 16) ≠ 10)]; exact h9le,
                      by simp [st1, ImpState.setReg, h13], hmi, ?_⟩
                    · dsimp only [htFlatToRealLoopBody, bSeq]
                      exact BImp.Run.of_exists_le ⟨_,
                        BImp.Run.ifNz_true (c := .reg 1) (by simp [RExpr.eval, h1])
                          (by simp [RExpr.maxVal, h1]; omega)
                          (BImp.Run.ifNz_true (c := .lt (.reg 9) (.reg 0)) (by simp [hlt1]) hltV
                            (hr10_run.seq ((BImp.Run.ifNz_false (c := .eq (.reg 10) (.const 0)) hif_t0_c hif_t0_V
                              (BImp.Run.ifNz_true (c := .eq (.reg 10) (.const 1))
                                (by simp [RExpr.eval, hst1_r.2.2.2.2.1])
                                (by simp [RExpr.maxVal, hst1_r.2.2.2.2.1]; omega)
                                (BImp.Run.ifNz_false (c := .lt (.add (.reg 9) (.const 3)) (.reg 0))
                                  (by simp [RExpr.eval, hst1_r.1, hst1_r.2.2.2.1, hpos3])
                                  (by simp only [RExpr.maxVal, RExpr.eval, hst1_r.1, hst1_r.2.2.2.1, max_le_iff]; omega) hass0))).seq (BImp.Run.skip _ V M)))),
                        by simp [RExpr.steps]⟩
                    · rw [haux_step, hprev, htail_c]
                      rcases tl with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
                      · simp [htFlatToRealFlatAux, st1, ImpState.setReg]
                      · simp [htFlatToRealFlatAux, st1, ImpState.setReg]
                      · simp [htFlatToRealFlatAux, st1, ImpState.setReg]
                      · simp at htl_lt; omega
                · -- tag ≥ 2 failure
                  have htag_ge2 : 2 ≤ tag := by omega
                  have hass0 : (BImp.assign 1 (.const 0)).Run st1 (st1.setReg 1 0) 2 V M :=
                    BImp.Run.assign rfl (by simp [RExpr.maxVal])
                  refine ⟨st1.setReg 1 0, ?_,
                    ho, by simp [st1, ImpState.setReg, h0], by simp [st1, ImpState.setReg, h6],
                    by simp only [st1, ImpState.setReg, Function.update_of_ne (by decide : (9 : Fin 16) ≠ 1), Function.update_of_ne (by decide : (9 : Fin 16) ≠ 10)]; exact h9le,
                    by simp [st1, ImpState.setReg, h13], hmi, ?_⟩
                  · dsimp only [htFlatToRealLoopBody, bSeq]
                    exact BImp.Run.of_exists_le ⟨_,
                      BImp.Run.ifNz_true (c := .reg 1) (by simp [RExpr.eval, h1])
                        (by simp [RExpr.maxVal, h1]; omega)
                        (BImp.Run.ifNz_true (c := .lt (.reg 9) (.reg 0)) (by simp [hlt1]) hltV
                          (hr10_run.seq ((BImp.Run.ifNz_false (c := .eq (.reg 10) (.const 0))
                            (by simp [RExpr.eval, hst1_r.2.2.2.2.1, htag0])
                            (by simp [RExpr.maxVal, hst1_r.2.2.2.2.1]; omega)
                            (BImp.Run.ifNz_false (c := .eq (.reg 10) (.const 1))
                              (by simp [RExpr.eval, hst1_r.2.2.2.2.1, htag1])
                              (by simp [RExpr.maxVal, hst1_r.2.2.2.2.1]; omega) hass0)).seq (BImp.Run.skip _ V M)))),
                      by simp [RExpr.steps]⟩
                  · rw [haux_step, hprev, htail_c]
                    obtain ⟨t', rfl⟩ : ∃ t', tag = t' + 2 := ⟨tag - 2, by omega⟩
                    simp [htFlatToRealFlatAux, st1, ImpState.setReg])
  rcases hInvF with ⟨hoF, h0F, _, h9leF, h13F, _, hmatchF⟩
  refine ⟨sf, hRunF, hoF, h0F, h9leF, h13F, ?_⟩
  cases hfin : htFlatToRealFlatAux n g (xs.drop 4) with
  | none => rw [hfin] at hmatchF; exact hmatchF
  | some p =>
      rcases p with ⟨rgs, tail⟩
      rw [hfin] at hmatchF
      rcases hmatchF with ⟨h1F, hptF, _, h14F, hlenF, _, hmoF⟩
      exact ⟨h1F, hptF, h14F, hlenF, hmoF⟩

set_option maxHeartbeats 800000 in
theorem htUnaryToRealCode_polyTimeComputable : PolyTimeComputable htUnaryToRealCode := by
  let pSteps : Polynomial ℕ := Polynomial.C 1000 * Polynomial.X + Polynomial.C 500
  let pBits : Polynomial ℕ := Polynomial.C 40 * Polynomial.X + Polynomial.C 60
  let pMem : Polynomial ℕ := Polynomial.C 40 * Polynomial.X + Polynomial.C 40
  let valBound : ℕ → ℕ := fun L => 40 * L + 40
  refine bimpUnaryToNatListStage_run_polyTimeComputable htFlatToRealFlat htFlatToRealBImp
    htFlatToRealBImp_ok pSteps pBits pMem valBound
    (fun L => by dsimp only [valBound]; omega)
    (fun L => by simp [pMem]; omega)
    (fun L v hv => by
      have h2 := bitsOfNat_length_le_of_poly (C := 40) (D := 1) (n := L) (v := v) (by
        dsimp only [valBound] at hv; simp only [pow_one]; omega)
      simp only [pBits, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
    (fun L xs st hxs_len hxs_le hr0 _ hout hmem _ => ?_)
  set V := valBound L
  set M := pMem.eval L
  have hVM : 40 * L + 40 ≤ V ∧ 40 * L + 40 ≤ M := by
    constructor
    · dsimp only [V, valBound]; omega
    · simp only [M, pMem, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega
  have h13 := BImp.Run.assign (dst := 13) (e := .reg 0) (s := st) (v := xs.length) (V := V) (M := M)
    (by simp [RExpr.eval, hr0]) (by simp [RExpr.maxVal, hr0]; omega)
  let st1 := st.setReg 13 xs.length
  have h14 := BImp.Run.assign (dst := 14) (e := .const 0) (s := st1) (v := 0) (V := V) (M := M)
    rfl (by simp [RExpr.maxVal])
  let st2 := st1.setReg 14 0
  have hxs_lt4_or : xs.length ≤ 3 ∨ 4 ≤ xs.length := by omega
  rcases hxs_lt4_or with hle3 | hge4
  · have hfnil : htFlatToRealFlat xs = [] := by
      rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · simp at hle3; omega
    refine ⟨st2, (h13.seq (h14.seq ((BImp.Run.ifNz_false (c := .lt (.const 3) (.reg 0))
      (by simp [RExpr.eval, st2, st1, ImpState.setReg, hr0]; omega)
      (by simp [RExpr.maxVal, st2, st1, ImpState.setReg, hr0]; omega)
      (BImp.Run.skip st2 V M)).seq (BImp.Run.skip st2 V M)))).mono ?_ le_rfl le_rfl,
      hout, by simp [st2, ImpState.setReg, hfnil],
      by simp [st2, st1, ImpState.setReg, hfnil]; omega,
      by simp [st2, st1, ImpState.setReg, hfnil]; omega,
      by simp [hfnil], fun _ h => by simp [hfnil] at h⟩
    simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, RExpr.steps]; omega
  · rcases xs with _ | ⟨m, _ | ⟨a, _ | ⟨o, _ | ⟨g, rest⟩⟩⟩⟩
    · simp at hge4
    · simp at hge4
    · simp at hge4
    · simp at hge4
    · let xs_full := m :: a :: o :: g :: rest
      have hxsf_len : xs_full.length ≤ L := hxs_len
      have hrest_le : rest.length + 4 ≤ L := by simp only [List.length_cons] at hxs_len; omega
      have hm_le : m ≤ L := hxs_le m (by simp)
      have ha_le : a ≤ L := hxs_le a (by simp)
      have ho_le : o ≤ L := hxs_le o (by simp)
      have hg_le : g ≤ L := hxs_le g (by simp)
      have hn_le : m + a ≤ 2 * L := by omega
      have hld0 := BImp.Run.assign (dst := 2) (e := .load (.const 0)) (s := st2) (v := m) (V := V) (M := M)
        (by simp [RExpr.eval, st2, st1, hmem 0 (by omega)])
        (by simp [RExpr.maxVal, RExpr.eval, st2, st1, hmem 0 (by omega)]; omega)
      let s3 := st2.setReg 2 m
      have hld1 := BImp.Run.assign (dst := 3) (e := .load (.const 1)) (s := s3) (v := a) (V := V) (M := M)
        (by simp [RExpr.eval, s3, st2, st1, hmem 1 (by omega)])
        (by simp [RExpr.maxVal, RExpr.eval, s3, st2, st1, hmem 1 (by omega)]; omega)
      let s4 := s3.setReg 3 a
      have hld2 := BImp.Run.assign (dst := 4) (e := .load (.const 2)) (s := s4) (v := o) (V := V) (M := M)
        (by simp [RExpr.eval, s4, s3, st2, st1, hmem 2 (by omega)])
        (by simp [RExpr.maxVal, RExpr.eval, s4, s3, st2, st1, hmem 2 (by omega)]; omega)
      let s5 := s4.setReg 4 o
      have hld3 := BImp.Run.assign (dst := 5) (e := .load (.const 3)) (s := s5) (v := g) (V := V) (M := M)
        (by simp [RExpr.eval, s5, s4, s3, st2, st1, hmem 3 (by omega)])
        (by simp [RExpr.maxVal, RExpr.eval, s5, s4, s3, st2, st1, hmem 3 (by omega)]; omega)
      let s6 := s5.setReg 5 g
      have hn_ass := BImp.Run.assign (dst := 6) (e := .add (.reg 2) (.reg 3)) (s := s6) (v := m + a) (V := V) (M := M)
        (by simp [RExpr.eval, s6, s5, s4, s3, ImpState.setReg])
        (by simp [RExpr.maxVal, RExpr.eval, s6, s5, s4, s3, ImpState.setReg]; omega)
      let s7 := s6.setReg 6 (m + a)
      let g1 := if 0 < m + a then 1 else 0
      let g2 := g1 * (if o < m + a then 1 else 0)
      let g3 := g2 * (if g < xs_full.length + 1 then 1 else 0)
      have hg1 := BImp.Run.assign (dst := 1) (e := .lt (.const 0) (.reg 6)) (s := s7) (v := g1) (V := V) (M := M)
        (by simp [RExpr.eval, s7, ImpState.setReg, g1])
        (by simp [RExpr.maxVal, s7, ImpState.setReg]; omega)
      let s8 := s7.setReg 1 g1
      have hg2 := BImp.Run.assign (dst := 1) (e := .mul (.reg 1) (.lt (.reg 4) (.reg 6))) (s := s8) (v := g2) (V := V) (M := M)
        (by simp [RExpr.eval, s8, s7, s6, s5, ImpState.setReg, g2])
        (by simp [RExpr.maxVal, RExpr.eval, s8, s7, s6, s5, ImpState.setReg, g1]; split_ifs <;> omega)
      let s9 := s8.setReg 1 g2
      have hg3 := BImp.Run.assign (dst := 1) (e := .mul (.reg 1) (.lt (.reg 5) (.add (.reg 0) (.const 1))))
        (s := s9) (v := g3) (V := V) (M := M)
        (by simp [RExpr.eval, s9, s8, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, hr0, g3, xs_full])
        (by simp [RExpr.maxVal, RExpr.eval, s9, s8, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, hr0, g2, g1]; split_ifs <;> omega)
      let s10 := s9.setReg 1 g3
      let wrapPref := fun {p : BImp} {sf : ImpState} {k : ℕ} (h : p.Run s10 sf k V M) =>
        hld0.seq (hld1.seq (hld2.seq (hld3.seq (hn_ass.seq (hg1.seq (hg2.seq (hg3.seq h)))))))
      by_cases hguard : 0 < m + a ∧ o < m + a ∧ g ≤ xs_full.length
      · have hg3_1 : g3 = 1 := by
          dsimp only [g3, g2, g1]
          have h1 : 0 < m + a := hguard.1
          have h2 : o < m + a := hguard.2.1
          have h3 : g < xs_full.length + 1 := by omega
          simp [h1, h2, h3]
        -- Emit placeholder header `[m, a, o, 0]`
        obtain ⟨sH, hPushH, hoH, hr14H, hregsH, hloH, hhiH⟩ := pushOutList_run_append
          [.reg 2, .reg 3, .reg 4, .const 0] s10 xs_full.length [] [m, a, o, 0] V M
          (by simp [s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, xs_full])
          (by simp [s10, s9, s8, s7, s6, s5, s4, s3, st2, ImpState.setReg])
          (by decide) (by decide)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl | rfl <;> (simp [RExpr.maxVal, s10, s9, s8, s7, s6, s5, s4, s3, ImpState.setReg]; try omega))
          (by simp [RExpr.eval, s10, s9, s8, s7, s6, s5, s4, s3, ImpState.setReg])
          (by simp; omega) (by simp; omega) (fun _ h => nomatch h)
        -- Emit `padHFlat (m + a)`
        let padInv : ℕ → ImpState → Prop := fun k stp =>
          stp.out = [] ∧ stp.regs 0 = xs_full.length ∧ stp.regs 1 = 1 ∧ stp.regs 5 = g ∧
          stp.regs 6 = m + a ∧ stp.regs 7 = k ∧ stp.regs 13 = xs_full.length ∧ stp.regs 14 = 4 + 8 * k ∧
          (∀ j (hj : j < xs_full.length), memRead stp.mem j = xs_full[j]) ∧
          (∀ j (hj : j < ([m, a, o, 0] ++ (List.range k).flatMap fun q => [0, q, 0, 0, 0, q, 0, 0]).length),
            memRead stp.mem (xs_full.length + j) = ([m, a, o, 0] ++ (List.range k).flatMap fun q => [0, q, 0, 0, 0, q, 0, 0])[j])
        have hpad_len : ∀ k, ((List.range k).flatMap fun q => [0, q, 0, 0, 0, q, 0, 0]).length = 8 * k := fun k => by
          induction k with | zero => simp | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega
        obtain ⟨sPad, hPadInv, hPadRun⟩ := BImp.Run.forLoop (i := 7) (limReg := 8) (lim := .reg 6)
          (body := pushOutList [.const 0, .reg 7, .const 0, .const 0, .const 0, .reg 7, .const 0, .const 0])
          (s := sH) (N := m + a) (K := 80) (V := V) (M := M) padInv
          (by simp [RExpr.eval, hregsH 6 (by decide), s10, s9, s8, s7, ImpState.setReg])
          (by simp [RExpr.maxVal, hregsH 6 (by decide), s10, s9, s8, s7, ImpState.setReg]; omega) (by omega)
          (by
            refine ⟨by simpa [ImpState.setReg_out, s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, hout] using hoH,
              by simp [ImpState.setReg, hregsH 0 (by decide), s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, hr0, xs_full],
              by simp [ImpState.setReg, hregsH 1 (by decide), s10, hg3_1],
              by simp [ImpState.setReg, hregsH 5 (by decide), s10, s9, s8, s7, s6],
              by simp [ImpState.setReg, hregsH 6 (by decide), s10, s9, s8, s7],
              by simp [ImpState.setReg],
              by simp [ImpState.setReg, hregsH 13 (by decide), s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, xs_full],
              by simpa [ImpState.setReg] using hr14H,
              fun j hj => by change memRead sH.mem j = xs_full[j]; rw [hloH j hj]; exact hmem j hj,
              by simpa using hhiH⟩)
          (fun k hk stp hinv => by
            rcases hinv with ⟨hoP, h0P, h1P, h5P, h6P, h7P, h13P, h14P, hmiP, hmoP⟩
            let curPad := [m, a, o, 0] ++ (List.range k).flatMap fun q => [0, q, 0, 0, 0, q, 0, 0]
            have hcurPad_len : curPad.length = 4 + 8 * k := by simp [curPad, hpad_len]; omega
            obtain ⟨stp', hpush, ho', hr14', hregs', hlo', hhi'⟩ := pushOutList_run_append
              [.const 0, .reg 7, .const 0, .const 0, .const 0, .reg 7, .const 0, .const 0]
              stp xs_full.length curPad [0, k, 0, 0, 0, k, 0, 0] V M h13P (by rw [hcurPad_len]; exact h14P)
              (by decide) (by decide)
              (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                  repeat (rcases he with rfl | he; · (simp [RExpr.maxVal, h7P]; try omega))
                  try (subst he; simp [RExpr.maxVal, h7P]; try omega))
              (by simp [RExpr.eval, h7P]) (by simp [hcurPad_len]; omega) (by simp [hcurPad_len]; omega) hmoP
            have heq : [m, a, o, 0] ++ ((List.range (k + 1)).flatMap fun q => [0, q, 0, 0, 0, q, 0, 0]) =
                curPad ++ [0, k, 0, 0, 0, k, 0, 0] := by
              simp only [curPad, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
            refine ⟨stp', hpush.mono (by decide) le_rfl le_rfl,
              ho'.trans hoP,
              by simp [ImpState.setReg, hregs' 0 (by decide), h0P],
              by simp [ImpState.setReg, hregs' 1 (by decide), h1P],
              by simp [ImpState.setReg, hregs' 5 (by decide), h5P],
              by simp [ImpState.setReg, hregs' 6 (by decide), h6P],
              by simp [ImpState.setReg],
              by simp [ImpState.setReg, hregs' 13 (by decide), h13P],
              by simp [ImpState.setReg, hr14', hcurPad_len]; omega,
              fun j hj => by change memRead stp'.mem j = xs_full[j]; rw [hlo' j hj]; exact hmiP j hj,
              by rw [heq]; exact hhi'⟩)
        rcases hPadInv with ⟨hoP, h0P, h1P, h5P, h6P, _, h13P, h14P, hmiP, hmoP⟩
        have hr9_run := BImp.Run.assign (dst := 9) (e := .const 4) (s := sPad) (v := 4) (V := V) (M := M)
          rfl (by simp [RExpr.maxVal]; omega)
        let sL0 := sPad.setReg 9 4
        let pref := [m, a, o, 0] ++ padHFlat (m + a)
        have hpref_len : pref.length = 4 + 8 * (m + a) := by
          simp only [pref, padHFlat, List.length_append, List.length_cons, List.length_nil, hpad_len]
        obtain ⟨sL, hLRun, hoL, h0L, h9L, h13L, hLmatch⟩ := htFlatToRealLoop_run L V M xs_full (m + a) g
          (by simp [xs_full]) hxsf_len hxs_le hn_le hg_le hVM.1 hVM.2 sL0 pref
          (by simp [sL0, ImpState.setReg, h0P]) (by simp [sL0, ImpState.setReg, h1P])
          (by simp [sL0, ImpState.setReg, h5P]) (by simp [sL0, ImpState.setReg, h6P])
          (by simp [sL0, ImpState.setReg]) (by simp [sL0, ImpState.setReg, h13P])
          (by simp [sL0, ImpState.setReg, h14P, hpref_len]) (by omega) hoP hmiP
          (fun j hj => hmoP j hj)
        have hdrop4 : xs_full.drop 4 = rest := rfl
        rw [hdrop4] at hLmatch
        have hrgs_mul4 : ∀ (n' k : ℕ) (l rgs tl : List ℕ),
            htFlatToRealFlatAux n' k l = some (rgs, tl) → rgs.length % 4 = 0 := by
          intro n' k; induction k with
          | zero => intro l rgs tl h; simp [htFlatToRealFlatAux] at h; rcases h with ⟨rfl, _⟩; rfl
          | succ k ih =>
              intro l rgs tl h
              rcases l with _ | ⟨t, tl0⟩
              · simp [htFlatToRealFlatAux] at h
              · rcases t with _ | (_ | _)
                · rcases tl0 with _ | ⟨w0, tl1⟩
                  · simp [htFlatToRealFlatAux] at h
                  · simp only [htFlatToRealFlatAux] at h; split_ifs at h
                    · cases hp : htFlatToRealFlatAux n' k tl1 with
                      | none => rw [hp] at h; simp at h
                      | some q =>
                          rw [hp] at h; rcases q with ⟨rgs0, tl0'⟩; simp at h
                          rcases h with ⟨rfl, _⟩; have := ih tl1 rgs0 tl0' hp; simp; omega
                · rcases tl0 with _ | ⟨a', _ | ⟨b', _ | ⟨c', tl1⟩⟩⟩
                  · simp [htFlatToRealFlatAux] at h
                  · simp [htFlatToRealFlatAux] at h
                  · simp [htFlatToRealFlatAux] at h
                  · change htFlatToRealFlatAux n' (k + 1) (1 :: a' :: b' :: c' :: tl1) = some (rgs, tl) at h
                    simp only [htFlatToRealFlatAux] at h; split_ifs at h
                    · cases hp : htFlatToRealFlatAux n' k tl1 with
                      | none => rw [hp] at h; simp at h
                      | some q =>
                          rw [hp] at h; rcases q with ⟨rgs0, tl0'⟩; simp at h
                          rcases h with ⟨rfl, _⟩; have := ih tl1 rgs0 tl0' hp; simp; omega
                · simp [htFlatToRealFlatAux] at h
        have hfn_unfold : htFlatToRealFlat xs_full =
            match htFlatToRealFlatAux (m + a) g rest with
            | some (rgs, []) => [m, a, o, 2 * (m + a) + rgs.length / 4] ++ padHFlat (m + a) ++ rgs
            | _ => [] := by
          dsimp only [htFlatToRealFlat, xs_full]
          rw [if_pos hguard]
        rw [show htFlatToRealFlat (m :: a :: o :: g :: rest) = htFlatToRealFlat xs_full from rfl, hfn_unfold]
        revert hLmatch
        cases haux : htFlatToRealFlatAux (m + a) g rest with
        | none =>
            intro hLmatch
            have hr10 := BImp.Run.assign (dst := 10) (e := .mul (.reg 1) (.eq (.reg 9) (.reg 0)))
              (s := sL) (v := 0) (V := V) (M := M)
              (by simp [RExpr.eval, hLmatch])
              (by simp [RExpr.maxVal, RExpr.eval, hLmatch, h0L]; omega)
            let s11 := sL.setReg 10 0
            have hclr := BImp.Run.assign (dst := 14) (e := .const 0) (s := s11) (v := 0) (V := V) (M := M)
              rfl (by simp [RExpr.maxVal])
            have hif_end := BImp.Run.ifNz_false (c := .reg 10)
              (t := .store (.add (.reg 13) (.const 3)) (.div (.sub (.reg 14) (.const 4)) (.const 4)))
              (by simp [RExpr.eval, s11, ImpState.setReg]) (by simp [RExpr.maxVal, s11, ImpState.setReg]) hclr
            have hbody := hPushH.seq (hPadRun.seq (hr9_run.seq (hLRun.seq (hr10.seq (hif_end.seq (BImp.Run.skip _ V M))))))
            have hif_g := BImp.Run.ifNz_true (c := .reg 1) (e := .skip)
              (by simp [RExpr.eval, s10, ImpState.setReg, hg3_1])
              (by simp [RExpr.maxVal, s10, ImpState.setReg, hg3_1]; omega) hbody
            have hif_4 := BImp.Run.ifNz_true (c := .lt (.const 3) (.reg 0)) (e := .skip)
              (by simp [RExpr.eval, st2, st1, ImpState.setReg, hr0]; try omega)
              (by simp [RExpr.maxVal, st2, st1, ImpState.setReg, hr0]; try omega)
              (wrapPref (hif_g.seq (BImp.Run.skip _ V M)))
            refine ⟨s11.setReg 14 0, (h13.seq (h14.seq (hif_4.seq (BImp.Run.skip _ V M)))).mono ?_ le_rfl le_rfl,
              hoL, by simp [s11, ImpState.setReg],
              by simp [s11, ImpState.setReg, h13L]; omega,
              by simp [s11, ImpState.setReg, h13L]; omega,
              by simp, fun _ h => nomatch h⟩
            simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, RExpr.steps]; omega
        | some p =>
            intro hLmatch
            rcases p with ⟨rgs, tail⟩
            rcases hLmatch with ⟨h1L, hptL, h14L, hrgs_le, hmoL⟩
            cases tail with
            | nil =>
                have h9eq : sL.regs 9 = xs_full.length := by simp at hptL; exact hptL
                have hr10 := BImp.Run.assign (dst := 10) (e := .mul (.reg 1) (.eq (.reg 9) (.reg 0)))
                  (s := sL) (v := 1) (V := V) (M := M)
                  (by simp [RExpr.eval, h1L, h9eq, h0L])
                  (by simp [RExpr.maxVal, RExpr.eval, h1L, h9eq, h0L]; omega)
                let s11 := sL.setReg 10 1
                have hcnt_val : (s11.regs 14 - 4) / 4 = 2 * (m + a) + rgs.length / 4 := by
                  have hmod4 := hrgs_mul4 (m + a) g rest rgs [] haux
                  have h14s : s11.regs 14 = 4 + 8 * (m + a) + rgs.length := by
                    simp [s11, ImpState.setReg, h14L, hpref_len]
                  rw [h14s]; omega
                have hpatch := BImp.Run.store
                  (a := .add (.reg 13) (.const 3)) (v := .div (.sub (.reg 14) (.const 4)) (.const 4))
                  (s := s11) (idx := xs_full.length + 3) (val := 2 * (m + a) + rgs.length / 4) (V := V) (M := M)
                  (by simp [RExpr.eval, s11, ImpState.setReg, h13L])
                  (by simp [RExpr.eval, hcnt_val])
                  (by simp [RExpr.maxVal, RExpr.eval, s11, ImpState.setReg, h13L]; omega)
                  (by simp [RExpr.maxVal, RExpr.eval, s11, ImpState.setReg, h14L, hpref_len]; omega)
                  (by omega)
                let s12 : ImpState := { s11 with mem := memWrite s11.mem (xs_full.length + 3) (2 * (m + a) + rgs.length / 4) }
                have hif_end := BImp.Run.ifNz_true (c := .reg 10) (e := .assign 14 (.const 0))
                  (by simp [RExpr.eval, s11, ImpState.setReg]) (by simp [RExpr.maxVal, s11, ImpState.setReg]; omega) hpatch
                have hbody := hPushH.seq (hPadRun.seq (hr9_run.seq (hLRun.seq (hr10.seq (hif_end.seq (BImp.Run.skip s12 V M))))))
                have hif_g := BImp.Run.ifNz_true (c := .reg 1) (e := .skip)
                  (by simp [RExpr.eval, s10, ImpState.setReg, hg3_1])
                  (by simp [RExpr.maxVal, s10, ImpState.setReg, hg3_1]; omega) hbody
                have hif_4 := BImp.Run.ifNz_true (c := .lt (.const 3) (.reg 0)) (e := .skip)
                  (by simp [RExpr.eval, st2, st1, ImpState.setReg, hr0]; try omega)
                  (by simp [RExpr.maxVal, st2, st1, ImpState.setReg, hr0]; try omega)
                  (wrapPref (hif_g.seq (BImp.Run.skip s12 V M)))
                let outL := [m, a, o, 2 * (m + a) + rgs.length / 4] ++ padHFlat (m + a) ++ rgs
                have houtL_len : outL.length = pref.length + rgs.length := by
                  simp [outL, pref, List.length_append]; omega
                refine ⟨s12, (h13.seq (h14.seq (hif_4.seq (BImp.Run.skip s12 V M)))).mono ?_ le_rfl le_rfl,
                  hoL,
                  by change s12.regs 14 = outL.length; simp [s12, s11, ImpState.setReg, h14L, houtL_len],
                  by change s12.regs 13 + outL.length ≤ V; simp [s12, s11, ImpState.setReg, h13L, houtL_len, hpref_len]; omega,
                  by change s12.regs 13 + outL.length ≤ M; simp [s12, s11, ImpState.setReg, h13L, houtL_len, hpref_len]; omega,
                  by change outL.length ≤ pSteps.eval L
                     simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
                       houtL_len, hpref_len]; omega,
                  fun j hj => ?_⟩
                · simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
                    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, RExpr.steps]
                  linarith only [hn_le, hg_le]
                · have hr13_s12 : s12.regs 13 = xs_full.length := by simp [s12, s11, ImpState.setReg, h13L]
                  change j < outL.length at hj
                  rw [hr13_s12]
                  change memRead (memWrite sL.mem (xs_full.length + 3) (2 * (m + a) + rgs.length / 4)) (xs_full.length + j) = outL[j]
                  by_cases hj3 : j = 3
                  · subst hj3; rw [memRead_memWrite_self]; simp [outL]
                  · rw [memRead_memWrite_ne sL.mem (by omega), hmoL j (by simpa [houtL_len] using hj)]
                    have hj_pr : j < ([m, a, o, 0] ++ (padHFlat (m + a) ++ rgs)).length := by
                      have h1 : ([m, a, o, 0] ++ (padHFlat (m + a) ++ rgs)).length = outL.length := by
                        simp [outL, List.length_append]
                      omega
                    have hj_or : j < ([m, a, o, 2 * (m + a) + rgs.length / 4] ++ (padHFlat (m + a) ++ rgs)).length := by
                      have h1 : ([m, a, o, 2 * (m + a) + rgs.length / 4] ++ (padHFlat (m + a) ++ rgs)).length = outL.length := by
                        simp [outL, List.length_append]
                      omega
                    have hget_L : (pref ++ rgs)[j]'(by simpa [houtL_len] using hj) =
                        ([m, a, o, 0] ++ (padHFlat (m + a) ++ rgs))[j]'hj_pr := by
                      congr 1; try simp [pref, List.append_assoc]
                    have hget_R : outL[j]'hj =
                        ([m, a, o, 2 * (m + a) + rgs.length / 4] ++ (padHFlat (m + a) ++ rgs))[j]'hj_or := by
                      congr 1; try simp [outL, List.append_assoc]
                    rw [hget_L, hget_R]
                    by_cases hj4 : j < 4
                    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
                      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
                      rcases this with rfl | rfl | rfl <;> rfl
                    · have h4 : ([m, a, o, 0] : List ℕ).length ≤ j := by simp; omega
                      have h4' : ([m, a, o, 2 * (m + a) + rgs.length / 4] : List ℕ).length ≤ j := by simp; omega
                      rw [List.getElem_append_right h4, List.getElem_append_right h4']
                      congr 1
            | cons _ _ =>
                have h9ne : sL.regs 9 ≠ xs_full.length := by simp at hptL; omega
                have hr10 := BImp.Run.assign (dst := 10) (e := .mul (.reg 1) (.eq (.reg 9) (.reg 0)))
                  (s := sL) (v := 0) (V := V) (M := M)
                  (by simp [RExpr.eval, h1L, h0L, h9ne])
                  (by simp [RExpr.maxVal, RExpr.eval, h1L, h0L, h9ne]; omega)
                let s11 := sL.setReg 10 0
                have hclr := BImp.Run.assign (dst := 14) (e := .const 0) (s := s11) (v := 0) (V := V) (M := M)
                  rfl (by simp [RExpr.maxVal])
                have hif_end := BImp.Run.ifNz_false (c := .reg 10)
                  (t := .store (.add (.reg 13) (.const 3)) (.div (.sub (.reg 14) (.const 4)) (.const 4)))
                  (by simp [RExpr.eval, s11, ImpState.setReg]) (by simp [RExpr.maxVal, s11, ImpState.setReg]) hclr
                have hbody := hPushH.seq (hPadRun.seq (hr9_run.seq (hLRun.seq (hr10.seq (hif_end.seq (BImp.Run.skip _ V M))))))
                have hif_g := BImp.Run.ifNz_true (c := .reg 1) (e := .skip)
                  (by simp [RExpr.eval, s10, ImpState.setReg, hg3_1])
                  (by simp [RExpr.maxVal, s10, ImpState.setReg, hg3_1]; omega) hbody
                have hif_4 := BImp.Run.ifNz_true (c := .lt (.const 3) (.reg 0)) (e := .skip)
                  (by simp [RExpr.eval, st2, st1, ImpState.setReg, hr0]; try omega)
                  (by simp [RExpr.maxVal, st2, st1, ImpState.setReg, hr0]; try omega)
                  (wrapPref (hif_g.seq (BImp.Run.skip _ V M)))
                refine ⟨s11.setReg 14 0, (h13.seq (h14.seq (hif_4.seq (BImp.Run.skip _ V M)))).mono ?_ le_rfl le_rfl,
                  hoL, by simp [s11, ImpState.setReg],
                  by simp [s11, ImpState.setReg, h13L]; omega,
                  by simp [s11, ImpState.setReg, h13L]; omega,
                  by simp, fun _ h => nomatch h⟩
                simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
                  List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, RExpr.steps]
                linarith only [hn_le, hg_le]
      · -- guard failed
        have hg3_0 : g3 = 0 := by
          dsimp only [g3, g2, g1]
          have hiff : g < xs_full.length + 1 ↔ g ≤ xs_full.length := by omega
          by_cases h1 : 0 < m + a <;> by_cases h2 : o < m + a <;> by_cases h3 : g ≤ xs_full.length
          · exact absurd ⟨h1, h2, h3⟩ hguard
          all_goals simp [h1, h2, hiff, h3]
        have hfnil : htFlatToRealFlat xs_full = [] := by
          dsimp only [htFlatToRealFlat, xs_full]
          split_ifs with h
          · exfalso; apply hguard; omega
          · rfl
        refine ⟨s10, ?_,
          hout,
          by change s10.regs 14 = (htFlatToRealFlat xs_full).length; simp only [s10, s9, s8, s7, s6, s5, s4, s3, st2, ImpState.setReg, Function.update_of_ne, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, hfnil, List.length_nil],
          by change s10.regs 13 + (htFlatToRealFlat xs_full).length ≤ V; simp only [s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, Function.update_of_ne, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, hfnil, List.length_nil, add_zero]; linarith only [hxs_len, hVM.1],
          by change s10.regs 13 + (htFlatToRealFlat xs_full).length ≤ M; simp only [s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, Function.update_of_ne, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, hfnil, List.length_nil, add_zero]; linarith only [hxs_len, hVM.2],
          by change (htFlatToRealFlat xs_full).length ≤ pSteps.eval L; simp [hfnil],
          fun _ h => by change _ < (htFlatToRealFlat xs_full).length at h; simp [hfnil] at h⟩
        dsimp only [htFlatToRealBImp, bSeq]
        exact BImp.Run.of_exists_le ⟨_,
          h13.seq (h14.seq ((BImp.Run.ifNz_true (c := .lt (.const 3) (.reg 0))
            (by simp [RExpr.eval, st2, st1, ImpState.setReg, hr0]; try omega)
            (by simp [RExpr.maxVal, st2, st1, ImpState.setReg, hr0]; try omega)
            (hld0.seq (hld1.seq (hld2.seq (hld3.seq (hn_ass.seq (hg1.seq (hg2.seq (hg3.seq
              ((BImp.Run.ifNz_false (c := .reg 1)
                (by simp [RExpr.eval, s10, ImpState.setReg, hg3_0])
                (by simp [RExpr.maxVal, s10, ImpState.setReg, hg3_0])
                (BImp.Run.skip s10 V M)).seq (BImp.Run.skip s10 V M))))))))))).seq (BImp.Run.skip s10 V M))),
          by simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, RExpr.steps]; omega⟩

/-! #### 3D.2: `realFlatTo1DFlat_polyTimeComputable` -/

/-- Emit `swap1DRecords u` (45 words) assuming `r4 = u`, using `r15 := u + 1`. -/
def swap1DRecordsBImp : BImp :=
  bSeq [
    .assign 15 (.add (.reg 4) (.const 1)),
    pushOutList [
      .const 0, .reg 15, .const 0, .const 0, .reg 4,
      .const 1, .reg 4, .reg 15, .const 0, .reg 4,
      .const 0, .reg 15, .const 0, .const 0, .reg 4,
      .const 0, .reg 4, .const 0, .const 0, .reg 4,
      .const 1, .reg 4, .reg 15, .const 0, .reg 4,
      .const 0, .reg 4, .const 0, .const 0, .reg 4,
      .const 0, .reg 15, .const 0, .const 0, .reg 4,
      .const 1, .reg 4, .reg 15, .const 0, .reg 4,
      .const 0, .reg 15, .const 0, .const 0, .reg 4
    ]
  ]

/-- Loop emitting `((List.range len).map (fun j => base + j)).flatMap swap1DRecords` (with `len = r9`). -/
def swapLoopFwdBImp (baseExpr : RExpr) : BImp :=
  .forLoop 2 3 (.reg 9) (bSeq [.assign 4 (.add baseExpr (.reg 2)), swap1DRecordsBImp])

/-- Loop emitting `((List.range len).map (fun j => base + j)).reverse.flatMap swap1DRecords` (with `len = r9`). -/
def swapLoopRevBImp (baseExpr : RExpr) : BImp :=
  .forLoop 2 3 (.reg 9) (bSeq [.assign 4 (.add baseExpr (.sub (.sub (.reg 9) (.const 1)) (.reg 2))), swap1DRecordsBImp])

def realFlatTo1DLoopBody : BImp :=
  .ifNz (.reg 1)
    (bSeq [
      .assign 9 (.load (.add (.const 4) (.mul (.const 4) (.reg 7)))),
      .assign 10 (.load (.add (.const 5) (.mul (.const 4) (.reg 7)))),
      .assign 11 (.load (.add (.const 6) (.mul (.const 4) (.reg 7)))),
      .assign 12 (.load (.add (.const 7) (.mul (.const 4) (.reg 7)))),
      .assign 15 (.mul (.lt (.reg 10) (.reg 6)) (.mul (.lt (.reg 11) (.reg 6)) (.lt (.reg 12) (.reg 6)))),
      .ifNz (.reg 15)
        (.ifNz (.eq (.reg 9) (.const 0))
          (pushOutList [.const 0, .reg 10, .const 0, .const 0, .reg 10])
          (.ifNz (.eq (.reg 9) (.const 1))
            (bSeq [
              .ifNz (.lt (.reg 11) (.reg 10))
                (bSeq [.assign 15 (.reg 10), .assign 10 (.reg 11), .assign 11 (.reg 15)]) .skip,
              .assign 9 (.sub (.sub (.reg 11) (.const 1)) (.reg 10)),
              swapLoopFwdBImp (.reg 10),
              pushOutList [.const 1, .sub (.reg 11) (.const 1), .reg 11, .const 0, .reg 11],
              swapLoopRevBImp (.reg 10)
            ])
            (bSeq [
              .ifNz (.lt (.reg 11) (.reg 10))
                (bSeq [.assign 15 (.reg 10), .assign 10 (.reg 11), .assign 11 (.reg 15)]) .skip,
              .ifNz (.lt (.reg 12) (.reg 11))
                (bSeq [.assign 15 (.reg 11), .assign 11 (.reg 12), .assign 12 (.reg 15)]) .skip,
              .ifNz (.lt (.reg 11) (.reg 10))
                (bSeq [.assign 15 (.reg 10), .assign 10 (.reg 11), .assign 11 (.reg 15)]) .skip,
              .assign 9 (.sub (.sub (.reg 11) (.const 1)) (.reg 10)),
              swapLoopFwdBImp (.reg 10),
              .assign 9 (.sub (.reg 12) (.add (.reg 11) (.const 1))),
              swapLoopRevBImp (.add (.reg 11) (.const 1)),
              pushOutList [.const 2, .sub (.reg 11) (.const 1), .reg 11, .add (.reg 11) (.const 1), .reg 11],
              swapLoopFwdBImp (.add (.reg 11) (.const 1)),
              .assign 9 (.sub (.sub (.reg 11) (.const 1)) (.reg 10)),
              swapLoopRevBImp (.reg 10)
            ])))
        (.assign 1 (.const 0))
    ])
    .skip

def realFlatTo1DBImp : BImp :=
  bSeq [
    .assign 13 (.reg 0),
    .assign 14 (.const 0),
    .ifNz (.lt (.const 3) (.reg 0))
      (bSeq [
        .assign 2 (.load (.const 0)),
        .assign 3 (.load (.const 1)),
        .assign 4 (.load (.const 2)),
        .assign 5 (.load (.const 3)),
        .assign 6 (.add (.reg 2) (.reg 3)),
        .assign 1 (.lt (.const 0) (.reg 6)),
        .assign 1 (.mul (.reg 1) (.lt (.reg 4) (.reg 6))),
        .assign 1 (.mul (.reg 1) (.lt (.const 0) (.reg 5))),
        .assign 1 (.mul (.reg 1) (.lt (.reg 6) (.add (.reg 0) (.const 1)))),
        .assign 1 (.mul (.reg 1) (.eq (.add (.const 4) (.mul (.const 4) (.reg 5))) (.reg 0))),
        .ifNz (.reg 1)
          (bSeq [
            pushOutList [.reg 2, .reg 3, .reg 4, .const 0],
            .forLoop 7 8 (.reg 5) realFlatTo1DLoopBody,
            .ifNz (.reg 1)
              (.store (.add (.reg 13) (.const 3)) (.div (.sub (.reg 14) (.const 4)) (.const 5)))
              (.assign 14 (.const 0))
          ])
          .skip
      ])
      .skip
  ]

lemma realFlatTo1DBImp_ok : realFlatTo1DBImp.ok = true := by decide

lemma swap1DRecordsBImp_run (s : ImpState) (base u : ℕ) (acc : List ℕ) (V M : ℕ)
    (hr4 : s.regs 4 = u) (hr13 : s.regs 13 = base) (hr14 : s.regs 14 = acc.length)
    (huV : u + 1 ≤ V) (hblV : base + acc.length + 45 ≤ V) (hblM : base + acc.length + 45 ≤ M)
    (hmo : ∀ j (hj : j < acc.length), memRead s.mem (base + j) = acc[j]) :
    ∃ s' : ImpState,
      swap1DRecordsBImp.Run s s' 450 V M ∧
      s'.out = s.out ∧
      s'.regs 14 = (acc ++ swap1DRecords u).length ∧
      (∀ r, r ≠ 14 → r ≠ 15 → s'.regs r = s.regs r) ∧
      (∀ j, j < base → memRead s'.mem j = memRead s.mem j) ∧
      (∀ j (hj : j < (acc ++ swap1DRecords u).length), memRead s'.mem (base + j) = (acc ++ swap1DRecords u)[j]) := by
  have h1 := BImp.Run.assign (dst := 15) (e := .add (.reg 4) (.const 1)) (s := s) (v := u + 1) (V := V) (M := M)
    (by simp [RExpr.eval, hr4]) (by simp only [RExpr.maxVal, RExpr.eval, hr4, max_le_iff]; omega)
  let s1 := s.setReg 15 (u + 1)
  let es : List RExpr := [
      .const 0, .reg 15, .const 0, .const 0, .reg 4,
      .const 1, .reg 4, .reg 15, .const 0, .reg 4,
      .const 0, .reg 15, .const 0, .const 0, .reg 4,
      .const 0, .reg 4, .const 0, .const 0, .reg 4,
      .const 1, .reg 4, .reg 15, .const 0, .reg 4,
      .const 0, .reg 4, .const 0, .const 0, .reg 4,
      .const 0, .reg 15, .const 0, .const 0, .reg 4,
      .const 1, .reg 4, .reg 15, .const 0, .reg 4,
      .const 0, .reg 15, .const 0, .const 0, .reg 4
    ]
  obtain ⟨s', hpush, ho, hr14', hregs, hlo, hhi⟩ := pushOutList_run_append es s1 base acc (swap1DRecords u) V M
    (by simp [s1, ImpState.setReg, hr13]) (by simp [s1, ImpState.setReg, hr14])
    (by decide) (by decide)
    (by intro e he; simp only [es, List.mem_cons, List.not_mem_nil, or_false] at he
        repeat (rcases he with rfl | he; · (simp [RExpr.maxVal, s1, ImpState.setReg, hr4]; try omega))
        try (subst he; simp [RExpr.maxVal, s1, ImpState.setReg, hr4]; try omega))
    (by simp [es, swap1DRecords, RExpr.eval, s1, ImpState.setReg, hr4])
    hblV hblM hmo
  refine ⟨s', (h1.seq (hpush.seq (BImp.Run.skip s' V M))).mono (by decide) le_rfl le_rfl,
    ho, hr14', fun r hr14ne hr15ne => by rw [hregs r hr14ne]; simp [s1, ImpState.setReg, Function.update_of_ne hr15ne],
    hlo, hhi⟩

lemma swapLoopFwdBImp_run (baseExpr : RExpr) (hnd : baseExpr.noLoad = true)
    (hnr2 : baseExpr.noReg 2 = true) (hnr3 : baseExpr.noReg 3 = true) (hnr4 : baseExpr.noReg 4 = true)
    (hnr14 : baseExpr.noReg 14 = true) (hnr15 : baseExpr.noReg 15 = true)
    (hsteps : baseExpr.steps ≤ 5)
    (s : ImpState) (bufBase bVal len : ℕ) (acc : List ℕ) (V M : ℕ)
    (hbe : baseExpr.eval s.regs s.mem = bVal) (hbV : baseExpr.maxVal s.regs s.mem ≤ V)
    (hr9 : s.regs 9 = len) (hr13 : s.regs 13 = bufBase) (hr14 : s.regs 14 = acc.length)
    (hVal : bVal + len + 2 ≤ V)
    (hblV : bufBase + acc.length + 45 * len ≤ V) (hblM : bufBase + acc.length + 45 * len ≤ M)
    (hmo : ∀ j (hj : j < acc.length), memRead s.mem (bufBase + j) = acc[j]) :
    ∃ s' : ImpState,
      (swapLoopFwdBImp baseExpr).Run s s' (1 + 1 + (2 + len * (465 + 8) + 4)) V M ∧
      s'.out = s.out ∧
      s'.regs 14 = (acc ++ ((List.range len).map fun j => bVal + j).flatMap swap1DRecords).length ∧
      (∀ r, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 14 → r ≠ 15 → s'.regs r = s.regs r) ∧
      (∀ j, j < bufBase → memRead s'.mem j = memRead s.mem j) ∧
      (∀ j (hj : j < (acc ++ ((List.range len).map fun j => bVal + j).flatMap swap1DRecords).length),
        memRead s'.mem (bufBase + j) = (acc ++ ((List.range len).map fun j => bVal + j).flatMap swap1DRecords)[j]) := by
  have hlen_fm : ∀ k, (((List.range k).map fun j => bVal + j).flatMap swap1DRecords).length = 45 * k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.map_append, List.flatMap_append, List.length_append, ih]; simp [swap1DRecords]; omega
  let Inv : ℕ → ImpState → Prop := fun k st =>
    st.out = s.out ∧ st.regs 2 = k ∧ st.regs 9 = len ∧ st.regs 13 = bufBase ∧
    st.regs 14 = (acc ++ ((List.range k).map fun j => bVal + j).flatMap swap1DRecords).length ∧
    (∀ r, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 14 → r ≠ 15 → st.regs r = s.regs r) ∧
    (∀ j, j < bufBase → memRead st.mem j = memRead s.mem j) ∧
    (∀ j (hj : j < (acc ++ ((List.range k).map fun j => bVal + j).flatMap swap1DRecords).length),
      memRead st.mem (bufBase + j) = (acc ++ ((List.range k).map fun j => bVal + j).flatMap swap1DRecords)[j])
  have hbe_inv : ∀ st : ImpState,
      (∀ r, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 14 → r ≠ 15 → st.regs r = s.regs r) →
      baseExpr.eval st.regs st.mem = bVal ∧ baseExpr.maxVal st.regs st.mem ≤ V := by
    intro st hregs
    have hregs_eq : ∀ e : RExpr, e.noLoad = true → e.noReg 2 = true → e.noReg 3 = true → e.noReg 4 = true →
        e.noReg 14 = true → e.noReg 15 = true → e.eval st.regs st.mem = e.eval s.regs s.mem ∧ e.maxVal st.regs st.mem = e.maxVal s.regs s.mem := by
      intro e; induction e with
      | const _ => intro _ _ _ _ _ _; exact ⟨rfl, rfl⟩
      | reg r =>
          intro _ h2 h3 h4 h14 h15
          simp only [RExpr.noReg, bne_iff_ne] at h2 h3 h4 h14 h15
          have hr := hregs r h2 h3 h4 h14 h15
          exact ⟨hr, hr⟩
      | load _ => intro h; simp [RExpr.noLoad] at h
      | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | mod a b iha ihb
      | eq a b iha ihb | lt a b iha ihb =>
          intro hl h2 h3 h4 h14 h15
          simp only [RExpr.noLoad, RExpr.noReg, Bool.and_eq_true] at hl h2 h3 h4 h14 h15
          have ha := iha hl.1 h2.1 h3.1 h4.1 h14.1 h15.1
          have hb := ihb hl.2 h2.2 h3.2 h4.2 h14.2 h15.2
          simp [RExpr.eval, RExpr.maxVal, ha.1, ha.2, hb.1, hb.2]
    have h := hregs_eq baseExpr hnd hnr2 hnr3 hnr4 hnr14 hnr15
    exact ⟨h.1.trans hbe, h.2.symm ▸ hbV⟩
  obtain ⟨sf, hInvF, hRunF⟩ := BImp.Run.forLoop (i := 2) (limReg := 3) (lim := .reg 9)
    (body := bSeq [.assign 4 (.add baseExpr (.reg 2)), swap1DRecordsBImp])
    (s := s) (N := len) (K := 465) (V := V) (M := M) Inv
    (by simp [RExpr.eval, hr9]) (by simp [RExpr.maxVal, hr9]; omega) (by omega)
    (⟨rfl, by simp [ImpState.setReg], by simp [ImpState.setReg, hr9], by simp [ImpState.setReg, hr13],
      by simp [ImpState.setReg, hr14], fun r h2 h3 _ _ _ => by simp [ImpState.setReg, Function.update_of_ne, h2, h3],
      fun _ _ => rfl, by simpa using hmo⟩)
    (fun k hk st hinv => by
      rcases hinv with ⟨ho, h2, h9, h13, h14, hregs, hmi, hmo_k⟩
      obtain ⟨hbe_st, hbV_st⟩ := hbe_inv st hregs
      have hr4_run := BImp.Run.assign (dst := 4) (e := .add baseExpr (.reg 2)) (s := st) (v := bVal + k) (V := V) (M := M)
        (by simp [RExpr.eval, hbe_st, h2])
        (by simp only [RExpr.maxVal, RExpr.eval, hbe_st, h2, max_le_iff]; omega)
      let st1 := st.setReg 4 (bVal + k)
      have hacc_len : (acc ++ ((List.range k).map fun j => bVal + j).flatMap swap1DRecords).length = acc.length + 45 * k := by
        rw [List.length_append, hlen_fm]
      obtain ⟨st2, hsw, ho2, h14_2, hregs2, hmi2, hmo2⟩ := swap1DRecordsBImp_run st1 bufBase (bVal + k)
        (acc ++ ((List.range k).map fun j => bVal + j).flatMap swap1DRecords) V M
        (by simp [st1, ImpState.setReg]) (by simp [st1, ImpState.setReg, h13]) (by simp [st1, ImpState.setReg, h14])
        (by omega) (by omega) (by omega) hmo_k
      have happ_eq : acc ++ ((List.range (k + 1)).map fun j => bVal + j).flatMap swap1DRecords =
          (acc ++ ((List.range k).map fun j => bVal + j).flatMap swap1DRecords) ++ swap1DRecords (bVal + k) := by
        rw [List.range_succ, List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_singleton, List.append_assoc]
      refine ⟨st2, (hr4_run.seq (hsw.seq (BImp.Run.skip st2 V M))).mono (by simp [RExpr.steps]; omega) le_rfl le_rfl,
        ho2.trans ho, by simp [ImpState.setReg],
        by simp [ImpState.setReg, hregs2 9 (by decide) (by decide), st1, h9],
        by simp [ImpState.setReg, hregs2 13 (by decide) (by decide), st1, h13],
        by simp [ImpState.setReg, h14_2, happ_eq],
        fun r h2' h3' h4' h14' h15' => by
          simp only [ImpState.setReg, Function.update_of_ne h2']
          rw [hregs2 r h14' h15']; simp [st1, ImpState.setReg, Function.update_of_ne h4', hregs r h2' h3' h4' h14' h15'],
        fun j hj => by change memRead st2.mem j = memRead s.mem j; rw [hmi2 j hj]; exact hmi j hj,
        by rw [happ_eq]; exact hmo2⟩)
  rcases hInvF with ⟨hoF, _, _, _, h14F, hregsF, hmiF, hmoF⟩
  exact ⟨sf, hRunF, hoF, h14F, hregsF, hmiF, hmoF⟩

lemma swapLoopRevBImp_run (baseExpr : RExpr) (hnd : baseExpr.noLoad = true)
    (hnr2 : baseExpr.noReg 2 = true) (hnr3 : baseExpr.noReg 3 = true) (hnr4 : baseExpr.noReg 4 = true)
    (hnr14 : baseExpr.noReg 14 = true) (hnr15 : baseExpr.noReg 15 = true)
    (hsteps : baseExpr.steps ≤ 5)
    (s : ImpState) (bufBase bVal len : ℕ) (acc : List ℕ) (V M : ℕ)
    (hbe : baseExpr.eval s.regs s.mem = bVal) (hbV : baseExpr.maxVal s.regs s.mem ≤ V)
    (hr9 : s.regs 9 = len) (hr13 : s.regs 13 = bufBase) (hr14 : s.regs 14 = acc.length)
    (hVal : bVal + len + 2 ≤ V)
    (hblV : bufBase + acc.length + 45 * len ≤ V) (hblM : bufBase + acc.length + 45 * len ≤ M)
    (hmo : ∀ j (hj : j < acc.length), memRead s.mem (bufBase + j) = acc[j]) :
    ∃ s' : ImpState,
      (swapLoopRevBImp baseExpr).Run s s' (1 + 1 + (2 + len * (470 + 8) + 4)) V M ∧
      s'.out = s.out ∧
      s'.regs 14 = (acc ++ ((List.range len).map fun j => bVal + j).reverse.flatMap swap1DRecords).length ∧
      (∀ r, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 14 → r ≠ 15 → s'.regs r = s.regs r) ∧
      (∀ j, j < bufBase → memRead s'.mem j = memRead s.mem j) ∧
      (∀ j (hj : j < (acc ++ ((List.range len).map fun j => bVal + j).reverse.flatMap swap1DRecords).length),
        memRead s'.mem (bufBase + j) = (acc ++ ((List.range len).map fun j => bVal + j).reverse.flatMap swap1DRecords)[j]) := by
  have hrev_eq : ((List.range len).map fun j => bVal + j).reverse.flatMap swap1DRecords =
      (List.range len).flatMap (fun j => swap1DRecords (bVal + (len - 1 - j))) := by
    rw [← List.map_reverse, List.flatMap_map]
    exact range_reverse_flatMap len (fun j => swap1DRecords (bVal + j))
  rw [hrev_eq]
  have hlen_fm : ∀ k, ((List.range k).flatMap (fun j => swap1DRecords (bVal + (len - 1 - j)))).length = 45 * k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [swap1DRecords]; omega
  let Inv : ℕ → ImpState → Prop := fun k st =>
    st.out = s.out ∧ st.regs 2 = k ∧ st.regs 9 = len ∧ st.regs 13 = bufBase ∧
    st.regs 14 = (acc ++ (List.range k).flatMap (fun j => swap1DRecords (bVal + (len - 1 - j)))).length ∧
    (∀ r, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 14 → r ≠ 15 → st.regs r = s.regs r) ∧
    (∀ j, j < bufBase → memRead st.mem j = memRead s.mem j) ∧
    (∀ j (hj : j < (acc ++ (List.range k).flatMap (fun j => swap1DRecords (bVal + (len - 1 - j)))).length),
      memRead st.mem (bufBase + j) = (acc ++ (List.range k).flatMap (fun j => swap1DRecords (bVal + (len - 1 - j))))[j])
  have hbe_inv : ∀ st : ImpState,
      (∀ r, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 14 → r ≠ 15 → st.regs r = s.regs r) →
      baseExpr.eval st.regs st.mem = bVal ∧ baseExpr.maxVal st.regs st.mem ≤ V := by
    intro st hregs
    have hregs_eq : ∀ e : RExpr, e.noLoad = true → e.noReg 2 = true → e.noReg 3 = true → e.noReg 4 = true →
        e.noReg 14 = true → e.noReg 15 = true → e.eval st.regs st.mem = e.eval s.regs s.mem ∧ e.maxVal st.regs st.mem = e.maxVal s.regs s.mem := by
      intro e; induction e with
      | const _ => intro _ _ _ _ _ _; exact ⟨rfl, rfl⟩
      | reg r =>
          intro _ h2 h3 h4 h14 h15
          simp only [RExpr.noReg, bne_iff_ne] at h2 h3 h4 h14 h15
          have hr := hregs r h2 h3 h4 h14 h15
          exact ⟨hr, hr⟩
      | load _ => intro h; simp [RExpr.noLoad] at h
      | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | mod a b iha ihb
      | eq a b iha ihb | lt a b iha ihb =>
          intro hl h2 h3 h4 h14 h15
          simp only [RExpr.noLoad, RExpr.noReg, Bool.and_eq_true] at hl h2 h3 h4 h14 h15
          have ha := iha hl.1 h2.1 h3.1 h4.1 h14.1 h15.1
          have hb := ihb hl.2 h2.2 h3.2 h4.2 h14.2 h15.2
          simp [RExpr.eval, RExpr.maxVal, ha.1, ha.2, hb.1, hb.2]
    have h := hregs_eq baseExpr hnd hnr2 hnr3 hnr4 hnr14 hnr15
    exact ⟨h.1.trans hbe, h.2.symm ▸ hbV⟩
  obtain ⟨sf, hInvF, hRunF⟩ := BImp.Run.forLoop (i := 2) (limReg := 3) (lim := .reg 9)
    (body := bSeq [.assign 4 (.add baseExpr (.sub (.sub (.reg 9) (.const 1)) (.reg 2))), swap1DRecordsBImp])
    (s := s) (N := len) (K := 470) (V := V) (M := M) Inv
    (by simp [RExpr.eval, hr9]) (by simp [RExpr.maxVal, hr9]; omega) (by omega)
    (⟨rfl, by simp [ImpState.setReg], by simp [ImpState.setReg, hr9], by simp [ImpState.setReg, hr13],
      by simp [ImpState.setReg, hr14], fun r h2 h3 _ _ _ => by simp [ImpState.setReg, Function.update_of_ne, h2, h3],
      fun _ _ => rfl, by simpa using hmo⟩)
    (fun k hk st hinv => by
      rcases hinv with ⟨ho, h2, h9, h13, h14, hregs, hmi, hmo_k⟩
      obtain ⟨hbe_st, hbV_st⟩ := hbe_inv st hregs
      have hr4_run := BImp.Run.assign (dst := 4) (e := .add baseExpr (.sub (.sub (.reg 9) (.const 1)) (.reg 2)))
        (s := st) (v := bVal + (len - 1 - k)) (V := V) (M := M)
        (by simp [RExpr.eval, hbe_st, h9, h2])
        (by simp only [RExpr.maxVal, RExpr.eval, hbe_st, h9, h2, max_le_iff]; omega)
      let st1 := st.setReg 4 (bVal + (len - 1 - k))
      have hacc_len : (acc ++ (List.range k).flatMap (fun j => swap1DRecords (bVal + (len - 1 - j)))).length = acc.length + 45 * k := by
        rw [List.length_append, hlen_fm]
      obtain ⟨st2, hsw, ho2, h14_2, hregs2, hmi2, hmo2⟩ := swap1DRecordsBImp_run st1 bufBase (bVal + (len - 1 - k))
        (acc ++ (List.range k).flatMap (fun j => swap1DRecords (bVal + (len - 1 - j)))) V M
        (by simp [st1, ImpState.setReg]) (by simp [st1, ImpState.setReg, h13]) (by simp [st1, ImpState.setReg, h14])
        (by omega) (by omega) (by omega) hmo_k
      have happ_eq : acc ++ (List.range (k + 1)).flatMap (fun j => swap1DRecords (bVal + (len - 1 - j))) =
          (acc ++ (List.range k).flatMap (fun j => swap1DRecords (bVal + (len - 1 - j)))) ++ swap1DRecords (bVal + (len - 1 - k)) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      refine ⟨st2, (hr4_run.seq (hsw.seq (BImp.Run.skip st2 V M))).mono (by simp [RExpr.steps]; omega) le_rfl le_rfl,
        ho2.trans ho, by simp [ImpState.setReg],
        by simp [ImpState.setReg, hregs2 9 (by decide) (by decide), st1, h9],
        by simp [ImpState.setReg, hregs2 13 (by decide) (by decide), st1, h13],
        by simp [ImpState.setReg, h14_2, happ_eq],
        fun r h2' h3' h4' h14' h15' => by
          simp only [ImpState.setReg, Function.update_of_ne h2']
          rw [hregs2 r h14' h15']; simp [st1, ImpState.setReg, Function.update_of_ne h4', hregs r h2' h3' h4' h14' h15'],
        fun j hj => by change memRead st2.mem j = memRead s.mem j; rw [hmi2 j hj]; exact hmi j hj,
        by rw [happ_eq]; exact hmo2⟩)
  rcases hInvF with ⟨hoF, _, _, _, h14F, hregsF, hmiF, hmoF⟩
  exact ⟨sf, hRunF, hoF, h14F, hregsF, hmiF, hmoF⟩

lemma compile1DGateRec_length_le {n tag q0 q1 q2 : ℕ} (hq0 : q0 < n) (hq1 : q1 < n) (hq2 : q2 < n) :
    (compile1DGateRec tag q0 q1 q2).length ≤ 180 * n + 5 ∧ (compile1DGateRec tag q0 q1 q2).length % 5 = 0 := by
  have hfm : ∀ l : List ℕ, (l.flatMap swap1DRecords).length = 45 * l.length := fun l => by
    induction l with | nil => simp | cons _ tl ih => rw [List.flatMap_cons, List.length_append, ih]; simp [swap1DRecords]; omega
  rcases tag with _ | (_ | _)
  · simp [compile1DGateRec]
  · simp only [compile1DGateRec, List.length_append, hfm, List.length_reverse, List.length_map, List.length_range,
      List.length_cons, List.length_nil]
    split_ifs <;> omega
  · simp only [compile1DGateRec, List.length_append, hfm, List.length_reverse, List.length_map, List.length_range,
      List.length_cons, List.length_nil]
    split_ifs <;> omega

set_option maxHeartbeats 1200000 in
lemma realFlatTo1DLoop_run (L V M : ℕ) (xs : List ℕ) (m a o T : ℕ)
    (hxs_len : xs.length ≤ L) (hxs_lt : ∀ x ∈ xs, x < 2 ^ L)
    (hxs_eq : xs.length = 4 + 4 * T) (hn_le : m + a ≤ L) (hT_le : T ≤ L)
    (hV : 16 * 2 ^ (L + 1) + 200 * (L + 1) ^ 2 + 100 ≤ V)
    (hM : 200 * (L + 1) ^ 2 + 100 ≤ M)
    (st0 : ImpState)
    (hr0 : st0.regs 0 = xs.length) (hr1 : st0.regs 1 = 1) (hr5 : st0.regs 5 = T)
    (hr6 : st0.regs 6 = m + a) (hr13 : st0.regs 13 = xs.length) (hr14 : st0.regs 14 = 4)
    (hout : st0.out = [])
    (hmem_in : ∀ j (hj : j < xs.length), memRead st0.mem j = xs[j])
    (hmem_out : ∀ j (hj : j < ([m, a, o, 0] : List ℕ).length), memRead st0.mem (xs.length + j) = ([m, a, o, 0] : List ℕ)[j]) :
    ∃ sf : ImpState,
      (BImp.forLoop 7 8 (.reg 5) realFlatTo1DLoopBody).Run st0 sf (1 + 1 + (2 + T * ((2000 * (L + 1) + 200) + 8) + 4)) V M ∧
      sf.out = [] ∧ sf.regs 13 = xs.length ∧
      match realFlatTo1DFlatAux (m + a) T (xs.drop 4) with
      | some (gs1D, []) =>
          sf.regs 1 = 1 ∧ sf.regs 14 = 4 + gs1D.length ∧
          gs1D.length ≤ T * (180 * (m + a) + 5) ∧ gs1D.length % 5 = 0 ∧
          (∀ j (hj : j < ([m, a, o, 0] ++ gs1D).length), memRead sf.mem (xs.length + j) = ([m, a, o, 0] ++ gs1D)[j])
      | _ => sf.regs 1 = 0 := by
  let n := m + a
  have haux_step : ∀ k (rest : List ℕ), 4 * (k + 1) ≤ rest.length →
      realFlatTo1DFlatAux n (k + 1) rest =
      match realFlatTo1DFlatAux n k rest with
      | none => none
      | some (gs, tl) =>
          match tl with
          | tag :: q0 :: q1 :: q2 :: tl' =>
              if q0 < n ∧ q1 < n ∧ q2 < n then some (gs ++ compile1DGateRec tag q0 q1 q2, tl') else none
          | _ => none := by
    intro k; induction k with
    | zero =>
        intro rest hlen
        rcases rest with _ | ⟨tag, _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, tl'⟩⟩⟩⟩
        · simp at hlen
        · simp at hlen
        · simp at hlen
        · simp at hlen
        · simp [realFlatTo1DFlatAux]
    | succ k ih =>
        intro rest hlen
        rcases rest with _ | ⟨tag, _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, tl'⟩⟩⟩⟩
        · simp at hlen
        · simp at hlen; omega
        · simp at hlen; omega
        · simp at hlen; omega
        · simp only [realFlatTo1DFlatAux]
          split_ifs with hq
          · rw [ih tl' (by simp at hlen; omega)]
            cases realFlatTo1DFlatAux n k tl' with
            | none => simp
            | some p =>
                rcases p with ⟨gs, tl⟩
                rcases tl with _ | ⟨t2, _ | ⟨a2, _ | ⟨b2, _ | ⟨c2, tl2⟩⟩⟩⟩
                · rfl
                · rfl
                · rfl
                · rfl
                · by_cases h2 : a2 < n ∧ b2 < n ∧ c2 < n <;> simp [h2, List.append_assoc]
          · simp
  have haux_tl : ∀ k (rest gs tl : List ℕ), realFlatTo1DFlatAux n k rest = some (gs, tl) → tl = rest.drop (4 * k) := by
    intro k; induction k with
    | zero => intro rest gs tl h; simp [realFlatTo1DFlatAux] at h; rcases h with ⟨_, rfl⟩; simp
    | succ k ih =>
        intro rest gs tl h
        rcases rest with _ | ⟨tag, _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, tl'⟩⟩⟩⟩
        · simp [realFlatTo1DFlatAux] at h
        · simp [realFlatTo1DFlatAux] at h
        · simp [realFlatTo1DFlatAux] at h
        · simp [realFlatTo1DFlatAux] at h
        · simp only [realFlatTo1DFlatAux] at h; split_ifs at h
          · cases hp : realFlatTo1DFlatAux n k tl' with
            | none => rw [hp] at h; simp at h
            | some p =>
                rw [hp] at h; rcases p with ⟨gs0, tl0⟩; simp at h; rcases h with ⟨_, rfl⟩
                rw [ih tl' gs0 tl0 hp]; rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (4 * k) 4, ← List.drop_drop]; rfl
  have h2L : 2 ^ L ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hLV : L + 1 ≤ V := by have : L + 1 ≤ (L + 1) ^ 2 := (by nlinarith only); omega
  let Inv : ℕ → ImpState → Prop := fun k st =>
    st.out = [] ∧ st.regs 6 = n ∧ st.regs 7 = k ∧ st.regs 13 = xs.length ∧
    (∀ j (hj : j < xs.length), memRead st.mem j = xs[j]) ∧
    match realFlatTo1DFlatAux n k (xs.drop 4) with
    | some (gs, _) =>
        st.regs 1 = 1 ∧ st.regs 14 = 4 + gs.length ∧
        gs.length ≤ k * (180 * n + 5) ∧ gs.length % 5 = 0 ∧
        (∀ j (hj : j < ([m, a, o, 0] ++ gs).length), memRead st.mem (xs.length + j) = ([m, a, o, 0] ++ gs)[j])
    | none => st.regs 1 = 0
  obtain ⟨sf, hInvF, hRunF⟩ := BImp.Run.forLoop (i := 7) (limReg := 8) (lim := .reg 5)
    (body := realFlatTo1DLoopBody) (s := st0) (N := T) (K := 2000 * (L + 1) + 200) (V := V) (M := M) Inv
    (by simp [RExpr.eval, hr5]) (by simp [RExpr.maxVal, hr5]; omega) (by omega)
    (⟨hout, by simp [ImpState.setReg, hr6, n], by simp [ImpState.setReg], by simp [ImpState.setReg, hr13], hmem_in,
      by simp only [realFlatTo1DFlatAux, ImpState.setReg,
           Function.update_of_ne (by decide : (1 : Fin 16) ≠ 7),
           Function.update_of_ne (by decide : (1 : Fin 16) ≠ 8),
           Function.update_of_ne (by decide : (14 : Fin 16) ≠ 7),
           Function.update_of_ne (by decide : (14 : Fin 16) ≠ 8),
           hr1, hr14, List.length_nil, add_zero, Nat.zero_mul, Nat.zero_mod, List.append_nil]
         exact ⟨by simp, by simp, le_rfl, by simp, hmem_out⟩⟩)
    (fun k hk st hinv => by
      rcases hinv with ⟨ho, h6, h7, h13, hmi, hmatch⟩
      have hdrop_len : 4 * (k + 1) ≤ (xs.drop 4).length := by simp only [List.length_drop]; omega
      dsimp only [Inv]
      cases hprev : realFlatTo1DFlatAux n k (xs.drop 4) with
      | none =>
          rw [hprev] at hmatch
          refine ⟨st, (BImp.Run.ifNz_false (c := .reg 1) (e := .skip)
            (by simp [RExpr.eval, hmatch]) (by simp [RExpr.maxVal, hmatch]) (BImp.Run.skip st V M)).mono
            (by simp [RExpr.steps]) le_rfl le_rfl,
            ho, by simp [ImpState.setReg, h6], by simp [ImpState.setReg], by simp [ImpState.setReg, h13],
            hmi, by rw [haux_step k (xs.drop 4) hdrop_len, hprev]; simp [ImpState.setReg, hmatch]⟩
      | some p =>
          rcases p with ⟨gs, tl⟩
          rw [hprev] at hmatch
          rcases hmatch with ⟨h1, h14, hgs_len, hgs_mod5, hmo⟩
          have htl_eq : tl = xs.drop (4 + 4 * k) := by
            rw [haux_tl k (xs.drop 4) gs tl hprev, List.drop_drop, Nat.add_comm]
          have htl_len : 4 ≤ tl.length := by rw [htl_eq, List.length_drop]; omega
          rcases tl with _ | ⟨tag, _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, tl'⟩⟩⟩⟩
          · simp at htl_len
          · simp at htl_len
          · simp at htl_len
          · simp at htl_len
          · have hget_at : ∀ d (hd : 4 + 4 * k + d < xs.length),
                (tag :: q0 :: q1 :: q2 :: tl')[d]? = some (xs[4 + 4 * k + d]'hd) := fun d hd => by
              rw [htl_eq, List.getElem?_drop, List.getElem?_eq_getElem hd]
            have htag_eq : xs[4 + 4 * k]'(by omega) = tag := by
              have h := hget_at 0 (by omega); simpa using h.symm
            have hq0_eq : xs[5 + 4 * k]'(by omega) = q0 := by
              have h := hget_at 1 (by omega)
              have hidx : xs[4 + 4 * k + 1]'(by omega) = xs[5 + 4 * k]'(by omega) := by congr 1; omega
              rw [hidx] at h; simpa using h.symm
            have hq1_eq : xs[6 + 4 * k]'(by omega) = q1 := by
              have h := hget_at 2 (by omega)
              have hidx : xs[4 + 4 * k + 2]'(by omega) = xs[6 + 4 * k]'(by omega) := by congr 1; omega
              rw [hidx] at h; simpa using h.symm
            have hq2_eq : xs[7 + 4 * k]'(by omega) = q2 := by
              have h := hget_at 3 (by omega)
              have hidx : xs[4 + 4 * k + 3]'(by omega) = xs[7 + 4 * k]'(by omega) := by congr 1; omega
              rw [hidx] at h; simpa using h.symm
            have htag_lt : tag < 2 ^ L := htag_eq ▸ hxs_lt _ (List.getElem_mem _)
            have hq0_lt : q0 < 2 ^ L := hq0_eq ▸ hxs_lt _ (List.getElem_mem _)
            have hq1_lt : q1 < 2 ^ L := hq1_eq ▸ hxs_lt _ (List.getElem_mem _)
            have hq2_lt : q2 < 2 ^ L := hq2_eq ▸ hxs_lt _ (List.getElem_mem _)
            have hr9 := BImp.Run.assign (dst := 9) (e := .load (.add (.const 4) (.mul (.const 4) (.reg 7))))
              (s := st) (v := tag) (V := V) (M := M)
              (by simp [RExpr.eval, h7, hmi (4 + 4 * k) (by omega), htag_eq])
              (by simp [RExpr.maxVal, RExpr.eval, h7, hmi (4 + 4 * k) (by omega), htag_eq]; omega)
            let s1 := st.setReg 9 tag
            have hr10 := BImp.Run.assign (dst := 10) (e := .load (.add (.const 5) (.mul (.const 4) (.reg 7))))
              (s := s1) (v := q0) (V := V) (M := M)
              (by simp [RExpr.eval, s1, ImpState.setReg, h7, hmi (5 + 4 * k) (by omega), hq0_eq])
              (by simp [RExpr.maxVal, RExpr.eval, s1, ImpState.setReg, h7, hmi (5 + 4 * k) (by omega), hq0_eq]; omega)
            let s2 := s1.setReg 10 q0
            have hr11 := BImp.Run.assign (dst := 11) (e := .load (.add (.const 6) (.mul (.const 4) (.reg 7))))
              (s := s2) (v := q1) (V := V) (M := M)
              (by simp [RExpr.eval, s2, s1, ImpState.setReg, h7, hmi (6 + 4 * k) (by omega), hq1_eq])
              (by simp [RExpr.maxVal, RExpr.eval, s2, s1, ImpState.setReg, h7, hmi (6 + 4 * k) (by omega), hq1_eq]; omega)
            let s3 := s2.setReg 11 q1
            have hr12 := BImp.Run.assign (dst := 12) (e := .load (.add (.const 7) (.mul (.const 4) (.reg 7))))
              (s := s3) (v := q2) (V := V) (M := M)
              (by simp [RExpr.eval, s3, s2, s1, ImpState.setReg, h7, hmi (7 + 4 * k) (by omega), hq2_eq])
              (by simp [RExpr.maxVal, RExpr.eval, s3, s2, s1, ImpState.setReg, h7, hmi (7 + 4 * k) (by omega), hq2_eq]; omega)
            let s4 := s3.setReg 12 q2
            let chk := (if q0 < n then 1 else 0) * ((if q1 < n then 1 else 0) * (if q2 < n then 1 else 0))
            have hr15 := BImp.Run.assign (dst := 15)
              (e := .mul (.lt (.reg 10) (.reg 6)) (.mul (.lt (.reg 11) (.reg 6)) (.lt (.reg 12) (.reg 6))))
              (s := s4) (v := chk) (V := V) (M := M)
              (by simp [RExpr.eval, s4, s3, s2, s1, ImpState.setReg, h6, chk]; split_ifs <;> rfl)
              (by simp [RExpr.maxVal, RExpr.eval, s4, s3, s2, s1, ImpState.setReg, h6]; split_ifs <;> omega)
            let s5 := s4.setReg 15 chk
            let wrapLoad := fun {p : BImp} {sf : ImpState} {k' : ℕ} (h : p.Run s5 sf k' V M) =>
              hr9.seq (hr10.seq (hr11.seq (hr12.seq (hr15.seq h))))
            by_cases hq : q0 < n ∧ q1 < n ∧ q2 < n
            · have hchk1 : chk = 1 := by simp [chk, hq.1, hq.2.1, hq.2.2]
              have hrec_bd := compile1DGateRec_length_le (tag := tag) hq.1 hq.2.1 hq.2.2
              have hacc_len : ([m, a, o, 0] ++ gs).length = 4 + gs.length := by simp; omega
              have hgs_bound_L : xs.length + (4 + gs.length) + (180 * n + 5) ≤ 200 * (L + 1) ^ 2 + 100 := by
                have h1' : k * (180 * n + 5) ≤ L * (180 * L + 5) :=
                  Nat.mul_le_mul (by omega) (by omega)
                have hn_le' : n ≤ L := hn_le
                nlinarith only [hxs_len, hn_le', hgs_len, h1']
              -- Dispatch on `tag = 0`, `tag = 1`, `tag ≥ 2`!
              have hgate_run : ∃ sf_g : ImpState,
                  (BImp.ifNz (.eq (.reg 9) (.const 0))
                    (pushOutList [.const 0, .reg 10, .const 0, .const 0, .reg 10])
                    (.ifNz (.eq (.reg 9) (.const 1))
                      (bSeq [
                        .ifNz (.lt (.reg 11) (.reg 10))
                          (bSeq [.assign 15 (.reg 10), .assign 10 (.reg 11), .assign 11 (.reg 15)]) .skip,
                        .assign 9 (.sub (.sub (.reg 11) (.const 1)) (.reg 10)),
                        swapLoopFwdBImp (.reg 10),
                        pushOutList [.const 1, .sub (.reg 11) (.const 1), .reg 11, .const 0, .reg 11],
                        swapLoopRevBImp (.reg 10)
                      ])
                      (bSeq [
                        .ifNz (.lt (.reg 11) (.reg 10))
                          (bSeq [.assign 15 (.reg 10), .assign 10 (.reg 11), .assign 11 (.reg 15)]) .skip,
                        .ifNz (.lt (.reg 12) (.reg 11))
                          (bSeq [.assign 15 (.reg 11), .assign 11 (.reg 12), .assign 12 (.reg 15)]) .skip,
                        .ifNz (.lt (.reg 11) (.reg 10))
                          (bSeq [.assign 15 (.reg 10), .assign 10 (.reg 11), .assign 11 (.reg 15)]) .skip,
                        .assign 9 (.sub (.sub (.reg 11) (.const 1)) (.reg 10)),
                        swapLoopFwdBImp (.reg 10),
                        .assign 9 (.sub (.reg 12) (.add (.reg 11) (.const 1))),
                        swapLoopRevBImp (.add (.reg 11) (.const 1)),
                        pushOutList [.const 2, .sub (.reg 11) (.const 1), .reg 11, .add (.reg 11) (.const 1), .reg 11],
                        swapLoopFwdBImp (.add (.reg 11) (.const 1)),
                        .assign 9 (.sub (.sub (.reg 11) (.const 1)) (.reg 10)),
                        swapLoopRevBImp (.reg 10)
                      ]))).Run s5 sf_g (2000 * (L + 1) + 120) V M ∧
                  sf_g.out = [] ∧ sf_g.regs 1 = 1 ∧ sf_g.regs 6 = n ∧ sf_g.regs 13 = xs.length ∧
                  sf_g.regs 14 = 4 + (gs ++ compile1DGateRec tag q0 q1 q2).length ∧
                  (∀ j (hj : j < xs.length), memRead sf_g.mem j = xs[j]) ∧
                  (∀ j (hj : j < ([m, a, o, 0] ++ (gs ++ compile1DGateRec tag q0 q1 q2)).length),
                    memRead sf_g.mem (xs.length + j) = ([m, a, o, 0] ++ (gs ++ compile1DGateRec tag q0 q1 q2))[j]) := by
                have hswap2_run : ∀ (ra rb : Fin 16) (hne : ra ≠ rb) (ha15 : ra ≠ 15) (hb15 : rb ≠ 15)
                    (sa : ImpState) (va vb : ℕ), sa.regs ra = va → sa.regs rb = vb → va ≤ V → vb ≤ V →
                    ∃ sb : ImpState,
                      (BImp.ifNz (.lt (.reg rb) (.reg ra))
                        (bSeq [.assign 15 (.reg ra), .assign ra (.reg rb), .assign rb (.reg 15)]) .skip).Run sa sb 20 V M ∧
                      sb.out = sa.out ∧ sb.mem = sa.mem ∧
                      sb.regs ra = min va vb ∧ sb.regs rb = max va vb ∧
                      ∀ r, r ≠ ra → r ≠ rb → r ≠ 15 → sb.regs r = sa.regs r := by
                  intro ra rb hne ha15 hb15 sa va vb hva hvb hvaV hvbV
                  by_cases hlt : vb < va
                  · have p1 := BImp.Run.assign (dst := 15) (e := .reg ra) (s := sa) (v := va) (V := V) (M := M)
                      (by simp [RExpr.eval, hva]) (by simp [RExpr.maxVal, hva, hvaV])
                    let sb1 := sa.setReg 15 va
                    have p2 := BImp.Run.assign (dst := ra) (e := .reg rb) (s := sb1) (v := vb) (V := V) (M := M)
                      (by simp [RExpr.eval, sb1, ImpState.setReg, Function.update_of_ne hb15, hvb])
                      (by simp [RExpr.maxVal, sb1, ImpState.setReg, Function.update_of_ne hb15, hvb, hvbV])
                    let sb2 := sb1.setReg ra vb
                    have p3 := BImp.Run.assign (dst := rb) (e := .reg 15) (s := sb2) (v := va) (V := V) (M := M)
                      (by simp [RExpr.eval, sb2, sb1, ImpState.setReg, Function.update_of_ne ha15.symm])
                      (by simp [RExpr.maxVal, sb2, sb1, ImpState.setReg, Function.update_of_ne ha15.symm, hvaV])
                    let sb3 := sb2.setReg rb va
                    have hif := BImp.Run.ifNz_true (c := .lt (.reg rb) (.reg ra)) (e := .skip)
                      (by simp [RExpr.eval, hva, hvb, hlt])
                      (by simp only [RExpr.maxVal, hva, hvb, max_le_iff]; omega)
                      (p1.seq (p2.seq (p3.seq (BImp.Run.skip sb3 V M))))
                    refine ⟨sb3, hif.mono (by simp [RExpr.steps]) le_rfl le_rfl, rfl, rfl,
                      by simp [sb3, sb2, sb1, ImpState.setReg, Function.update_of_ne hne, min_eq_right hlt.le],
                      by simp [sb3, ImpState.setReg, max_eq_left hlt.le],
                      fun r h1' h2' h3' => by simp [sb3, sb2, sb1, ImpState.setReg, Function.update_of_ne, h1', h2', h3']⟩
                  · have hif := BImp.Run.ifNz_false (c := .lt (.reg rb) (.reg ra))
                      (t := bSeq [.assign 15 (.reg ra), .assign ra (.reg rb), .assign rb (.reg 15)])
                      (by simp [RExpr.eval, hva, hvb, hlt])
                      (by simp only [RExpr.maxVal, hva, hvb, max_le_iff]; omega)
                      (BImp.Run.skip sa V M)
                    refine ⟨sa, hif.mono (by simp [RExpr.steps]) le_rfl le_rfl, rfl, rfl,
                      by rw [hva, min_eq_left (by omega)], by rw [hvb, max_eq_right (by omega)],
                      fun _ _ _ _ => rfl⟩
                rcases tag with _ | (_ | tag')
                · -- tag = 0 (H)
                  obtain ⟨sg, hpush, hog, h14g, hregsg, hlog, hhig⟩ := pushOutList_run_append
                    [.const 0, .reg 10, .const 0, .const 0, .reg 10] s5 xs.length ([m, a, o, 0] ++ gs) [0, q0, 0, 0, q0] V M
                    (by simp [s5, s4, s3, s2, s1, ImpState.setReg, h13])
                    (by simp [s5, s4, s3, s2, s1, ImpState.setReg, h14, hacc_len]; omega)
                    (by decide) (by decide)
                    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                        rcases he with rfl | rfl | rfl | rfl | rfl <;> (simp [RExpr.maxVal, s5, s4, s3, s2, ImpState.setReg]; try omega))
                    (by simp [RExpr.eval, s5, s4, s3, s2, ImpState.setReg])
                    (by simp only [List.length_cons, List.length_nil, hacc_len]; omega)
                    (by simp only [List.length_cons, List.length_nil, hacc_len]; omega) hmo
                  refine ⟨sg, ?_,
                    hog.trans ho,
                    by rw [hregsg 1 (by decide)]; simp [s5, s4, s3, s2, s1, ImpState.setReg, h1],
                    by rw [hregsg 6 (by decide)]; simp [s5, s4, s3, s2, s1, ImpState.setReg, h6],
                    by rw [hregsg 13 (by decide)]; simp [s5, s4, s3, s2, s1, ImpState.setReg, h13],
                    by simp [h14g, compile1DGateRec]; omega,
                    fun j hj => by rw [hlog j hj]; exact hmi j hj,
                    by simpa [compile1DGateRec, List.append_assoc] using hhig⟩
                  exact BImp.Run.of_exists_le ⟨_,
                    BImp.Run.ifNz_true (c := .eq (.reg 9) (.const 0))
                      (by simp [RExpr.eval, s5, s4, s3, s2, s1, ImpState.setReg])
                      (by simp [RExpr.maxVal, s5, s4, s3, s2, s1, ImpState.setReg]; omega) hpush,
                    by simp [RExpr.steps]⟩
                · -- tag = 1 (CZ)
                  let a_v := min q0 q1; let b_v := max q0 q1
                  have hab_eq : (if q0 ≤ q1 then q0 else q1) = a_v ∧ (if q0 ≤ q1 then q1 else q0) = b_v := by
                    dsimp only [a_v, b_v]; split_ifs with hle
                    · exact ⟨(min_eq_left hle).symm, (max_eq_right hle).symm⟩
                    · exact ⟨(min_eq_right (by omega)).symm, (max_eq_left (by omega)).symm⟩
                  obtain ⟨sa, hsa, hoa, hma, hra10, hra11, hregsa⟩ := hswap2_run 10 11 (by decide) (by decide) (by decide) s5 q0 q1
                    (by simp [s5, s4, s3, s2, ImpState.setReg]) (by simp [s5, s4, s3, ImpState.setReg]) (by omega) (by omega)
                  let lenL := b_v - 1 - a_v
                  have hlenL_le : lenL ≤ L := by dsimp only [lenL, a_v, b_v]; omega
                  have hr9_l := BImp.Run.assign (dst := 9) (e := .sub (.sub (.reg 11) (.const 1)) (.reg 10))
                    (s := sa) (v := lenL) (V := V) (M := M)
                    (by simp [RExpr.eval, hra10, hra11, lenL, a_v, b_v])
                    (by simp only [RExpr.maxVal, RExpr.eval, hra10, hra11, max_le_iff]; omega)
                  let sb := sa.setReg 9 lenL
                  obtain ⟨sc, hsc, hoc, h14c, hregsc, hmic, hmoc⟩ := swapLoopFwdBImp_run (.reg 10) rfl rfl rfl rfl rfl rfl (by simp [RExpr.steps])
                    sb xs.length a_v lenL ([m, a, o, 0] ++ gs) V M
                    (by simp [RExpr.eval, sb, ImpState.setReg, hra10, a_v]) (by simp [RExpr.maxVal, sb, ImpState.setReg, hra10]; omega)
                    (by simp [sb, ImpState.setReg])
                    (by simp [sb, ImpState.setReg, hregsa 13 (by decide) (by decide) (by decide), s5, s4, s3, s2, s1, h13])
                    (by simp [sb, ImpState.setReg, hregsa 14 (by decide) (by decide) (by decide), s5, s4, s3, s2, s1, h14, hacc_len]; omega)
                    (by dsimp only [lenL, a_v, b_v]; omega)
                    (by rw [hacc_len]; omega) (by rw [hacc_len]; omega) (by dsimp only [sb, ImpState.setReg]; rw [hma]; exact hmo)
                  let acc1 := ([m, a, o, 0] ++ gs) ++ ((List.range lenL).map fun j => a_v + j).flatMap swap1DRecords
                  have hacc1_len : acc1.length = 4 + gs.length + 45 * lenL := by
                    have hfm : ∀ l : List ℕ, (l.flatMap swap1DRecords).length = 45 * l.length := fun l => by
                      induction l with | nil => simp | cons _ tl ih => rw [List.flatMap_cons, List.length_append, ih]; simp [swap1DRecords]; omega
                    simp [acc1, hfm]; omega
                  obtain ⟨sd, hsd, hod, h14d, hregsd, hmid, hmod⟩ := pushOutList_run_append
                    [.const 1, .sub (.reg 11) (.const 1), .reg 11, .const 0, .reg 11]
                    sc xs.length acc1 [1, b_v - 1, b_v, 0, b_v] V M
                    (by rw [hregsc 13 (by decide) (by decide) (by decide) (by decide) (by decide)]
                        simp [sb, ImpState.setReg, hregsa 13 (by decide) (by decide) (by decide), s5, s4, s3, s2, s1, h13])
                    h14c (by decide) (by decide)
                    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                        have h11c : sc.regs 11 = b_v := by
                          rw [hregsc 11 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [sb, ImpState.setReg, hra11, b_v]
                        rcases he with rfl | rfl | rfl | rfl | rfl <;> (simp only [RExpr.maxVal, RExpr.eval, h11c, max_le_iff]; try omega))
                    (by have h11c : sc.regs 11 = b_v := by
                          rw [hregsc 11 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [sb, ImpState.setReg, hra11, b_v]
                        simp [RExpr.eval, h11c])
                    (by rw [hacc1_len]; simp only [List.length_cons, List.length_nil]; omega)
                    (by rw [hacc1_len]; simp only [List.length_cons, List.length_nil]; omega) hmoc
                  let acc2 := acc1 ++ [1, b_v - 1, b_v, 0, b_v]
                  have hacc2_len : acc2.length = 4 + gs.length + 45 * lenL + 5 := by simp [acc2, hacc1_len]
                  obtain ⟨se, hse, hoe, h14e, hregse, hmie, hmoe⟩ := swapLoopRevBImp_run (.reg 10) rfl rfl rfl rfl rfl rfl (by simp [RExpr.steps])
                    sd xs.length a_v lenL acc2 V M
                    (by simp [RExpr.eval, hregsd 10 (by decide), hregsc 10 (by decide) (by decide) (by decide) (by decide) (by decide),
                          sb, ImpState.setReg, hra10, a_v])
                    (by simp [RExpr.maxVal, hregsd 10 (by decide), hregsc 10 (by decide) (by decide) (by decide) (by decide) (by decide),
                          sb, ImpState.setReg, hra10]; omega)
                    (by rw [hregsd 9 (by decide), hregsc 9 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [sb, ImpState.setReg])
                    (by rw [hregsd 13 (by decide), hregsc 13 (by decide) (by decide) (by decide) (by decide) (by decide)]
                        simp [sb, ImpState.setReg, hregsa 13 (by decide) (by decide) (by decide), s5, s4, s3, s2, s1, h13])
                    h14d (by dsimp only [lenL, a_v, b_v]; omega)
                    (by rw [hacc2_len]; omega) (by rw [hacc2_len]; omega) hmod
                  have hseq_cz := hsa.seq (hr9_l.seq (hsc.seq (hsd.seq (hse.seq (BImp.Run.skip se V M)))))
                  have hcz_eq : acc2 ++ ((List.range lenL).map fun j => a_v + j).reverse.flatMap swap1DRecords =
                      [m, a, o, 0] ++ (gs ++ compile1DGateRec 1 q0 q1 q2) := by
                    simp only [acc2, acc1, compile1DGateRec, hab_eq.1, hab_eq.2, lenL, List.append_assoc]
                  refine ⟨se, ?_,
                    hoe.trans (hod.trans (hoc.trans (hoa.trans ho))),
                    by rw [hregse 1 (by decide) (by decide) (by decide) (by decide) (by decide),
                           hregsd 1 (by decide), hregsc 1 (by decide) (by decide) (by decide) (by decide) (by decide)]
                       simp [sb, ImpState.setReg, hregsa 1 (by decide) (by decide) (by decide), s5, s4, s3, s2, s1, h1],
                    by rw [hregse 6 (by decide) (by decide) (by decide) (by decide) (by decide),
                           hregsd 6 (by decide), hregsc 6 (by decide) (by decide) (by decide) (by decide) (by decide)]
                       simp [sb, ImpState.setReg, hregsa 6 (by decide) (by decide) (by decide), s5, s4, s3, s2, s1, h6],
                    by rw [hregse 13 (by decide) (by decide) (by decide) (by decide) (by decide),
                           hregsd 13 (by decide), hregsc 13 (by decide) (by decide) (by decide) (by decide) (by decide)]
                       simp [sb, ImpState.setReg, hregsa 13 (by decide) (by decide) (by decide), s5, s4, s3, s2, s1, h13],
                    by rw [h14e, hcz_eq]; simp; omega,
                    fun j hj => by rw [hmie j hj, hmid j hj, hmic j hj]; dsimp only [sb, ImpState.setReg]; rw [hma]; exact hmi j hj,
                    by rw [← hcz_eq]; exact hmoe⟩
                  exact BImp.Run.of_exists_le ⟨_,
                    BImp.Run.ifNz_false (c := .eq (.reg 9) (.const 0))
                      (by simp [RExpr.eval, s5, s4, s3, s2, s1, ImpState.setReg])
                      (by simp [RExpr.maxVal, s5, s4, s3, s2, s1, ImpState.setReg]; omega)
                      (BImp.Run.ifNz_true (c := .eq (.reg 9) (.const 1))
                        (by simp [RExpr.eval, s5, s4, s3, s2, s1, ImpState.setReg])
                        (by simp [RExpr.maxVal, s5, s4, s3, s2, s1, ImpState.setReg]; omega) hseq_cz),
                    by simp [RExpr.steps]; nlinarith only [hlenL_le]⟩
                · -- tag = tag' + 2 (CCZ)
                  obtain ⟨sa1, hsa1, hoa1, hma1, hra1_10, hra1_11, hregsa1⟩ := hswap2_run 10 11 (by decide) (by decide) (by decide) s5 q0 q1
                    (by simp [s5, s4, s3, s2, ImpState.setReg]) (by simp [s5, s4, s3, ImpState.setReg]) (by omega) (by omega)
                  obtain ⟨sa2, hsa2, hoa2, hma2, hra2_11, hra2_12, hregsa2⟩ := hswap2_run 11 12 (by decide) (by decide) (by decide) sa1 (max q0 q1) q2
                    hra1_11 (by rw [hregsa1 12 (by decide) (by decide) (by decide)]; simp [s5, s4, ImpState.setReg]) (by omega) (by omega)
                  obtain ⟨sa3, hsa3, hoa3, hma3, hra3_10, hra3_11, hregsa3⟩ := hswap2_run 10 11 (by decide) (by decide) (by decide) sa2 (min q0 q1) (min (max q0 q1) q2)
                    (by rw [hregsa2 10 (by decide) (by decide) (by decide)]; exact hra1_10) hra2_11 (by omega) (by omega)
                  let a_v := min (min q0 q1) (min (max q0 q1) q2)
                  let b_v := max (min q0 q1) (min (max q0 q1) q2)
                  let c_v := max (max q0 q1) q2
                  have h12_sa3 : sa3.regs 12 = c_v := by rw [hregsa3 12 (by decide) (by decide) (by decide)]; exact hra2_12
                  have hsort_eq :
                      let (x, y) := if q0 ≤ q1 then (q0, q1) else (q1, q0)
                      (if q2 ≤ x then (q2, x, y) else if q2 ≤ y then (x, q2, y) else (x, y, q2)) = (a_v, b_v, c_v) := by
                    have hgen : ∀ x0 x1 x2 : ℕ,
                        (let (x, y) := if x0 ≤ x1 then (x0, x1) else (x1, x0)
                         if x2 ≤ x then (x2, x, y) else if x2 ≤ y then (x, x2, y) else (x, y, x2)) =
                        (min (min x0 x1) (min (max x0 x1) x2),
                         max (min x0 x1) (min (max x0 x1) x2),
                         max (max x0 x1) x2) := fun x0 x1 x2 => by
                      by_cases h01 : x0 ≤ x1 <;> by_cases h20 : x2 ≤ x0 <;> by_cases h21 : x2 ≤ x1 <;>
                        simp only [h01, h20, h21, ↓reduceIte, Prod.mk.injEq] <;> exact ⟨by omega, by omega, by omega⟩
                    exact hgen q0 q1 q2
                  have habc_lt : a_v ≤ b_v ∧ b_v ≤ c_v ∧ c_v < n := by dsimp only [a_v, b_v, c_v]; omega
                  let lenL := b_v - 1 - a_v; let lenR := c_v - (b_v + 1)
                  have hlenLR_le : lenL + lenR ≤ n := by dsimp only [lenL, lenR]; omega
                  have hreg_sa3 : ∀ r, r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 15 → sa3.regs r = s5.regs r := fun r h10 h11 h12 h15 => by
                    rw [hregsa3 r h10 h11 h15, hregsa2 r h11 h12 h15, hregsa1 r h10 h11 h15]
                  have hn_le' : n ≤ L := hn_le
                  have haV : a_v ≤ V := by linarith only [habc_lt.1, habc_lt.2.1, habc_lt.2.2, hn_le', hLV]
                  have hbV : b_v ≤ V := by linarith only [habc_lt.2.1, habc_lt.2.2, hn_le', hLV]
                  have hcV : c_v ≤ V := by linarith only [habc_lt.2.2, hn_le', hLV]
                  have h1V : 1 ≤ V := by linarith only [hLV]
                  have hra3_10' : sa3.regs 10 = a_v := hra3_10
                  have hra3_11' : sa3.regs 11 = b_v := hra3_11
                  have hr9_1 := BImp.Run.assign (dst := 9) (e := .sub (.sub (.reg 11) (.const 1)) (.reg 10))
                    (s := sa3) (v := lenL) (V := V) (M := M)
                    (by simp [RExpr.eval, hra3_10', hra3_11', lenL])
                    (by simp only [RExpr.maxVal, RExpr.eval, hra3_10', hra3_11']
                        exact max_le (max_le (max_le (max_le hbV h1V) (Nat.le_trans (Nat.sub_le _ _) hbV)) haV)
                          (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _) hbV)))
                  let sb1 := sa3.setReg 9 lenL
                  obtain ⟨sc1, hsc1, hoc1, h14c1, hregsc1, hmic1, hmoc1⟩ := swapLoopFwdBImp_run (.reg 10) rfl rfl rfl rfl rfl rfl (by simp [RExpr.steps])
                    sb1 xs.length a_v lenL ([m, a, o, 0] ++ gs) V M
                    (by simp [RExpr.eval, sb1, ImpState.setReg, hra3_10'])
                    (by simp only [RExpr.maxVal, sb1, ImpState.setReg, Function.update_of_ne (by decide : (10 : Fin 16) ≠ 9), hra3_10']; exact haV)
                    (by simp [sb1, ImpState.setReg])
                    (by simp [sb1, ImpState.setReg, hreg_sa3 13 (by decide) (by decide) (by decide) (by decide), s5, s4, s3, s2, s1, h13])
                    (by simp [sb1, ImpState.setReg, hreg_sa3 14 (by decide) (by decide) (by decide) (by decide), s5, s4, s3, s2, s1, h14, hacc_len]; omega)
                    (by omega) (by rw [hacc_len]; omega) (by rw [hacc_len]; omega)
                    (by dsimp only [sb1, ImpState.setReg]; rw [hma3, hma2, hma1]; exact hmo)
                  let pL := (List.range lenL).map fun j => a_v + j
                  let pR := ((List.range lenR).map fun j => b_v + 1 + j).reverse
                  let acc1 := ([m, a, o, 0] ++ gs) ++ pL.flatMap swap1DRecords
                  have hfm_len : ∀ l : List ℕ, (l.flatMap swap1DRecords).length = 45 * l.length := fun l => by
                    induction l with | nil => simp | cons _ tl ih => rw [List.flatMap_cons, List.length_append, ih]; simp [swap1DRecords]; omega
                  have hacc1_len : acc1.length = 4 + gs.length + 45 * lenL := by simp [acc1, pL, hfm_len]; omega
                  have hr9_2 := BImp.Run.assign (dst := 9) (e := .sub (.reg 12) (.add (.reg 11) (.const 1)))
                    (s := sc1) (v := lenR) (V := V) (M := M)
                    (by simp [RExpr.eval, hregsc1 12 (by decide) (by decide) (by decide) (by decide) (by decide),
                          hregsc1 11 (by decide) (by decide) (by decide) (by decide) (by decide),
                          sb1, ImpState.setReg, h12_sa3, hra3_11, lenR, b_v, c_v])
                    (by simp [RExpr.maxVal, RExpr.eval, hregsc1 12 (by decide) (by decide) (by decide) (by decide) (by decide),
                          hregsc1 11 (by decide) (by decide) (by decide) (by decide) (by decide),
                          sb1, ImpState.setReg, h12_sa3, hra3_11]; omega)
                  let sb2 := sc1.setReg 9 lenR
                  obtain ⟨sc2, hsc2, hoc2, h14c2, hregsc2, hmic2, hmoc2⟩ := swapLoopRevBImp_run (.add (.reg 11) (.const 1))
                    rfl rfl rfl rfl rfl rfl (by simp [RExpr.steps])
                    sb2 xs.length (b_v + 1) lenR acc1 V M
                    (by simp [RExpr.eval, sb2, ImpState.setReg, hregsc1 11 (by decide) (by decide) (by decide) (by decide) (by decide),
                          sb1, hra3_11, b_v])
                    (by simp [RExpr.maxVal, RExpr.eval, sb2, ImpState.setReg,
                          hregsc1 11 (by decide) (by decide) (by decide) (by decide) (by decide), sb1, hra3_11]; omega)
                    (by simp [sb2, ImpState.setReg])
                    (by simp [sb2, ImpState.setReg, hregsc1 13 (by decide) (by decide) (by decide) (by decide) (by decide),
                          sb1, hreg_sa3 13 (by decide) (by decide) (by decide) (by decide), s5, s4, s3, s2, s1, h13])
                    (by simp [sb2, ImpState.setReg, h14c1, acc1, pL])
                    (by omega) (by rw [hacc1_len]; omega) (by rw [hacc1_len]; omega) hmoc1
                  let acc2 := acc1 ++ pR.flatMap swap1DRecords
                  have hacc2_len : acc2.length = 4 + gs.length + 45 * lenL + 45 * lenR := by simp [acc2, pR, hacc1_len, hfm_len]
                  obtain ⟨sc3, hsc3, hoc3, h14c3, hregsc3, hmic3, hmoc3⟩ := pushOutList_run_append
                    [.const 2, .sub (.reg 11) (.const 1), .reg 11, .add (.reg 11) (.const 1), .reg 11]
                    sc2 xs.length acc2 [2, b_v - 1, b_v, b_v + 1, b_v] V M
                    (by rw [hregsc2 13 (by decide) (by decide) (by decide) (by decide) (by decide)]
                        simp [sb2, ImpState.setReg, hregsc1 13 (by decide) (by decide) (by decide) (by decide) (by decide),
                          sb1, hreg_sa3 13 (by decide) (by decide) (by decide) (by decide), s5, s4, s3, s2, s1, h13])
                    h14c2 (by decide) (by decide)
                    (by have h11c2 : sc2.regs 11 = b_v := by
                          rw [hregsc2 11 (by decide) (by decide) (by decide) (by decide) (by decide)]
                          simp [sb2, ImpState.setReg, hregsc1 11 (by decide) (by decide) (by decide) (by decide) (by decide), sb1, hra3_11, b_v]
                        intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                        rcases he with rfl | rfl | rfl | rfl | rfl <;> (simp only [RExpr.maxVal, RExpr.eval, h11c2, max_le_iff]; try omega))
                    (by have h11c2 : sc2.regs 11 = b_v := by
                          rw [hregsc2 11 (by decide) (by decide) (by decide) (by decide) (by decide)]
                          simp [sb2, ImpState.setReg, hregsc1 11 (by decide) (by decide) (by decide) (by decide) (by decide), sb1, hra3_11, b_v]
                        simp [RExpr.eval, h11c2])
                    (by rw [hacc2_len]; simp only [List.length_cons, List.length_nil]; omega)
                    (by rw [hacc2_len]; simp only [List.length_cons, List.length_nil]; omega) hmoc2
                  let acc3 := acc2 ++ [2, b_v - 1, b_v, b_v + 1, b_v]
                  have hacc3_len : acc3.length = 4 + gs.length + 45 * lenL + 45 * lenR + 5 := by simp [acc3, hacc2_len]
                  obtain ⟨sc4, hsc4, hoc4, h14c4, hregsc4, hmic4, hmoc4⟩ := swapLoopFwdBImp_run (.add (.reg 11) (.const 1))
                    rfl rfl rfl rfl rfl rfl (by simp [RExpr.steps])
                    sc3 xs.length (b_v + 1) lenR acc3 V M
                    (by simp [RExpr.eval, hregsc3 11 (by decide),
                          hregsc2 11 (by decide) (by decide) (by decide) (by decide) (by decide),
                          sb2, ImpState.setReg, hregsc1 11 (by decide) (by decide) (by decide) (by decide) (by decide), sb1, hra3_11, b_v])
                    (by simp [RExpr.maxVal, RExpr.eval, hregsc3 11 (by decide),
                          hregsc2 11 (by decide) (by decide) (by decide) (by decide) (by decide),
                          sb2, ImpState.setReg, hregsc1 11 (by decide) (by decide) (by decide) (by decide) (by decide), sb1, hra3_11]; omega)
                    (by rw [hregsc3 9 (by decide), hregsc2 9 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [sb2, ImpState.setReg])
                    (by rw [hregsc3 13 (by decide), hregsc2 13 (by decide) (by decide) (by decide) (by decide) (by decide)]
                        simp [sb2, ImpState.setReg, hregsc1 13 (by decide) (by decide) (by decide) (by decide) (by decide),
                          sb1, hreg_sa3 13 (by decide) (by decide) (by decide) (by decide), s5, s4, s3, s2, s1, h13])
                    h14c3 (by omega) (by rw [hacc3_len]; omega) (by rw [hacc3_len]; omega) hmoc3
                  let acc4 := acc3 ++ ((List.range lenR).map fun j => b_v + 1 + j).flatMap swap1DRecords
                  have hacc4_len : acc4.length = 4 + gs.length + 45 * lenL + 90 * lenR + 5 := by
                    simp [acc4, hacc3_len, hfm_len]; omega
                  have hr9_3 := BImp.Run.assign (dst := 9) (e := .sub (.sub (.reg 11) (.const 1)) (.reg 10))
                    (s := sc4) (v := lenL) (V := V) (M := M)
                    (by simp [RExpr.eval,
                          hregsc4 11 (by decide) (by decide) (by decide) (by decide) (by decide), hregsc3 11 (by decide),
                          hregsc2 11 (by decide) (by decide) (by decide) (by decide) (by decide),
                          hregsc4 10 (by decide) (by decide) (by decide) (by decide) (by decide), hregsc3 10 (by decide),
                          hregsc2 10 (by decide) (by decide) (by decide) (by decide) (by decide),
                          sb2, ImpState.setReg,
                          hregsc1 11 (by decide) (by decide) (by decide) (by decide) (by decide),
                          hregsc1 10 (by decide) (by decide) (by decide) (by decide) (by decide),
                          sb1, hra3_10, hra3_11, lenL, a_v, b_v])
                    (by simp [RExpr.maxVal, RExpr.eval,
                          hregsc4 11 (by decide) (by decide) (by decide) (by decide) (by decide), hregsc3 11 (by decide),
                          hregsc2 11 (by decide) (by decide) (by decide) (by decide) (by decide),
                          hregsc4 10 (by decide) (by decide) (by decide) (by decide) (by decide), hregsc3 10 (by decide),
                          hregsc2 10 (by decide) (by decide) (by decide) (by decide) (by decide),
                          sb2, ImpState.setReg,
                          hregsc1 11 (by decide) (by decide) (by decide) (by decide) (by decide),
                          hregsc1 10 (by decide) (by decide) (by decide) (by decide) (by decide),
                          sb1, hra3_10, hra3_11]; omega)
                  let sb3 := sc4.setReg 9 lenL
                  obtain ⟨sc5, hsc5, hoc5, h14c5, hregsc5, hmic5, hmoc5⟩ := swapLoopRevBImp_run (.reg 10)
                    rfl rfl rfl rfl rfl rfl (by simp [RExpr.steps])
                    sb3 xs.length a_v lenL acc4 V M
                    (by simp [RExpr.eval, sb3, ImpState.setReg,
                          hregsc4 10 (by decide) (by decide) (by decide) (by decide) (by decide), hregsc3 10 (by decide),
                          hregsc2 10 (by decide) (by decide) (by decide) (by decide) (by decide),
                          sb2, hregsc1 10 (by decide) (by decide) (by decide) (by decide) (by decide), sb1, hra3_10, a_v])
                    (by simp [RExpr.maxVal, sb3, ImpState.setReg,
                          hregsc4 10 (by decide) (by decide) (by decide) (by decide) (by decide), hregsc3 10 (by decide),
                          hregsc2 10 (by decide) (by decide) (by decide) (by decide) (by decide),
                          sb2, hregsc1 10 (by decide) (by decide) (by decide) (by decide) (by decide), sb1, hra3_10]; omega)
                    (by simp [sb3, ImpState.setReg])
                    (by simp [sb3, ImpState.setReg,
                          hregsc4 13 (by decide) (by decide) (by decide) (by decide) (by decide), hregsc3 13 (by decide),
                          hregsc2 13 (by decide) (by decide) (by decide) (by decide) (by decide),
                          sb2, hregsc1 13 (by decide) (by decide) (by decide) (by decide) (by decide), sb1,
                          hreg_sa3 13 (by decide) (by decide) (by decide) (by decide), s5, s4, s3, s2, s1, h13])
                    (by simp [sb3, ImpState.setReg, h14c4, acc4])
                    (by omega) (by rw [hacc4_len]; omega) (by rw [hacc4_len]; omega) hmoc4
                  have hseq_ccz := hsa1.seq (hsa2.seq (hsa3.seq (hr9_1.seq (hsc1.seq (hr9_2.seq (hsc2.seq (hsc3.seq (hsc4.seq (hr9_3.seq (hsc5.seq (BImp.Run.skip sc5 V M)))))))))))
                  have hccz_eq : acc4 ++ pL.reverse.flatMap swap1DRecords =
                      [m, a, o, 0] ++ (gs ++ compile1DGateRec (tag' + 2) q0 q1 q2) := by
                    have hccz_def : compile1DGateRec (tag' + 2) q0 q1 q2 =
                        pL.flatMap swap1DRecords ++ pR.flatMap swap1DRecords ++ [2, b_v - 1, b_v, b_v + 1, b_v] ++
                        ((List.range lenR).map fun j => b_v + 1 + j).flatMap swap1DRecords ++ pL.reverse.flatMap swap1DRecords := by
                      unfold compile1DGateRec
                      dsimp only at hsort_eq
                      change let (x, y) := if q0 ≤ q1 then (q0, q1) else (q1, q0)
                             let (a, b, c) := if q2 ≤ x then (q2, x, y) else if q2 ≤ y then (x, q2, y) else (x, y, q2)
                             (((List.range (b - 1 - a)).map fun j => a + j) ++ ((List.range (c - (b + 1))).map fun j => b + 1 + j).reverse).flatMap swap1DRecords ++
                             [2, b - 1, b, b + 1, b] ++
                             (((List.range (b - 1 - a)).map fun j => a + j) ++ ((List.range (c - (b + 1))).map fun j => b + 1 + j).reverse).reverse.flatMap swap1DRecords = _
                      rcases hxy : (if q0 ≤ q1 then (q0, q1) else (q1, q0)) with ⟨x, y⟩
                      rw [hxy] at hsort_eq
                      dsimp only at hsort_eq ⊢
                      rw [hsort_eq]
                      simp only [pL, pR, lenL, lenR, List.flatMap_append, List.reverse_append, List.reverse_reverse, List.append_assoc]
                    rw [hccz_def]
                    simp only [acc4, acc3, acc2, acc1, List.append_assoc]
                  refine ⟨sc5, ?_,
                    hoc5.trans (hoc4.trans (hoc3.trans (hoc2.trans (hoc1.trans (hoa3.trans (hoa2.trans (hoa1.trans ho))))))),
                    by rw [hregsc5 1 (by decide) (by decide) (by decide) (by decide) (by decide)]
                       simp [sb3, ImpState.setReg,
                         hregsc4 1 (by decide) (by decide) (by decide) (by decide) (by decide), hregsc3 1 (by decide),
                         hregsc2 1 (by decide) (by decide) (by decide) (by decide) (by decide),
                         sb2, hregsc1 1 (by decide) (by decide) (by decide) (by decide) (by decide), sb1,
                         hreg_sa3 1 (by decide) (by decide) (by decide) (by decide), s5, s4, s3, s2, s1, h1],
                    by rw [hregsc5 6 (by decide) (by decide) (by decide) (by decide) (by decide)]
                       simp [sb3, ImpState.setReg,
                         hregsc4 6 (by decide) (by decide) (by decide) (by decide) (by decide), hregsc3 6 (by decide),
                         hregsc2 6 (by decide) (by decide) (by decide) (by decide) (by decide),
                         sb2, hregsc1 6 (by decide) (by decide) (by decide) (by decide) (by decide), sb1,
                         hreg_sa3 6 (by decide) (by decide) (by decide) (by decide), s5, s4, s3, s2, s1, h6],
                    by rw [hregsc5 13 (by decide) (by decide) (by decide) (by decide) (by decide)]
                       simp [sb3, ImpState.setReg,
                         hregsc4 13 (by decide) (by decide) (by decide) (by decide) (by decide), hregsc3 13 (by decide),
                         hregsc2 13 (by decide) (by decide) (by decide) (by decide) (by decide),
                         sb2, hregsc1 13 (by decide) (by decide) (by decide) (by decide) (by decide), sb1,
                         hreg_sa3 13 (by decide) (by decide) (by decide) (by decide), s5, s4, s3, s2, s1, h13],
                    by rw [h14c5]; change (acc4 ++ pL.reverse.flatMap swap1DRecords).length = _; rw [hccz_eq]; simp only [List.length_append, List.length_cons, List.length_nil],
                    fun j hj => by
                      rw [hmic5 j hj]; dsimp only [sb3, ImpState.setReg]
                      rw [hmic4 j hj, hmic3 j hj, hmic2 j hj]; dsimp only [sb2, ImpState.setReg]
                      rw [hmic1 j hj]; dsimp only [sb1, ImpState.setReg]
                      rw [hma3, hma2, hma1]; exact hmi j hj,
                    by change ∀ j hj, memRead sc5.mem (xs.length + j) = _; rw [← hccz_eq]; exact hmoc5⟩
                  exact BImp.Run.of_exists_le ⟨_,
                    BImp.Run.ifNz_false (c := .eq (.reg 9) (.const 0))
                      (by simp [RExpr.eval, s5, s4, s3, s2, s1, ImpState.setReg])
                      (by simp [RExpr.maxVal, s5, s4, s3, s2, s1, ImpState.setReg]; omega)
                      (BImp.Run.ifNz_false (c := .eq (.reg 9) (.const 1))
                        (by simp [RExpr.eval, s5, s4, s3, s2, s1, ImpState.setReg])
                        (by simp [RExpr.maxVal, s5, s4, s3, s2, s1, ImpState.setReg]; omega) hseq_ccz),
                    by simp [RExpr.steps]; have hn_le' : n ≤ L := hn_le; nlinarith only [hlenLR_le, hn_le']⟩
              obtain ⟨sf_g, hrun_g, hog, h1g, h6g, h13g, h14g, hmig, hmog⟩ := hgate_run
              have hif15 := BImp.Run.ifNz_true (c := .reg 15) (e := .assign 1 (.const 0))
                (by simp [RExpr.eval, s5, ImpState.setReg, hchk1])
                (by simp [RExpr.maxVal, s5, ImpState.setReg, hchk1]; omega) hrun_g
              have hif1 := BImp.Run.ifNz_true (c := .reg 1) (e := .skip) (by simp [RExpr.eval, h1])
                (by simp [RExpr.maxVal, h1]; omega) (wrapLoad (hif15.seq (BImp.Run.skip sf_g V M)))
              refine ⟨sf_g, hif1.mono (by simp [RExpr.steps]; omega) le_rfl le_rfl,
                hog, by simp [ImpState.setReg, h6g], by simp [ImpState.setReg], by simp [ImpState.setReg, h13g],
                hmig, ?_⟩
              rw [haux_step k (xs.drop 4) hdrop_len, hprev]
              simp only [hq, and_self, ↓reduceIte]
              refine ⟨by simp [ImpState.setReg, h1g], by simp [ImpState.setReg, h14g],
                by rw [List.length_append]; nlinarith only [hgs_len, hrec_bd.1],
                by rw [List.length_append]; omega, hmog⟩
            · -- wire out of bounds failure
              have hchk0 : chk = 0 := by
                dsimp only [chk]; by_cases h0' : q0 < n <;> by_cases h1' : q1 < n <;> by_cases h2' : q2 < n
                · exact absurd ⟨h0', h1', h2'⟩ hq
                all_goals simp [h0', h1', h2']
              have hass0 := BImp.Run.assign (dst := 1) (e := .const 0) (s := s5) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
              refine ⟨s5.setReg 1 0, ?_,
                ho, by simp [s5, s4, s3, s2, s1, ImpState.setReg, h6], by simp [ImpState.setReg],
                by simp [s5, s4, s3, s2, s1, ImpState.setReg, h13], hmi, ?_⟩
              · dsimp only [realFlatTo1DLoopBody, bSeq]
                exact BImp.Run.of_exists_le ⟨_,
                  BImp.Run.ifNz_true (c := .reg 1) (by simp [RExpr.eval, h1])
                    (by simp [RExpr.maxVal, h1]; omega)
                    (hr9.seq (hr10.seq (hr11.seq (hr12.seq (hr15.seq
                      ((BImp.Run.ifNz_false (c := .reg 15) (by simp [RExpr.eval, s5, ImpState.setReg, hchk0])
                        (by simp [RExpr.maxVal, s5, ImpState.setReg, hchk0]) hass0).seq (BImp.Run.skip _ V M))))))),
                  by simp [RExpr.steps]⟩
              · rw [haux_step k (xs.drop 4) hdrop_len, hprev]
                simp [hq, s5, s4, s3, s2, s1, ImpState.setReg])
  rcases hInvF with ⟨hoF, _, _, h13F, _, hmatchF⟩
  refine ⟨sf, hRunF, hoF, h13F, ?_⟩
  cases hfin : realFlatTo1DFlatAux n T (xs.drop 4) with
  | none => rw [hfin] at hmatchF; exact hmatchF
  | some p =>
      rcases p with ⟨gs, tl⟩
      have htl0 : tl = [] := by
        have := haux_tl T (xs.drop 4) gs tl hfin
        rw [this, List.drop_drop, List.drop_eq_nil_iff]; omega
      subst htl0
      rw [hfin] at hmatchF; exact hmatchF

theorem realFlatTo1DFlat_polyTimeComputable : PolyTimeComputable (liftNatListFn realFlatTo1DFlat) := by
  let pSteps : Polynomial ℕ := Polynomial.C 3000 * (Polynomial.X + 1) ^ 2 + Polynomial.C 2000
  let pBits : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 400
  let pMem : Polynomial ℕ := Polynomial.C 200 * (Polynomial.X + 1) ^ 2 + Polynomial.C 100
  let valBound : ℕ → ℕ := fun L => 16 * 2 ^ (L + 1) + 200 * (L + 1) ^ 2 + 100
  refine bimpNatListStage_run_polyTimeComputable realFlatTo1DFlat realFlatTo1DBImp
    realFlatTo1DBImp_ok pSteps pBits pMem valBound
    (fun L => by dsimp only [valBound]; omega)
    (fun L => by simp only [pMem, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]; nlinarith only)
    (fun L v hv => by
      have hpow1 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow _ _ (by decide)
      have hL2 : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 (L + 1) (by omega)
      have hv' : v ≤ 216 * 2 ^ (1 * (L + 1)) * (L + 1) ^ 2 + 100 := by
        dsimp only [valBound] at hv; rw [one_mul]; nlinarith only [hv, hpow1, hL2]
      have h := bitsOfNat_length_le_exp_poly hv'
      simp only [pBits, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
    (fun L xs st hxs_len hxs_lt hr0 _ hout hmem _ => ?_)
  set V := valBound L
  set M := pMem.eval L
  have h2L : 2 ^ L ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hVM : 16 * 2 ^ (L + 1) + 200 * (L + 1) ^ 2 + 100 ≤ V ∧ 200 * (L + 1) ^ 2 + 100 ≤ M := by
    constructor
    · dsimp only [V, valBound]; omega
    · simp only [M, pMem, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]; omega
  have hL_le_V : L ≤ V := by have : L ≤ (L + 1) ^ 2 := (by nlinarith only); omega
  have h13 := BImp.Run.assign (dst := 13) (e := .reg 0) (s := st) (v := xs.length) (V := V) (M := M)
    (by simp [RExpr.eval, hr0]) (by simp [RExpr.maxVal, hr0]; omega)
  let st1 := st.setReg 13 xs.length
  have h14 := BImp.Run.assign (dst := 14) (e := .const 0) (s := st1) (v := 0) (V := V) (M := M)
    rfl (by simp [RExpr.maxVal])
  let st2 := st1.setReg 14 0
  rcases (by omega : xs.length ≤ 3 ∨ 4 ≤ xs.length) with hle3 | hge4
  · have hfnil : realFlatTo1DFlat xs = [] := by
      rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · simp at hle3; omega
    refine ⟨st2, (h13.seq (h14.seq ((BImp.Run.ifNz_false (c := .lt (.const 3) (.reg 0))
      (by simp [RExpr.eval, st2, st1, ImpState.setReg, hr0]; omega)
      (by simp [RExpr.maxVal, st2, st1, ImpState.setReg, hr0]; omega) (BImp.Run.skip st2 V M)).seq (BImp.Run.skip st2 V M)))).mono ?_ le_rfl le_rfl,
      hout, by simp [st2, ImpState.setReg, hfnil],
      by simp [st2, st1, ImpState.setReg, hfnil]; omega,
      by simp [st2, st1, ImpState.setReg, hfnil]; nlinarith only [hxs_len, hVM.2],
      by simp [hfnil], fun _ h => by simp [hfnil] at h⟩
    simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, RExpr.steps]; nlinarith only
  · rcases xs with _ | ⟨m, _ | ⟨a, _ | ⟨o, _ | ⟨T, rest⟩⟩⟩⟩
    · simp at hge4
    · simp at hge4
    · simp at hge4
    · simp at hge4
    · let xs_full := m :: a :: o :: T :: rest
      have hxsf_len : xs_full.length ≤ L := hxs_len
      have hrest_le : rest.length + 4 ≤ L := by simp only [List.length_cons] at hxs_len; omega
      have hL_le_sq : L ≤ (L + 1) ^ 2 := by nlinarith only
      have hL_le_V : L + 1 ≤ V := by omega
      have hm_lt : m < 2 ^ L := hxs_lt m (by simp)
      have ha_lt : a < 2 ^ L := hxs_lt a (by simp)
      have ho_lt : o < 2 ^ L := hxs_lt o (by simp)
      have hT_lt : T < 2 ^ L := hxs_lt T (by simp)
      have hld0 := BImp.Run.assign (dst := 2) (e := .load (.const 0)) (s := st2) (v := m) (V := V) (M := M)
        (by simp [RExpr.eval, st2, st1, hmem 0 (by omega)])
        (by simp [RExpr.maxVal, RExpr.eval, st2, st1, hmem 0 (by omega)]; omega)
      let s3 := st2.setReg 2 m
      have hld1 := BImp.Run.assign (dst := 3) (e := .load (.const 1)) (s := s3) (v := a) (V := V) (M := M)
        (by simp [RExpr.eval, s3, st2, st1, hmem 1 (by omega)])
        (by simp [RExpr.maxVal, RExpr.eval, s3, st2, st1, hmem 1 (by omega)]; omega)
      let s4 := s3.setReg 3 a
      have hld2 := BImp.Run.assign (dst := 4) (e := .load (.const 2)) (s := s4) (v := o) (V := V) (M := M)
        (by simp [RExpr.eval, s4, s3, st2, st1, hmem 2 (by omega)])
        (by simp [RExpr.maxVal, RExpr.eval, s4, s3, st2, st1, hmem 2 (by omega)]; omega)
      let s5 := s4.setReg 4 o
      have hld3 := BImp.Run.assign (dst := 5) (e := .load (.const 3)) (s := s5) (v := T) (V := V) (M := M)
        (by simp [RExpr.eval, s5, s4, s3, st2, st1, hmem 3 (by omega)])
        (by simp [RExpr.maxVal, RExpr.eval, s5, s4, s3, st2, st1, hmem 3 (by omega)]; omega)
      let s6 := s5.setReg 5 T
      have hn_ass := BImp.Run.assign (dst := 6) (e := .add (.reg 2) (.reg 3)) (s := s6) (v := m + a) (V := V) (M := M)
        (by simp [RExpr.eval, s6, s5, s4, s3, ImpState.setReg])
        (by simp [RExpr.maxVal, RExpr.eval, s6, s5, s4, s3, ImpState.setReg]; omega)
      let s7 := s6.setReg 6 (m + a)
      let g1 := if 0 < m + a then 1 else 0
      let g2 := g1 * (if o < m + a then 1 else 0)
      let g3 := g2 * (if 0 < T then 1 else 0)
      let g4 := g3 * (if m + a < xs_full.length + 1 then 1 else 0)
      let g5 := g4 * (if 4 + 4 * T = xs_full.length then 1 else 0)
      have hg1 := BImp.Run.assign (dst := 1) (e := .lt (.const 0) (.reg 6)) (s := s7) (v := g1) (V := V) (M := M)
        (by simp [RExpr.eval, s7, ImpState.setReg, g1]) (by simp [RExpr.maxVal, s7, ImpState.setReg]; omega)
      let s8 := s7.setReg 1 g1
      have hg2 := BImp.Run.assign (dst := 1) (e := .mul (.reg 1) (.lt (.reg 4) (.reg 6))) (s := s8) (v := g2) (V := V) (M := M)
        (by simp [RExpr.eval, s8, s7, s6, s5, ImpState.setReg, g2])
        (by simp [RExpr.maxVal, RExpr.eval, s8, s7, s6, s5, ImpState.setReg, g1]; split_ifs <;> omega)
      let s9 := s8.setReg 1 g2
      have hg3 := BImp.Run.assign (dst := 1) (e := .mul (.reg 1) (.lt (.const 0) (.reg 5))) (s := s9) (v := g3) (V := V) (M := M)
        (by simp [RExpr.eval, s9, s8, s7, s6, ImpState.setReg, g3])
        (by simp [RExpr.maxVal, RExpr.eval, s9, s8, s7, s6, ImpState.setReg, g2, g1]; split_ifs <;> omega)
      let s10 := s9.setReg 1 g3
      have hg4 := BImp.Run.assign (dst := 1) (e := .mul (.reg 1) (.lt (.reg 6) (.add (.reg 0) (.const 1))))
        (s := s10) (v := g4) (V := V) (M := M)
        (by simp [RExpr.eval, s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, hr0, g4, xs_full])
        (by simp [RExpr.maxVal, RExpr.eval, s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, hr0, g3, g2, g1]; split_ifs <;> omega)
      let s11 := s10.setReg 1 g4
      have hg5 := BImp.Run.assign (dst := 1) (e := .mul (.reg 1) (.eq (.add (.const 4) (.mul (.const 4) (.reg 5))) (.reg 0)))
        (s := s11) (v := g5) (V := V) (M := M)
        (by simp [RExpr.eval, s11, s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, hr0, g5, xs_full])
        (by simp [RExpr.maxVal, RExpr.eval, s11, s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, hr0, g4, g3, g2, g1]; split_ifs <;> omega)
      let s12 := s11.setReg 1 g5
      let wrapPref := fun {p : BImp} {sf : ImpState} {k : ℕ} (h : p.Run s12 sf k V M) =>
        hld0.seq (hld1.seq (hld2.seq (hld3.seq (hn_ass.seq (hg1.seq (hg2.seq (hg3.seq (hg4.seq (hg5.seq h)))))))))
      by_cases hguard : 0 < m + a ∧ o < m + a ∧ 1 ≤ T ∧ m + a ≤ xs_full.length ∧ 4 + 4 * T = xs_full.length
      · have hg5_1 : g5 = 1 := by
          dsimp only [g5, g4, g3, g2, g1]
          have h1 : 0 < m + a := hguard.1
          have h2 : o < m + a := hguard.2.1
          have h3 : 0 < T := hguard.2.2.1
          have h4 : m + a < xs_full.length + 1 := by omega
          have h5 : 4 + 4 * T = xs_full.length := hguard.2.2.2.2
          simp [h1, h2, h3, h4, h5]
        obtain ⟨sH, hPushH, hoH, hr14H, hregsH, hloH, hhiH⟩ := pushOutList_run_append
          [.reg 2, .reg 3, .reg 4, .const 0] s12 xs_full.length [] [m, a, o, 0] V M
          (by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, xs_full])
          (by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, st2, ImpState.setReg])
          (by decide) (by decide)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl | rfl <;> (simp [RExpr.maxVal, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, ImpState.setReg]; try omega))
          (by simp [RExpr.eval, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, ImpState.setReg])
          (by simp only [List.length_nil, List.length_cons]; omega)
          (by simp only [List.length_nil, List.length_cons]; have : L ≤ (L + 1) ^ 2 := (by nlinarith only); omega)
          (fun _ h => nomatch h)
        obtain ⟨sL, hLRun, hoL, h13L, hLmatch⟩ := realFlatTo1DLoop_run L V M xs_full m a o T
          hxs_len hxs_lt hguard.2.2.2.2.symm (by omega) (by omega) hVM.1 hVM.2 sH
          (by rw [hregsH 0 (by decide)]; simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, hr0, xs_full])
          (by rw [hregsH 1 (by decide)]; simp [s12, ImpState.setReg, hg5_1])
          (by rw [hregsH 5 (by decide)]; simp [s12, s11, s10, s9, s8, s7, s6, ImpState.setReg])
          (by rw [hregsH 6 (by decide)]; simp [s12, s11, s10, s9, s8, s7, ImpState.setReg])
          (by rw [hregsH 13 (by decide)]; simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, xs_full])
          (by simpa using hr14H) (hoH.trans hout)
          (fun j hj => by rw [hloH j hj]; exact hmem j hj) (by simpa using hhiH)
        have hdrop4 : xs_full.drop 4 = rest := rfl
        rw [hdrop4] at hLmatch
        have hstep_bd : ∀ k_ext, k_ext ≤ 400 →
            2 + 2 + (3 + (2 + 2 + 2 + 2 + 4 + 4 + 6 + 6 + 8 + 10 + (1 + (41 + (1 + 1 + (2 + T * (2000 * (L + 1) + 200 + 8) + 4) + k_ext)) + 1) + 1) + 1) + 1 ≤ pSteps.eval L := by
          intro k_ext hk_ext
          simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
          have hTL : T ≤ L := by omega
          nlinarith only [hTL, hk_ext]
        have hfn_unfold : realFlatTo1DFlat xs_full =
            match realFlatTo1DFlatAux (m + a) T rest with
            | some (gs, []) => [m, a, o, gs.length / 5] ++ gs
            | _ => [] := by
          dsimp only [realFlatTo1DFlat, xs_full]
          rw [if_pos hguard]
        rw [show realFlatTo1DFlat (m :: a :: o :: T :: rest) = realFlatTo1DFlat xs_full from rfl, hfn_unfold]
        revert hLmatch
        cases haux : realFlatTo1DFlatAux (m + a) T rest with
        | none =>
            intro hLmatch
            have hclr := BImp.Run.assign (dst := 14) (e := .const 0) (s := sL) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
            have hif_end := BImp.Run.ifNz_false (c := .reg 1) (t := .store (.add (.reg 13) (.const 3)) (.div (.sub (.reg 14) (.const 4)) (.const 5))) (by simp [RExpr.eval, hLmatch]) (by simp [RExpr.maxVal, hLmatch]) hclr
            have hbody := hPushH.seq (hLRun.seq (hif_end.seq (BImp.Run.skip _ V M)))
            have hif_g := BImp.Run.ifNz_true (c := .reg 1) (e := .skip) (by simp [RExpr.eval, s12, ImpState.setReg, hg5_1])
              (by simp [RExpr.maxVal, s12, ImpState.setReg, hg5_1]; omega) hbody
            have hif_4 := BImp.Run.ifNz_true (c := .lt (.const 3) (.reg 0)) (e := .skip)
              (by simp [RExpr.eval, st2, st1, ImpState.setReg, hr0]; try omega)
              (by simp [RExpr.maxVal, st2, st1, ImpState.setReg, hr0]; try omega) (wrapPref (hif_g.seq (BImp.Run.skip _ V M)))
            refine ⟨sL.setReg 14 0, (h13.seq (h14.seq (hif_4.seq (BImp.Run.skip _ V M)))).mono ?_ le_rfl le_rfl,
              hoL, by simp [ImpState.setReg],
              by simp [ImpState.setReg, h13L]; omega,
              by simp [ImpState.setReg, h13L]; nlinarith only [hxs_len, hVM.2],
              by simp, fun _ h => nomatch h⟩
            simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, RExpr.steps]
            have hTL : T ≤ L := by omega
            nlinarith only [hTL]
        | some p =>
            intro hLmatch
            rcases p with ⟨gs1D, tail⟩
            cases tail with
            | cons _ _ =>
                have hclr := BImp.Run.assign (dst := 14) (e := .const 0) (s := sL) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
                have hif_end := BImp.Run.ifNz_false (c := .reg 1) (t := .store (.add (.reg 13) (.const 3)) (.div (.sub (.reg 14) (.const 4)) (.const 5))) (by simp [RExpr.eval, hLmatch]) (by simp [RExpr.maxVal, hLmatch]) hclr
                have hbody := hPushH.seq (hLRun.seq (hif_end.seq (BImp.Run.skip _ V M)))
                have hif_g := BImp.Run.ifNz_true (c := .reg 1) (e := .skip) (by simp [RExpr.eval, s12, ImpState.setReg, hg5_1])
                  (by simp [RExpr.maxVal, s12, ImpState.setReg, hg5_1]; omega) hbody
                have hif_4 := BImp.Run.ifNz_true (c := .lt (.const 3) (.reg 0)) (e := .skip)
                  (by simp [RExpr.eval, st2, st1, ImpState.setReg, hr0]; try omega)
                  (by simp [RExpr.maxVal, st2, st1, ImpState.setReg, hr0]; try omega) (wrapPref (hif_g.seq (BImp.Run.skip _ V M)))
                refine ⟨sL.setReg 14 0, (h13.seq (h14.seq (hif_4.seq (BImp.Run.skip _ V M)))).mono ?_ le_rfl le_rfl,
                  hoL, by simp [ImpState.setReg],
                  by simp [ImpState.setReg, h13L]; omega,
                  by simp [ImpState.setReg, h13L]; nlinarith only [hxs_len, hVM.2],
                  by simp, fun _ h => nomatch h⟩
                simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
                  Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, List.map_cons, List.map_nil,
                  List.sum_cons, List.sum_nil, RExpr.steps]
                have hTL : T ≤ L := by omega
                nlinarith only [hTL]
            | nil =>
                rcases hLmatch with ⟨h1L, h14L, hgs_bd, _, hmoL⟩
                have hgs_L2 : xs_full.length + (4 + gs1D.length) ≤ 200 * (L + 1) ^ 2 + 100 := by
                  have h1' : T * (180 * (m + a) + 5) ≤ L * (180 * L + 5) := Nat.mul_le_mul (by omega) (by omega)
                  nlinarith only [hxs_len, hgs_bd, h1']
                have hpatch := BImp.Run.store
                  (a := .add (.reg 13) (.const 3)) (v := .div (.sub (.reg 14) (.const 4)) (.const 5))
                  (s := sL) (idx := xs_full.length + 3) (val := gs1D.length / 5) (V := V) (M := M)
                  (by simp [RExpr.eval, h13L]) (by simp [RExpr.eval, h14L])
                  (by simp only [RExpr.maxVal, RExpr.eval, h13L, max_le_iff]; omega)
                  (by simp only [RExpr.maxVal, RExpr.eval, h14L, max_le_iff]; omega)
                  (by omega)
                let sFin : ImpState := { sL with mem := memWrite sL.mem (xs_full.length + 3) (gs1D.length / 5) }
                have hif_end := BImp.Run.ifNz_true (c := .reg 1) (e := .assign 14 (.const 0)) (by simp [RExpr.eval, h1L]) (by simp [RExpr.maxVal, h1L]; omega) hpatch
                have hbody := hPushH.seq (hLRun.seq (hif_end.seq (BImp.Run.skip sFin V M)))
                have hif_g := BImp.Run.ifNz_true (c := .reg 1) (e := .skip) (by simp [RExpr.eval, s12, ImpState.setReg, hg5_1])
                  (by simp [RExpr.maxVal, s12, ImpState.setReg, hg5_1]; omega) hbody
                have hif_4 := BImp.Run.ifNz_true (c := .lt (.const 3) (.reg 0)) (e := .skip)
                  (by simp [RExpr.eval, st2, st1, ImpState.setReg, hr0]; try omega)
                  (by simp [RExpr.maxVal, st2, st1, ImpState.setReg, hr0]; try omega) (wrapPref (hif_g.seq (BImp.Run.skip sFin V M)))
                let outL := [m, a, o, gs1D.length / 5] ++ gs1D
                refine ⟨sFin, (h13.seq (h14.seq (hif_4.seq (BImp.Run.skip sFin V M)))).mono ?_ le_rfl le_rfl,
                  hoL, by simp [sFin, h14L, outL]; omega,
                  by simp [sFin, h13L, outL]; omega,
                  by simp [sFin, h13L, outL]; omega,
                  by simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
                       Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, outL, List.length_append,
                       List.length_cons, List.length_nil]; omega,
                  fun j hj => ?_⟩
                · simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
                    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, List.map_cons, List.map_nil,
                    List.sum_cons, List.sum_nil, RExpr.steps]
                  have hTL : T ≤ L := by omega
                  nlinarith only [hTL]
                · have h13_fin : sFin.regs 13 = xs_full.length := h13L
                  rw [h13_fin]
                  change memRead (memWrite sL.mem (xs_full.length + 3) (gs1D.length / 5)) (xs_full.length + j) = outL[j]
                  by_cases hj3 : j = 3
                  · subst hj3; rw [memRead_memWrite_self]; simp [outL]
                  · rw [memRead_memWrite_ne sL.mem (by omega), hmoL j (by simpa [outL] using hj)]
                    by_cases hj4 : j < 4
                    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
                      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
                      rcases this with rfl | rfl | rfl <;> rfl
                    · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
                      rfl
      · -- guard failed
        have hg5_0 : g5 = 0 := by
          dsimp only [g5, g4, g3, g2, g1]
          by_cases h1 : 0 < m + a <;> by_cases h2 : o < m + a <;> by_cases h3 : 1 ≤ T <;>
            by_cases h4 : m + a ≤ xs_full.length <;> by_cases h5 : 4 + 4 * T = xs_full.length
          · exact absurd ⟨h1, h2, h3, h4, h5⟩ hguard
          all_goals (have : (0 < T) ∨ ¬(0 < T) := by omega
                     have : (m + a < xs_full.length + 1) ∨ ¬(m + a < xs_full.length + 1) := by omega
                     simp_all)
        have hfnil : realFlatTo1DFlat xs_full = [] := by
          dsimp only [realFlatTo1DFlat, xs_full]
          rw [if_neg hguard]
        refine ⟨s12, ?_,
          hout,
          by change s12.regs 14 = (realFlatTo1DFlat xs_full).length; simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, st2, ImpState.setReg, hfnil],
          by change s12.regs 13 + (realFlatTo1DFlat xs_full).length ≤ V; simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, hfnil]; omega,
          by change s12.regs 13 + (realFlatTo1DFlat xs_full).length ≤ M
             simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg,
               Function.update_of_ne, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, hfnil, List.length_nil, add_zero]
             have : (m :: a :: o :: T :: rest).length ≤ 200 * (L + 1) ^ 2 + 100 := by nlinarith only [hxs_len]
             linarith only [this, hVM.2],
          by change (realFlatTo1DFlat xs_full).length ≤ pSteps.eval L; simp [hfnil],
          fun _ h => by change _ < (realFlatTo1DFlat xs_full).length at h; simp [hfnil] at h⟩
        dsimp only [realFlatTo1DBImp, bSeq]
        exact BImp.Run.of_exists_le ⟨_,
          h13.seq (h14.seq ((BImp.Run.ifNz_true (c := .lt (.const 3) (.reg 0))
            (by simp [RExpr.eval, st2, st1, ImpState.setReg, hr0]; try omega)
            (by simp [RExpr.maxVal, st2, st1, ImpState.setReg, hr0]; try omega)
            (hld0.seq (hld1.seq (hld2.seq (hld3.seq (hn_ass.seq (hg1.seq (hg2.seq (hg3.seq (hg4.seq (hg5.seq
              ((BImp.Run.ifNz_false (c := .reg 1)
                (by simp [RExpr.eval, s12, ImpState.setReg, hg5_0]) (by simp [RExpr.maxVal, s12, ImpState.setReg, hg5_0])
                (BImp.Run.skip s12 V M)).seq (BImp.Run.skip s12 V M))))))))))))).seq (BImp.Run.skip s12 V M))),
          by simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
               Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, RExpr.steps]; nlinarith only⟩

/-! #### 3D.3: `real1DFlatToSnakeFlat_polyTimeComputable` -/

/-- Emit `[r, i, 2, 1, v, 0, 0, 0, 0] ++ swapSnakeRecords r i u v` (90 words)
    with `r6 = r`, `r15 = i`, `r2 = u`, `r10 = v`. -/
def snakeBwdStepBImp : BImp :=
  pushOutList [
    .reg 6, .reg 15, .const 2, .const 1, .reg 10, .const 0, .const 0, .const 0, .const 0,
    .reg 6, .reg 15, .const 3, .const 0, .const 0, .const 1, .reg 10, .const 0, .const 0,
    .reg 6, .reg 15, .const 4, .const 0, .const 0, .const 2, .reg 2, .reg 10, .const 0,
    .reg 6, .reg 15, .const 5, .const 0, .const 0, .const 1, .reg 10, .const 0, .const 0,
    .reg 6, .reg 15, .const 6, .const 0, .const 0, .const 1, .reg 2, .const 0, .const 0,
    .reg 6, .reg 15, .const 7, .const 0, .const 0, .const 2, .reg 2, .reg 10, .const 0,
    .reg 6, .reg 15, .const 8, .const 0, .const 0, .const 1, .reg 2, .const 0, .const 0,
    .reg 6, .reg 15, .const 9, .const 0, .const 0, .const 1, .reg 10, .const 0, .const 0,
    .reg 6, .reg 15, .const 10, .const 0, .const 0, .const 2, .reg 2, .reg 10, .const 0,
    .reg 6, .reg 15, .const 11, .const 0, .const 0, .const 1, .reg 10, .const 0, .const 0
  ]

def real1DToSnakeLayerBody : BImp :=
  bSeq [
    .assign 15 (.load (.add (.const 4) (.mul (.const 5) (.reg 6)))),
    .assign 10 (.load (.add (.const 5) (.mul (.const 5) (.reg 6)))),
    .assign 11 (.load (.add (.const 6) (.mul (.const 5) (.reg 6)))),
    .assign 12 (.load (.add (.const 7) (.mul (.const 5) (.reg 6)))),
    .assign 2 (.load (.add (.const 8) (.mul (.const 5) (.reg 6)))),
    .forLoop 8 9 (.reg 5)
      (.ifNz (.eq (.reg 8) (.reg 2))
        (bSeq [
          pushOutList [.reg 6, .reg 8, .const 1, .const 0, .const 0,
                       .add (.reg 15) (.const 1), .add (.mul (.reg 6) (.reg 5)) (.reg 10)],
          .ifNz (.eq (.reg 15) (.const 0))
            (pushOutList [.const 0])
            (pushOutList [.add (.mul (.reg 6) (.reg 5)) (.reg 11)]),
          .ifNz (.eq (.reg 15) (.const 2))
            (pushOutList [.add (.mul (.reg 6) (.reg 5)) (.reg 12)])
            (pushOutList [.const 0])
        ])
        (pushOutList [.reg 6, .reg 8, .const 1, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0])),
    .forLoop 8 9 (.reg 5)
      (bSeq [
        .assign 15 (.sub (.sub (.reg 5) (.const 1)) (.reg 8)),
        .assign 2 (.add (.mul (.reg 6) (.reg 5)) (.reg 15)),
        .assign 10 (.add (.mul (.add (.reg 6) (.const 1)) (.reg 5)) (.reg 15)),
        snakeBwdStepBImp
      ])
  ]

def real1DToSnakeBImp : BImp :=
  bSeq [
    .assign 13 (.reg 0),
    .assign 14 (.const 0),
    .ifNz (.lt (.const 3) (.reg 0))
      (bSeq [
        .assign 1 (.load (.const 0)),
        .assign 2 (.load (.const 1)),
        .assign 3 (.load (.const 2)),
        .assign 4 (.load (.const 3)),
        .assign 5 (.add (.reg 1) (.reg 2)),
        .assign 15 (.lt (.const 0) (.reg 5)),
        .assign 15 (.mul (.reg 15) (.lt (.reg 3) (.reg 5))),
        .assign 15 (.mul (.reg 15) (.lt (.const 0) (.reg 4))),
        .assign 15 (.mul (.reg 15) (.lt (.reg 5) (.add (.reg 0) (.const 1)))),
        .assign 15 (.mul (.reg 15) (.eq (.add (.const 4) (.mul (.const 5) (.reg 4))) (.reg 0))),
        .ifNz (.reg 15)
          (bSeq [
            .assign 10 (.mul (.reg 5) (.add (.reg 4) (.const 1))),
            .assign 11 (.add (.add (.reg 5) (.mul (.const 11) (.mul (.reg 5) (.reg 4)))) (.add (.reg 3) (.const 1))),
            .assign 12 (.add (.mul (.reg 4) (.reg 5)) (.reg 3)),
            pushOutList [.reg 5, .reg 4, .reg 10, .reg 11, .reg 12],
            .forLoop 8 9 (.reg 5)
              (bSeq [
                .assign 15 (.sub (.sub (.reg 5) (.const 1)) (.reg 8)),
                .ifNz (.lt (.reg 15) (.reg 1))
                  (pushOutList [.const 0, .reg 15, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0])
                  (pushOutList [.const 0, .reg 15, .const 0, .const 1, .reg 15, .const 0, .const 0, .const 0, .const 0])
              ]),
            .forLoop 6 7 (.reg 4) real1DToSnakeLayerBody,
            .forLoop 8 9 (.add (.reg 3) (.const 1))
              (pushOutList [.reg 4, .reg 8, .const 12, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0])
          ])
          .skip
      ])
      .skip
  ]

lemma real1DToSnakeBImp_ok : real1DToSnakeBImp.ok = true := by decide

set_option maxHeartbeats 400000 in
lemma real1DToSnakeLayerBody_run (L V M_mem : ℕ) (xs rest : List ℕ) (n L₁ r : ℕ)
    (hxs_len : xs.length ≤ L) (hxs_lt : ∀ x ∈ xs, x < 2 ^ L)
    (hrest : rest = xs.drop 4) (hxs_eq : xs.length = 4 + 5 * L₁)
    (hn_le : n ≤ L) (hL1_le : L₁ ≤ L) (hr_lt : r < L₁)
    (hV : 16 * 2 ^ (L + 1) + 200 * (L + 1) ^ 2 + 100 ≤ V)
    (hM : 200 * (L + 1) ^ 2 + 100 ≤ M_mem)
    (st : ImpState) (acc : List ℕ) (hacc_bd : acc.length + 99 * n ≤ 140 * (L + 1) ^ 2)
    (ho : st.out = []) (h3 : st.regs 3 < n) (h4 : st.regs 4 = L₁) (h5 : st.regs 5 = n)
    (h6 : st.regs 6 = r) (h13 : st.regs 13 = xs.length) (h14 : st.regs 14 = acc.length)
    (hmi : ∀ j (hj : j < xs.length), memRead st.mem j = xs[j])
    (hmo : ∀ j (hj : j < acc.length), memRead st.mem (xs.length + j) = acc[j]) :
    let tag := rest[5 * r]?.getD 0
    let q0 := rest[5 * r + 1]?.getD 0
    let q1 := rest[5 * r + 2]?.getD 0
    let q2 := rest[5 * r + 3]?.getD 0
    let col := rest[5 * r + 4]?.getD 0
    let fwd := (List.range n).flatMap fun i =>
      if i = col then [r, i, 1, 0, 0, tag + 1, r * n + q0, if tag = 0 then 0 else r * n + q1, if tag = 2 then r * n + q2 else 0]
      else [r, i, 1, 0, 0, 0, 0, 0, 0]
    let bwd := (List.range n).flatMap fun k =>
      let i := n - 1 - k
      [r, i, 2, 1, (r + 1) * n + i, 0, 0, 0, 0] ++ swapSnakeRecords r i (r * n + i) ((r + 1) * n + i)
    ∃ st' : ImpState,
      real1DToSnakeLayerBody.Run st st' (1500 * (L + 1) + 200) V M_mem ∧
      st'.out = [] ∧ st'.regs 3 = st.regs 3 ∧ st'.regs 4 = L₁ ∧ st'.regs 5 = n ∧
      st'.regs 13 = xs.length ∧ st'.regs 14 = (acc ++ (fwd ++ bwd)).length ∧
      (fwd ++ bwd).length = 99 * n ∧
      (∀ j (hj : j < xs.length), memRead st'.mem j = xs[j]) ∧
      (∀ j (hj : j < (acc ++ (fwd ++ bwd)).length), memRead st'.mem (xs.length + j) = (acc ++ (fwd ++ bwd))[j]) := by
  intro tag q0 q1 q2 col fwd bwd
  have h2L : 2 ^ L ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hL_le_sq : L ≤ (L + 1) ^ 2 := by nlinarith only
  have hL_le_V : L ≤ V := by omega
  have hrest_get : ∀ d (hd : d < 5), rest[5 * r + d]?.getD 0 = xs[4 + 5 * r + d]'(by omega) := fun d hd => by
    rw [hrest, List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some]; congr 1; omega
  have htag_eq : tag = xs[4 + 5 * r]'(by omega) := by simpa [tag] using hrest_get 0 (by omega)
  have hq0_eq : q0 = xs[5 + 5 * r]'(by omega) := by
    have h := hrest_get 1 (by omega)
    have hidx : xs[4 + 5 * r + 1]'(by omega) = xs[5 + 5 * r]'(by omega) := by congr 1; omega
    simpa [q0, hidx] using h
  have hq1_eq : q1 = xs[6 + 5 * r]'(by omega) := by
    have h := hrest_get 2 (by omega)
    have hidx : xs[4 + 5 * r + 2]'(by omega) = xs[6 + 5 * r]'(by omega) := by congr 1; omega
    simpa [q1, hidx] using h
  have hq2_eq : q2 = xs[7 + 5 * r]'(by omega) := by
    have h := hrest_get 3 (by omega)
    have hidx : xs[4 + 5 * r + 3]'(by omega) = xs[7 + 5 * r]'(by omega) := by congr 1; omega
    simpa [q2, hidx] using h
  have hcol_eq : col = xs[8 + 5 * r]'(by omega) := by
    have h := hrest_get 4 (by omega)
    have hidx : xs[4 + 5 * r + 4]'(by omega) = xs[8 + 5 * r]'(by omega) := by congr 1; omega
    simpa [col, hidx] using h
  have htag_lt : tag < 2 ^ L := htag_eq ▸ hxs_lt _ (List.getElem_mem _)
  have hq0_lt : q0 < 2 ^ L := hq0_eq ▸ hxs_lt _ (List.getElem_mem _)
  have hq1_lt : q1 < 2 ^ L := hq1_eq ▸ hxs_lt _ (List.getElem_mem _)
  have hq2_lt : q2 < 2 ^ L := hq2_eq ▸ hxs_lt _ (List.getElem_mem _)
  have hcol_lt : col < 2 ^ L := hcol_eq ▸ hxs_lt _ (List.getElem_mem _)
  have hrn_le : (r + 1) * n ≤ (L + 1) ^ 2 := by nlinarith only [hn_le, hL1_le, hr_lt]
  have h2L_le_V : 2 ^ L ≤ V := by omega
  have hrn_le_V : (r + 1) * n ≤ V := by omega
  have hr15 := BImp.Run.assign (dst := 15) (e := .load (.add (.const 4) (.mul (.const 5) (.reg 6))))
    (s := st) (v := tag) (V := V) (M := M_mem)
    (by simp [RExpr.eval, h6, hmi (4 + 5 * r) (by omega), htag_eq])
    (by simp [RExpr.maxVal, RExpr.eval, h6, hmi (4 + 5 * r) (by omega), htag_eq]; omega)
  let s1 := st.setReg 15 tag
  have hr10 := BImp.Run.assign (dst := 10) (e := .load (.add (.const 5) (.mul (.const 5) (.reg 6))))
    (s := s1) (v := q0) (V := V) (M := M_mem)
    (by simp [RExpr.eval, s1, ImpState.setReg, h6, hmi (5 + 5 * r) (by omega), hq0_eq])
    (by simp [RExpr.maxVal, RExpr.eval, s1, ImpState.setReg, h6, hmi (5 + 5 * r) (by omega), hq0_eq]; omega)
  let s2 := s1.setReg 10 q0
  have hr11 := BImp.Run.assign (dst := 11) (e := .load (.add (.const 6) (.mul (.const 5) (.reg 6))))
    (s := s2) (v := q1) (V := V) (M := M_mem)
    (by simp [RExpr.eval, s2, s1, ImpState.setReg, h6, hmi (6 + 5 * r) (by omega), hq1_eq])
    (by simp [RExpr.maxVal, RExpr.eval, s2, s1, ImpState.setReg, h6, hmi (6 + 5 * r) (by omega), hq1_eq]; omega)
  let s3 := s2.setReg 11 q1
  have hr12 := BImp.Run.assign (dst := 12) (e := .load (.add (.const 7) (.mul (.const 5) (.reg 6))))
    (s := s3) (v := q2) (V := V) (M := M_mem)
    (by simp [RExpr.eval, s3, s2, s1, ImpState.setReg, h6, hmi (7 + 5 * r) (by omega), hq2_eq])
    (by simp [RExpr.maxVal, RExpr.eval, s3, s2, s1, ImpState.setReg, h6, hmi (7 + 5 * r) (by omega), hq2_eq]; omega)
  let s4 := s3.setReg 12 q2
  have hr2 := BImp.Run.assign (dst := 2) (e := .load (.add (.const 8) (.mul (.const 5) (.reg 6))))
    (s := s4) (v := col) (V := V) (M := M_mem)
    (by simp [RExpr.eval, s4, s3, s2, s1, ImpState.setReg, h6, hmi (8 + 5 * r) (by omega), hcol_eq])
    (by simp [RExpr.maxVal, RExpr.eval, s4, s3, s2, s1, ImpState.setReg, h6, hmi (8 + 5 * r) (by omega), hcol_eq]; omega)
  let s5 := s4.setReg 2 col
  -- Forward loop
  let fwdPre : ℕ → List ℕ := fun k => (List.range k).flatMap fun i =>
    if i = col then [r, i, 1, 0, 0, tag + 1, r * n + q0, if tag = 0 then 0 else r * n + q1, if tag = 2 then r * n + q2 else 0]
    else [r, i, 1, 0, 0, 0, 0, 0, 0]
  have hfwd_len : ∀ k, (fwdPre k).length = 9 * k := fun k => by
    induction k with
    | zero => simp [fwdPre]
    | succ k ih =>
        have hstep : fwdPre (k + 1) = fwdPre k ++
            (if k = col then [r, k, 1, 0, 0, tag + 1, r * n + q0, if tag = 0 then 0 else r * n + q1, if tag = 2 then r * n + q2 else 0]
             else [r, k, 1, 0, 0, 0, 0, 0, 0]) := by
          simp [fwdPre, List.range_succ, List.flatMap_append]
        rw [hstep, List.length_append, ih]; split_ifs <;> simp <;> omega
  let InvF : ℕ → ImpState → Prop := fun k sf =>
    sf.out = [] ∧ sf.regs 2 = col ∧ sf.regs 3 = st.regs 3 ∧ sf.regs 4 = L₁ ∧ sf.regs 5 = n ∧ sf.regs 6 = r ∧
    sf.regs 8 = k ∧ sf.regs 10 = q0 ∧ sf.regs 11 = q1 ∧ sf.regs 12 = q2 ∧ sf.regs 13 = xs.length ∧
    sf.regs 14 = (acc ++ fwdPre k).length ∧ sf.regs 15 = tag ∧
    (∀ j (hj : j < xs.length), memRead sf.mem j = xs[j]) ∧
    (∀ j (hj : j < (acc ++ fwdPre k).length), memRead sf.mem (xs.length + j) = (acc ++ fwdPre k)[j])
  obtain ⟨sF, hInvF, hRunF⟩ := BImp.Run.forLoop (i := 8) (limReg := 9) (lim := .reg 5)
    (body := .ifNz (.eq (.reg 8) (.reg 2))
      (bSeq [
        pushOutList [.reg 6, .reg 8, .const 1, .const 0, .const 0,
                     .add (.reg 15) (.const 1), .add (.mul (.reg 6) (.reg 5)) (.reg 10)],
        .ifNz (.eq (.reg 15) (.const 0))
          (pushOutList [.const 0])
          (pushOutList [.add (.mul (.reg 6) (.reg 5)) (.reg 11)]),
        .ifNz (.eq (.reg 15) (.const 2))
          (pushOutList [.add (.mul (.reg 6) (.reg 5)) (.reg 12)])
          (pushOutList [.const 0])
      ])
      (pushOutList [.reg 6, .reg 8, .const 1, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0]))
    (s := s5) (N := n) (K := 200) (V := V) (M := M_mem) InvF
    (by simp [RExpr.eval, s5, s4, s3, s2, s1, ImpState.setReg, h5])
    (by simp [RExpr.maxVal, s5, s4, s3, s2, s1, ImpState.setReg, h5]; omega)
    (by omega)
    (⟨ho, by simp [s5, ImpState.setReg], by simp [s5, s4, s3, s2, s1, ImpState.setReg],
      by simp [s5, s4, s3, s2, s1, ImpState.setReg, h4], by simp [s5, s4, s3, s2, s1, ImpState.setReg, h5],
      by simp [s5, s4, s3, s2, s1, ImpState.setReg, h6], by simp [ImpState.setReg],
      by simp [s5, s4, s3, s2, ImpState.setReg], by simp [s5, s4, s3, ImpState.setReg],
      by simp [s5, s4, ImpState.setReg], by simp [s5, s4, s3, s2, s1, ImpState.setReg, h13],
      by simp [s5, s4, s3, s2, s1, ImpState.setReg, h14, fwdPre], by simp [s5, s4, s3, s2, s1, ImpState.setReg],
      hmi, by simpa [s5, s4, s3, s2, s1, fwdPre] using hmo⟩)
    (fun k hk sf hinv => by
      rcases hinv with ⟨hof, h2f, h3f, h4f, h5f, h6f, h8f, h10f, h11f, h12f, h13f, h14f, h15f, hmif, hmof⟩
      have hlen_acc : (acc ++ fwdPre k).length = acc.length + 9 * k := by rw [List.length_append, hfwd_len]
      have hfitV : xs.length + (acc ++ fwdPre k).length + 9 ≤ V := by omega
      have hfitM : xs.length + (acc ++ fwdPre k).length + 9 ≤ M_mem := by omega
      have h10_le_V : r * n + q0 ≤ V := by have : r * n ≤ (r + 1) * n := (by nlinarith only); omega
      have h11_le_V : r * n + q1 ≤ V := by have : r * n ≤ (r + 1) * n := (by nlinarith only); omega
      have h12_le_V : r * n + q2 ≤ V := by have : r * n ≤ (r + 1) * n := (by nlinarith only); omega
      by_cases heq : k = col
      · obtain ⟨sf1, hp1, ho1, h14_1, hregs1, hlo1, hhi1⟩ := pushOutList_run_append
          [.reg 6, .reg 8, .const 1, .const 0, .const 0, .add (.reg 15) (.const 1), .add (.mul (.reg 6) (.reg 5)) (.reg 10)]
          sf xs.length (acc ++ fwdPre k) [r, k, 1, 0, 0, tag + 1, r * n + q0] V M_mem h13f h14f
          (by decide) (by decide)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              repeat (rcases he with rfl | he; · (simp [RExpr.maxVal, RExpr.eval, h6f, h8f, h15f, h5f, h10f]; try omega))
              try (subst he; simp [RExpr.maxVal, RExpr.eval, h6f, h8f, h15f, h5f, h10f]; try omega))
          (by simp [RExpr.eval, h6f, h8f, h15f, h5f, h10f])
          (by simp only [List.length_cons, List.length_nil]; omega)
          (by simp only [List.length_cons, List.length_nil]; omega) hmof
        let acc1 := (acc ++ fwdPre k) ++ [r, k, 1, 0, 0, tag + 1, r * n + q0]
        have hacc1_len : acc1.length = (acc ++ fwdPre k).length + 7 := by dsimp only [acc1]; rw [List.length_append]; rfl
        let v7 := if tag = 0 then 0 else r * n + q1
        have hstep7 : ∃ sf2 : ImpState,
            (BImp.ifNz (.eq (.reg 15) (.const 0)) (pushOutList [.const 0])
              (pushOutList [.add (.mul (.reg 6) (.reg 5)) (.reg 11)])).Run sf1 sf2 30 V M_mem ∧
            sf2.out = [] ∧ sf2.regs 14 = (acc1 ++ [v7]).length ∧
            (∀ r', r' ≠ 14 → sf2.regs r' = sf1.regs r') ∧
            (∀ j, j < xs.length → memRead sf2.mem j = memRead sf1.mem j) ∧
            (∀ j (hj : j < (acc1 ++ [v7]).length), memRead sf2.mem (xs.length + j) = (acc1 ++ [v7])[j]) := by
          by_cases ht0 : tag = 0
          · obtain ⟨sf2, hp2, ho2, h14_2, hregs2, hlo2, hhi2⟩ := pushOutList_run_append [.const 0]
              sf1 xs.length acc1 [0] V M_mem (by rw [hregs1 13 (by decide)]; exact h13f) h14_1
              (by decide) (by decide) (by intro e he; simp at he; subst he; simp [RExpr.maxVal])
              (by simp [RExpr.eval])
              (by rw [hacc1_len]; simp only [List.length_cons, List.length_nil]; omega)
              (by rw [hacc1_len]; simp only [List.length_cons, List.length_nil]; omega) hhi1
            have hif := BImp.Run.ifNz_true (c := .eq (.reg 15) (.const 0))
              (e := pushOutList [.add (.mul (.reg 6) (.reg 5)) (.reg 11)])
              (by simp [RExpr.eval, hregs1 15 (by decide), h15f, ht0])
              (by simp [RExpr.maxVal, hregs1 15 (by decide), h15f, ht0]; omega) hp2
            exact ⟨sf2, hif.mono (by decide) le_rfl le_rfl, ho2.trans (ho1.trans hof), by simpa [v7, ht0] using h14_2,
              hregs2, hlo2, by simpa [v7, ht0] using hhi2⟩
          · obtain ⟨sf2, hp2, ho2, h14_2, hregs2, hlo2, hhi2⟩ := pushOutList_run_append [.add (.mul (.reg 6) (.reg 5)) (.reg 11)]
              sf1 xs.length acc1 [r * n + q1] V M_mem (by rw [hregs1 13 (by decide)]; exact h13f) h14_1
              (by decide) (by decide)
              (by intro e he; simp at he; subst he
                  simp [RExpr.maxVal, RExpr.eval, hregs1 6 (by decide), hregs1 5 (by decide), hregs1 11 (by decide), h6f, h5f, h11f]; omega)
              (by simp [RExpr.eval, hregs1 6 (by decide), hregs1 5 (by decide), hregs1 11 (by decide), h6f, h5f, h11f])
              (by rw [hacc1_len]; simp only [List.length_cons, List.length_nil]; omega)
              (by rw [hacc1_len]; simp only [List.length_cons, List.length_nil]; omega) hhi1
            have hif := BImp.Run.ifNz_false (c := .eq (.reg 15) (.const 0))
              (t := pushOutList [.const 0])
              (by simp [RExpr.eval, hregs1 15 (by decide), h15f, ht0])
              (by simp [RExpr.maxVal, hregs1 15 (by decide), h15f]; omega) hp2
            exact ⟨sf2, hif.mono (by decide) le_rfl le_rfl, ho2.trans (ho1.trans hof), by simpa [v7, ht0] using h14_2,
              hregs2, hlo2, by simpa [v7, ht0] using hhi2⟩
        obtain ⟨sf2, hp2, ho2, h14_2, hregs2, hlo2, hhi2⟩ := hstep7
        let acc2 := acc1 ++ [v7]
        have hacc2_len : acc2.length = (acc ++ fwdPre k).length + 8 := by dsimp only [acc2]; rw [List.length_append, hacc1_len]; rfl
        let v8 := if tag = 2 then r * n + q2 else 0
        have hstep8 : ∃ sf3 : ImpState,
            (BImp.ifNz (.eq (.reg 15) (.const 2)) (pushOutList [.add (.mul (.reg 6) (.reg 5)) (.reg 12)])
              (pushOutList [.const 0])).Run sf2 sf3 30 V M_mem ∧
            sf3.out = [] ∧ sf3.regs 14 = (acc2 ++ [v8]).length ∧
            (∀ r', r' ≠ 14 → sf3.regs r' = sf2.regs r') ∧
            (∀ j, j < xs.length → memRead sf3.mem j = memRead sf2.mem j) ∧
            (∀ j (hj : j < (acc2 ++ [v8]).length), memRead sf3.mem (xs.length + j) = (acc2 ++ [v8])[j]) := by
          by_cases ht2 : tag = 2
          · obtain ⟨sf3, hp3, ho3, h14_3, hregs3, hlo3, hhi3⟩ := pushOutList_run_append [.add (.mul (.reg 6) (.reg 5)) (.reg 12)]
              sf2 xs.length acc2 [r * n + q2] V M_mem (by rw [hregs2 13 (by decide), hregs1 13 (by decide)]; exact h13f) h14_2
              (by decide) (by decide)
              (by intro e he; simp at he; subst he
                  simp [RExpr.maxVal, RExpr.eval, hregs2 6 (by decide), hregs1 6 (by decide), hregs2 5 (by decide), hregs1 5 (by decide),
                    hregs2 12 (by decide), hregs1 12 (by decide), h6f, h5f, h12f]; omega)
              (by simp [RExpr.eval, hregs2 6 (by decide), hregs1 6 (by decide), hregs2 5 (by decide), hregs1 5 (by decide),
                    hregs2 12 (by decide), hregs1 12 (by decide), h6f, h5f, h12f])
              (by rw [hacc2_len]; simp only [List.length_cons, List.length_nil]; omega)
              (by rw [hacc2_len]; simp only [List.length_cons, List.length_nil]; omega) hhi2
            have hif := BImp.Run.ifNz_true (c := .eq (.reg 15) (.const 2))
              (e := pushOutList [.const 0])
              (by simp [RExpr.eval, hregs2 15 (by decide), hregs1 15 (by decide), h15f, ht2])
              (by simp [RExpr.maxVal, hregs2 15 (by decide), hregs1 15 (by decide), h15f, ht2]; omega) hp3
            exact ⟨sf3, hif.mono (by decide) le_rfl le_rfl, ho3.trans ho2, by simpa [v8, ht2] using h14_3,
              hregs3, hlo3, by simpa [v8, ht2] using hhi3⟩
          · obtain ⟨sf3, hp3, ho3, h14_3, hregs3, hlo3, hhi3⟩ := pushOutList_run_append [.const 0]
              sf2 xs.length acc2 [0] V M_mem (by rw [hregs2 13 (by decide), hregs1 13 (by decide)]; exact h13f) h14_2
              (by decide) (by decide) (by intro e he; simp at he; subst he; simp [RExpr.maxVal])
              (by simp [RExpr.eval])
              (by rw [hacc2_len]; simp only [List.length_cons, List.length_nil]; omega)
              (by rw [hacc2_len]; simp only [List.length_cons, List.length_nil]; omega) hhi2
            have hif := BImp.Run.ifNz_false (c := .eq (.reg 15) (.const 2))
              (t := pushOutList [.add (.mul (.reg 6) (.reg 5)) (.reg 12)])
              (by simp [RExpr.eval, hregs2 15 (by decide), hregs1 15 (by decide), h15f, ht2])
              (by simp [RExpr.maxVal, hregs2 15 (by decide), hregs1 15 (by decide), h15f]; omega) hp3
            exact ⟨sf3, hif.mono (by decide) le_rfl le_rfl, ho3.trans ho2, by simpa [v8, ht2] using h14_3,
              hregs3, hlo3, by simpa [v8, ht2] using hhi3⟩
        obtain ⟨sf3, hp3, ho3, h14_3, hregs3, hlo3, hhi3⟩ := hstep8
        have hif_col := BImp.Run.ifNz_true (c := .eq (.reg 8) (.reg 2))
          (e := pushOutList [.reg 6, .reg 8, .const 1, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0])
          (by simp [RExpr.eval, h8f, h2f, heq])
          (by simp [RExpr.maxVal, h8f, h2f]; omega)
          (hp1.seq (hp2.seq (hp3.seq (BImp.Run.skip sf3 V M_mem))))
        have happ : acc ++ fwdPre (k + 1) = acc2 ++ [v8] := by
          simp only [acc2, acc1, v7, v8, fwdPre, List.range_succ, List.flatMap_append, List.flatMap_singleton, heq, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
        refine ⟨sf3, hif_col.mono (by decide) le_rfl le_rfl,
          ho3,
          by simp [ImpState.setReg, hregs3 2 (by decide), hregs2 2 (by decide), hregs1 2 (by decide), h2f],
          by simp [ImpState.setReg, hregs3 3 (by decide), hregs2 3 (by decide), hregs1 3 (by decide), h3f],
          by simp [ImpState.setReg, hregs3 4 (by decide), hregs2 4 (by decide), hregs1 4 (by decide), h4f],
          by simp [ImpState.setReg, hregs3 5 (by decide), hregs2 5 (by decide), hregs1 5 (by decide), h5f],
          by simp [ImpState.setReg, hregs3 6 (by decide), hregs2 6 (by decide), hregs1 6 (by decide), h6f],
          by simp [ImpState.setReg],
          by simp [ImpState.setReg, hregs3 10 (by decide), hregs2 10 (by decide), hregs1 10 (by decide), h10f],
          by simp [ImpState.setReg, hregs3 11 (by decide), hregs2 11 (by decide), hregs1 11 (by decide), h11f],
          by simp [ImpState.setReg, hregs3 12 (by decide), hregs2 12 (by decide), hregs1 12 (by decide), h12f],
          by simp [ImpState.setReg, hregs3 13 (by decide), hregs2 13 (by decide), hregs1 13 (by decide), h13f],
          by simp [ImpState.setReg, h14_3, happ],
          by simp [ImpState.setReg, hregs3 15 (by decide), hregs2 15 (by decide), hregs1 15 (by decide), h15f],
          fun j hj => by change memRead sf3.mem j = xs[j]; rw [hlo3 j hj, hlo2 j hj, hlo1 j hj]; exact hmif j hj,
          by rw [happ]; exact hhi3⟩
      · obtain ⟨sf1, hp1, ho1, h14_1, hregs1, hlo1, hhi1⟩ := pushOutList_run_append
          [.reg 6, .reg 8, .const 1, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0]
          sf xs.length (acc ++ fwdPre k) [r, k, 1, 0, 0, 0, 0, 0, 0] V M_mem h13f h14f
          (by decide) (by decide)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [RExpr.maxVal, h6f, h8f]; try omega))
          (by simp [RExpr.eval, h6f, h8f])
          (by simp only [List.length_cons, List.length_nil]; omega)
          (by simp only [List.length_cons, List.length_nil]; omega) hmof
        have happ : acc ++ fwdPre (k + 1) = (acc ++ fwdPre k) ++ [r, k, 1, 0, 0, 0, 0, 0, 0] := by
          simp only [fwdPre, List.range_succ, List.flatMap_append, List.flatMap_singleton, heq, ↓reduceIte, List.append_assoc]
        refine ⟨sf1, ?_,
          ho1.trans hof,
          by simp [ImpState.setReg, hregs1 2 (by decide), h2f],
          by simp [ImpState.setReg, hregs1 3 (by decide), h3f],
          by simp [ImpState.setReg, hregs1 4 (by decide), h4f],
          by simp [ImpState.setReg, hregs1 5 (by decide), h5f],
          by simp [ImpState.setReg, hregs1 6 (by decide), h6f],
          by simp [ImpState.setReg],
          by simp [ImpState.setReg, hregs1 10 (by decide), h10f],
          by simp [ImpState.setReg, hregs1 11 (by decide), h11f],
          by simp [ImpState.setReg, hregs1 12 (by decide), h12f],
          by simp [ImpState.setReg, hregs1 13 (by decide), h13f],
          by simp [ImpState.setReg, h14_1, happ],
          by simp [ImpState.setReg, hregs1 15 (by decide), h15f],
          fun j hj => by change memRead sf1.mem j = xs[j]; rw [hlo1 j hj]; exact hmif j hj,
          by rw [happ]; exact hhi1⟩
        exact BImp.Run.of_exists_le ⟨_,
          BImp.Run.ifNz_false (c := .eq (.reg 8) (.reg 2))
            (by simp [RExpr.eval, h8f, h2f, heq])
            (by simp [RExpr.maxVal, h8f, h2f]; omega) hp1,
          by decide⟩)
  rcases hInvF with ⟨hoF, _, h3F, h4F, h5F, h6F, _, _, _, _, h13F, h14F, _, hmiF, hmoF⟩
  -- Backward loop
  let bwdPre : ℕ → List ℕ := fun k => (List.range k).flatMap fun j =>
    let i := n - 1 - j
    [r, i, 2, 1, (r + 1) * n + i, 0, 0, 0, 0] ++ swapSnakeRecords r i (r * n + i) ((r + 1) * n + i)
  have hbwd_len : ∀ k, (bwdPre k).length = 90 * k := fun k => by
    induction k with
    | zero => simp [bwdPre]
    | succ k ih =>
        have hstep : bwdPre (k + 1) = bwdPre k ++
            ([r, n - 1 - k, 2, 1, (r + 1) * n + (n - 1 - k), 0, 0, 0, 0] ++
              swapSnakeRecords r (n - 1 - k) (r * n + (n - 1 - k)) ((r + 1) * n + (n - 1 - k))) := by
          simp [bwdPre, List.range_succ, List.flatMap_append]
        rw [hstep, List.length_append, ih]; simp [swapSnakeRecords]; omega
  let InvB : ℕ → ImpState → Prop := fun k sb =>
    sb.out = [] ∧ sb.regs 3 = st.regs 3 ∧ sb.regs 4 = L₁ ∧ sb.regs 5 = n ∧ sb.regs 6 = r ∧
    sb.regs 8 = k ∧ sb.regs 13 = xs.length ∧ sb.regs 14 = ((acc ++ fwd) ++ bwdPre k).length ∧
    (∀ j (hj : j < xs.length), memRead sb.mem j = xs[j]) ∧
    (∀ j (hj : j < ((acc ++ fwd) ++ bwdPre k).length), memRead sb.mem (xs.length + j) = ((acc ++ fwd) ++ bwdPre k)[j])
  obtain ⟨sB, hInvB, hRunB⟩ := BImp.Run.forLoop (i := 8) (limReg := 9) (lim := .reg 5)
    (body := bSeq [
      .assign 15 (.sub (.sub (.reg 5) (.const 1)) (.reg 8)),
      .assign 2 (.add (.mul (.reg 6) (.reg 5)) (.reg 15)),
      .assign 10 (.add (.mul (.add (.reg 6) (.const 1)) (.reg 5)) (.reg 15)),
      snakeBwdStepBImp
    ])
    (s := sF) (N := n) (K := 1000) (V := V) (M := M_mem) InvB
    (by simp [RExpr.eval, h5F]) (by simp [RExpr.maxVal, h5F]; omega)
    (by omega)
    (⟨hoF, by simp [ImpState.setReg, h3F], by simp [ImpState.setReg, h4F], by simp [ImpState.setReg, h5F],
      by simp [ImpState.setReg, h6F], by simp [ImpState.setReg], by simp [ImpState.setReg, h13F],
      by simpa [ImpState.setReg, bwdPre] using h14F, hmiF, by simpa [bwdPre] using hmoF⟩)
    (fun k hk sb hinv => by
      rcases hinv with ⟨hob, h3b, h4b, h5b, h6b, h8b, h13b, h14b, hmib, hmob⟩
      let iv := n - 1 - k
      let uv := r * n + iv
      let vv := (r + 1) * n + iv
      have h15_run := BImp.Run.assign (dst := 15) (e := .sub (.sub (.reg 5) (.const 1)) (.reg 8))
        (s := sb) (v := iv) (V := V) (M := M_mem)
        (by simp [RExpr.eval, h5b, h8b, iv])
        (by simp [RExpr.maxVal, RExpr.eval, h5b, h8b]; omega)
      let sb1 := sb.setReg 15 iv
      have h2_run := BImp.Run.assign (dst := 2) (e := .add (.mul (.reg 6) (.reg 5)) (.reg 15))
        (s := sb1) (v := uv) (V := V) (M := M_mem)
        (by simp [RExpr.eval, sb1, ImpState.setReg, h6b, h5b, uv])
        (by simp [RExpr.maxVal, RExpr.eval, sb1, ImpState.setReg, h6b, h5b]; have : r * n ≤ (r + 1) * n := (by nlinarith only); omega)
      let sb2 := sb1.setReg 2 uv
      have h10_run := BImp.Run.assign (dst := 10) (e := .add (.mul (.add (.reg 6) (.const 1)) (.reg 5)) (.reg 15))
        (s := sb2) (v := vv) (V := V) (M := M_mem)
        (by simp [RExpr.eval, sb2, sb1, ImpState.setReg, h6b, h5b, vv])
        (by simp [RExpr.maxVal, RExpr.eval, sb2, sb1, ImpState.setReg, h6b, h5b]; omega)
      let sb3 := sb2.setReg 10 vv
      have hlen_cur : ((acc ++ fwd) ++ bwdPre k).length = acc.length + 9 * n + 90 * k := by
        simp only [List.length_append, show fwd = fwdPre n from rfl, hfwd_len, hbwd_len]
      let esBwd : List RExpr := [
        .reg 6, .reg 15, .const 2, .const 1, .reg 10, .const 0, .const 0, .const 0, .const 0,
        .reg 6, .reg 15, .const 3, .const 0, .const 0, .const 1, .reg 10, .const 0, .const 0,
        .reg 6, .reg 15, .const 4, .const 0, .const 0, .const 2, .reg 2, .reg 10, .const 0,
        .reg 6, .reg 15, .const 5, .const 0, .const 0, .const 1, .reg 10, .const 0, .const 0,
        .reg 6, .reg 15, .const 6, .const 0, .const 0, .const 1, .reg 2, .const 0, .const 0,
        .reg 6, .reg 15, .const 7, .const 0, .const 0, .const 2, .reg 2, .reg 10, .const 0,
        .reg 6, .reg 15, .const 8, .const 0, .const 0, .const 1, .reg 2, .const 0, .const 0,
        .reg 6, .reg 15, .const 9, .const 0, .const 0, .const 1, .reg 10, .const 0, .const 0,
        .reg 6, .reg 15, .const 10, .const 0, .const 0, .const 2, .reg 2, .reg 10, .const 0,
        .reg 6, .reg 15, .const 11, .const 0, .const 0, .const 1, .reg 10, .const 0, .const 0
      ]
      obtain ⟨sb4, hpush, ho4, h14_4, hregs4, hlo4, hhi4⟩ := pushOutList_run_append esBwd sb3 xs.length
        ((acc ++ fwd) ++ bwdPre k) ([r, iv, 2, 1, vv, 0, 0, 0, 0] ++ swapSnakeRecords r iv uv vv) V M_mem
        (by simp [sb3, sb2, sb1, ImpState.setReg, h13b]) (by simp [sb3, sb2, sb1, ImpState.setReg, h14b])
        (by decide) (by decide)
        (by have huv_V : uv ≤ V := by dsimp only [uv]; have : r * n ≤ (r + 1) * n := (by nlinarith only); omega
            have hvv_V : vv ≤ V := by dsimp only [vv]; omega
            intro e he; simp only [esBwd, List.mem_cons, List.not_mem_nil, or_false] at he
            repeat (rcases he with rfl | he; · (simp [RExpr.maxVal, sb3, sb2, sb1, ImpState.setReg, h6b]; try omega))
            try (subst he; simp [RExpr.maxVal, sb3, sb2, sb1, ImpState.setReg, h6b]; try omega))
        (by simp [esBwd, swapSnakeRecords, RExpr.eval, sb3, sb2, sb1, ImpState.setReg, h6b])
        (by rw [hlen_cur]; simp only [esBwd, List.length_cons, List.length_nil]; omega)
        (by rw [hlen_cur]; simp only [esBwd, List.length_cons, List.length_nil]; omega) hmob
      have happ : (acc ++ fwd) ++ bwdPre (k + 1) =
          ((acc ++ fwd) ++ bwdPre k) ++ ([r, iv, 2, 1, vv, 0, 0, 0, 0] ++ swapSnakeRecords r iv uv vv) := by
        simp only [bwdPre, iv, uv, vv, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      refine ⟨sb4, (h15_run.seq (h2_run.seq (h10_run.seq (hpush.seq (BImp.Run.skip sb4 V M_mem))))).mono (by dsimp only [esBwd]; decide) le_rfl le_rfl,
        ho4.trans hob,
        by simp [ImpState.setReg, hregs4 3 (by decide), sb3, sb2, sb1, h3b],
        by simp [ImpState.setReg, hregs4 4 (by decide), sb3, sb2, sb1, h4b],
        by simp [ImpState.setReg, hregs4 5 (by decide), sb3, sb2, sb1, h5b],
        by simp [ImpState.setReg, hregs4 6 (by decide), sb3, sb2, sb1, h6b],
        by simp [ImpState.setReg],
        by simp [ImpState.setReg, hregs4 13 (by decide), sb3, sb2, sb1, h13b],
        by simp [ImpState.setReg, h14_4, happ],
        fun j hj => by change memRead sb4.mem j = xs[j]; rw [hlo4 j hj]; exact hmib j hj,
        by rw [happ]; exact hhi4⟩)
  rcases hInvB with ⟨hoB, h3B, h4B, h5B, _, _, h13B, h14B, hmiB, hmoB⟩
  have hfull := hr15.seq (hr10.seq (hr11.seq (hr12.seq (hr2.seq (hRunF.seq (hRunB.seq (BImp.Run.skip sB V M_mem)))))))
  have hbwd_eq : bwd = bwdPre n := rfl
  refine ⟨sB, hfull.mono (by simp [RExpr.steps]; nlinarith only [hn_le]) le_rfl le_rfl,
    hoB, h3B, h4B, h5B, h13B, by rw [hbwd_eq, ← List.append_assoc]; exact h14B,
    by rw [List.length_append, show fwd = fwdPre n from rfl, hfwd_len, hbwd_eq, hbwd_len]; omega,
    hmiB, by rw [hbwd_eq]; intro j hj; have hj' : j < ((acc ++ fwd) ++ bwdPre n).length := by simpa only [List.append_assoc] using hj
             have := hmoB j hj'; simpa only [List.append_assoc] using this⟩

set_option maxHeartbeats 400000 in
theorem real1DFlatToSnakeFlat_polyTimeComputable : PolyTimeComputable (liftNatListFn real1DFlatToSnakeFlat) := by
  let pSteps : Polynomial ℕ := Polynomial.C 2500 * (Polynomial.X + 1) ^ 2 + Polynomial.C 2000
  let pBits : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 400
  let pMem : Polynomial ℕ := Polynomial.C 200 * (Polynomial.X + 1) ^ 2 + Polynomial.C 100
  let valBound : ℕ → ℕ := fun L => 16 * 2 ^ (L + 1) + 200 * (L + 1) ^ 2 + 100
  refine bimpNatListStage_run_polyTimeComputable real1DFlatToSnakeFlat real1DToSnakeBImp
    real1DToSnakeBImp_ok pSteps pBits pMem valBound
    (fun L => by dsimp only [valBound]; omega)
    (fun L => by simp only [pMem, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]; nlinarith only)
    (fun L v hv => by
      have hpow1 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow _ _ (by decide)
      have hL2 : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 (L + 1) (by omega)
      have hv' : v ≤ 216 * 2 ^ (1 * (L + 1)) * (L + 1) ^ 2 + 100 := by
        dsimp only [valBound] at hv; rw [one_mul]; nlinarith only [hv, hpow1, hL2]
      have h := bitsOfNat_length_le_exp_poly hv'
      simp only [pBits, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
    (fun L xs st hxs_len hxs_lt hr0 _ hout hmem _ => ?_)
  set V := valBound L
  set M_mem := pMem.eval L
  have h2L : 2 ^ L ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hVM : 16 * 2 ^ (L + 1) + 200 * (L + 1) ^ 2 + 100 ≤ V ∧ 200 * (L + 1) ^ 2 + 100 ≤ M_mem := by
    constructor
    · dsimp only [V, valBound]; omega
    · simp only [M_mem, pMem, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]; omega
  have h13 := BImp.Run.assign (dst := 13) (e := .reg 0) (s := st) (v := xs.length) (V := V) (M := M_mem)
    (by simp [RExpr.eval, hr0]) (by simp [RExpr.maxVal, hr0]; have : L ≤ (L + 1) ^ 2 := (by nlinarith only); omega)
  let st1 := st.setReg 13 xs.length
  have h14 := BImp.Run.assign (dst := 14) (e := .const 0) (s := st1) (v := 0) (V := V) (M := M_mem)
    rfl (by simp [RExpr.maxVal])
  let st2 := st1.setReg 14 0
  rcases (by omega : xs.length ≤ 3 ∨ 4 ≤ xs.length) with hle3 | hge4
  · have hfnil : real1DFlatToSnakeFlat xs = [] := by
      rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · simp at hle3; omega
    refine ⟨st2, (h13.seq (h14.seq ((BImp.Run.ifNz_false (c := .lt (.const 3) (.reg 0))
      (by simp [RExpr.eval, st2, st1, ImpState.setReg, hr0]; omega)
      (by simp [RExpr.maxVal, st2, st1, ImpState.setReg, hr0]; have : L ≤ (L + 1) ^ 2 := (by nlinarith only); omega)
      (BImp.Run.skip st2 V M_mem)).seq (BImp.Run.skip st2 V M_mem)))).mono ?_ le_rfl le_rfl,
      hout, by simp [st2, ImpState.setReg, hfnil],
      by simp [st2, st1, ImpState.setReg, hfnil]; have : L ≤ (L + 1) ^ 2 := (by nlinarith only); omega,
      by simp [st2, st1, ImpState.setReg, hfnil]; have : L ≤ (L + 1) ^ 2 := (by nlinarith only); omega,
      by simp [hfnil], fun _ h => by simp [hfnil] at h⟩
    simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, RExpr.steps]; nlinarith only
  · rcases xs with _ | ⟨m, _ | ⟨a, _ | ⟨o, _ | ⟨L₁, rest⟩⟩⟩⟩
    · simp at hge4
    · simp at hge4
    · simp at hge4
    · simp at hge4
    · let xs_full := m :: a :: o :: L₁ :: rest
      have hxsf_len : xs_full.length ≤ L := hxs_len
      have hrest_le : rest.length + 4 ≤ L := by simp only [List.length_cons] at hxs_len; omega
      have hL_le_sq : L ≤ (L + 1) ^ 2 := by nlinarith only
      have hL_le_V : L ≤ V := by omega
      have hm_lt : m < 2 ^ L := hxs_lt m (by simp)
      have ha_lt : a < 2 ^ L := hxs_lt a (by simp)
      have ho_lt : o < 2 ^ L := hxs_lt o (by simp)
      have hL1_lt : L₁ < 2 ^ L := hxs_lt L₁ (by simp)
      have hld0 := BImp.Run.assign (dst := 1) (e := .load (.const 0)) (s := st2) (v := m) (V := V) (M := M_mem)
        (by simp [RExpr.eval, st2, st1, hmem 0 (by omega)])
        (by simp [RExpr.maxVal, RExpr.eval, st2, st1, hmem 0 (by omega)]; omega)
      let s3 := st2.setReg 1 m
      have hld1 := BImp.Run.assign (dst := 2) (e := .load (.const 1)) (s := s3) (v := a) (V := V) (M := M_mem)
        (by simp [RExpr.eval, s3, st2, st1, hmem 1 (by omega)])
        (by simp [RExpr.maxVal, RExpr.eval, s3, st2, st1, hmem 1 (by omega)]; omega)
      let s4 := s3.setReg 2 a
      have hld2 := BImp.Run.assign (dst := 3) (e := .load (.const 2)) (s := s4) (v := o) (V := V) (M := M_mem)
        (by simp [RExpr.eval, s4, s3, st2, st1, hmem 2 (by omega)])
        (by simp [RExpr.maxVal, RExpr.eval, s4, s3, st2, st1, hmem 2 (by omega)]; omega)
      let s5 := s4.setReg 3 o
      have hld3 := BImp.Run.assign (dst := 4) (e := .load (.const 3)) (s := s5) (v := L₁) (V := V) (M := M_mem)
        (by simp [RExpr.eval, s5, s4, s3, st2, st1, hmem 3 (by omega)])
        (by simp [RExpr.maxVal, RExpr.eval, s5, s4, s3, st2, st1, hmem 3 (by omega)]; omega)
      let s6 := s5.setReg 4 L₁
      have hn_ass := BImp.Run.assign (dst := 5) (e := .add (.reg 1) (.reg 2)) (s := s6) (v := m + a) (V := V) (M := M_mem)
        (by simp [RExpr.eval, s6, s5, s4, s3, ImpState.setReg])
        (by simp [RExpr.maxVal, RExpr.eval, s6, s5, s4, s3, ImpState.setReg]; omega)
      let s7 := s6.setReg 5 (m + a)
      let g1 := if 0 < m + a then 1 else 0
      let g2 := g1 * (if o < m + a then 1 else 0)
      let g3 := g2 * (if 0 < L₁ then 1 else 0)
      let g4 := g3 * (if m + a < xs_full.length + 1 then 1 else 0)
      let g5 := g4 * (if 4 + 5 * L₁ = xs_full.length then 1 else 0)
      have hg1 := BImp.Run.assign (dst := 15) (e := .lt (.const 0) (.reg 5)) (s := s7) (v := g1) (V := V) (M := M_mem)
        (by simp [RExpr.eval, s7, ImpState.setReg, g1]) (by simp [RExpr.maxVal, s7, ImpState.setReg]; omega)
      let s8 := s7.setReg 15 g1
      have hg2 := BImp.Run.assign (dst := 15) (e := .mul (.reg 15) (.lt (.reg 3) (.reg 5))) (s := s8) (v := g2) (V := V) (M := M_mem)
        (by simp [RExpr.eval, s8, s7, s6, s5, ImpState.setReg, g2])
        (by simp [RExpr.maxVal, RExpr.eval, s8, s7, s6, s5, ImpState.setReg, g1]; split_ifs <;> omega)
      let s9 := s8.setReg 15 g2
      have hg3 := BImp.Run.assign (dst := 15) (e := .mul (.reg 15) (.lt (.const 0) (.reg 4))) (s := s9) (v := g3) (V := V) (M := M_mem)
        (by simp [RExpr.eval, s9, s8, s7, s6, ImpState.setReg, g3])
        (by simp [RExpr.maxVal, RExpr.eval, s9, s8, s7, s6, ImpState.setReg, g2, g1]; split_ifs <;> omega)
      let s10 := s9.setReg 15 g3
      have hg4 := BImp.Run.assign (dst := 15) (e := .mul (.reg 15) (.lt (.reg 5) (.add (.reg 0) (.const 1))))
        (s := s10) (v := g4) (V := V) (M := M_mem)
        (by simp [RExpr.eval, s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, hr0, g4, xs_full])
        (by simp [RExpr.maxVal, RExpr.eval, s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, hr0, g3, g2, g1]; split_ifs <;> omega)
      let s11 := s10.setReg 15 g4
      have hg5 := BImp.Run.assign (dst := 15) (e := .mul (.reg 15) (.eq (.add (.const 4) (.mul (.const 5) (.reg 4))) (.reg 0)))
        (s := s11) (v := g5) (V := V) (M := M_mem)
        (by simp [RExpr.eval, s11, s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, hr0, g5, xs_full])
        (by simp [RExpr.maxVal, RExpr.eval, s11, s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, hr0, g4, g3, g2, g1]; split_ifs <;> omega)
      let s12 := s11.setReg 15 g5
      let wrapPref := fun {p : BImp} {sf : ImpState} {k : ℕ} (h : p.Run s12 sf k V M_mem) =>
        hld0.seq (hld1.seq (hld2.seq (hld3.seq (hn_ass.seq (hg1.seq (hg2.seq (hg3.seq (hg4.seq (hg5.seq h)))))))))
      by_cases hguard : 0 < m + a ∧ o < m + a ∧ 1 ≤ L₁ ∧ m + a ≤ xs_full.length ∧ 4 + 5 * L₁ = xs_full.length
      · have hg5_1 : g5 = 1 := by
          dsimp only [g5, g4, g3, g2, g1]
          have h1 : 0 < m + a := hguard.1; have h2 : o < m + a := hguard.2.1
          have h3 : 0 < L₁ := hguard.2.2.1; have h4 : m + a < xs_full.length + 1 := by omega
          have h5 : 4 + 5 * L₁ = xs_full.length := hguard.2.2.2.2
          simp [h1, h2, h3, h4, h5]
        let n := m + a
        let M_q := n * (L₁ + 1)
        let T_s := n + 11 * n * L₁ + (o + 1)
        let oData := L₁ * n + o
        have hn_le : n ≤ L := by omega
        have hL1_le : L₁ ≤ L := by omega
        have ho_le : o ≤ n := by dsimp only [n]; omega
        have hMq_le : M_q ≤ (L + 1) ^ 2 := by dsimp only [M_q]; nlinarith only [hn_le, hL1_le]
        have hTs_le : T_s ≤ 14 * (L + 1) ^ 2 := by dsimp only [T_s]; nlinarith only [hn_le, hL1_le, ho_le]
        have hoD_le : oData ≤ (L + 1) ^ 2 := by dsimp only [oData]; nlinarith only [hn_le, hL1_le, ho_le]
        have h10_ass := BImp.Run.assign (dst := 10) (e := .mul (.reg 5) (.add (.reg 4) (.const 1)))
          (s := s12) (v := M_q) (V := V) (M := M_mem)
          (by simp [RExpr.eval, s12, s11, s10, s9, s8, s7, s6, ImpState.setReg, M_q, n])
          (by simp [RExpr.maxVal, RExpr.eval, s12, s11, s10, s9, s8, s7, s6, ImpState.setReg]; have : (m + a) * (L₁ + 1) ≤ (L + 1) ^ 2 := hMq_le; omega)
        let s13 := s12.setReg 10 M_q
        have h11_ass := BImp.Run.assign (dst := 11) (e := .add (.add (.reg 5) (.mul (.const 11) (.mul (.reg 5) (.reg 4)))) (.add (.reg 3) (.const 1)))
          (s := s13) (v := T_s) (V := V) (M := M_mem)
          (by simp [RExpr.eval, s13, s12, s11, s10, s9, s8, s7, s6, s5, ImpState.setReg, T_s, n]; ring)
          (by simp [RExpr.maxVal, RExpr.eval, s13, s12, s11, s10, s9, s8, s7, s6, s5, ImpState.setReg]
              have hma : m + a ≤ L := hn_le
              have hml : (m + a) * L₁ ≤ (L + 1) ^ 2 := by nlinarith only [hma, hL1_le]
              omega)
        let s14 := s13.setReg 11 T_s
        have h12_ass := BImp.Run.assign (dst := 12) (e := .add (.mul (.reg 4) (.reg 5)) (.reg 3))
          (s := s14) (v := oData) (V := V) (M := M_mem)
          (by simp [RExpr.eval, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, ImpState.setReg, oData, n])
          (by simp [RExpr.maxVal, RExpr.eval, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, ImpState.setReg]
              have hma : m + a ≤ L := hn_le
              have hml : L₁ * (m + a) ≤ (L + 1) ^ 2 := by nlinarith only [hma, hL1_le]
              omega)
        let s15 := s14.setReg 12 oData
        obtain ⟨sH, hPushH, hoH, h14H, hregsH, hloH, hhiH⟩ := pushOutList_run_append
          [.reg 5, .reg 4, .reg 10, .reg 11, .reg 12] s15 xs_full.length [] [n, L₁, M_q, T_s, oData] V M_mem
          (by simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, xs_full])
          (by simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, st2, ImpState.setReg])
          (by decide) (by decide)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl | rfl | rfl <;>
                (simp [RExpr.maxVal, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, ImpState.setReg]; omega))
          (by simp [RExpr.eval, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, ImpState.setReg, n])
          (by simp; omega) (by simp; omega) (fun _ h => nomatch h)
        -- Phase 0 loop
        let ph0Pre : ℕ → List ℕ := fun k => (List.range k).flatMap fun j =>
          let i := n - 1 - j
          if m ≤ i then [0, i, 0, 1, i, 0, 0, 0, 0] else [0, i, 0, 0, 0, 0, 0, 0, 0]
        have hph0_len : ∀ k, (ph0Pre k).length = 9 * k := fun k => by
          induction k with
          | zero => simp [ph0Pre]
          | succ k ih =>
              have hstep : ph0Pre (k + 1) = ph0Pre k ++
                  (if m ≤ n - 1 - k then [0, n - 1 - k, 0, 1, n - 1 - k, 0, 0, 0, 0] else [0, n - 1 - k, 0, 0, 0, 0, 0, 0, 0]) := by
                simp [ph0Pre, List.range_succ, List.flatMap_append]
              rw [hstep, List.length_append, ih]; split_ifs <;> simp <;> omega
        let InvP0 : ℕ → ImpState → Prop := fun k sp =>
          sp.out = [] ∧ sp.regs 1 = m ∧ sp.regs 3 = o ∧ sp.regs 4 = L₁ ∧ sp.regs 5 = n ∧ sp.regs 8 = k ∧
          sp.regs 13 = xs_full.length ∧ sp.regs 14 = ([n, L₁, M_q, T_s, oData] ++ ph0Pre k).length ∧
          (∀ j (hj : j < xs_full.length), memRead sp.mem j = xs_full[j]) ∧
          (∀ j (hj : j < ([n, L₁, M_q, T_s, oData] ++ ph0Pre k).length), memRead sp.mem (xs_full.length + j) = ([n, L₁, M_q, T_s, oData] ++ ph0Pre k)[j])
        obtain ⟨sP0, hInvP0, hRunP0⟩ := BImp.Run.forLoop (i := 8) (limReg := 9) (lim := .reg 5)
          (body := bSeq [
            .assign 15 (.sub (.sub (.reg 5) (.const 1)) (.reg 8)),
            .ifNz (.lt (.reg 15) (.reg 1))
              (pushOutList [.const 0, .reg 15, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0])
              (pushOutList [.const 0, .reg 15, .const 0, .const 1, .reg 15, .const 0, .const 0, .const 0, .const 0])
          ])
          (s := sH) (N := n) (K := 120) (V := V) (M := M_mem) InvP0
          (by simp [RExpr.eval, hregsH 5 (by decide), s15, s14, s13, s12, s11, s10, s9, s8, s7, ImpState.setReg, n])
          (by simp [RExpr.maxVal, hregsH 5 (by decide), s15, s14, s13, s12, s11, s10, s9, s8, s7, ImpState.setReg]; omega)
          (by omega)
          (⟨hoH.trans hout,
            by simp [ImpState.setReg, hregsH 1 (by decide), s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3],
            by simp [ImpState.setReg, hregsH 3 (by decide), s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5],
            by simp [ImpState.setReg, hregsH 4 (by decide), s15, s14, s13, s12, s11, s10, s9, s8, s7, s6],
            by simp [ImpState.setReg, hregsH 5 (by decide), s15, s14, s13, s12, s11, s10, s9, s8, s7, n],
            by simp [ImpState.setReg],
            by simp [ImpState.setReg, hregsH 13 (by decide), s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, xs_full],
            by simpa [ImpState.setReg, ph0Pre] using h14H,
            fun j hj => by change memRead sH.mem j = xs_full[j]; rw [hloH j hj]; exact hmem j hj, by simpa [ph0Pre] using hhiH⟩)
          (fun k hk sp hinv => by
            rcases hinv with ⟨hop, h1p, h3p, h4p, h5p, h8p, h13p, h14p, hmip, hmop⟩
            let iv := n - 1 - k
            have h15_run := BImp.Run.assign (dst := 15) (e := .sub (.sub (.reg 5) (.const 1)) (.reg 8))
              (s := sp) (v := iv) (V := V) (M := M_mem) (by simp [RExpr.eval, h5p, h8p, iv])
              (by simp [RExpr.maxVal, RExpr.eval, h5p, h8p]; omega)
            let sp1 := sp.setReg 15 iv
            have hacc_l : ([n, L₁, M_q, T_s, oData] ++ ph0Pre k).length = 5 + 9 * k := by simp [hph0_len]; omega
            by_cases hlt_m : iv < m
            · have hnm : ¬(m ≤ iv) := by omega
              obtain ⟨sp2, hpush, ho2, h14_2, hregs2, hlo2, hhi2⟩ := pushOutList_run_append
                [.const 0, .reg 15, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0]
                sp1 xs_full.length ([n, L₁, M_q, T_s, oData] ++ ph0Pre k) [0, iv, 0, 0, 0, 0, 0, 0, 0] V M_mem
                (by simp [sp1, ImpState.setReg, h13p]) (by simp [sp1, ImpState.setReg, h14p])
                (by decide) (by decide)
                (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [RExpr.maxVal, sp1, ImpState.setReg]; try omega))
                (by simp [RExpr.eval, sp1, ImpState.setReg])
                (by rw [hacc_l]; simp; omega)
                (by rw [hacc_l]; simp; omega) hmop
              have hif := BImp.Run.ifNz_true (c := .lt (.reg 15) (.reg 1))
                (e := pushOutList [.const 0, .reg 15, .const 0, .const 1, .reg 15, .const 0, .const 0, .const 0, .const 0])
                (by simp [RExpr.eval, sp1, ImpState.setReg, h1p, hlt_m])
                (by simp [RExpr.maxVal, sp1, ImpState.setReg, h1p]; omega) hpush
              have happ : [n, L₁, M_q, T_s, oData] ++ ph0Pre (k + 1) = ([n, L₁, M_q, T_s, oData] ++ ph0Pre k) ++ [0, iv, 0, 0, 0, 0, 0, 0, 0] := by
                simp only [ph0Pre, iv, List.range_succ, List.flatMap_append, List.flatMap_singleton, hnm, ↓reduceIte, List.append_assoc]
              refine ⟨sp2, (h15_run.seq (hif.seq (BImp.Run.skip sp2 V M_mem))).mono (by decide) le_rfl le_rfl,
                ho2.trans hop,
                by simp [ImpState.setReg, hregs2 1 (by decide), sp1, h1p],
                by simp [ImpState.setReg, hregs2 3 (by decide), sp1, h3p],
                by simp [ImpState.setReg, hregs2 4 (by decide), sp1, h4p],
                by simp [ImpState.setReg, hregs2 5 (by decide), sp1, h5p],
                by simp [ImpState.setReg],
                by simp [ImpState.setReg, hregs2 13 (by decide), sp1, h13p],
                by simp [ImpState.setReg, h14_2, happ],
                fun j hj => by change memRead sp2.mem j = xs_full[j]; rw [hlo2 j hj]; exact hmip j hj,
                by rw [happ]; exact hhi2⟩
            · have hm_le : m ≤ iv := by omega
              obtain ⟨sp2, hpush, ho2, h14_2, hregs2, hlo2, hhi2⟩ := pushOutList_run_append
                [.const 0, .reg 15, .const 0, .const 1, .reg 15, .const 0, .const 0, .const 0, .const 0]
                sp1 xs_full.length ([n, L₁, M_q, T_s, oData] ++ ph0Pre k) [0, iv, 0, 1, iv, 0, 0, 0, 0] V M_mem
                (by simp [sp1, ImpState.setReg, h13p]) (by simp [sp1, ImpState.setReg, h14p])
                (by decide) (by decide)
                (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [RExpr.maxVal, sp1, ImpState.setReg]; try omega))
                (by simp [RExpr.eval, sp1, ImpState.setReg])
                (by rw [hacc_l]; simp; omega)
                (by rw [hacc_l]; simp; omega) hmop
              have hif := BImp.Run.ifNz_false (c := .lt (.reg 15) (.reg 1))
                (t := pushOutList [.const 0, .reg 15, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0])
                (by simp [RExpr.eval, sp1, ImpState.setReg, h1p, hlt_m])
                (by simp [RExpr.maxVal, sp1, ImpState.setReg, h1p]; omega) hpush
              have happ : [n, L₁, M_q, T_s, oData] ++ ph0Pre (k + 1) = ([n, L₁, M_q, T_s, oData] ++ ph0Pre k) ++ [0, iv, 0, 1, iv, 0, 0, 0, 0] := by
                simp only [ph0Pre, iv, List.range_succ, List.flatMap_append, List.flatMap_singleton, hm_le, ↓reduceIte, List.append_assoc]
              refine ⟨sp2, (h15_run.seq (hif.seq (BImp.Run.skip sp2 V M_mem))).mono (by decide) le_rfl le_rfl,
                ho2.trans hop,
                by simp [ImpState.setReg, hregs2 1 (by decide), sp1, h1p],
                by simp [ImpState.setReg, hregs2 3 (by decide), sp1, h3p],
                by simp [ImpState.setReg, hregs2 4 (by decide), sp1, h4p],
                by simp [ImpState.setReg, hregs2 5 (by decide), sp1, h5p],
                by simp [ImpState.setReg],
                by simp [ImpState.setReg, hregs2 13 (by decide), sp1, h13p],
                by simp [ImpState.setReg, h14_2, happ],
                fun j hj => by change memRead sp2.mem j = xs_full[j]; rw [hlo2 j hj]; exact hmip j hj,
                by rw [happ]; exact hhi2⟩)
        rcases hInvP0 with ⟨hoP0, _, h3P0, h4P0, h5P0, _, h13P0, h14P0, hmiP0, hmoP0⟩
        -- Layers loop
        let layerRec : ℕ → List ℕ := fun r =>
          let tag := rest[5 * r]?.getD 0
          let q0 := rest[5 * r + 1]?.getD 0
          let q1 := rest[5 * r + 2]?.getD 0
          let q2 := rest[5 * r + 3]?.getD 0
          let col := rest[5 * r + 4]?.getD 0
          ((List.range n).flatMap fun i =>
            if i = col then [r, i, 1, 0, 0, tag + 1, r * n + q0, if tag = 0 then 0 else r * n + q1, if tag = 2 then r * n + q2 else 0]
            else [r, i, 1, 0, 0, 0, 0, 0, 0]) ++
          ((List.range n).flatMap fun k =>
            let i := n - 1 - k
            [r, i, 2, 1, (r + 1) * n + i, 0, 0, 0, 0] ++ swapSnakeRecords r i (r * n + i) ((r + 1) * n + i))
        let layersPre : ℕ → List ℕ := fun r => (List.range r).flatMap layerRec
        have hlay_len : ∀ k, (layersPre k).length = 99 * n * k := fun k => by
          have h1 : ∀ r, (layerRec r).length = 99 * n := fun r => by
            have hf : ∀ m', ((List.range m').flatMap fun i =>
                if i = rest[5 * r + 4]?.getD 0 then
                  [r, i, 1, 0, 0, rest[5 * r]?.getD 0 + 1, r * n + rest[5 * r + 1]?.getD 0,
                    if rest[5 * r]?.getD 0 = 0 then 0 else r * n + rest[5 * r + 2]?.getD 0,
                    if rest[5 * r]?.getD 0 = 2 then r * n + rest[5 * r + 3]?.getD 0 else 0]
                else [r, i, 1, 0, 0, 0, 0, 0, 0]).length = 9 * m' := fun m' => by
              induction m' with | zero => simp | succ m' ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; split_ifs <;> simp <;> omega
            have hb : ∀ m', ((List.range m').flatMap fun k =>
                let i := n - 1 - k
                [r, i, 2, 1, (r + 1) * n + i, 0, 0, 0, 0] ++ swapSnakeRecords r i (r * n + i) ((r + 1) * n + i)).length = 90 * m' := fun m' => by
              induction m' with | zero => simp | succ m' ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [swapSnakeRecords]; omega
            dsimp only [layerRec]; rw [List.length_append, hf n, hb n]; omega
          induction k with
          | zero => simp [layersPre]
          | succ k ih => rw [show layersPre (k + 1) = layersPre k ++ layerRec k from by simp [layersPre, List.range_succ, List.flatMap_append], List.length_append, ih, h1 k]; ring
        let acc0 := [n, L₁, M_q, T_s, oData] ++ ph0Pre n
        have hacc0_len : acc0.length = 5 + 9 * n := by simp [acc0, hph0_len]; omega
        let InvL : ℕ → ImpState → Prop := fun r sl =>
          sl.out = [] ∧ sl.regs 3 = o ∧ sl.regs 4 = L₁ ∧ sl.regs 5 = n ∧ sl.regs 6 = r ∧
          sl.regs 13 = xs_full.length ∧ sl.regs 14 = (acc0 ++ layersPre r).length ∧
          (∀ j (hj : j < xs_full.length), memRead sl.mem j = xs_full[j]) ∧
          (∀ j (hj : j < (acc0 ++ layersPre r).length), memRead sl.mem (xs_full.length + j) = (acc0 ++ layersPre r)[j])
        obtain ⟨sLay, hInvL, hRunL⟩ := BImp.Run.forLoop (i := 6) (limReg := 7) (lim := .reg 4)
          (body := real1DToSnakeLayerBody) (s := sP0) (N := L₁) (K := 1500 * (L + 1) + 200) (V := V) (M := M_mem) InvL
          (by simp [RExpr.eval, h4P0]) (by simp [RExpr.maxVal, h4P0]; omega)
          (by omega)
          (⟨hoP0, by simp [ImpState.setReg, h3P0], by simp [ImpState.setReg, h4P0], by simp [ImpState.setReg, h5P0],
            by simp [ImpState.setReg], by simp [ImpState.setReg, h13P0], by simpa [ImpState.setReg, acc0, layersPre] using h14P0,
            hmiP0, by simpa [acc0, layersPre] using hmoP0⟩)
          (fun r hr sl hinv => by
            rcases hinv with ⟨hol, h3l, h4l, h5l, h6l, h13l, h14l, hmil, hmol⟩
            have hacc_bd : (acc0 ++ layersPre r).length + 99 * n ≤ 140 * (L + 1) ^ 2 := by
              rw [List.length_append, hacc0_len, hlay_len]
              have h1 : 99 * n * r + 99 * n = 99 * n * (r + 1) := by ring
              have h2 : n * (r + 1) ≤ L * L := Nat.mul_le_mul hn_le (by omega)
              nlinarith only [h1, h2, hn_le]
            obtain ⟨sl', hrl, hol', h3l', h4l', h5l', h13l', h14l', _, hmil', hmol'⟩ :=
              real1DToSnakeLayerBody_run L V M_mem xs_full rest n L₁ r hxs_len hxs_lt rfl hguard.2.2.2.2.symm
                hn_le hL1_le hr hVM.1 hVM.2 sl (acc0 ++ layersPre r) hacc_bd hol (by rw [h3l]; exact hguard.2.1)
                h4l h5l h6l h13l h14l hmil hmol
            have happ : acc0 ++ layersPre (r + 1) = (acc0 ++ layersPre r) ++ layerRec r := by
              simp only [layersPre, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
            refine ⟨sl', hrl, hol', by simp [ImpState.setReg, h3l', h3l], by simp [ImpState.setReg, h4l'],
              by simp [ImpState.setReg, h5l'], by simp [ImpState.setReg], by simp [ImpState.setReg, h13l'],
              by rw [happ]; change sl'.regs 14 = ((acc0 ++ layersPre r) ++ layerRec r).length; exact h14l',
              hmil', by rw [happ]; exact hmol'⟩)
        rcases hInvL with ⟨hoL, h3L, h4L, _, _, h13L, h14L, hmiL, hmoL⟩
        -- Final pass loop
        let finPre : ℕ → List ℕ := fun k => (List.range k).flatMap fun j => [L₁, j, 12, 0, 0, 0, 0, 0, 0]
        have hfin_len : ∀ k, (finPre k).length = 9 * k := fun k => by
          induction k with | zero => simp [finPre] | succ k ih => rw [show finPre (k + 1) = finPre k ++ [L₁, k, 12, 0, 0, 0, 0, 0, 0] from by simp [finPre, List.range_succ, List.flatMap_append], List.length_append, ih]; simp; omega
        let acc1 := acc0 ++ layersPre L₁
        have hacc1_len : acc1.length = 5 + 9 * n + 99 * n * L₁ := by simp [acc1, hacc0_len, hlay_len]
        let InvFin : ℕ → ImpState → Prop := fun k sf =>
          sf.out = [] ∧ sf.regs 4 = L₁ ∧ sf.regs 8 = k ∧ sf.regs 13 = xs_full.length ∧
          sf.regs 14 = (acc1 ++ finPre k).length ∧
          (∀ j (hj : j < (acc1 ++ finPre k).length), memRead sf.mem (xs_full.length + j) = (acc1 ++ finPre k)[j])
        obtain ⟨sFin, hInvFin, hRunFin⟩ := BImp.Run.forLoop (i := 8) (limReg := 9) (lim := .add (.reg 3) (.const 1))
          (body := pushOutList [.reg 4, .reg 8, .const 12, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0])
          (s := sLay) (N := o + 1) (K := 100) (V := V) (M := M_mem) InvFin
          (by simp [RExpr.eval, h3L]) (by simp [RExpr.maxVal, RExpr.eval, h3L]; omega)
          (by omega)
          (⟨hoL, by simp [ImpState.setReg, h4L], by simp [ImpState.setReg], by simp [ImpState.setReg, h13L],
            by simp only [ImpState.setReg, Function.update_of_ne (by decide : (14 : Fin 16) ≠ 8),
              Function.update_of_ne (by decide : (14 : Fin 16) ≠ 9), finPre, List.range_zero,
              List.flatMap_nil, List.append_nil]; exact h14L,
            by simp only [finPre, List.range_zero, List.flatMap_nil, List.append_nil]; exact hmoL⟩)
          (fun k hk sf hinv => by
            rcases hinv with ⟨hof, h4f, h8f, h13f, h14f, hmof⟩
            have hcur : (acc1 ++ finPre k).length = 5 + 9 * n + 99 * n * L₁ + 9 * k := by rw [List.length_append, hacc1_len, hfin_len]
            have hfit : xs_full.length + (acc1 ++ finPre k).length + 9 ≤ 200 * (L + 1) ^ 2 + 100 := by
              have h1 : n * L₁ ≤ L * L := Nat.mul_le_mul hn_le hL1_le
              nlinarith only [hcur, hxsf_len, hn_le, ho_le, hk, h1]
            obtain ⟨sf1, hp, ho1, h14_1, hregs1, _, hhi1⟩ := pushOutList_run_append
              [.reg 4, .reg 8, .const 12, .const 0, .const 0, .const 0, .const 0, .const 0, .const 0] sf xs_full.length
              (acc1 ++ finPre k) [L₁, k, 12, 0, 0, 0, 0, 0, 0] V M_mem h13f h14f (by decide) (by decide)
              (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [RExpr.maxVal, h4f, h8f]; try omega))
              (by simp [RExpr.eval, h4f, h8f]) (by simp only [List.length_cons, List.length_nil]; omega)
              (by simp only [List.length_cons, List.length_nil]; omega) hmof
            have happ : acc1 ++ finPre (k + 1) = (acc1 ++ finPre k) ++ [L₁, k, 12, 0, 0, 0, 0, 0, 0] := by
              simp only [finPre, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
            refine ⟨sf1, hp.mono (by decide) le_rfl le_rfl, ho1.trans hof,
              by simp [ImpState.setReg, hregs1 4 (by decide), h4f], by simp [ImpState.setReg],
              by simp [ImpState.setReg, hregs1 13 (by decide), h13f], by simp [ImpState.setReg, h14_1, happ],
              by rw [happ]; exact hhi1⟩)
        rcases hInvFin with ⟨hoFin, _, _, h13Fin, h14Fin, hmoFin⟩
        have hbody := h10_ass.seq (h11_ass.seq (h12_ass.seq (hPushH.seq (hRunP0.seq (hRunL.seq (hRunFin.seq (BImp.Run.skip sFin V M_mem)))))))
        have hif_g := BImp.Run.ifNz_true (c := .reg 15) (e := .skip) (by simp [RExpr.eval, s12, ImpState.setReg, hg5_1])
          (by simp [RExpr.maxVal, s12, ImpState.setReg, hg5_1]; omega) hbody
        have hif_4 := BImp.Run.ifNz_true (c := .lt (.const 3) (.reg 0)) (e := .skip)
          (by simp [RExpr.eval, st2, st1, ImpState.setReg, hr0]; try omega)
          (by simp [RExpr.maxVal, st2, st1, ImpState.setReg, hr0]; try omega)
          (wrapPref (hif_g.seq (BImp.Run.skip sFin V M_mem)))
        have hout_eq : real1DFlatToSnakeFlat xs_full = acc1 ++ finPre (o + 1) := by
          dsimp only [real1DFlatToSnakeFlat, xs_full]
          rw [if_pos hguard]
          try simp only [acc1, acc0, ph0Pre, layersPre, layerRec, finPre, n, M_q, T_s, oData, List.append_assoc]
        have hout_len : (real1DFlatToSnakeFlat xs_full).length = 5 + 9 * n + 99 * n * L₁ + 9 * (o + 1) := by
          rw [hout_eq, List.length_append, hacc1_len, hfin_len]
        have hout_bd : xs_full.length + (real1DFlatToSnakeFlat xs_full).length ≤ 200 * (L + 1) ^ 2 + 100 := by
          have h1 : n * L₁ ≤ L * L := Nat.mul_le_mul hn_le hL1_le
          nlinarith only [hout_len, hxsf_len, hn_le, ho_le, h1]
        refine ⟨sFin, (h13.seq (h14.seq (hif_4.seq (BImp.Run.skip sFin V M_mem)))).mono ?_ le_rfl le_rfl,
          hoFin, by change sFin.regs 14 = (real1DFlatToSnakeFlat xs_full).length; rw [hout_eq]; exact h14Fin,
          by change sFin.regs 13 + (real1DFlatToSnakeFlat xs_full).length ≤ V; rw [h13Fin]; omega,
          by change sFin.regs 13 + (real1DFlatToSnakeFlat xs_full).length ≤ M_mem; rw [h13Fin]; omega,
          by change (real1DFlatToSnakeFlat xs_full).length ≤ pSteps.eval L
             simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
               Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]; nlinarith only [hout_bd],
          fun j hj => by change memRead sFin.mem (sFin.regs 13 + j) = (real1DFlatToSnakeFlat xs_full)[j]
                         change j < (real1DFlatToSnakeFlat xs_full).length at hj
                         rw [h13Fin]; simp only [hout_eq] at hj ⊢; exact hmoFin j hj⟩
        simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, RExpr.steps]
        have h1 : L₁ * (1500 * (L + 1) + 200 + 8) ≤ L * (1500 * (L + 1) + 208) :=
          Nat.mul_le_mul hL1_le le_rfl
        nlinarith only [hn_le, ho_le, h1]
      · have hg5_0 : g5 = 0 := by
          dsimp only [g5, g4, g3, g2, g1]
          by_cases h1 : 0 < m + a <;> by_cases h2 : o < m + a <;> by_cases h3 : 1 ≤ L₁ <;>
            by_cases h4 : m + a ≤ xs_full.length <;> by_cases h5 : 4 + 5 * L₁ = xs_full.length
          · exact absurd ⟨h1, h2, h3, h4, h5⟩ hguard
          all_goals (have : (0 < L₁) ∨ ¬(0 < L₁) := by omega
                     have : (m + a < xs_full.length + 1) ∨ ¬(m + a < xs_full.length + 1) := by omega
                     simp_all)
        have hfnil : real1DFlatToSnakeFlat xs_full = [] := by
          dsimp only [real1DFlatToSnakeFlat, xs_full]
          rw [if_neg hguard]
        have hrun_fail : real1DToSnakeBImp.Run st s12 _ V M_mem :=
          h13.seq (h14.seq ((BImp.Run.ifNz_true (c := .lt (.const 3) (.reg 0)) (e := .skip)
            (by simp [RExpr.eval, st2, st1, ImpState.setReg, hr0]; try omega)
            (by simp [RExpr.maxVal, st2, st1, ImpState.setReg, hr0]; try omega)
            (wrapPref ((BImp.Run.ifNz_false (c := .reg 15) (by simp [RExpr.eval, s12, ImpState.setReg, hg5_0])
              (by simp [RExpr.maxVal, s12, ImpState.setReg, hg5_0]) (BImp.Run.skip s12 V M_mem)).seq (BImp.Run.skip s12 V M_mem)))).seq (BImp.Run.skip s12 V M_mem)))
        refine ⟨s12, hrun_fail.mono ?_ le_rfl le_rfl,
          hout, by change s12.regs 14 = (real1DFlatToSnakeFlat xs_full).length; simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, st2, ImpState.setReg, hfnil],
          by change s12.regs 13 + (real1DFlatToSnakeFlat xs_full).length ≤ V; simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, hfnil]; omega,
          by change s12.regs 13 + (real1DFlatToSnakeFlat xs_full).length ≤ M_mem; simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, hfnil]; omega,
          by change (real1DFlatToSnakeFlat xs_full).length ≤ pSteps.eval L; simp [hfnil],
          fun _ h => by change _ < (real1DFlatToSnakeFlat xs_full).length at h; simp [hfnil] at h⟩
        simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, RExpr.steps]; nlinarith only

/-! #### 3D.4: `snakeFlatToPauli6Int_polyTimeComputable` & `stage01Code_uniform` -/

/-- Emit a single 14-nat `pauliTermIntToNats` record for `(coeffE, ops)` via `pushOutList`. -/
def emitPauliTerm14 (coeffE : RExpr) (ops : List (RExpr × ℕ)) : BImp :=
  let getQ (i : ℕ) : RExpr := match ops[i]? with | some (q, _) => q | none => .const 0
  let getB (i : ℕ) : RExpr := match ops[i]? with | some (_, b) => .const b | none => .const 0
  pushOutList [
    coeffE, .const ops.length,
    getQ 0, getB 0, getQ 1, getB 1, getQ 2, getB 2,
    getQ 3, getB 3, getQ 4, getB 4, getQ 5, getB 5
  ]

lemma emitPauliTerm14_ok (coeffE : RExpr) (ops : List (RExpr × ℕ))
    (hc : coeffE.depth ≤ 7) (ho : ∀ p ∈ ops, p.1.depth ≤ 7) :
    (emitPauliTerm14 coeffE ops).ok = true := by
  refine pushOutList_ok _ (fun e he => ?_)
  have hgetQ : ∀ i : ℕ, (match ops[i]? with | some (q, _) => q | none => RExpr.const 0).depth ≤ 7 := fun i => by
    cases h : ops[i]? with
    | none => simp [RExpr.depth]
    | some p => rcases p with ⟨q, b⟩; exact ho (q, b) (List.mem_of_getElem? h)
  have hgetB : ∀ i : ℕ, (match ops[i]? with | some (_, b) => RExpr.const b | none => RExpr.const 0).depth ≤ 7 := fun i => by
    cases h : ops[i]? with
    | none => simp [RExpr.depth]
    | some p => rcases p with ⟨q, b⟩; simp [RExpr.depth]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact hc | exact hgetQ _ | exact hgetB _ | simp [RExpr.depth]

lemma emitPauliTerm14_writesReg (coeffE : RExpr) (ops : List (RExpr × ℕ)) (r : Fin 16) (hr : r ≠ 14) :
    (emitPauliTerm14 coeffE ops).writesReg r = false :=
  pushOutList_writesReg _ r hr

lemma emitPauliTerm14_run (coeffE : RExpr) (ops : List (RExpr × ℕ))
    (s : ImpState) (base : ℕ) (acc : List ℕ) (t : PauliXZTermInt) (V M : ℕ)
    (hr13 : s.regs 13 = base) (hr14 : s.regs 14 = acc.length)
    (hc14 : coeffE.noReg 14 = true) (hcnl : coeffE.noLoad = true) (hcst : coeffE.steps ≤ 5)
    (ho14 : ∀ p ∈ ops, p.1.noReg 14 = true) (honl : ∀ p ∈ ops, p.1.noLoad = true) (host : ∀ p ∈ ops, p.1.steps ≤ 5)
    (hcV : coeffE.maxVal s.regs s.mem ≤ V) (hoV : ∀ p ∈ ops, p.1.maxVal s.regs s.mem ≤ V)
    (h14V : ops.length ≤ V) (h1V : 1 ≤ V)
    (hc_eq : coeffE.eval s.regs s.mem = encZ t.coeff)
    (ho_eq : ops.map (fun p => (p.1.eval s.regs s.mem, decide (p.2 = 1))) = t.ops)
    (ho_b01 : ∀ p ∈ ops, p.2 = 0 ∨ p.2 = 1)
    (hblV : base + acc.length + 14 ≤ V) (hblM : base + acc.length + 14 ≤ M)
    (hmo : ∀ j (hj : j < acc.length), memRead s.mem (base + j) = acc[j]) :
    ∃ s' : ImpState,
      (emitPauliTerm14 coeffE ops).Run s s' 200 V M ∧
      s'.out = s.out ∧
      s'.regs 14 = (acc ++ pauliTermIntToNats t).length ∧
      (∀ r, r ≠ 14 → s'.regs r = s.regs r) ∧
      (∀ j, j < base → memRead s'.mem j = memRead s.mem j) ∧
      (∀ j (hj : j < (acc ++ pauliTermIntToNats t).length), memRead s'.mem (base + j) = (acc ++ pauliTermIntToNats t)[j]) := by
  have hgetQ_eval : ∀ i : ℕ, (match ops[i]? with | some (q, _) => q | none => RExpr.const 0).eval s.regs s.mem =
      match t.ops[i]? with | some (q, _) => q | none => 0 := fun i => by
    rw [← ho_eq, List.getElem?_map]
    cases h : ops[i]? with
    | none => simp [RExpr.eval]
    | some p => rcases p with ⟨q, b⟩; simp
  have hgetB_eval : ∀ i : ℕ, (match ops[i]? with | some (_, b) => RExpr.const b | none => RExpr.const 0).eval s.regs s.mem =
      match t.ops[i]? with | some (_, true) => 1 | _ => 0 := fun i => by
    rw [← ho_eq, List.getElem?_map]
    cases h : ops[i]? with
    | none => simp [RExpr.eval]
    | some p =>
        rcases p with ⟨q, b⟩
        rcases ho_b01 (q, b) (List.mem_of_getElem? h) with h0 | h0 <;> (dsimp only at h0; subst h0; simp [RExpr.eval])
  have hgetQ_prop : ∀ i : ℕ,
      (match ops[i]? with | some (q, _) => q | none => RExpr.const 0).noReg 14 = true ∧
      (match ops[i]? with | some (q, _) => q | none => RExpr.const 0).noLoad = true ∧
      (match ops[i]? with | some (q, _) => q | none => RExpr.const 0).steps ≤ 5 ∧
      (match ops[i]? with | some (q, _) => q | none => RExpr.const 0).maxVal s.regs s.mem ≤ V := fun i => by
    cases h : ops[i]? with
    | none => exact ⟨rfl, rfl, by simp [RExpr.steps], by simp [RExpr.maxVal]⟩
    | some p =>
        rcases p with ⟨q, b⟩
        exact ⟨ho14 (q, b) (List.mem_of_getElem? h), honl (q, b) (List.mem_of_getElem? h),
          host (q, b) (List.mem_of_getElem? h), hoV (q, b) (List.mem_of_getElem? h)⟩
  have hgetB_prop : ∀ i : ℕ,
      (match ops[i]? with | some (_, b) => RExpr.const b | none => RExpr.const 0).noReg 14 = true ∧
      (match ops[i]? with | some (_, b) => RExpr.const b | none => RExpr.const 0).noLoad = true ∧
      (match ops[i]? with | some (_, b) => RExpr.const b | none => RExpr.const 0).steps ≤ 5 ∧
      (match ops[i]? with | some (_, b) => RExpr.const b | none => RExpr.const 0).maxVal s.regs s.mem ≤ V := fun i => by
    cases h : ops[i]? with
    | none => exact ⟨rfl, rfl, by simp [RExpr.steps], by simp [RExpr.maxVal]⟩
    | some p =>
        rcases ho_b01 p (List.mem_of_getElem? h) with h0 | h1
        · exact ⟨rfl, rfl, by simp [RExpr.steps], by simp [RExpr.maxVal, h0]⟩
        · exact ⟨rfl, rfl, by simp [RExpr.steps], by simp [RExpr.maxVal, h1]; omega⟩
  let getQ (i : ℕ) : RExpr := match ops[i]? with | some (q, _) => q | none => .const 0
  let getB (i : ℕ) : RExpr := match ops[i]? with | some (_, b) => .const b | none => .const 0
  let es14 : List RExpr := [
    coeffE, .const ops.length,
    getQ 0, getB 0, getQ 1, getB 1, getQ 2, getB 2,
    getQ 3, getB 3, getQ 4, getB 4, getQ 5, getB 5
  ]
  obtain ⟨s', hrun, ho, h14', hregs, hlo, hhi⟩ := pushOutList_run_append es14 s base acc (pauliTermIntToNats t) V M
    hr13 hr14
    (fun e he => by
      simp only [es14, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact hc14 | rfl | exact (hgetQ_prop _).1 | exact (hgetB_prop _).1)
    (fun e he => by
      simp only [es14, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact hcnl | rfl | exact (hgetQ_prop _).2.1 | exact (hgetB_prop _).2.1)
    (fun e he => by
      simp only [es14, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact hcV | exact h14V | exact (hgetQ_prop _).2.2.2 | exact (hgetB_prop _).2.2.2)
    (by
      have hlen_eq : ops.length = t.ops.length := by rw [← ho_eq, List.length_map]
      simp only [es14, getQ, getB, pauliTermIntToNats, List.map_cons, List.map_nil, hc_eq, hlen_eq, hgetQ_eval, hgetB_eval, RExpr.eval])
    (by simpa [es14] using hblV) (by simpa [es14] using hblM) hmo
  refine ⟨s', hrun.mono ?_ le_rfl le_rfl, ho, h14', hregs, hlo, hhi⟩
  simp only [es14, getQ, getB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, RExpr.steps]
  have hq0 := (hgetQ_prop 0).2.2.1; have hq1 := (hgetQ_prop 1).2.2.1; have hq2 := (hgetQ_prop 2).2.2.1
  have hq3 := (hgetQ_prop 3).2.2.1; have hq4 := (hgetQ_prop 4).2.2.1; have hq5 := (hgetQ_prop 5).2.2.1
  have hb0 := (hgetB_prop 0).2.2.1; have hb1 := (hgetB_prop 1).2.2.1; have hb2 := (hgetB_prop 2).2.2.1
  have hb3 := (hgetB_prop 3).2.2.1; have hb4 := (hgetB_prop 4).2.2.1; have hb5 := (hgetB_prop 5).2.2.1
  omega

/-- Encoded signed multiple of register `r` (`isNeg = false ↦ 2 * k * reg r`, `true ↦ 2 * k * reg r + 1`). -/
def encCoeffExpr (k : ℕ) (isNeg : Bool) (r : Fin 16) : RExpr :=
  if isNeg then .add (.mul (.const (2 * k)) (.reg r)) (.const 1) else .mul (.const (2 * k)) (.reg r)

/-- Emit one scaled/sign-flipped/clock-prefixed copy of `snakePropStepPauliInt`'s `base` list!
    Assumes `r1 = P_0 * W`, `r2 = a_2 * W`, `r3 = M`, `r9 = t`, `r15 = gTag`, `r8 = q0`, `r11 = q1`, `r12 = q2`. -/
def emitPropBaseBImp (div : ℕ) (flipSign : Bool) (pref : List (RExpr × ℕ)) : BImp :=
  let clkX : RExpr × ℕ := (.add (.reg 3) (.reg 9), 1)
  let cP (k : ℕ) (neg : Bool) : RExpr := encCoeffExpr (k / div) (if neg then !flipSign else flipSign) 1
  let cA (k : ℕ) (neg : Bool) : RExpr := encCoeffExpr (k / div) (if neg then !flipSign else flipSign) 2
  bSeq [
    emitPauliTerm14 (cP 16 false) pref,
    .ifNz (.eq (.reg 15) (.const 0))
      (emitPauliTerm14 (cP 16 true) (pref ++ [clkX]))
      (.ifNz (.eq (.reg 15) (.const 1))
        (bSeq [
          emitPauliTerm14 (cA 16 true) (pref ++ [clkX, (.reg 8, 1)]),
          emitPauliTerm14 (cA 16 true) (pref ++ [clkX, (.reg 8, 0)])
        ])
        (.ifNz (.eq (.reg 15) (.const 2))
          (bSeq [
            emitPauliTerm14 (cP 8 true) (pref ++ [clkX]),
            emitPauliTerm14 (cP 8 true) (pref ++ [clkX, (.reg 8, 0)]),
            emitPauliTerm14 (cP 8 true) (pref ++ [clkX, (.reg 11, 0)]),
            emitPauliTerm14 (cP 8 false) (pref ++ [clkX, (.reg 8, 0), (.reg 11, 0)])
          ])
          (bSeq [
            emitPauliTerm14 (cP 12 true) (pref ++ [clkX]),
            emitPauliTerm14 (cP 4 true) (pref ++ [clkX, (.reg 8, 0)]),
            emitPauliTerm14 (cP 4 true) (pref ++ [clkX, (.reg 11, 0)]),
            emitPauliTerm14 (cP 4 true) (pref ++ [clkX, (.reg 12, 0)]),
            emitPauliTerm14 (cP 4 false) (pref ++ [clkX, (.reg 8, 0), (.reg 11, 0)]),
            emitPauliTerm14 (cP 4 false) (pref ++ [clkX, (.reg 8, 0), (.reg 12, 0)]),
            emitPauliTerm14 (cP 4 false) (pref ++ [clkX, (.reg 11, 0), (.reg 12, 0)]),
            emitPauliTerm14 (cP 4 true) (pref ++ [clkX, (.reg 8, 0), (.reg 11, 0), (.reg 12, 0)])
          ])))
  ]

def snakePropLoopBody : BImp :=
  let qPrev : RExpr × ℕ := (.sub (.add (.reg 3) (.reg 9)) (.const 1), 0)
  let qNext : RExpr × ℕ := (.add (.add (.reg 3) (.reg 9)) (.const 1), 0)
  bSeq [
    .assign 15 (.load (.add (.const 10) (.mul (.const 9) (.reg 9)))),
    .assign 8 (.load (.add (.const 11) (.mul (.const 9) (.reg 9)))),
    .assign 11 (.load (.add (.const 12) (.mul (.const 9) (.reg 9)))),
    .assign 12 (.load (.add (.const 13) (.mul (.const 9) (.reg 9)))),
    .ifNz (.eq (.reg 9) (.const 0))
      (.ifNz (.lt (.add (.reg 9) (.const 1)) (.reg 4))
        (bSeq [emitPropBaseBImp 2 false [], emitPropBaseBImp 2 false [qNext]])
        (emitPropBaseBImp 1 false []))
      (.ifNz (.lt (.add (.reg 9) (.const 1)) (.reg 4))
        (bSeq [
          emitPropBaseBImp 4 false [],
          emitPropBaseBImp 4 true [qPrev],
          emitPropBaseBImp 4 false [qNext],
          emitPropBaseBImp 4 true [qNext, qPrev]
        ])
        (bSeq [
          emitPropBaseBImp 2 false [],
          emitPropBaseBImp 2 true [qPrev]
        ]))
  ]

def snakeJitLoopBody : BImp :=
  bSeq [
    .assign 11 (.load (.add (.const 8) (.mul (.const 9) (.reg 9)))),
    .assign 12 (.load (.add (.const 9) (.mul (.const 9) (.reg 9)))),
    .ifNz (.eq (.reg 11) (.const 1))
      (.ifNz (.eq (.reg 9) (.const 0))
        (bSeq [
          .assign 1 (.mul (.const 8) (.reg 6)),
          .assign 2 (.add (.reg 1) (.const 1)),
          emitPauliTerm14 (.reg 1) [],
          emitPauliTerm14 (.reg 2) [(.reg 12, 0)],
          emitPauliTerm14 (.reg 1) [(.reg 3, 0)],
          emitPauliTerm14 (.reg 2) [(.reg 3, 0), (.reg 12, 0)]
        ])
        (bSeq [
          .assign 1 (.mul (.const 4) (.reg 6)),
          .assign 2 (.add (.reg 1) (.const 1)),
          .assign 8 (.sub (.add (.reg 3) (.reg 9)) (.const 1)),
          .assign 15 (.add (.reg 3) (.reg 9)),
          emitPauliTerm14 (.reg 1) [],
          emitPauliTerm14 (.reg 2) [(.reg 12, 0)],
          emitPauliTerm14 (.reg 2) [(.reg 8, 0)],
          emitPauliTerm14 (.reg 1) [(.reg 8, 0), (.reg 12, 0)],
          emitPauliTerm14 (.reg 1) [(.reg 15, 0)],
          emitPauliTerm14 (.reg 2) [(.reg 15, 0), (.reg 12, 0)],
          emitPauliTerm14 (.reg 2) [(.reg 15, 0), (.reg 8, 0)],
          emitPauliTerm14 (.reg 1) [(.reg 15, 0), (.reg 8, 0), (.reg 12, 0)]
        ]))
      .skip
  ]

def snakeToPauli6IntBImp (R_tot : ℕ) : BImp :=
  bSeq [
    .assign 13 (.reg 0),
    .assign 14 (.const 0),
    .ifNz (.lt (.const 4) (.reg 0))
      (bSeq [
        .assign 1 (.load (.const 0)),
        .assign 2 (.load (.const 1)),
        .assign 3 (.load (.const 2)),
        .assign 4 (.load (.const 3)),
        .assign 5 (.load (.const 4)),
        .assign 15 (.lt (.const 0) (.reg 1)),
        .assign 15 (.mul (.reg 15) (.lt (.const 0) (.reg 2))),
        .assign 15 (.mul (.reg 15) (.eq (.reg 3) (.mul (.reg 1) (.add (.reg 2) (.const 1))))),
        .assign 15 (.mul (.reg 15) (.lt (.reg 3) (.add (.reg 4) (.const 1)))),
        .assign 15 (.mul (.reg 15) (.lt (.const 0) (.reg 4))),
        .assign 15 (.mul (.reg 15) (.lt (.reg 5) (.reg 3))),
        .assign 15 (.mul (.reg 15) (.eq (.add (.const 5) (.mul (.const 9) (.reg 4))) (.reg 0))),
        .ifNz (.reg 15)
          (bSeq [
            -- Compute `P_0 = 144000 * R_tot * (T_s + 1)^4` into `r6`, `a_2` into `r7`, `Δ_q` into `r8`
            .assign 11 (.add (.reg 4) (.const 1)),
            .assign 11 (.mul (.reg 11) (.reg 11)),
            .assign 6 (.mul (.const (144000 * R_tot)) (.mul (.reg 11) (.reg 11))),
            .assign 12 (.div (.mul (.reg 6) (.reg 6)) (.const 2)),
            .sqrt 12 7 8 15,
            .assign 12 (.mul (.const 16) (.mul (.reg 6) (.add (.mul (.const 6) (.mul (.reg 11) (.add (.reg 4) (.const 1)))) (.const 2)))),
            .assign 8 (.add (.add (.mul (.const 36) (.mul (.reg 12) (.reg 12))) (.mul (.const 10) (.reg 12))) (.const 2)),
            -- Header `[M + T_s, 0, encZ alpha1, encZ beta1]`
            .assign 12 (.mul (.const (34000 * R_tot)) (.mul (.reg 11) (.add (.reg 4) (.const 1)))),
            .assign 15 (.mul (.const (382000 * R_tot)) (.mul (.reg 11) (.add (.reg 4) (.const 1)))),
            pushOutList [.add (.reg 3) (.reg 4), .const 0, .reg 12, .reg 15],
            -- `dataSites` (`q = 0..M-1`)
            .forLoop 9 10 (.reg 3)
              (pushOutList [.mul (.const 8) (.mod (.reg 9) (.reg 1)), .mul (.const 8) (.div (.reg 9) (.reg 1))]),
            -- `clockSites` (`k = 0..T_s-1`)
            .forLoop 9 10 (.reg 4)
              (bSeq [
                .assign 11 (.load (.add (.const 5) (.mul (.const 9) (.reg 9)))),
                .assign 12 (.load (.add (.const 6) (.mul (.const 9) (.reg 9)))),
                .assign 15 (.load (.add (.const 7) (.mul (.const 9) (.reg 9)))),
                .assign 12 (.mul (.const 2) (.add (.mul (.const 4) (.reg 12)) (.mod (.add (.reg 15) (.const 1)) (.const 4)))),
                .assign 11 (.mul (.const 2) (.add (.mul (.const 4) (.reg 11)) (.div (.add (.reg 15) (.const 1)) (.const 4)))),
                pushOutList [.reg 12, .reg 11]
              ]),
            -- `hClk` (`k = 0..T_s-2`)
            .assign 15 (.mul (.const 2) (.reg 8)),
            .assign 2 (.add (.reg 15) (.const 1)),
            .forLoop 9 10 (.sub (.reg 4) (.const 1))
              (bSeq [
                .assign 11 (.add (.reg 3) (.reg 9)),
                .assign 12 (.add (.reg 11) (.const 1)),
                emitPauliTerm14 (.reg 15) [],
                emitPauliTerm14 (.reg 15) [(.reg 11, 0)],
                emitPauliTerm14 (.reg 2) [(.reg 12, 0)],
                emitPauliTerm14 (.reg 2) [(.reg 11, 0), (.reg 12, 0)]
              ]),
            -- `hJit` (`s = 0..T_s-1`)
            .forLoop 9 10 (.reg 4) snakeJitLoopBody,
            -- `hProp` (`t = 0..T_s-1`) with `r1 = P_0 * W`, `r2 = a_2 * W`
            .assign 5 (.mul (.add (.reg 4) (.const 1)) (.add (.reg 4) (.const 1))),
            .assign 1 (.mul (.reg 6) (.reg 5)),
            .assign 2 (.mul (.reg 7) (.reg 5)),
            .forLoop 9 10 (.reg 4) snakePropLoopBody,
            -- `hOut`
            .assign 1 (.load (.const 4)),
            .assign 2 (.sub (.add (.reg 3) (.reg 4)) (.const 1)),
            .assign 11 (.mul (.const 8) (.reg 6)),
            .assign 12 (.add (.reg 11) (.const 1)),
            emitPauliTerm14 (.reg 11) [],
            emitPauliTerm14 (.reg 12) [(.reg 2, 0)],
            emitPauliTerm14 (.reg 12) [(.reg 1, 0)],
            emitPauliTerm14 (.reg 11) [(.reg 2, 0), (.reg 1, 0)],
            -- Patch `termCount = (r14 - (4 + 2*(M + T_s))) / 14`
            .store (.add (.reg 13) (.const 1))
              (.div (.sub (.reg 14) (.add (.const 4) (.mul (.const 2) (.add (.reg 3) (.reg 4))))) (.const 14))
          ])
          .skip
      ])
      .skip
  ]

lemma snakeToPauli6IntBImp_ok (R_tot : ℕ) : (snakeToPauli6IntBImp R_tot).ok = true := by
  have h1 : ∀ (div : ℕ) (fs : Bool) (pref : List (RExpr × ℕ)),
      (∀ p ∈ pref, p.1.depth ≤ 7) → (emitPropBaseBImp div fs pref).ok = true := by
    intro div fs pref hp
    have hc : ∀ k b r, (encCoeffExpr k b r).depth ≤ 7 := fun k b r => by cases b <;> simp [encCoeffExpr, RExpr.depth]
    have hclk : ∀ p ∈ [((RExpr.add (.reg 3) (.reg 9)), 1)], p.1.depth ≤ 7 := by simp [RExpr.depth]
    have hall : ∀ l : List (RExpr × ℕ), (∀ p ∈ l, p.1.depth ≤ 7) →
        ∀ p ∈ pref ++ l, p.1.depth ≤ 7 := fun l hl p hmem => by
      rcases List.mem_append.mp hmem with h | h; exact hp p h; exact hl p h
    simp only [emitPropBaseBImp, bSeq, BImp.ok, RExpr.depth, Bool.and_eq_true, decide_eq_true_eq, true_and, and_true]
    repeat (first | constructor | exact emitPauliTerm14_ok _ _ (hc _ _ _) hp | exact emitPauliTerm14_ok _ _ (hc _ _ _) (hall _ (by simp [RExpr.depth])) | omega | decide)
  have hwr : ∀ (div : ℕ) (fs : Bool) (pref : List (RExpr × ℕ)) (r : Fin 16), r ≠ 14 →
      (emitPropBaseBImp div fs pref).writesReg r = false := by
    intro div fs pref r hr
    simp only [emitPropBaseBImp, bSeq, BImp.writesReg, emitPauliTerm14_writesReg _ _ r hr, Bool.or_false]
  have hprop_ok : snakePropLoopBody.ok = true := by
    simp only [snakePropLoopBody, bSeq, BImp.ok, RExpr.depth, Bool.and_eq_true, decide_eq_true_eq, true_and, and_true]
    repeat (first | constructor | exact h1 _ _ _ (by simp [RExpr.depth]) | omega | decide)
  have hprop_wr : ∀ r : Fin 16, r = 9 ∨ r = 10 → snakePropLoopBody.writesReg r = false := by
    intro r hr
    have hr14 : r ≠ 14 := by rcases hr with rfl | rfl <;> decide
    have hr15 : (15 == r) = false := by rcases hr with rfl | rfl <;> decide
    have hr8 : (8 == r) = false := by rcases hr with rfl | rfl <;> decide
    have hr11 : (11 == r) = false := by rcases hr with rfl | rfl <;> decide
    have hr12 : (12 == r) = false := by rcases hr with rfl | rfl <;> decide
    simp only [snakePropLoopBody, bSeq, BImp.writesReg, hr15, hr8, hr11, hr12, hwr _ _ _ r hr14, Bool.or_false]
  have hjit_ok : snakeJitLoopBody.ok = true := by decide
  have hjit_wr9 : snakeJitLoopBody.writesReg 9 = false := by decide
  have hjit_wr10 : snakeJitLoopBody.writesReg 10 = false := by decide
  simp [snakeToPauli6IntBImp, bSeq, BImp.ok, BImp.writesReg, pushOutList, pushOut, emitPauliTerm14,
    RExpr.depth, hprop_ok, hprop_wr 9 (Or.inl rfl), hprop_wr 10 (Or.inr rfl), hjit_ok, hjit_wr9, hjit_wr10]

set_option maxHeartbeats 400000 in
lemma emitPropBaseBImp_run (div : ℕ) (hdiv : div = 1 ∨ div = 2 ∨ div = 4) (flipSign : Bool)
    (pref : List (RExpr × ℕ)) (prefVal : List (ℕ × Bool))
    (hp_len : pref.length ≤ 2)
    (hp14 : ∀ p ∈ pref, p.1.noReg 14 = true) (hpnl : ∀ p ∈ pref, p.1.noLoad = true)
    (hpst : ∀ p ∈ pref, p.1.steps ≤ 5) (hpb01 : ∀ p ∈ pref, p.2 = 0 ∨ p.2 = 1)
    (s : ImpState) (base P0 a2 M_q T_s t gTag q0 q1 q2 : ℕ) (acc : List ℕ) (V M_mem : ℕ)
    (hP0_pos : 0 < P0) (ha2_pos : 0 < a2)
    (hr1 : s.regs 1 = P0 * (T_s + 1) ^ 2) (hr2 : s.regs 2 = a2 * (T_s + 1) ^ 2)
    (hr3 : s.regs 3 = M_q) (hr8 : s.regs 8 = q0) (hr9 : s.regs 9 = t)
    (hr11 : s.regs 11 = q1) (hr12 : s.regs 12 = q2) (hr13 : s.regs 13 = base)
    (hr14 : s.regs 14 = acc.length) (hr15 : s.regs 15 = gTag)
    (hpV : ∀ p ∈ pref, p.1.maxVal s.regs s.mem ≤ V)
    (hp_eq : pref.map (fun p => (p.1.eval s.regs s.mem, decide (p.2 = 1))) = prefVal)
    (hVal : 32 * P0 * (T_s + 1) ^ 2 + 32 * a2 * (T_s + 1) ^ 2 + M_q + t + gTag + q0 + q1 + q2 + 20 ≤ V)
    (hblV : base + acc.length + 126 ≤ V) (hblM : base + acc.length + 126 ≤ M_mem)
    (hmo : ∀ j (hj : j < acc.length), memRead s.mem (base + j) = acc[j]) :
    let W : ℤ := ((T_s + 1 : ℕ) : ℤ) ^ 2
    let baseTerms : List PauliXZTermInt :=
      ⟨16 * (P0 : ℤ) * W, []⟩ ::
      ((realGatePauliInt P0 a2 gTag q0 q1 q2).map fun tm => ⟨-(tm.coeff * W), (M_q + t, true) :: tm.ops⟩)
    let sgn : ℤ := if flipSign then -1 else 1
    let emitTerms : List PauliXZTermInt :=
      baseTerms.map fun tm => ⟨sgn * (tm.coeff / (div : ℤ)), prefVal ++ tm.ops⟩
    ∃ s' : ImpState,
      (emitPropBaseBImp div flipSign pref).Run s s' 2000 V M_mem ∧
      s'.out = s.out ∧
      s'.regs 14 = (acc ++ emitTerms.flatMap pauliTermIntToNats).length ∧
      (∀ r, r ≠ 14 → s'.regs r = s.regs r) ∧
      (∀ j, j < base → memRead s'.mem j = memRead s.mem j) ∧
      (∀ j (hj : j < (acc ++ emitTerms.flatMap pauliTermIntToNats).length),
        memRead s'.mem (base + j) = (acc ++ emitTerms.flatMap pauliTermIntToNats)[j]) := by
  intro W baseTerms sgn emitTerms
  have hPW_pos : 0 < P0 * (T_s + 1) ^ 2 := Nat.mul_pos hP0_pos (by positivity)
  have hAW_pos : 0 < a2 * (T_s + 1) ^ 2 := Nat.mul_pos ha2_pos (by positivity)
  have henc_P : ∀ (k : ℕ) (hk4 : k = 4 ∨ k = 8 ∨ k = 12 ∨ k = 16) (neg : Bool),
      (encCoeffExpr (k / div) (xor neg flipSign) 1).eval s.regs s.mem =
        encZ (sgn * ((if neg then -((k : ℤ) * (P0 : ℤ) * W) else (k : ℤ) * (P0 : ℤ) * W) / (div : ℤ))) := by
    intro k hk4 neg
    have hk_nat : k = div * (k / div) ∧ 0 < k / div := by
      rcases hdiv with rfl | rfl | rfl <;> rcases hk4 with rfl | rfl | rfl | rfl <;> omega
    have hdiv_eq : ((k : ℤ) * (P0 : ℤ) * W) / (div : ℤ) = (((k / div) * (P0 * (T_s + 1) ^ 2) : ℕ) : ℤ) := by
      have hpos : (div : ℤ) ≠ 0 := by rcases hdiv with rfl | rfl | rfl <;> omega
      rw [show (k : ℤ) * (P0 : ℤ) * W = (div : ℤ) * (((k / div) * (P0 * (T_s + 1) ^ 2) : ℕ) : ℤ) by
        dsimp only [W]
        conv_lhs => rw [hk_nat.1]
        push_cast; ring]
      exact Int.mul_ediv_cancel_left _ hpos
    have hneg_div_eq : (-((k : ℤ) * (P0 : ℤ) * W)) / (div : ℤ) = -(((k / div) * (P0 * (T_s + 1) ^ 2) : ℕ) : ℤ) := by
      have hpos : (div : ℤ) ≠ 0 := by rcases hdiv with rfl | rfl | rfl <;> omega
      rw [show -((k : ℤ) * (P0 : ℤ) * W) = (div : ℤ) * (-(((k / div) * (P0 * (T_s + 1) ^ 2) : ℕ) : ℤ)) by
        dsimp only [W]
        conv_lhs => rw [hk_nat.1]
        push_cast; ring]
      exact Int.mul_ediv_cancel_left _ hpos
    have hmul_pos : 0 < (k / div) * (P0 * (T_s + 1) ^ 2) := Nat.mul_pos hk_nat.2 hPW_pos
    cases neg <;> cases flipSign <;>
      simp only [encCoeffExpr, xor, Bool.false_bne, Bool.true_bne, Bool.not_false, Bool.not_true,
        ↓reduceIte, Bool.false_eq_true, sgn, hdiv_eq, hneg_div_eq, one_mul, neg_mul, neg_neg,
        RExpr.eval, hr1, encZ_ofNat, encZ_neg_pos hmul_pos] <;> ring
  have henc_A : ∀ (neg : Bool),
      (encCoeffExpr (16 / div) (xor neg flipSign) 2).eval s.regs s.mem =
        encZ (sgn * ((if neg then -((16 : ℤ) * (a2 : ℤ) * W) else (16 : ℤ) * (a2 : ℤ) * W) / (div : ℤ))) := by
    intro neg
    have hk_nat : 16 = div * (16 / div) ∧ 0 < 16 / div := by
      rcases hdiv with rfl | rfl | rfl <;> omega
    have hdiv_eq : ((16 : ℤ) * (a2 : ℤ) * W) / (div : ℤ) = (((16 / div) * (a2 * (T_s + 1) ^ 2) : ℕ) : ℤ) := by
      have hpos : (div : ℤ) ≠ 0 := by rcases hdiv with rfl | rfl | rfl <;> omega
      rw [show (16 : ℤ) * (a2 : ℤ) * W = (div : ℤ) * (((16 / div) * (a2 * (T_s + 1) ^ 2) : ℕ) : ℤ) by
        dsimp only [W]
        conv_lhs => rw [show (16 : ℤ) = ((div * (16 / div) : ℕ) : ℤ) by rw [← hk_nat.1]; rfl]
        push_cast; ring]
      exact Int.mul_ediv_cancel_left _ hpos
    have hneg_div_eq : (-((16 : ℤ) * (a2 : ℤ) * W)) / (div : ℤ) = -(((16 / div) * (a2 * (T_s + 1) ^ 2) : ℕ) : ℤ) := by
      have hpos : (div : ℤ) ≠ 0 := by rcases hdiv with rfl | rfl | rfl <;> omega
      rw [show -((16 : ℤ) * (a2 : ℤ) * W) = (div : ℤ) * (-(((16 / div) * (a2 * (T_s + 1) ^ 2) : ℕ) : ℤ)) by
        dsimp only [W]
        conv_lhs => rw [show (16 : ℤ) = ((div * (16 / div) : ℕ) : ℤ) by rw [← hk_nat.1]; rfl]
        push_cast; ring]
      exact Int.mul_ediv_cancel_left _ hpos
    have hmul_pos : 0 < (16 / div) * (a2 * (T_s + 1) ^ 2) := Nat.mul_pos hk_nat.2 hAW_pos
    cases neg <;> cases flipSign <;>
      simp only [encCoeffExpr, xor, Bool.false_bne, Bool.true_bne, Bool.not_false, Bool.not_true,
        ↓reduceIte, Bool.false_eq_true, sgn, hdiv_eq, hneg_div_eq, one_mul, neg_mul, neg_neg,
        RExpr.eval, hr2, encZ_ofNat, encZ_neg_pos hmul_pos] <;> ring
  -- Generic step helper for emitting one term on any state `st` whose regs (`≠ 14`) match `s`
  have hstep_term : ∀ (st : ImpState) (curAcc : List ℕ) (coeffE : RExpr) (ops : List (RExpr × ℕ)) (tm : PauliXZTermInt),
      st.out = s.out → (∀ r, r ≠ 14 → st.regs r = s.regs r) →
      st.regs 14 = curAcc.length → curAcc.length ≤ acc.length + 112 →
      (∀ j, j < base → memRead st.mem j = memRead s.mem j) →
      (∀ j (hj : j < curAcc.length), memRead st.mem (base + j) = curAcc[j]) →
      coeffE.noReg 14 = true → coeffE.noLoad = true → coeffE.steps ≤ 5 → coeffE.maxVal s.regs s.mem ≤ V →
      coeffE.eval s.regs s.mem = encZ tm.coeff →
      (∀ p ∈ ops, p.1.noReg 14 = true ∧ p.1.noLoad = true ∧ p.1.steps ≤ 5 ∧ p.1.maxVal s.regs s.mem ≤ V ∧ (p.2 = 0 ∨ p.2 = 1)) →
      ops.length ≤ 6 →
      ops.map (fun p => (p.1.eval s.regs s.mem, decide (p.2 = 1))) = tm.ops →
      ∃ st' : ImpState,
        (emitPauliTerm14 coeffE ops).Run st st' 200 V M_mem ∧
        st'.out = s.out ∧ st'.regs 14 = (curAcc ++ pauliTermIntToNats tm).length ∧
        (∀ r, r ≠ 14 → st'.regs r = s.regs r) ∧
        (∀ j, j < base → memRead st'.mem j = memRead s.mem j) ∧
        (∀ j (hj : j < (curAcc ++ pauliTermIntToNats tm).length),
          memRead st'.mem (base + j) = (curAcc ++ pauliTermIntToNats tm)[j]) := by
    intro st curAcc coeffE ops tm ho hregs h14 hcur hmi hmo hc14 hcnl hcst hcV hce hops holen hoe
    have he_eq : ∀ e : RExpr, e.noReg 14 = true → e.noLoad = true →
        e.eval st.regs st.mem = e.eval s.regs s.mem ∧ e.maxVal st.regs st.mem = e.maxVal s.regs s.mem := by
      intro e; induction e with
      | const _ => intro _ _; exact ⟨rfl, rfl⟩
      | reg r => intro h14' _; simp only [RExpr.noReg, bne_iff_ne] at h14'; have h := hregs r h14'; exact ⟨h, h⟩
      | load _ => intro _ h; simp [RExpr.noLoad] at h
      | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | mod a b iha ihb
      | eq a b iha ihb | lt a b iha ihb =>
          intro h14' hl; simp only [RExpr.noReg, RExpr.noLoad, Bool.and_eq_true] at h14' hl
          have ha := iha h14'.1 hl.1; have hb := ihb h14'.2 hl.2
          simp [RExpr.eval, RExpr.maxVal, ha.1, ha.2, hb.1, hb.2]
    obtain ⟨st', hrun, ho', h14', hregs', hlo', hhi'⟩ := emitPauliTerm14_run coeffE ops st base curAcc tm V M_mem
      (by rw [hregs 13 (by decide)]; exact hr13) h14 hc14 hcnl hcst
      (fun p hp => (hops p hp).1) (fun p hp => (hops p hp).2.1) (fun p hp => (hops p hp).2.2.1)
      (by rw [(he_eq coeffE hc14 hcnl).2]; exact hcV)
      (fun p hp => by rw [(he_eq p.1 (hops p hp).1 (hops p hp).2.1).2]; exact (hops p hp).2.2.2.1)
      (by omega) (by omega)
      (by rw [(he_eq coeffE hc14 hcnl).1]; exact hce)
      (by rw [← hoe]; refine List.map_congr_left fun p hp => ?_; rw [(he_eq p.1 (hops p hp).1 (hops p hp).2.1).1])
      (fun p hp => (hops p hp).2.2.2.2) (by omega) (by omega) hmo
    exact ⟨st', hrun, ho'.trans ho, h14', fun r hr => (hregs' r hr).trans (hregs r hr),
      fun j hj => (hlo' j hj).trans (hmi j hj), hhi'⟩
  -- Properties of `encCoeffExpr` and `pref ++ extra`
  have hcP_prop : ∀ k (hk : k ≤ 16) b,
      (encCoeffExpr (k / div) b 1).noReg 14 = true ∧ (encCoeffExpr (k / div) b 1).noLoad = true ∧
      (encCoeffExpr (k / div) b 1).steps ≤ 5 ∧ (encCoeffExpr (k / div) b 1).maxVal s.regs s.mem ≤ V := fun k hk b => by
    have hk_le : k / div ≤ 16 := Nat.div_le_self k div |>.trans hk
    have hmul : 2 * (k / div) * (P0 * (T_s + 1) ^ 2) ≤ 32 * P0 * (T_s + 1) ^ 2 := by
      rw [Nat.mul_assoc 32]; exact Nat.mul_le_mul_right _ (by omega)
    have h1 : P0 * (T_s + 1) ^ 2 ≤ 32 * P0 * (T_s + 1) ^ 2 := by
      rw [Nat.mul_assoc 32]; exact Nat.le_mul_of_pos_left _ (by decide)
    cases b <;> refine ⟨rfl, rfl, by simp [encCoeffExpr, RExpr.steps], ?_⟩ <;>
      (simp [encCoeffExpr, RExpr.maxVal, RExpr.eval, hr1]; omega)
  have hcA_prop : ∀ b,
      (encCoeffExpr (16 / div) b 2).noReg 14 = true ∧ (encCoeffExpr (16 / div) b 2).noLoad = true ∧
      (encCoeffExpr (16 / div) b 2).steps ≤ 5 ∧ (encCoeffExpr (16 / div) b 2).maxVal s.regs s.mem ≤ V := fun b => by
    have hk_le : 16 / div ≤ 16 := Nat.div_le_self 16 div
    have hmul : 2 * (16 / div) * (a2 * (T_s + 1) ^ 2) ≤ 32 * a2 * (T_s + 1) ^ 2 := by
      rw [Nat.mul_assoc 32]; exact Nat.mul_le_mul_right _ (by omega)
    have h1 : a2 * (T_s + 1) ^ 2 ≤ 32 * a2 * (T_s + 1) ^ 2 := by
      rw [Nat.mul_assoc 32]; exact Nat.le_mul_of_pos_left _ (by decide)
    cases b <;> refine ⟨rfl, rfl, by simp [encCoeffExpr, RExpr.steps], ?_⟩ <;>
      (simp [encCoeffExpr, RExpr.maxVal, RExpr.eval, hr2]; omega)
  have hpref_props : ∀ p ∈ pref, p.1.noReg 14 = true ∧ p.1.noLoad = true ∧ p.1.steps ≤ 5 ∧ p.1.maxVal s.regs s.mem ≤ V ∧ (p.2 = 0 ∨ p.2 = 1) :=
    fun p hp => ⟨hp14 p hp, hpnl p hp, hpst p hp, hpV p hp, hpb01 p hp⟩
  have hclkX_prop : ∀ p ∈ [((RExpr.add (.reg 3) (.reg 9)), 1)],
      p.1.noReg 14 = true ∧ p.1.noLoad = true ∧ p.1.steps ≤ 5 ∧ p.1.maxVal s.regs s.mem ≤ V ∧ (p.2 = 0 ∨ p.2 = 1) := by
    intro p hp; simp at hp; subst hp
    exact ⟨rfl, rfl, by simp [RExpr.steps], by simp only [RExpr.maxVal, RExpr.eval, hr3, hr9, max_le_iff]; omega, Or.inr rfl⟩
  have hq_prop : ∀ (r : Fin 16) (b : ℕ), (r = 8 ∨ r = 11 ∨ r = 12) → (b = 0 ∨ b = 1) →
      (RExpr.reg r).noReg 14 = true ∧ (RExpr.reg r).noLoad = true ∧ (RExpr.reg r).steps ≤ 5 ∧
      (RExpr.reg r).maxVal s.regs s.mem ≤ V ∧ (b = 0 ∨ b = 1) := fun r b hr hb => by
    rcases hr with rfl | rfl | rfl <;>
      exact ⟨rfl, rfl, by simp [RExpr.steps], by simp [RExpr.maxVal, hr8, hr11, hr12]; omega, hb⟩
  have hcomb : ∀ (l : List (RExpr × ℕ)),
      (∀ p ∈ l, p.1.noReg 14 = true ∧ p.1.noLoad = true ∧ p.1.steps ≤ 5 ∧ p.1.maxVal s.regs s.mem ≤ V ∧ (p.2 = 0 ∨ p.2 = 1)) →
      ∀ p ∈ pref ++ l, p.1.noReg 14 = true ∧ p.1.noLoad = true ∧ p.1.steps ≤ 5 ∧ p.1.maxVal s.regs s.mem ≤ V ∧ (p.2 = 0 ∨ p.2 = 1) :=
    fun l hl p hp => by rcases List.mem_append.mp hp with h | h; exact hpref_props p h; exact hl p h
  -- First term: `⟨sgn * ((16 * P0 * W) / div), prefVal⟩`
  let t0 : PauliXZTermInt := ⟨sgn * ((16 * (P0 : ℤ) * W) / (div : ℤ)), prefVal⟩
  obtain ⟨s1, hr_t0, ho1, h14_1, hregs1, hlo1, hhi1⟩ := hstep_term s acc _ pref t0 rfl (fun _ _ => rfl) hr14 (by omega)
    (fun _ _ => rfl) hmo (hcP_prop 16 le_rfl _).1 (hcP_prop 16 le_rfl _).2.1 (hcP_prop 16 le_rfl _).2.2.1
    (hcP_prop 16 le_rfl _).2.2.2 (by simpa [t0] using henc_P 16 (Or.inr (Or.inr (Or.inr rfl))) false)
    hpref_props (by omega) hp_eq
  let acc1 := acc ++ pauliTermIntToNats t0
  have hacc1_len : acc1.length = acc.length + 14 := by simp [acc1, pauliTermIntToNats]
  have hpauli_len : ∀ tm : PauliXZTermInt, (pauliTermIntToNats tm).length = 14 := fun _ => rfl
  -- Dispatch on `gTag = 0, 1, 2, ≥ 3`!
  rcases gTag with _ | (_ | (_ | gTag'))
  · -- gTag = 0 (Id): 1 term
    let t1 : PauliXZTermInt := ⟨sgn * ((-(16 * (P0 : ℤ) * W)) / (div : ℤ)), prefVal ++ [(M_q + t, true)]⟩
    obtain ⟨s2, hr_t1, ho2, h14_2, hregs2, hlo2, hhi2⟩ := hstep_term s1 acc1 _ (pref ++ [(.add (.reg 3) (.reg 9), 1)]) t1
      ho1 hregs1 h14_1 (by omega) hlo1 hhi1
      (hcP_prop 16 le_rfl _).1 (hcP_prop 16 le_rfl _).2.1 (hcP_prop 16 le_rfl _).2.2.1 (hcP_prop 16 le_rfl _).2.2.2
      (by simpa [t1] using henc_P 16 (Or.inr (Or.inr (Or.inr rfl))) true)
      (hcomb _ hclkX_prop) (by simp; omega) (by simp [List.map_append, hp_eq, RExpr.eval, hr3, hr9, t1])
    have hemit_eq : emitTerms.flatMap pauliTermIntToNats = pauliTermIntToNats t0 ++ pauliTermIntToNats t1 := by
      simp [emitTerms, baseTerms, realGatePauliInt, t0, t1]
    have hrun : (emitPropBaseBImp div flipSign pref).Run s s2 _ V M_mem :=
      hr_t0.seq ((BImp.Run.ifNz_true (c := .eq (.reg 15) (.const 0))
        (by simp [RExpr.eval, hregs1 15 (by decide), hr15])
        (by simp [RExpr.maxVal, hregs1 15 (by decide), hr15]; omega) hr_t1).seq (BImp.Run.skip s2 V M_mem))
    refine ⟨s2, hrun.mono (by decide) le_rfl le_rfl,
      ho2, by rw [hemit_eq, ← List.append_assoc]; exact h14_2, hregs2, hlo2,
      by rw [hemit_eq, ← List.append_assoc]; exact hhi2⟩
  · -- gTag = 1 (H): 2 terms
    let t1 : PauliXZTermInt := ⟨sgn * ((-(16 * (a2 : ℤ) * W)) / (div : ℤ)), prefVal ++ [(M_q + t, true), (q0, true)]⟩
    let t2 : PauliXZTermInt := ⟨sgn * ((-(16 * (a2 : ℤ) * W)) / (div : ℤ)), prefVal ++ [(M_q + t, true), (q0, false)]⟩
    obtain ⟨s2, hr_t1, ho2, h14_2, hregs2, hlo2, hhi2⟩ := hstep_term s1 acc1 _ (pref ++ [(.add (.reg 3) (.reg 9), 1), (.reg 8, 1)]) t1
      ho1 hregs1 h14_1 (by omega) hlo1 hhi1
      (hcA_prop _).1 (hcA_prop _).2.1 (hcA_prop _).2.2.1 (hcA_prop _).2.2.2
      (by simpa [t1] using henc_A true)
      (hcomb _ (fun p hp => by simp at hp; rcases hp with rfl | rfl; exact hclkX_prop _ (by simp); exact hq_prop 8 1 (Or.inl rfl) (Or.inr rfl)))
      (by simp; omega) (by simp [List.map_append, hp_eq, RExpr.eval, hr3, hr9, hr8, t1])
    obtain ⟨s3, hr_t2, ho3, h14_3, hregs3, hlo3, hhi3⟩ := hstep_term s2 (acc1 ++ pauliTermIntToNats t1) _ (pref ++ [(.add (.reg 3) (.reg 9), 1), (.reg 8, 0)]) t2
      ho2 hregs2 h14_2 (by simp [hacc1_len, hpauli_len]; try omega) hlo2 hhi2
      (hcA_prop _).1 (hcA_prop _).2.1 (hcA_prop _).2.2.1 (hcA_prop _).2.2.2
      (by simpa [t2] using henc_A true)
      (hcomb _ (fun p hp => by simp at hp; rcases hp with rfl | rfl; exact hclkX_prop _ (by simp); exact hq_prop 8 0 (Or.inl rfl) (Or.inl rfl)))
      (by simp; omega) (by simp [List.map_append, hp_eq, RExpr.eval, hr3, hr9, hr8, t2])
    have hemit_eq : emitTerms.flatMap pauliTermIntToNats = pauliTermIntToNats t0 ++ pauliTermIntToNats t1 ++ pauliTermIntToNats t2 := by
      simp [emitTerms, baseTerms, realGatePauliInt, t0, t1, t2, List.append_assoc]
    have hrun : (emitPropBaseBImp div flipSign pref).Run s s3 _ V M_mem :=
      hr_t0.seq ((BImp.Run.ifNz_false (c := .eq (.reg 15) (.const 0))
        (by simp [RExpr.eval, hregs1 15 (by decide), hr15])
        (by simp [RExpr.maxVal, hregs1 15 (by decide), hr15]; omega)
        (BImp.Run.ifNz_true (c := .eq (.reg 15) (.const 1))
          (by simp [RExpr.eval, hregs1 15 (by decide), hr15])
          (by simp [RExpr.maxVal, hregs1 15 (by decide), hr15]; omega)
          (hr_t1.seq (hr_t2.seq (BImp.Run.skip s3 V M_mem))))).seq (BImp.Run.skip s3 V M_mem))
    refine ⟨s3, hrun.mono (by decide) le_rfl le_rfl,
      ho3, by rw [hemit_eq, ← List.append_assoc, ← List.append_assoc]; exact h14_3, hregs3, hlo3,
      by rw [hemit_eq, ← List.append_assoc, ← List.append_assoc]; exact hhi3⟩
  · -- gTag = 2 (CZ): 4 terms
    let t1 : PauliXZTermInt := ⟨sgn * ((-(8 * (P0 : ℤ) * W)) / (div : ℤ)), prefVal ++ [(M_q + t, true)]⟩
    let t2 : PauliXZTermInt := ⟨sgn * ((-(8 * (P0 : ℤ) * W)) / (div : ℤ)), prefVal ++ [(M_q + t, true), (q0, false)]⟩
    let t3 : PauliXZTermInt := ⟨sgn * ((-(8 * (P0 : ℤ) * W)) / (div : ℤ)), prefVal ++ [(M_q + t, true), (q1, false)]⟩
    let t4 : PauliXZTermInt := ⟨sgn * ((8 * (P0 : ℤ) * W) / (div : ℤ)), prefVal ++ [(M_q + t, true), (q0, false), (q1, false)]⟩
    obtain ⟨s2, hr_t1, ho2, h14_2, hregs2, hlo2, hhi2⟩ := hstep_term s1 acc1 _ (pref ++ [(.add (.reg 3) (.reg 9), 1)]) t1
      ho1 hregs1 h14_1 (by omega) hlo1 hhi1
      (hcP_prop 8 (by omega) _).1 (hcP_prop 8 (by omega) _).2.1 (hcP_prop 8 (by omega) _).2.2.1 (hcP_prop 8 (by omega) _).2.2.2
      (by simpa [t1] using henc_P 8 (Or.inr (Or.inl rfl)) true)
      (hcomb _ hclkX_prop) (by simp; omega) (by simp [List.map_append, hp_eq, RExpr.eval, hr3, hr9, t1])
    obtain ⟨s3, hr_t2, ho3, h14_3, hregs3, hlo3, hhi3⟩ := hstep_term s2 (acc1 ++ pauliTermIntToNats t1) _ (pref ++ [(.add (.reg 3) (.reg 9), 1), (.reg 8, 0)]) t2
      ho2 hregs2 h14_2 (by simp [hacc1_len, hpauli_len]; try omega) hlo2 hhi2
      (hcP_prop 8 (by omega) _).1 (hcP_prop 8 (by omega) _).2.1 (hcP_prop 8 (by omega) _).2.2.1 (hcP_prop 8 (by omega) _).2.2.2
      (by simpa [t2] using henc_P 8 (Or.inr (Or.inl rfl)) true)
      (hcomb _ (fun p hp => by simp at hp; rcases hp with rfl | rfl; exact hclkX_prop _ (by simp); exact hq_prop 8 0 (Or.inl rfl) (Or.inl rfl)))
      (by simp; omega) (by simp [List.map_append, hp_eq, RExpr.eval, hr3, hr9, hr8, t2])
    obtain ⟨s4, hr_t3, ho4, h14_4, hregs4, hlo4, hhi4⟩ := hstep_term s3 (acc1 ++ pauliTermIntToNats t1 ++ pauliTermIntToNats t2) _ (pref ++ [(.add (.reg 3) (.reg 9), 1), (.reg 11, 0)]) t3
      ho3 hregs3 h14_3 (by simp [hacc1_len, hpauli_len]; try omega) hlo3 hhi3
      (hcP_prop 8 (by omega) _).1 (hcP_prop 8 (by omega) _).2.1 (hcP_prop 8 (by omega) _).2.2.1 (hcP_prop 8 (by omega) _).2.2.2
      (by simpa [t3] using henc_P 8 (Or.inr (Or.inl rfl)) true)
      (hcomb _ (fun p hp => by simp at hp; rcases hp with rfl | rfl; exact hclkX_prop _ (by simp); exact hq_prop 11 0 (Or.inr (Or.inl rfl)) (Or.inl rfl)))
      (by simp; omega) (by simp [List.map_append, hp_eq, RExpr.eval, hr3, hr9, hr11, t3])
    obtain ⟨s5, hr_t4, ho5, h14_5, hregs5, hlo5, hhi5⟩ := hstep_term s4 (acc1 ++ pauliTermIntToNats t1 ++ pauliTermIntToNats t2 ++ pauliTermIntToNats t3) _
      (pref ++ [(.add (.reg 3) (.reg 9), 1), (.reg 8, 0), (.reg 11, 0)]) t4
      ho4 hregs4 h14_4 (by simp [hacc1_len, hpauli_len]; try omega) hlo4 hhi4
      (hcP_prop 8 (by omega) _).1 (hcP_prop 8 (by omega) _).2.1 (hcP_prop 8 (by omega) _).2.2.1 (hcP_prop 8 (by omega) _).2.2.2
      (by simpa [t4] using henc_P 8 (Or.inr (Or.inl rfl)) false)
      (hcomb _ (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl; exact hclkX_prop _ (by simp); exact hq_prop 8 0 (Or.inl rfl) (Or.inl rfl); exact hq_prop 11 0 (Or.inr (Or.inl rfl)) (Or.inl rfl)))
      (by simp; omega) (by simp [List.map_append, hp_eq, RExpr.eval, hr3, hr9, hr8, hr11, t4])
    have hemit_eq : emitTerms.flatMap pauliTermIntToNats =
        pauliTermIntToNats t0 ++ pauliTermIntToNats t1 ++ pauliTermIntToNats t2 ++ pauliTermIntToNats t3 ++ pauliTermIntToNats t4 := by
      simp [emitTerms, baseTerms, realGatePauliInt, t0, t1, t2, t3, t4, List.append_assoc]
    have hrun : (emitPropBaseBImp div flipSign pref).Run s s5 _ V M_mem :=
      hr_t0.seq ((BImp.Run.ifNz_false (c := .eq (.reg 15) (.const 0))
        (by simp [RExpr.eval, hregs1 15 (by decide), hr15]) (by simp [RExpr.maxVal, hregs1 15 (by decide), hr15]; omega)
        (BImp.Run.ifNz_false (c := .eq (.reg 15) (.const 1))
          (by simp [RExpr.eval, hregs1 15 (by decide), hr15]) (by simp [RExpr.maxVal, hregs1 15 (by decide), hr15]; omega)
          (BImp.Run.ifNz_true (c := .eq (.reg 15) (.const 2))
            (by simp [RExpr.eval, hregs1 15 (by decide), hr15]) (by simp [RExpr.maxVal, hregs1 15 (by decide), hr15]; omega)
            (hr_t1.seq (hr_t2.seq (hr_t3.seq (hr_t4.seq (BImp.Run.skip s5 V M_mem)))))))).seq (BImp.Run.skip s5 V M_mem))
    refine ⟨s5, hrun.mono (by decide) le_rfl le_rfl,
      ho5, by rw [hemit_eq]; simpa [acc1, List.append_assoc] using h14_5, hregs5, hlo5,
      by rw [hemit_eq]; simpa [acc1, List.append_assoc] using hhi5⟩
  · -- gTag ≥ 3 (CCZ): 8 terms
    let t1 : PauliXZTermInt := ⟨sgn * ((-(12 * (P0 : ℤ) * W)) / (div : ℤ)), prefVal ++ [(M_q + t, true)]⟩
    let t2 : PauliXZTermInt := ⟨sgn * ((-(4 * (P0 : ℤ) * W)) / (div : ℤ)), prefVal ++ [(M_q + t, true), (q0, false)]⟩
    let t3 : PauliXZTermInt := ⟨sgn * ((-(4 * (P0 : ℤ) * W)) / (div : ℤ)), prefVal ++ [(M_q + t, true), (q1, false)]⟩
    let t4 : PauliXZTermInt := ⟨sgn * ((-(4 * (P0 : ℤ) * W)) / (div : ℤ)), prefVal ++ [(M_q + t, true), (q2, false)]⟩
    let t5 : PauliXZTermInt := ⟨sgn * ((4 * (P0 : ℤ) * W) / (div : ℤ)), prefVal ++ [(M_q + t, true), (q0, false), (q1, false)]⟩
    let t6 : PauliXZTermInt := ⟨sgn * ((4 * (P0 : ℤ) * W) / (div : ℤ)), prefVal ++ [(M_q + t, true), (q0, false), (q2, false)]⟩
    let t7 : PauliXZTermInt := ⟨sgn * ((4 * (P0 : ℤ) * W) / (div : ℤ)), prefVal ++ [(M_q + t, true), (q1, false), (q2, false)]⟩
    let t8 : PauliXZTermInt := ⟨sgn * ((-(4 * (P0 : ℤ) * W)) / (div : ℤ)), prefVal ++ [(M_q + t, true), (q0, false), (q1, false), (q2, false)]⟩
    obtain ⟨s2, hr_t1, ho2, h14_2, hregs2, hlo2, hhi2⟩ := hstep_term s1 acc1 _ (pref ++ [(.add (.reg 3) (.reg 9), 1)]) t1
      ho1 hregs1 h14_1 (by omega) hlo1 hhi1
      (hcP_prop 12 (by omega) _).1 (hcP_prop 12 (by omega) _).2.1 (hcP_prop 12 (by omega) _).2.2.1 (hcP_prop 12 (by omega) _).2.2.2
      (by simpa [t1] using henc_P 12 (Or.inr (Or.inr (Or.inl rfl))) true)
      (hcomb _ hclkX_prop) (by simp; omega) (by simp [List.map_append, hp_eq, RExpr.eval, hr3, hr9, t1])
    obtain ⟨s3, hr_t2, ho3, h14_3, hregs3, hlo3, hhi3⟩ := hstep_term s2 (acc1 ++ pauliTermIntToNats t1) _ (pref ++ [(.add (.reg 3) (.reg 9), 1), (.reg 8, 0)]) t2
      ho2 hregs2 h14_2 (by simp [hacc1_len, hpauli_len]; try omega) hlo2 hhi2
      (hcP_prop 4 (by omega) _).1 (hcP_prop 4 (by omega) _).2.1 (hcP_prop 4 (by omega) _).2.2.1 (hcP_prop 4 (by omega) _).2.2.2
      (by simpa [t2] using henc_P 4 (Or.inl rfl) true)
      (hcomb _ (fun p hp => by simp at hp; rcases hp with rfl | rfl; exact hclkX_prop _ (by simp); exact hq_prop 8 0 (Or.inl rfl) (Or.inl rfl)))
      (by simp; omega) (by simp [List.map_append, hp_eq, RExpr.eval, hr3, hr9, hr8, t2])
    obtain ⟨s4, hr_t3, ho4, h14_4, hregs4, hlo4, hhi4⟩ := hstep_term s3 (acc1 ++ pauliTermIntToNats t1 ++ pauliTermIntToNats t2) _ (pref ++ [(.add (.reg 3) (.reg 9), 1), (.reg 11, 0)]) t3
      ho3 hregs3 h14_3 (by simp [hacc1_len, hpauli_len]; try omega) hlo3 hhi3
      (hcP_prop 4 (by omega) _).1 (hcP_prop 4 (by omega) _).2.1 (hcP_prop 4 (by omega) _).2.2.1 (hcP_prop 4 (by omega) _).2.2.2
      (by simpa [t3] using henc_P 4 (Or.inl rfl) true)
      (hcomb _ (fun p hp => by simp at hp; rcases hp with rfl | rfl; exact hclkX_prop _ (by simp); exact hq_prop 11 0 (Or.inr (Or.inl rfl)) (Or.inl rfl)))
      (by simp; omega) (by simp [List.map_append, hp_eq, RExpr.eval, hr3, hr9, hr11, t3])
    obtain ⟨s5, hr_t4, ho5, h14_5, hregs5, hlo5, hhi5⟩ := hstep_term s4 (acc1 ++ pauliTermIntToNats t1 ++ pauliTermIntToNats t2 ++ pauliTermIntToNats t3) _ (pref ++ [(.add (.reg 3) (.reg 9), 1), (.reg 12, 0)]) t4
      ho4 hregs4 h14_4 (by simp [hacc1_len, hpauli_len]; try omega) hlo4 hhi4
      (hcP_prop 4 (by omega) _).1 (hcP_prop 4 (by omega) _).2.1 (hcP_prop 4 (by omega) _).2.2.1 (hcP_prop 4 (by omega) _).2.2.2
      (by simpa [t4] using henc_P 4 (Or.inl rfl) true)
      (hcomb _ (fun p hp => by simp at hp; rcases hp with rfl | rfl; exact hclkX_prop _ (by simp); exact hq_prop 12 0 (Or.inr (Or.inr rfl)) (Or.inl rfl)))
      (by simp; omega) (by simp [List.map_append, hp_eq, RExpr.eval, hr3, hr9, hr12, t4])
    obtain ⟨s6, hr_t5, ho6, h14_6, hregs6, hlo6, hhi6⟩ := hstep_term s5 (acc1 ++ pauliTermIntToNats t1 ++ pauliTermIntToNats t2 ++ pauliTermIntToNats t3 ++ pauliTermIntToNats t4) _
      (pref ++ [(.add (.reg 3) (.reg 9), 1), (.reg 8, 0), (.reg 11, 0)]) t5
      ho5 hregs5 h14_5 (by simp [hacc1_len, hpauli_len]; try omega) hlo5 hhi5
      (hcP_prop 4 (by omega) _).1 (hcP_prop 4 (by omega) _).2.1 (hcP_prop 4 (by omega) _).2.2.1 (hcP_prop 4 (by omega) _).2.2.2
      (by simpa [t5] using henc_P 4 (Or.inl rfl) false)
      (hcomb _ (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl; exact hclkX_prop _ (by simp); exact hq_prop 8 0 (Or.inl rfl) (Or.inl rfl); exact hq_prop 11 0 (Or.inr (Or.inl rfl)) (Or.inl rfl)))
      (by simp; omega) (by simp [List.map_append, hp_eq, RExpr.eval, hr3, hr9, hr8, hr11, t5])
    obtain ⟨s7, hr_t6, ho7, h14_7, hregs7, hlo7, hhi7⟩ := hstep_term s6 (acc1 ++ pauliTermIntToNats t1 ++ pauliTermIntToNats t2 ++ pauliTermIntToNats t3 ++ pauliTermIntToNats t4 ++ pauliTermIntToNats t5) _
      (pref ++ [(.add (.reg 3) (.reg 9), 1), (.reg 8, 0), (.reg 12, 0)]) t6
      ho6 hregs6 h14_6 (by simp [hacc1_len, hpauli_len]; try omega) hlo6 hhi6
      (hcP_prop 4 (by omega) _).1 (hcP_prop 4 (by omega) _).2.1 (hcP_prop 4 (by omega) _).2.2.1 (hcP_prop 4 (by omega) _).2.2.2
      (by simpa [t6] using henc_P 4 (Or.inl rfl) false)
      (hcomb _ (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl; exact hclkX_prop _ (by simp); exact hq_prop 8 0 (Or.inl rfl) (Or.inl rfl); exact hq_prop 12 0 (Or.inr (Or.inr rfl)) (Or.inl rfl)))
      (by simp; omega) (by simp [List.map_append, hp_eq, RExpr.eval, hr3, hr9, hr8, hr12, t6])
    obtain ⟨s8, hr_t7, ho8, h14_8, hregs8, hlo8, hhi8⟩ := hstep_term s7 (acc1 ++ pauliTermIntToNats t1 ++ pauliTermIntToNats t2 ++ pauliTermIntToNats t3 ++ pauliTermIntToNats t4 ++ pauliTermIntToNats t5 ++ pauliTermIntToNats t6) _
      (pref ++ [(.add (.reg 3) (.reg 9), 1), (.reg 11, 0), (.reg 12, 0)]) t7
      ho7 hregs7 h14_7 (by simp [hacc1_len, hpauli_len]; try omega) hlo7 hhi7
      (hcP_prop 4 (by omega) _).1 (hcP_prop 4 (by omega) _).2.1 (hcP_prop 4 (by omega) _).2.2.1 (hcP_prop 4 (by omega) _).2.2.2
      (by simpa [t7] using henc_P 4 (Or.inl rfl) false)
      (hcomb _ (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl; exact hclkX_prop _ (by simp); exact hq_prop 11 0 (Or.inr (Or.inl rfl)) (Or.inl rfl); exact hq_prop 12 0 (Or.inr (Or.inr rfl)) (Or.inl rfl)))
      (by simp; omega) (by simp [List.map_append, hp_eq, RExpr.eval, hr3, hr9, hr11, hr12, t7])
    obtain ⟨s9, hr_t8, ho9, h14_9, hregs9, hlo9, hhi9⟩ := hstep_term s8 (acc1 ++ pauliTermIntToNats t1 ++ pauliTermIntToNats t2 ++ pauliTermIntToNats t3 ++ pauliTermIntToNats t4 ++ pauliTermIntToNats t5 ++ pauliTermIntToNats t6 ++ pauliTermIntToNats t7) _
      (pref ++ [(.add (.reg 3) (.reg 9), 1), (.reg 8, 0), (.reg 11, 0), (.reg 12, 0)]) t8
      ho8 hregs8 h14_8 (by simp [hacc1_len, hpauli_len]; try omega) hlo8 hhi8
      (hcP_prop 4 (by omega) _).1 (hcP_prop 4 (by omega) _).2.1 (hcP_prop 4 (by omega) _).2.2.1 (hcP_prop 4 (by omega) _).2.2.2
      (by simpa [t8] using henc_P 4 (Or.inl rfl) true)
      (hcomb _ (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl; exact hclkX_prop _ (by simp); exact hq_prop 8 0 (Or.inl rfl) (Or.inl rfl); exact hq_prop 11 0 (Or.inr (Or.inl rfl)) (Or.inl rfl); exact hq_prop 12 0 (Or.inr (Or.inr rfl)) (Or.inl rfl)))
      (by simp; omega) (by simp [List.map_append, hp_eq, RExpr.eval, hr3, hr9, hr8, hr11, hr12, t8])
    have hemit_eq : emitTerms.flatMap pauliTermIntToNats =
        pauliTermIntToNats t0 ++ pauliTermIntToNats t1 ++ pauliTermIntToNats t2 ++ pauliTermIntToNats t3 ++
        pauliTermIntToNats t4 ++ pauliTermIntToNats t5 ++ pauliTermIntToNats t6 ++ pauliTermIntToNats t7 ++ pauliTermIntToNats t8 := by
      simp [emitTerms, baseTerms, realGatePauliInt, t0, t1, t2, t3, t4, t5, t6, t7, t8, List.append_assoc]
    have hrun : (emitPropBaseBImp div flipSign pref).Run s s9 _ V M_mem :=
      hr_t0.seq ((BImp.Run.ifNz_false (c := .eq (.reg 15) (.const 0))
        (by simp [RExpr.eval, hregs1 15 (by decide), hr15]) (by simp [RExpr.maxVal, hregs1 15 (by decide), hr15]; omega)
        (BImp.Run.ifNz_false (c := .eq (.reg 15) (.const 1))
          (by simp [RExpr.eval, hregs1 15 (by decide), hr15]) (by simp [RExpr.maxVal, hregs1 15 (by decide), hr15]; omega)
          (BImp.Run.ifNz_false (c := .eq (.reg 15) (.const 2))
            (by simp [RExpr.eval, hregs1 15 (by decide), hr15]) (by simp [RExpr.maxVal, hregs1 15 (by decide), hr15]; omega)
            (hr_t1.seq (hr_t2.seq (hr_t3.seq (hr_t4.seq (hr_t5.seq (hr_t6.seq (hr_t7.seq (hr_t8.seq (BImp.Run.skip s9 V M_mem)))))))))))).seq (BImp.Run.skip s9 V M_mem))
    refine ⟨s9, hrun.mono (by decide) le_rfl le_rfl,
      ho9, by rw [hemit_eq]; simpa [acc1, List.append_assoc] using h14_9, hregs9, hlo9,
      by rw [hemit_eq]; simpa [acc1, List.append_assoc] using hhi9⟩

/-- Exact equality relating `snakePropStepPauliInt` to the 1/2/4-branch `emitPropBaseBImp` terms! -/
lemma snakePropStepPauliInt_eq_blocks (P0 a2 M_q T_s t gTag q0 q1 q2 : ℕ) :
    let W : ℤ := ((T_s + 1 : ℕ) : ℤ) ^ 2
    let baseTerms : List PauliXZTermInt :=
      ⟨16 * (P0 : ℤ) * W, []⟩ ::
      ((realGatePauliInt P0 a2 gTag q0 q1 q2).map fun tm => ⟨-(tm.coeff * W), (M_q + t, true) :: tm.ops⟩)
    let blk (div : ℕ) (fs : Bool) (pref : List (ℕ × Bool)) : List PauliXZTermInt :=
      baseTerms.map fun tm => ⟨(if fs then (-1 : ℤ) else 1) * (tm.coeff / (div : ℤ)), pref ++ tm.ops⟩
    snakePropStepPauliInt P0 a2 M_q T_s t gTag q0 q1 q2 =
      if t = 0 then
        if t + 1 < T_s then blk 2 false [] ++ blk 2 false [(M_q + t + 1, false)] else blk 1 false []
      else
        if t + 1 < T_s then
          blk 4 false [] ++ blk 4 true [(M_q + t - 1, false)] ++
          blk 4 false [(M_q + t + 1, false)] ++ blk 4 true [(M_q + t + 1, false), (M_q + t - 1, false)]
        else blk 2 false [] ++ blk 2 true [(M_q + t - 1, false)] := by
  intro W baseTerms blk
  have hdiv4 : ∀ tm ∈ baseTerms, ∃ k : ℤ, tm.coeff = 4 * k := by
    intro tm htm
    simp only [baseTerms, List.mem_cons, List.mem_map] at htm
    rcases htm with rfl | ⟨gm, hgm, rfl⟩
    · exact ⟨4 * (P0 : ℤ) * W, by ring⟩
    · rcases gTag with _ | (_ | (_ | _)) <;>
        (simp only [realGatePauliInt, List.mem_cons, List.not_mem_nil, or_false] at hgm;
         rcases hgm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
         all_goals first
           | (refine ⟨-(4 * (P0 : ℤ) * W), ?_⟩; ring1)
           | (refine ⟨-(4 * (a2 : ℤ) * W), ?_⟩; ring1)
           | (refine ⟨4 * (a2 : ℤ) * W, ?_⟩; ring1)
           | (refine ⟨-(3 * (P0 : ℤ) * W), ?_⟩; ring1)
           | (refine ⟨-(2 * (P0 : ℤ) * W), ?_⟩; ring1)
           | (refine ⟨2 * (P0 : ℤ) * W, ?_⟩; ring1)
           | (refine ⟨-((P0 : ℤ) * W), ?_⟩; ring1)
           | (refine ⟨(P0 : ℤ) * W, ?_⟩; ring1))
  have hed4 : ∀ (c : ℤ), (∃ k : ℤ, c = 4 * k) →
      c / 2 / 2 = c / 4 ∧ (-(c / 2)) / 2 = -(c / 4) ∧ (-1 : ℤ) * (c / 2) = -(c / 2) ∧ (-1 : ℤ) * (c / 4) = -(c / 4) := by
    rintro c ⟨k, rfl⟩; omega
  unfold snakePropStepPauliInt
  change (if t + 1 < T_s then mulClockProjInt (M_q + t + 1) false
      (if 0 < t then mulClockProjInt (M_q + t - 1) true baseTerms else baseTerms)
    else (if 0 < t then mulClockProjInt (M_q + t - 1) true baseTerms else baseTerms)) = _
  by_cases ht0 : t = 0
  · simp only [ht0, lt_self_iff_false, ↓reduceIte, mulClockProjInt, blk, Bool.false_eq_true,
      one_mul, List.nil_append, List.singleton_append]
    by_cases hlt : 0 + 1 < T_s
    · simp only [hlt, ↓reduceIte]; congr 1 <;> refine List.map_congr_left fun tm _ => by simp
    · simp only [hlt, ↓reduceIte]
      conv_lhs => rw [← List.map_id baseTerms]
      refine List.map_congr_left fun tm _ => by cases tm; simp
  · have hpt : 0 < t := by omega
    simp only [ht0, ↓reduceIte, hpt, mulClockProjInt, List.map_append, List.map_map, blk,
      Bool.false_eq_true, one_mul, List.nil_append, List.cons_append, List.append_assoc]
    by_cases hlt : t + 1 < T_s
    · simp only [hlt, ↓reduceIte]
      congr 1
      · refine List.map_congr_left fun tm htm => ?_; dsimp [Function.comp_def]; rw [(hed4 _ (hdiv4 tm htm)).1]
      · congr 1
        · refine List.map_congr_left fun tm htm => ?_; dsimp [Function.comp_def]
          have h := hed4 _ (hdiv4 tm htm); rw [h.2.2.1, h.2.1, h.2.2.2]
        · congr 1
          · refine List.map_congr_left fun tm htm => ?_; dsimp [Function.comp_def]; rw [(hed4 _ (hdiv4 tm htm)).1]
          · refine List.map_congr_left fun tm htm => ?_; dsimp [Function.comp_def]
            have h := hed4 _ (hdiv4 tm htm); rw [h.2.2.1, h.2.1, h.2.2.2]
    · simp only [hlt, ↓reduceIte]
      congr 1
      try (refine List.map_congr_left fun tm _ => by simp [neg_mul])

lemma snakeToPauli6Int_valBounds (L R_tot T_s : ℕ) (hR : 30 ≤ R_tot) (hT : T_s ≤ L) :
    let P0 := 144000 * R_tot * (T_s + 1) ^ 4
    let a2 := Nat.sqrt (P0 * P0 / 2)
    let K_int := 16 * P0 * (6 * (T_s + 1) ^ 3 + 2)
    let Δ_q := 36 * K_int ^ 2 + 10 * K_int + 2
    let C_V := 4 * (144000 * R_tot) ^ 4 + 48 * (128 * 144000 * R_tot) ^ 2 + 1000 * R_tot + 1000
    let V := 16 * 2 ^ (L + 1) + C_V * (L + 1) ^ 16 + 1000
    0 < P0 ∧ 0 < a2 ∧ a2 ≤ P0 ∧
    (P0 * P0 / 2 + 1) ^ 2 + 2 ≤ V ∧
    2 * Δ_q + 2 ≤ V ∧
    32 * P0 * (T_s + 1) ^ 2 + 32 * a2 * (T_s + 1) ^ 2 + 382000 * R_tot * (T_s + 1) ^ 3 + 100 ≤ V ∧
    Nat.log 2 (P0 * P0 / 2 + 1) ≤ 10 * L + (C_V + 30) := by
  intro P0 a2 K_int Δ_q C_V V
  have hT1 : T_s + 1 ≤ L + 1 := by omega
  have hT1_ge : 1 ≤ T_s + 1 := by omega
  have hL1_ge : 1 ≤ L + 1 := by omega
  have hP0_pos : 0 < P0 := by dsimp only [P0]; positivity
  have hP0_ge2 : 2 ≤ P0 := by
    have h1 : 1 ≤ (T_s + 1) ^ 4 := Nat.one_le_pow 4 (T_s + 1) hT1_ge
    dsimp only [P0]; nlinarith only [hR, h1]
  have ha2_pos : 0 < a2 := by
    dsimp only [a2]; apply Nat.sqrt_pos.mpr; have : 4 ≤ P0 * P0 := (by nlinarith only [hP0_ge2]); omega
  have ha2_le : a2 ≤ P0 := by
    dsimp only [a2]
    have h1 : P0 * P0 / 2 ≤ P0 * P0 := Nat.div_le_self _ _
    have h2 := Nat.sqrt_le_sqrt h1; rwa [Nat.sqrt_eq] at h2
  have hP0_le : P0 ≤ 144000 * R_tot * (L + 1) ^ 4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT1 4)
  have hP0_pow4 : P0 ^ 4 ≤ (144000 * R_tot) ^ 4 * (L + 1) ^ 16 := by
    calc P0 ^ 4 ≤ (144000 * R_tot * (L + 1) ^ 4) ^ 4 := Nat.pow_le_pow_left hP0_le 4
      _ = (144000 * R_tot) ^ 4 * (L + 1) ^ 16 := by ring
  have hsqrtV : (P0 * P0 / 2 + 1) ^ 2 + 2 ≤ V := by
    have h1 : P0 * P0 / 2 ≤ P0 * P0 := Nat.div_le_self _ _
    have h2 : (P0 * P0 / 2 + 1) ^ 2 ≤ (P0 * P0 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : (P0 * P0 + 1) ^ 2 + 2 ≤ 4 * P0 ^ 4 + 4 := by
      have : 1 ≤ P0 ^ 4 := Nat.one_le_pow 4 P0 hP0_pos
      have : (P0 * P0 + 1) ^ 2 = P0 ^ 4 + 2 * P0 ^ 2 + 1 := by ring
      have : P0 ^ 2 ≤ P0 ^ 4 := Nat.pow_le_pow_right hP0_pos (by decide)
      omega
    have h4 : 4 * P0 ^ 4 ≤ 4 * (144000 * R_tot) ^ 4 * (L + 1) ^ 16 := by nlinarith only [hP0_pow4]
    have h5 : 4 * (144000 * R_tot) ^ 4 ≤ C_V := by dsimp only [C_V]; omega
    have h6 : 4 * (144000 * R_tot) ^ 4 * (L + 1) ^ 16 ≤ C_V * (L + 1) ^ 16 := Nat.mul_le_mul_right _ h5
    dsimp only [V]; omega
  have hK_le : K_int ≤ 128 * 144000 * R_tot * (L + 1) ^ 7 := by
    have h1 : 6 * (T_s + 1) ^ 3 + 2 ≤ 8 * (L + 1) ^ 3 := by
      have h3 : (T_s + 1) ^ 3 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_left hT1 3
      have h1' : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 (L + 1) hL1_ge
      omega
    calc K_int = 16 * P0 * (6 * (T_s + 1) ^ 3 + 2) := rfl
      _ ≤ 16 * (144000 * R_tot * (L + 1) ^ 4) * (8 * (L + 1) ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hP0_le) h1
      _ = 128 * 144000 * R_tot * (L + 1) ^ 7 := by ring
  have hΔV : 2 * Δ_q + 2 ≤ V := by
    have hK2 : K_int ^ 2 ≤ (128 * 144000 * R_tot) ^ 2 * (L + 1) ^ 14 := by
      calc K_int ^ 2 ≤ (128 * 144000 * R_tot * (L + 1) ^ 7) ^ 2 := Nat.pow_le_pow_left hK_le 2
        _ = (128 * 144000 * R_tot) ^ 2 * (L + 1) ^ 14 := by ring
    have hL14 : (L + 1) ^ 14 ≤ (L + 1) ^ 16 := Nat.pow_le_pow_right hL1_ge (by decide)
    have hK_le_K2 : K_int ≤ K_int ^ 2 := Nat.le_self_pow (by decide) K_int
    have h2Δ : 2 * Δ_q + 2 ≤ 92 * K_int ^ 2 + 10 := by dsimp only [Δ_q]; nlinarith only [hK_le_K2]
    have h92 : 92 * K_int ^ 2 ≤ 96 * (128 * 144000 * R_tot) ^ 2 * (L + 1) ^ 16 := by
      have h1 := Nat.mul_le_mul_left ((128 * 144000 * R_tot) ^ 2) hL14
      nlinarith only [hK2, h1]
    have h48 : 96 * (128 * 144000 * R_tot) ^ 2 ≤ 4 * (144000 * R_tot) ^ 4 := by
      have h1 : 96 * 128 ^ 2 ≤ 4 * 144000 ^ 2 * 30 ^ 2 := by norm_num
      have hR2 : 30 ^ 2 ≤ R_tot ^ 2 := Nat.pow_le_pow_left hR 2
      have h2 : 96 * 128 ^ 2 * (144000 * R_tot) ^ 2 ≤ 4 * (144000 * R_tot) ^ 4 := by
        have : 4 * (144000 * R_tot) ^ 4 = (4 * 144000 ^ 2 * R_tot ^ 2) * (144000 * R_tot) ^ 2 := by ring
        rw [this]
        exact Nat.mul_le_mul_right _ (by nlinarith only [h1, hR2])
      simpa [mul_pow, mul_assoc, mul_left_comm, mul_comm] using h2
    have hC_ge : 96 * (128 * 144000 * R_tot) ^ 2 ≤ C_V := by dsimp only [C_V]; omega
    have hmul : 96 * (128 * 144000 * R_tot) ^ 2 * (L + 1) ^ 16 ≤ C_V * (L + 1) ^ 16 := Nat.mul_le_mul_right _ hC_ge
    dsimp only [V]; omega
  have hmidV : 32 * P0 * (T_s + 1) ^ 2 + 32 * a2 * (T_s + 1) ^ 2 + 382000 * R_tot * (T_s + 1) ^ 3 + 100 ≤ V := by
    have hL6 : (T_s + 1) ^ 6 ≤ (L + 1) ^ 16 := le_trans (Nat.pow_le_pow_left hT1 6) (Nat.pow_le_pow_right hL1_ge (by decide))
    have hL3 : (T_s + 1) ^ 3 ≤ (L + 1) ^ 16 := le_trans (Nat.pow_le_pow_left hT1 3) (Nat.pow_le_pow_right hL1_ge (by decide))
    have hP0W : P0 * (T_s + 1) ^ 2 ≤ 144000 * R_tot * (L + 1) ^ 16 := by
      calc P0 * (T_s + 1) ^ 2 = 144000 * R_tot * (T_s + 1) ^ 6 := by dsimp only [P0]; ring
        _ ≤ 144000 * R_tot * (L + 1) ^ 16 := Nat.mul_le_mul_left _ hL6
    have ha2W : a2 * (T_s + 1) ^ 2 ≤ P0 * (T_s + 1) ^ 2 := Nat.mul_le_mul_right _ ha2_le
    have h382 : 382000 * R_tot * (T_s + 1) ^ 3 ≤ 382000 * R_tot * (L + 1) ^ 16 := Nat.mul_le_mul_left _ hL3
    have hc1 : (64 * 144000 + 382000) * R_tot ≤ 4 * (144000 * R_tot) ^ 4 := by
      have h1 : 1 ≤ R_tot ^ 3 := Nat.one_le_pow 3 R_tot (by omega)
      have : 4 * (144000 * R_tot) ^ 4 = (4 * 144000 ^ 4 * R_tot ^ 3) * R_tot := by ring
      rw [this]; exact Nat.mul_le_mul_right _ (by nlinarith only [h1])
    have hC_ge : (64 * 144000 + 382000) * R_tot ≤ C_V := by dsimp only [C_V]; omega
    have hmul := Nat.mul_le_mul_right ((L + 1) ^ 16) hC_ge
    have hdist : 64 * (144000 * R_tot * (L + 1) ^ 16) + 382000 * R_tot * (L + 1) ^ 16 =
        (64 * 144000 + 382000) * R_tot * (L + 1) ^ 16 := by ring
    dsimp only [V]; rw [Nat.mul_assoc 32, Nat.mul_assoc 32]; omega
  have hlog : Nat.log 2 (P0 * P0 / 2 + 1) ≤ 10 * L + (C_V + 30) := by
    have h1 : P0 * P0 / 2 + 1 ≤ P0 ^ 2 + 1 := by have := Nat.div_le_self (P0 * P0) 2; rw [sq]; omega
    have h2 : P0 ^ 2 ≤ (144000 * R_tot) ^ 2 * (L + 1) ^ 8 := by
      calc P0 ^ 2 ≤ (144000 * R_tot * (L + 1) ^ 4) ^ 2 := Nat.pow_le_pow_left hP0_le 2
        _ = (144000 * R_tot) ^ 2 * (L + 1) ^ 8 := by ring
    have hC2 : (144000 * R_tot) ^ 2 ≤ C_V := by
      have : (144000 * R_tot) ^ 2 ≤ (144000 * R_tot) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      dsimp only [C_V]; omega
    have h3 : P0 * P0 / 2 + 1 ≤ C_V * 2 ^ (0 * (L + 1)) * (L + 1) ^ 8 + 1 := by
      simp only [Nat.zero_mul, pow_zero, mul_one]
      have := Nat.mul_le_mul_right ((L + 1) ^ 8) hC2
      omega
    have hlg := nat_log2_le_exp_poly h3
    generalize C_V = cv at hlg ⊢
    omega
  exact ⟨hP0_pos, ha2_pos, ha2_le, hsqrtV, hΔV, hmidV, hlog⟩

lemma snakeJitLoop_run (L V M_mem : ℕ) (xs rest : List ℕ) (M_q T_s P0 : ℕ)
    (hxs_len : xs.length ≤ L) (hxs_lt : ∀ x ∈ xs, x < 2 ^ L)
    (hrest : rest = xs.drop 5) (hxs_eq : xs.length = 5 + 9 * T_s)
    (hM_le : M_q ≤ T_s) (hTs_le : T_s ≤ L) (hP0_pos : 0 < P0)
    (hV_2L : 2 ^ L ≤ V) (hV_P0 : 16 * P0 + 2 * T_s + 20 ≤ V)
    (st0 : ImpState) (acc0 : List ℕ)
    (hblV : xs.length + acc0.length + 112 * T_s ≤ V) (hblM : xs.length + acc0.length + 112 * T_s ≤ M_mem)
    (ho : st0.out = []) (h3 : st0.regs 3 = M_q) (h4 : st0.regs 4 = T_s) (h6 : st0.regs 6 = P0)
    (h7 : st0.regs 7 = Nat.sqrt (P0 * P0 / 2)) (h13 : st0.regs 13 = xs.length) (h14 : st0.regs 14 = acc0.length)
    (hmi : ∀ j (hj : j < xs.length), memRead st0.mem j = xs[j])
    (hmo : ∀ j (hj : j < acc0.length), memRead st0.mem (xs.length + j) = acc0[j]) :
    let hJit := (List.range T_s).flatMap fun s =>
      if rest[9 * s + 3]?.getD 0 = 1 then snakeJitStepPauliInt P0 M_q T_s (rest[9 * s + 4]?.getD 0) s else []
    ∃ sf : ImpState,
      (BImp.forLoop 9 10 (.reg 4) snakeJitLoopBody).Run st0 sf (1 + 1 + (2 + T_s * (1800 + 8) + 4)) V M_mem ∧
      sf.out = [] ∧ sf.regs 3 = M_q ∧ sf.regs 4 = T_s ∧ sf.regs 6 = P0 ∧
      sf.regs 7 = Nat.sqrt (P0 * P0 / 2) ∧ sf.regs 13 = xs.length ∧
      sf.regs 14 = (acc0 ++ hJit.flatMap pauliTermIntToNats).length ∧
      hJit.length ≤ 8 * T_s ∧
      (∀ j (hj : j < xs.length), memRead sf.mem j = xs[j]) ∧
      (∀ j (hj : j < (acc0 ++ hJit.flatMap pauliTermIntToNats).length),
        memRead sf.mem (xs.length + j) = (acc0 ++ hJit.flatMap pauliTermIntToNats)[j]) := by
  intro hJit
  let jitPre : ℕ → List PauliXZTermInt := fun k => (List.range k).flatMap fun s =>
    if rest[9 * s + 3]?.getD 0 = 1 then snakeJitStepPauliInt P0 M_q T_s (rest[9 * s + 4]?.getD 0) s else []
  have hstep_len : ∀ s q, (snakeJitStepPauliInt P0 M_q T_s q s).length ≤ 8 := fun s q => by
    unfold snakeJitStepPauliInt mulClockProjInt; split_ifs <;> simp
  have hjit_len : ∀ k, (jitPre k).length ≤ 8 * k := fun k => by
    induction k with
    | zero => simp [jitPre]
    | succ k ih =>
        rw [show jitPre (k + 1) = jitPre k ++
          (if rest[9 * k + 3]?.getD 0 = 1 then snakeJitStepPauliInt P0 M_q T_s (rest[9 * k + 4]?.getD 0) k else [])
          from by simp [jitPre, List.range_succ, List.flatMap_append]]
        rw [List.length_append]; split_ifs
        · have := hstep_len k (rest[9 * k + 4]?.getD 0); omega
        · simp; omega
  have hfm14 : ∀ l : List PauliXZTermInt, (l.flatMap pauliTermIntToNats).length = 14 * l.length := fun l => by
    induction l with | nil => simp | cons _ tl ih => rw [List.flatMap_cons, List.length_append, ih]; simp [pauliTermIntToNats]; omega
  let Inv : ℕ → ImpState → Prop := fun k st =>
    st.out = [] ∧ st.regs 3 = M_q ∧ st.regs 4 = T_s ∧ st.regs 6 = P0 ∧
    st.regs 7 = Nat.sqrt (P0 * P0 / 2) ∧ st.regs 9 = k ∧ st.regs 13 = xs.length ∧
    st.regs 14 = (acc0 ++ (jitPre k).flatMap pauliTermIntToNats).length ∧
    (∀ j (hj : j < xs.length), memRead st.mem j = xs[j]) ∧
    (∀ j (hj : j < (acc0 ++ (jitPre k).flatMap pauliTermIntToNats).length),
      memRead st.mem (xs.length + j) = (acc0 ++ (jitPre k).flatMap pauliTermIntToNats)[j])
  obtain ⟨sf, hInvF, hRunF⟩ := BImp.Run.forLoop (i := 9) (limReg := 10) (lim := .reg 4)
    (body := snakeJitLoopBody) (s := st0) (N := T_s) (K := 1800) (V := V) (M := M_mem) Inv
    (by simp [RExpr.eval, h4]) (by simp [RExpr.maxVal, h4]; omega) (by omega)
    (⟨ho, by simp [ImpState.setReg, h3], by simp [ImpState.setReg, h4], by simp [ImpState.setReg, h6],
      by simp [ImpState.setReg, h7], by simp [ImpState.setReg], by simp [ImpState.setReg, h13],
      by simpa [ImpState.setReg, jitPre] using h14, hmi, by simpa [jitPre] using hmo⟩)
    (fun k hk st hinv => by
      rcases hinv with ⟨hos, h3s, h4s, h6s, h7s, h9s, h13s, h14s, hmis, hmos⟩
      have hrest_get : ∀ d (hd : d < 9), rest[9 * k + d]?.getD 0 = xs[5 + 9 * k + d]'(by omega) := fun d hd => by
        rw [hrest, List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
        simp only [Option.getD_some]; congr 1; omega
      let hasJ := rest[9 * k + 3]?.getD 0
      let jitQ := rest[9 * k + 4]?.getD 0
      have hhj_eq : hasJ = xs[8 + 9 * k]'(by omega) := by simpa [hasJ, show 5 + 9 * k + 3 = 8 + 9 * k by omega] using hrest_get 3 (by omega)
      have hjq_eq : jitQ = xs[9 + 9 * k]'(by omega) := by simpa [jitQ, show 5 + 9 * k + 4 = 9 + 9 * k by omega] using hrest_get 4 (by omega)
      have hhj_lt : hasJ < 2 ^ L := hhj_eq ▸ hxs_lt _ (List.getElem_mem _)
      have hjq_lt : jitQ < 2 ^ L := hjq_eq ▸ hxs_lt _ (List.getElem_mem _)
      have hld1 := BImp.Run.assign (dst := 11) (e := .load (.add (.const 8) (.mul (.const 9) (.reg 9))))
        (s := st) (v := hasJ) (V := V) (M := M_mem)
        (by simp [RExpr.eval, h9s, hmis (8 + 9 * k) (by omega), hhj_eq])
        (by simp [RExpr.maxVal, RExpr.eval, h9s, hmis (8 + 9 * k) (by omega), hhj_eq]; omega)
      let s1 := st.setReg 11 hasJ
      have hld2 := BImp.Run.assign (dst := 12) (e := .load (.add (.const 9) (.mul (.const 9) (.reg 9))))
        (s := s1) (v := jitQ) (V := V) (M := M_mem)
        (by simp [RExpr.eval, s1, ImpState.setReg, h9s, hmis (9 + 9 * k) (by omega), hjq_eq])
        (by simp [RExpr.maxVal, RExpr.eval, s1, ImpState.setReg, h9s, hmis (9 + 9 * k) (by omega), hjq_eq]; omega)
      let s2 := s1.setReg 12 jitQ
      let curAcc := acc0 ++ (jitPre k).flatMap pauliTermIntToNats
      have hcur_le : curAcc.length ≤ acc0.length + 112 * k := by
        dsimp only [curAcc]; rw [List.length_append, hfm14]; have := hjit_len k; omega
      by_cases hj1 : hasJ = 1
      · by_cases hk0 : k = 0
        · -- `s = 0`: 4 terms
          have hr1 := BImp.Run.assign (dst := 1) (e := .mul (.const 8) (.reg 6)) (s := s2) (v := 8 * P0) (V := V) (M := M_mem)
            (by simp [RExpr.eval, s2, s1, ImpState.setReg, h6s])
            (by simp [RExpr.maxVal, RExpr.eval, s2, s1, ImpState.setReg, h6s]; omega)
          let s3 := s2.setReg 1 (8 * P0)
          have hr2 := BImp.Run.assign (dst := 2) (e := .add (.reg 1) (.const 1)) (s := s3) (v := 8 * P0 + 1) (V := V) (M := M_mem)
            (by simp [RExpr.eval, s3, ImpState.setReg])
            (by simp [RExpr.maxVal, RExpr.eval, s3, ImpState.setReg]; omega)
          let s4 := s3.setReg 2 (8 * P0 + 1)
          have h4P_pos : 0 < 4 * P0 := by omega
          have hencP : 8 * P0 = encZ ((4 * P0 : ℕ) : ℤ) := by rw [encZ_ofNat]; omega
          have hencN : 8 * P0 + 1 = encZ (-((4 * P0 : ℕ) : ℤ)) := by rw [encZ_neg_pos h4P_pos]; omega
          let t0 : PauliXZTermInt := ⟨((4 * P0 : ℕ) : ℤ), []⟩
          let t1 : PauliXZTermInt := ⟨-((4 * P0 : ℕ) : ℤ), [(jitQ, false)]⟩
          let t2 : PauliXZTermInt := ⟨((4 * P0 : ℕ) : ℤ), [(M_q, false)]⟩
          let t3 : PauliXZTermInt := ⟨-((4 * P0 : ℕ) : ℤ), [(M_q, false), (jitQ, false)]⟩
          have h14_len : ∀ tm : PauliXZTermInt, (pauliTermIntToNats tm).length = 14 := fun _ => rfl
          obtain ⟨p1, hp1, ho1, h14_1, hregs1, hlo1, hhi1⟩ := emitPauliTerm14_run (.reg 1) [] s4 xs.length curAcc t0 V M_mem
            (by simp [s4, s3, s2, s1, ImpState.setReg, h13s]) (by simp [s4, s3, s2, s1, ImpState.setReg, h14s, curAcc])
            rfl rfl (by simp [RExpr.steps]) (by simp) (by simp) (by simp)
            (by simp [RExpr.maxVal, s4, s3, ImpState.setReg]; omega) (by simp) (by simp only [List.length_nil]; omega) (by omega)
            (by simp [RExpr.eval, s4, s3, ImpState.setReg, hencP, t0]) (by simp [t0]) (by simp) (by omega) (by omega) hmos
          obtain ⟨p2, hp2, ho2, h14_2, hregs2, hlo2, hhi2⟩ := emitPauliTerm14_run (.reg 2) [(.reg 12, 0)] p1 xs.length (curAcc ++ pauliTermIntToNats t0) t1 V M_mem
            (by rw [hregs1 13 (by decide)]; simp [s4, s3, s2, s1, ImpState.setReg, h13s]) h14_1
            rfl rfl (by simp [RExpr.steps]) (by simp [RExpr.noReg]) (by simp [RExpr.noLoad]) (by simp [RExpr.steps])
            (by simp [RExpr.maxVal, hregs1 2 (by decide), s4, ImpState.setReg]; omega)
            (by intro p hp; simp at hp; subst hp; simp [RExpr.maxVal, hregs1 12 (by decide), s4, s3, s2, ImpState.setReg]; omega)
            (by simp only [List.length_cons, List.length_nil]; omega) (by omega) (by simp [RExpr.eval, hregs1 2 (by decide), s4, ImpState.setReg, hencN, t1])
            (by simp [RExpr.eval, hregs1 12 (by decide), s4, s3, s2, ImpState.setReg, t1]) (by simp)
            (by simp [h14_len]; omega) (by simp [h14_len]; omega) hhi1
          obtain ⟨p3, hp3, ho3, h14_3, hregs3, hlo3, hhi3⟩ := emitPauliTerm14_run (.reg 1) [(.reg 3, 0)] p2 xs.length (curAcc ++ pauliTermIntToNats t0 ++ pauliTermIntToNats t1) t2 V M_mem
            (by rw [hregs2 13 (by decide), hregs1 13 (by decide)]; simp [s4, s3, s2, s1, ImpState.setReg, h13s]) h14_2
            rfl rfl (by simp [RExpr.steps]) (by simp [RExpr.noReg]) (by simp [RExpr.noLoad]) (by simp [RExpr.steps])
            (by simp [RExpr.maxVal, hregs2 1 (by decide), hregs1 1 (by decide), s4, s3, ImpState.setReg]; omega)
            (by intro p hp; simp at hp; subst hp; simp [RExpr.maxVal, hregs2 3 (by decide), hregs1 3 (by decide), s4, s3, s2, s1, ImpState.setReg, h3s]; omega)
            (by simp only [List.length_cons, List.length_nil]; omega) (by omega) (by simp [RExpr.eval, hregs2 1 (by decide), hregs1 1 (by decide), s4, s3, ImpState.setReg, hencP, t2])
            (by simp [RExpr.eval, hregs2 3 (by decide), hregs1 3 (by decide), s4, s3, s2, s1, ImpState.setReg, h3s, t2]) (by simp)
            (by simp [h14_len]; omega) (by simp [h14_len]; omega) hhi2
          obtain ⟨p4, hp4, ho4, h14_4, hregs4, hlo4, hhi4⟩ := emitPauliTerm14_run (.reg 2) [(.reg 3, 0), (.reg 12, 0)] p3 xs.length
            (curAcc ++ pauliTermIntToNats t0 ++ pauliTermIntToNats t1 ++ pauliTermIntToNats t2) t3 V M_mem
            (by rw [hregs3 13 (by decide), hregs2 13 (by decide), hregs1 13 (by decide)]; simp [s4, s3, s2, s1, ImpState.setReg, h13s]) h14_3
            rfl rfl (by simp [RExpr.steps]) (by simp [RExpr.noReg]) (by simp [RExpr.noLoad]) (by simp [RExpr.steps])
            (by simp [RExpr.maxVal, hregs3 2 (by decide), hregs2 2 (by decide), hregs1 2 (by decide), s4, ImpState.setReg]; omega)
            (by intro p hp; simp at hp; rcases hp with rfl | rfl
                · simp [RExpr.maxVal, hregs3 3 (by decide), hregs2 3 (by decide), hregs1 3 (by decide), s4, s3, s2, s1, ImpState.setReg, h3s]; omega
                · simp [RExpr.maxVal, hregs3 12 (by decide), hregs2 12 (by decide), hregs1 12 (by decide), s4, s3, s2, ImpState.setReg]; omega)
            (by simp only [List.length_cons, List.length_nil]; omega) (by omega) (by simp [RExpr.eval, hregs3 2 (by decide), hregs2 2 (by decide), hregs1 2 (by decide), s4, ImpState.setReg, hencN, t3])
            (by simp [RExpr.eval, hregs3 3 (by decide), hregs2 3 (by decide), hregs1 3 (by decide),
                      hregs3 12 (by decide), hregs2 12 (by decide), hregs1 12 (by decide), s4, s3, s2, s1, ImpState.setReg, h3s, t3])
            (by simp) (by simp [h14_len]; omega) (by simp [h14_len]; omega) hhi3
          have hif0 := BImp.Run.ifNz_true (c := .eq (.reg 9) (.const 0))
            (e := bSeq [
              .assign 1 (.mul (.const 4) (.reg 6)),
              .assign 2 (.add (.reg 1) (.const 1)),
              .assign 8 (.sub (.add (.reg 3) (.reg 9)) (.const 1)),
              .assign 15 (.add (.reg 3) (.reg 9)),
              emitPauliTerm14 (.reg 1) [],
              emitPauliTerm14 (.reg 2) [(.reg 12, 0)],
              emitPauliTerm14 (.reg 2) [(.reg 8, 0)],
              emitPauliTerm14 (.reg 1) [(.reg 8, 0), (.reg 12, 0)],
              emitPauliTerm14 (.reg 1) [(.reg 15, 0)],
              emitPauliTerm14 (.reg 2) [(.reg 15, 0), (.reg 12, 0)],
              emitPauliTerm14 (.reg 2) [(.reg 15, 0), (.reg 8, 0)],
              emitPauliTerm14 (.reg 1) [(.reg 15, 0), (.reg 8, 0), (.reg 12, 0)]
            ])
            (by simp [RExpr.eval, s2, s1, ImpState.setReg, h9s, hk0])
            (by simp [RExpr.maxVal, s2, s1, ImpState.setReg, h9s, hk0]; omega)
            (hr1.seq (hr2.seq (hp1.seq (hp2.seq (hp3.seq (hp4.seq (BImp.Run.skip p4 V M_mem)))))))
          have hif1 := BImp.Run.ifNz_true (c := .eq (.reg 11) (.const 1)) (e := .skip)
            (by simp [RExpr.eval, s2, s1, ImpState.setReg, hj1])
            (by simp [RExpr.maxVal, s2, s1, ImpState.setReg, hj1]; omega) hif0
          have hjit_eq : snakeJitStepPauliInt P0 M_q T_s jitQ 0 = [t0, t1, t2, t3] := by
            unfold snakeJitStepPauliInt mulClockProjInt
            simp only [lt_self_iff_false, ↓reduceIte, Nat.add_zero, Bool.false_eq_true, List.map_cons, List.map_nil,
              List.cons_append, List.nil_append, one_mul, t0, t1, t2, t3]
            have h1 : (8 * (P0 : ℤ)) / 2 = ((4 * P0 : ℕ) : ℤ) := by push_cast; omega
            have h2 : (-(8 * (P0 : ℤ))) / 2 = -((4 * P0 : ℕ) : ℤ) := by push_cast; omega
            simp [h1, h2]
          have happ : acc0 ++ (jitPre (k + 1)).flatMap pauliTermIntToNats =
              curAcc ++ pauliTermIntToNats t0 ++ pauliTermIntToNats t1 ++ pauliTermIntToNats t2 ++ pauliTermIntToNats t3 := by
            have hj1' : rest[9 * 0 + 3]?.getD 0 = 1 := by simpa [hasJ, hk0] using hj1
            have hjq' : rest[9 * 0 + 4]?.getD 0 = jitQ := by simp [jitQ, hk0]
            simp only [jitPre, curAcc, List.range_succ, List.flatMap_append, List.flatMap_singleton,
              hk0, hj1', hjq', ↓reduceIte, hjit_eq, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, List.append_assoc]
          have hpres : ∀ r, r ≠ 1 → r ≠ 2 → r ≠ 11 → r ≠ 12 → r ≠ 14 → p4.regs r = st.regs r := fun r h1' h2' h11' h12' h14' => by
            rw [hregs4 r h14', hregs3 r h14', hregs2 r h14', hregs1 r h14']
            simp [s4, s3, s2, s1, ImpState.setReg, Function.update_of_ne, h1', h2', h11', h12']
          refine ⟨p4, (hld1.seq (hld2.seq (hif1.seq (BImp.Run.skip p4 V M_mem)))).mono (by decide) le_rfl le_rfl,
            ho4.trans (ho3.trans (ho2.trans (ho1.trans hos))),
            by simp [ImpState.setReg, hpres 3 (by decide) (by decide) (by decide) (by decide) (by decide), h3s],
            by simp [ImpState.setReg, hpres 4 (by decide) (by decide) (by decide) (by decide) (by decide), h4s],
            by simp [ImpState.setReg, hpres 6 (by decide) (by decide) (by decide) (by decide) (by decide), h6s],
            by simp [ImpState.setReg, hpres 7 (by decide) (by decide) (by decide) (by decide) (by decide), h7s],
            by simp [ImpState.setReg],
            by simp [ImpState.setReg, hpres 13 (by decide) (by decide) (by decide) (by decide) (by decide), h13s],
            by rw [happ]; simp [ImpState.setReg, h14_4],
            fun j hj => by change memRead p4.mem j = xs[j]; rw [hlo4 j hj, hlo3 j hj, hlo2 j hj, hlo1 j hj]; exact hmis j hj,
            by rw [happ]; exact hhi4⟩
        · -- `s > 0`: 8 terms
          have hr1 := BImp.Run.assign (dst := 1) (e := .mul (.const 4) (.reg 6)) (s := s2) (v := 4 * P0) (V := V) (M := M_mem)
            (by simp [RExpr.eval, s2, s1, ImpState.setReg, h6s])
            (by simp [RExpr.maxVal, RExpr.eval, s2, s1, ImpState.setReg, h6s]; omega)
          let s3 := s2.setReg 1 (4 * P0)
          have hr2 := BImp.Run.assign (dst := 2) (e := .add (.reg 1) (.const 1)) (s := s3) (v := 4 * P0 + 1) (V := V) (M := M_mem)
            (by simp [RExpr.eval, s3, ImpState.setReg])
            (by simp [RExpr.maxVal, RExpr.eval, s3, ImpState.setReg]; omega)
          let s4 := s3.setReg 2 (4 * P0 + 1)
          have hr8 := BImp.Run.assign (dst := 8) (e := .sub (.add (.reg 3) (.reg 9)) (.const 1)) (s := s4) (v := M_q + k - 1) (V := V) (M := M_mem)
            (by simp [RExpr.eval, s4, s3, s2, s1, ImpState.setReg, h3s, h9s])
            (by simp [RExpr.maxVal, RExpr.eval, s4, s3, s2, s1, ImpState.setReg, h3s, h9s]; omega)
          let s5 := s4.setReg 8 (M_q + k - 1)
          have hr15 := BImp.Run.assign (dst := 15) (e := .add (.reg 3) (.reg 9)) (s := s5) (v := M_q + k) (V := V) (M := M_mem)
            (by simp [RExpr.eval, s5, s4, s3, s2, s1, ImpState.setReg, h3s, h9s])
            (by simp [RExpr.maxVal, RExpr.eval, s5, s4, s3, s2, s1, ImpState.setReg, h3s, h9s]; omega)
          let s6 := s5.setReg 15 (M_q + k)
          have h2P_pos : 0 < 2 * P0 := by omega
          have hencP : 4 * P0 = encZ ((2 * P0 : ℕ) : ℤ) := by rw [encZ_ofNat]; omega
          have hencN : 4 * P0 + 1 = encZ (-((2 * P0 : ℕ) : ℤ)) := by rw [encZ_neg_pos h2P_pos]; omega
          let t0 : PauliXZTermInt := ⟨((2 * P0 : ℕ) : ℤ), []⟩
          let t1 : PauliXZTermInt := ⟨-((2 * P0 : ℕ) : ℤ), [(jitQ, false)]⟩
          let t2 : PauliXZTermInt := ⟨-((2 * P0 : ℕ) : ℤ), [(M_q + k - 1, false)]⟩
          let t3 : PauliXZTermInt := ⟨((2 * P0 : ℕ) : ℤ), [(M_q + k - 1, false), (jitQ, false)]⟩
          let t4 : PauliXZTermInt := ⟨((2 * P0 : ℕ) : ℤ), [(M_q + k, false)]⟩
          let t5 : PauliXZTermInt := ⟨-((2 * P0 : ℕ) : ℤ), [(M_q + k, false), (jitQ, false)]⟩
          let t6 : PauliXZTermInt := ⟨-((2 * P0 : ℕ) : ℤ), [(M_q + k, false), (M_q + k - 1, false)]⟩
          let t7 : PauliXZTermInt := ⟨((2 * P0 : ℕ) : ℤ), [(M_q + k, false), (M_q + k - 1, false), (jitQ, false)]⟩
          have hstep_j : ∀ (stj : ImpState) (ca : List ℕ) (rC : Fin 16) (ops : List (RExpr × ℕ)) (tm : PauliXZTermInt),
              stj.out = [] → (∀ r, r ≠ 14 → stj.regs r = s6.regs r) →
              stj.regs 14 = ca.length → ca.length ≤ acc0.length + 112 * k + 98 →
              (∀ j (hj : j < xs.length), memRead stj.mem j = xs[j]) →
              (∀ j (hj : j < ca.length), memRead stj.mem (xs.length + j) = ca[j]) →
              rC ≠ 14 → s6.regs rC ≤ V → s6.regs rC = encZ tm.coeff →
              (∀ p ∈ ops, p.1.noReg 14 = true ∧ p.1.noLoad = true ∧ p.1.steps ≤ 5 ∧ p.1.maxVal s6.regs s6.mem ≤ V ∧ (p.2 = 0 ∨ p.2 = 1)) →
              ops.length ≤ 3 → ops.map (fun p => (p.1.eval s6.regs s6.mem, decide (p.2 = 1))) = tm.ops →
              ∃ stj' : ImpState,
                (emitPauliTerm14 (.reg rC) ops).Run stj stj' 200 V M_mem ∧
                stj'.out = [] ∧ stj'.regs 14 = (ca ++ pauliTermIntToNats tm).length ∧
                (∀ r, r ≠ 14 → stj'.regs r = s6.regs r) ∧
                (∀ j (hj : j < xs.length), memRead stj'.mem j = xs[j]) ∧
                (∀ j (hj : j < (ca ++ pauliTermIntToNats tm).length), memRead stj'.mem (xs.length + j) = (ca ++ pauliTermIntToNats tm)[j]) := by
            intro stj ca rC ops tm hoj hregj h14j hcal hmij hmoj hrC14 hrCV hrCe hops holen hoe
            have he_eq : ∀ e : RExpr, e.noReg 14 = true → e.noLoad = true →
                e.eval stj.regs stj.mem = e.eval s6.regs s6.mem ∧ e.maxVal stj.regs stj.mem = e.maxVal s6.regs s6.mem := by
              intro e; induction e with
              | const _ => intro _ _; exact ⟨rfl, rfl⟩
              | reg r => intro h14' _; simp only [RExpr.noReg, bne_iff_ne] at h14'; have h := hregj r h14'; exact ⟨h, h⟩
              | load _ => intro _ h; simp [RExpr.noLoad] at h
              | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | mod a b iha ihb
              | eq a b iha ihb | lt a b iha ihb =>
                  intro h14' hl; simp only [RExpr.noReg, RExpr.noLoad, Bool.and_eq_true] at h14' hl
                  have ha := iha h14'.1 hl.1; have hb := ihb h14'.2 hl.2
                  simp [RExpr.eval, RExpr.maxVal, ha.1, ha.2, hb.1, hb.2]
            obtain ⟨stj', hr, ho', h14', hregs', hlo', hhi'⟩ := emitPauliTerm14_run (.reg rC) ops stj xs.length ca tm V M_mem
              (by rw [hregj 13 (by decide)]; simp [s6, s5, s4, s3, s2, s1, ImpState.setReg, h13s]) h14j
              (by simp [RExpr.noReg, bne_iff_ne, hrC14]) rfl (by simp [RExpr.steps])
              (fun p hp => (hops p hp).1) (fun p hp => (hops p hp).2.1) (fun p hp => (hops p hp).2.2.1)
              (by simp [RExpr.maxVal, hregj rC hrC14, hrCV])
              (fun p hp => by rw [(he_eq p.1 (hops p hp).1 (hops p hp).2.1).2]; exact (hops p hp).2.2.2.1)
              (by omega) (by omega) (by simp [RExpr.eval, hregj rC hrC14, hrCe])
              (by rw [← hoe]; refine List.map_congr_left fun p hp => ?_; rw [(he_eq p.1 (hops p hp).1 (hops p hp).2.1).1])
              (fun p hp => (hops p hp).2.2.2.2) (by omega) (by omega) hmoj
            exact ⟨stj', hr, ho'.trans hoj, h14', fun r hr => (hregs' r hr).trans (hregj r hr),
              fun j hj => (hlo' j hj).trans (hmij j hj), hhi'⟩
          have hreg_p : ∀ r : Fin 16, r = 8 ∨ r = 12 ∨ r = 15 →
              (RExpr.reg r).noReg 14 = true ∧ (RExpr.reg r).noLoad = true ∧ (RExpr.reg r).steps ≤ 5 ∧
              (RExpr.reg r).maxVal s6.regs s6.mem ≤ V ∧ (0 = 0 ∨ 0 = 1) := fun r hr => by
            rcases hr with rfl | rfl | rfl <;>
              exact ⟨rfl, rfl, by simp [RExpr.steps], by simp [RExpr.maxVal, s6, s5, s4, s3, s2, ImpState.setReg]; omega, Or.inl rfl⟩
          have h14_len : ∀ tm : PauliXZTermInt, (pauliTermIntToNats tm).length = 14 := fun _ => rfl
          have hs6_1 : s6.regs 1 = 4 * P0 := by simp [s6, s5, s4, s3, ImpState.setReg]
          have hs6_2 : s6.regs 2 = 4 * P0 + 1 := by simp [s6, s5, s4, ImpState.setReg]
          obtain ⟨p1, hp1, ho1, h14_1, hregs1, hlo1, hhi1⟩ := hstep_j s6 curAcc 1 [] t0 hos (fun _ _ => rfl)
            (by simp [s6, s5, s4, s3, s2, s1, ImpState.setReg, h14s, curAcc]) (by omega) hmis hmos (by decide)
            (by rw [hs6_1]; omega) (by rw [hs6_1, hencP]) (by simp) (by simp) (by simp [t0])
          obtain ⟨p2, hp2, ho2, h14_2, hregs2, hlo2, hhi2⟩ := hstep_j p1 _ 2 [(.reg 12, 0)] t1 ho1 hregs1 h14_1
            (by simp [h14_len]; omega) hlo1 hhi1 (by decide) (by rw [hs6_2]; omega) (by rw [hs6_2, hencN])
            (by intro p hp; simp at hp; subst hp; exact hreg_p 12 (Or.inr (Or.inl rfl))) (by simp)
            (by simp [RExpr.eval, s6, s5, s4, s3, s2, ImpState.setReg, t1])
          obtain ⟨p3, hp3, ho3, h14_3, hregs3, hlo3, hhi3⟩ := hstep_j p2 _ 2 [(.reg 8, 0)] t2 ho2 hregs2 h14_2
            (by simp [h14_len]; omega) hlo2 hhi2 (by decide) (by rw [hs6_2]; omega) (by rw [hs6_2, hencN])
            (by intro p hp; simp at hp; subst hp; exact hreg_p 8 (Or.inl rfl)) (by simp)
            (by simp [RExpr.eval, s6, s5, ImpState.setReg, t2])
          obtain ⟨p4, hp4, ho4, h14_4, hregs4, hlo4, hhi4⟩ := hstep_j p3 _ 1 [(.reg 8, 0), (.reg 12, 0)] t3 ho3 hregs3 h14_3
            (by simp [h14_len]; omega) hlo3 hhi3 (by decide) (by rw [hs6_1]; omega) (by rw [hs6_1, hencP])
            (by intro p hp; simp at hp; rcases hp with rfl | rfl; exact hreg_p 8 (Or.inl rfl); exact hreg_p 12 (Or.inr (Or.inl rfl)))
            (by simp) (by simp [RExpr.eval, s6, s5, s4, s3, s2, ImpState.setReg, t3])
          obtain ⟨p5, hp5, ho5, h14_5, hregs5, hlo5, hhi5⟩ := hstep_j p4 _ 1 [(.reg 15, 0)] t4 ho4 hregs4 h14_4
            (by simp [h14_len]; omega) hlo4 hhi4 (by decide) (by rw [hs6_1]; omega) (by rw [hs6_1, hencP])
            (by intro p hp; simp at hp; subst hp; exact hreg_p 15 (Or.inr (Or.inr rfl))) (by simp)
            (by simp [RExpr.eval, s6, ImpState.setReg, t4])
          obtain ⟨p6, hp6, ho6, h14_6, hregs6, hlo6, hhi6⟩ := hstep_j p5 _ 2 [(.reg 15, 0), (.reg 12, 0)] t5 ho5 hregs5 h14_5
            (by simp [h14_len]; omega) hlo5 hhi5 (by decide) (by rw [hs6_2]; omega) (by rw [hs6_2, hencN])
            (by intro p hp; simp at hp; rcases hp with rfl | rfl; exact hreg_p 15 (Or.inr (Or.inr rfl)); exact hreg_p 12 (Or.inr (Or.inl rfl)))
            (by simp) (by simp [RExpr.eval, s6, s5, s4, s3, s2, ImpState.setReg, t5])
          obtain ⟨p7, hp7, ho7, h14_7, hregs7, hlo7, hhi7⟩ := hstep_j p6 _ 2 [(.reg 15, 0), (.reg 8, 0)] t6 ho6 hregs6 h14_6
            (by simp [h14_len]; omega) hlo6 hhi6 (by decide) (by rw [hs6_2]; omega) (by rw [hs6_2, hencN])
            (by intro p hp; simp at hp; rcases hp with rfl | rfl; exact hreg_p 15 (Or.inr (Or.inr rfl)); exact hreg_p 8 (Or.inl rfl))
            (by simp) (by simp [RExpr.eval, s6, s5, ImpState.setReg, t6])
          obtain ⟨p8, hp8, ho8, h14_8, hregs8, hlo8, hhi8⟩ := hstep_j p7 _ 1 [(.reg 15, 0), (.reg 8, 0), (.reg 12, 0)] t7 ho7 hregs7 h14_7
            (by simp [h14_len]; omega) hlo7 hhi7 (by decide) (by rw [hs6_1]; omega) (by rw [hs6_1, hencP])
            (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl
                exact hreg_p 15 (Or.inr (Or.inr rfl)); exact hreg_p 8 (Or.inl rfl); exact hreg_p 12 (Or.inr (Or.inl rfl)))
            (by simp) (by simp [RExpr.eval, s6, s5, s4, s3, s2, ImpState.setReg, t7])
          have hjit_eq : snakeJitStepPauliInt P0 M_q T_s jitQ k = [t0, t1, t2, t3, t4, t5, t6, t7] := by
            have hkpos : 0 < k := by omega
            unfold snakeJitStepPauliInt mulClockProjInt
            simp only [hkpos, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.map_nil,
              List.map_append, List.cons_append, List.nil_append, one_mul, neg_mul, t0, t1, t2, t3, t4, t5, t6, t7]
            have h1 : (8 * (P0 : ℤ)) / 2 / 2 = ((2 * P0 : ℕ) : ℤ) := by push_cast; omega
            have h2 : (-(8 * (P0 : ℤ))) / 2 / 2 = -((2 * P0 : ℕ) : ℤ) := by push_cast; omega
            have h3 : (-((8 * (P0 : ℤ)) / 2)) / 2 = -((2 * P0 : ℕ) : ℤ) := by push_cast; omega
            have h4 : (-((-(8 * (P0 : ℤ))) / 2)) / 2 = ((2 * P0 : ℕ) : ℤ) := by push_cast; omega
            simp [h1, h2, h3, h4]
          have happ : acc0 ++ (jitPre (k + 1)).flatMap pauliTermIntToNats =
              curAcc ++ pauliTermIntToNats t0 ++ pauliTermIntToNats t1 ++ pauliTermIntToNats t2 ++ pauliTermIntToNats t3 ++
              pauliTermIntToNats t4 ++ pauliTermIntToNats t5 ++ pauliTermIntToNats t6 ++ pauliTermIntToNats t7 := by
            simp only [jitPre, curAcc, List.range_succ, List.flatMap_append, List.flatMap_singleton,
              show rest[9 * k + 3]?.getD 0 = 1 from hj1, show rest[9 * k + 4]?.getD 0 = jitQ from rfl,
              ↓reduceIte, hjit_eq, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, List.append_assoc]
          have hpres : ∀ r, r ≠ 1 → r ≠ 2 → r ≠ 8 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → p8.regs r = st.regs r :=
            fun r h1' h2' h8' h11' h12' h14' h15' => by
              rw [hregs8 r h14']
              simp [s6, s5, s4, s3, s2, s1, ImpState.setReg, Function.update_of_ne, h1', h2', h8', h11', h12', h15']
          refine ⟨p8, ?_,
            ho8,
            by simp [ImpState.setReg, hpres 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h3s],
            by simp [ImpState.setReg, hpres 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h4s],
            by simp [ImpState.setReg, hpres 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h6s],
            by simp [ImpState.setReg, hpres 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h7s],
            by simp [ImpState.setReg],
            by simp [ImpState.setReg, hpres 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h13s],
            by rw [happ]; simp [ImpState.setReg, h14_8],
            fun j hj => by change memRead p8.mem j = xs[j]; exact hlo8 j hj,
            by rw [happ]; exact hhi8⟩
          dsimp only [snakeJitLoopBody, bSeq]
          exact BImp.Run.of_exists_le ⟨_,
            hld1.seq (hld2.seq ((BImp.Run.ifNz_true (c := .eq (.reg 11) (.const 1))
              (by simp [RExpr.eval, s2, s1, ImpState.setReg, hj1])
              (by simp [RExpr.maxVal, s2, s1, ImpState.setReg, hj1]; omega)
              (BImp.Run.ifNz_false (c := .eq (.reg 9) (.const 0))
                (by simp [RExpr.eval, s2, s1, ImpState.setReg, h9s, hk0])
                (by simp [RExpr.maxVal, s2, s1, ImpState.setReg, h9s]; omega)
                (hr1.seq (hr2.seq (hr8.seq (hr15.seq (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq (hp7.seq (hp8.seq (BImp.Run.skip p8 V M_mem))))))))))))))).seq (BImp.Run.skip p8 V M_mem))),
            by decide⟩
      · -- `hasJ ≠ 1`: skip
        have happ : jitPre (k + 1) = jitPre k := by
          simp only [jitPre, List.range_succ, List.flatMap_append, List.flatMap_singleton,
            show rest[9 * k + 3]?.getD 0 ≠ 1 from hj1, ↓reduceIte, List.append_nil]
        refine ⟨s2, ?_,
          hos, by simp [s2, s1, ImpState.setReg, h3s], by simp [s2, s1, ImpState.setReg, h4s],
          by simp [s2, s1, ImpState.setReg, h6s], by simp [s2, s1, ImpState.setReg, h7s],
          by simp [ImpState.setReg], by simp [s2, s1, ImpState.setReg, h13s],
          by rw [happ]; simp [s2, s1, ImpState.setReg, h14s], hmis, by rw [happ]; exact hmos⟩
        dsimp only [snakeJitLoopBody, bSeq]
        exact BImp.Run.of_exists_le ⟨_,
          hld1.seq (hld2.seq ((BImp.Run.ifNz_false (c := .eq (.reg 11) (.const 1))
            (by simp [RExpr.eval, s2, s1, ImpState.setReg, hj1])
            (by simp [RExpr.maxVal, s2, s1, ImpState.setReg]; omega) (BImp.Run.skip s2 V M_mem)).seq (BImp.Run.skip s2 V M_mem))),
          by decide⟩)
  rcases hInvF with ⟨hoF, h3F, h4F, h6F, h7F, _, h13F, h14F, hmiF, hmoF⟩
  exact ⟨sf, hRunF, hoF, h3F, h4F, h6F, h7F, h13F, h14F, hjit_len T_s, hmiF, hmoF⟩

set_option maxHeartbeats 400000 in
lemma snakePropLoop_run (L V M_mem : ℕ) (xs rest : List ℕ) (M_q T_s P0 a2 : ℕ)
    (hxs_len : xs.length ≤ L) (hxs_lt : ∀ x ∈ xs, x < 2 ^ L)
    (hrest : rest = xs.drop 5) (hxs_eq : xs.length = 5 + 9 * T_s)
    (hM_le : M_q ≤ T_s) (hTs_le : T_s ≤ L) (hP0_pos : 0 < P0) (ha2_pos : 0 < a2)
    (hVal : 32 * P0 * (T_s + 1) ^ 2 + 32 * a2 * (T_s + 1) ^ 2 + 4 * 2 ^ L + 4 * T_s + 100 ≤ V)
    (st0 : ImpState) (acc0 : List ℕ)
    (hblV : xs.length + acc0.length + 504 * T_s ≤ V) (hblM : xs.length + acc0.length + 504 * T_s ≤ M_mem)
    (ho : st0.out = []) (h1 : st0.regs 1 = P0 * (T_s + 1) ^ 2) (h2 : st0.regs 2 = a2 * (T_s + 1) ^ 2)
    (h3 : st0.regs 3 = M_q) (h4 : st0.regs 4 = T_s) (h6 : st0.regs 6 = P0)
    (h13 : st0.regs 13 = xs.length) (h14 : st0.regs 14 = acc0.length)
    (hmi : ∀ j (hj : j < xs.length), memRead st0.mem j = xs[j])
    (hmo : ∀ j (hj : j < acc0.length), memRead st0.mem (xs.length + j) = acc0[j]) :
    let hProp := (List.range T_s).flatMap fun t =>
      snakePropStepPauliInt P0 a2 M_q T_s t (rest[9 * t + 5]?.getD 0) (rest[9 * t + 6]?.getD 0) (rest[9 * t + 7]?.getD 0) (rest[9 * t + 8]?.getD 0)
    ∃ sf : ImpState,
      (BImp.forLoop 9 10 (.reg 4) snakePropLoopBody).Run st0 sf (1 + 1 + (2 + T_s * (8500 + 8) + 4)) V M_mem ∧
      sf.out = [] ∧ sf.regs 3 = M_q ∧ sf.regs 4 = T_s ∧ sf.regs 6 = P0 ∧ sf.regs 13 = xs.length ∧
      sf.regs 14 = (acc0 ++ hProp.flatMap pauliTermIntToNats).length ∧
      hProp.length ≤ 36 * T_s ∧
      (∀ j (hj : j < xs.length), memRead sf.mem j = xs[j]) ∧
      (∀ j (hj : j < (acc0 ++ hProp.flatMap pauliTermIntToNats).length),
        memRead sf.mem (xs.length + j) = (acc0 ++ hProp.flatMap pauliTermIntToNats)[j]) := by
  intro hProp
  let propPre : ℕ → List PauliXZTermInt := fun k => (List.range k).flatMap fun t =>
    snakePropStepPauliInt P0 a2 M_q T_s t (rest[9 * t + 5]?.getD 0) (rest[9 * t + 6]?.getD 0) (rest[9 * t + 7]?.getD 0) (rest[9 * t + 8]?.getD 0)
  have hstep_len : ∀ t g q0 q1 q2, (snakePropStepPauliInt P0 a2 M_q T_s t g q0 q1 q2).length ≤ 36 := fun t g q0 q1 q2 => by
    unfold snakePropStepPauliInt mulClockProjInt
    have hg : (realGatePauliInt P0 a2 g q0 q1 q2).length ≤ 8 := by rcases g with _ | (_ | (_ | _)) <;> simp [realGatePauliInt]
    split_ifs <;> simp <;> omega
  have hprop_len : ∀ k, (propPre k).length ≤ 36 * k := fun k => by
    induction k with
    | zero => simp [propPre]
    | succ k ih =>
        rw [show propPre (k + 1) = propPre k ++
          snakePropStepPauliInt P0 a2 M_q T_s k (rest[9 * k + 5]?.getD 0) (rest[9 * k + 6]?.getD 0) (rest[9 * k + 7]?.getD 0) (rest[9 * k + 8]?.getD 0)
          from by simp [propPre, List.range_succ, List.flatMap_append]]
        rw [List.length_append]; have := hstep_len k (rest[9 * k + 5]?.getD 0) (rest[9 * k + 6]?.getD 0) (rest[9 * k + 7]?.getD 0) (rest[9 * k + 8]?.getD 0); omega
  have hfm14 : ∀ l : List PauliXZTermInt, (l.flatMap pauliTermIntToNats).length = 14 * l.length := fun l => by
    induction l with | nil => simp | cons _ tl ih => rw [List.flatMap_cons, List.length_append, ih]; simp [pauliTermIntToNats]; omega
  let Inv : ℕ → ImpState → Prop := fun k st =>
    st.out = [] ∧ st.regs 1 = P0 * (T_s + 1) ^ 2 ∧ st.regs 2 = a2 * (T_s + 1) ^ 2 ∧
    st.regs 3 = M_q ∧ st.regs 4 = T_s ∧ st.regs 6 = P0 ∧ st.regs 9 = k ∧ st.regs 13 = xs.length ∧
    st.regs 14 = (acc0 ++ (propPre k).flatMap pauliTermIntToNats).length ∧
    (∀ j (hj : j < xs.length), memRead st.mem j = xs[j]) ∧
    (∀ j (hj : j < (acc0 ++ (propPre k).flatMap pauliTermIntToNats).length),
      memRead st.mem (xs.length + j) = (acc0 ++ (propPre k).flatMap pauliTermIntToNats)[j])
  obtain ⟨sf, hInvF, hRunF⟩ := BImp.Run.forLoop (i := 9) (limReg := 10) (lim := .reg 4)
    (body := snakePropLoopBody) (s := st0) (N := T_s) (K := 8500) (V := V) (M := M_mem) Inv
    (by simp [RExpr.eval, h4]) (by simp [RExpr.maxVal, h4]; omega) (by omega)
    (⟨ho, by simp [ImpState.setReg, h1], by simp [ImpState.setReg, h2], by simp [ImpState.setReg, h3],
      by simp [ImpState.setReg, h4], by simp [ImpState.setReg, h6], by simp [ImpState.setReg],
      by simp [ImpState.setReg, h13], by simpa [ImpState.setReg, propPre] using h14,
      hmi, by simpa [propPre] using hmo⟩)
    (fun k hk st hinv => by
      rcases hinv with ⟨hos, h1s, h2s, h3s, h4s, h6s, h9s, h13s, h14s, hmis, hmos⟩
      have hrest_get : ∀ d (hd : d < 9), rest[9 * k + d]?.getD 0 = xs[5 + 9 * k + d]'(by omega) := fun d hd => by
        rw [hrest, List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
        simp only [Option.getD_some]; congr 1; omega
      let gT := rest[9 * k + 5]?.getD 0
      let q0 := rest[9 * k + 6]?.getD 0
      let q1 := rest[9 * k + 7]?.getD 0
      let q2 := rest[9 * k + 8]?.getD 0
      have hgT_eq : gT = xs[10 + 9 * k]'(by omega) := by simpa [gT, show 5 + 9 * k + 5 = 10 + 9 * k by omega] using hrest_get 5 (by omega)
      have hq0_eq : q0 = xs[11 + 9 * k]'(by omega) := by simpa [q0, show 5 + 9 * k + 6 = 11 + 9 * k by omega] using hrest_get 6 (by omega)
      have hq1_eq : q1 = xs[12 + 9 * k]'(by omega) := by simpa [q1, show 5 + 9 * k + 7 = 12 + 9 * k by omega] using hrest_get 7 (by omega)
      have hq2_eq : q2 = xs[13 + 9 * k]'(by omega) := by simpa [q2, show 5 + 9 * k + 8 = 13 + 9 * k by omega] using hrest_get 8 (by omega)
      have hgT_lt : gT < 2 ^ L := hgT_eq ▸ hxs_lt _ (List.getElem_mem _)
      have hq0_lt : q0 < 2 ^ L := hq0_eq ▸ hxs_lt _ (List.getElem_mem _)
      have hq1_lt : q1 < 2 ^ L := hq1_eq ▸ hxs_lt _ (List.getElem_mem _)
      have hq2_lt : q2 < 2 ^ L := hq2_eq ▸ hxs_lt _ (List.getElem_mem _)
      have hld1 := BImp.Run.assign (dst := 15) (e := .load (.add (.const 10) (.mul (.const 9) (.reg 9))))
        (s := st) (v := gT) (V := V) (M := M_mem)
        (by simp [RExpr.eval, h9s, hmis (10 + 9 * k) (by omega), hgT_eq])
        (by simp [RExpr.maxVal, RExpr.eval, h9s, hmis (10 + 9 * k) (by omega), hgT_eq]; omega)
      let s1 := st.setReg 15 gT
      have hld2 := BImp.Run.assign (dst := 8) (e := .load (.add (.const 11) (.mul (.const 9) (.reg 9))))
        (s := s1) (v := q0) (V := V) (M := M_mem)
        (by simp [RExpr.eval, s1, ImpState.setReg, h9s, hmis (11 + 9 * k) (by omega), hq0_eq])
        (by simp [RExpr.maxVal, RExpr.eval, s1, ImpState.setReg, h9s, hmis (11 + 9 * k) (by omega), hq0_eq]; omega)
      let s2 := s1.setReg 8 q0
      have hld3 := BImp.Run.assign (dst := 11) (e := .load (.add (.const 12) (.mul (.const 9) (.reg 9))))
        (s := s2) (v := q1) (V := V) (M := M_mem)
        (by simp [RExpr.eval, s2, s1, ImpState.setReg, h9s, hmis (12 + 9 * k) (by omega), hq1_eq])
        (by simp [RExpr.maxVal, RExpr.eval, s2, s1, ImpState.setReg, h9s, hmis (12 + 9 * k) (by omega), hq1_eq]; omega)
      let s3 := s2.setReg 11 q1
      have hld4 := BImp.Run.assign (dst := 12) (e := .load (.add (.const 13) (.mul (.const 9) (.reg 9))))
        (s := s3) (v := q2) (V := V) (M := M_mem)
        (by simp [RExpr.eval, s3, s2, s1, ImpState.setReg, h9s, hmis (13 + 9 * k) (by omega), hq2_eq])
        (by simp [RExpr.maxVal, RExpr.eval, s3, s2, s1, ImpState.setReg, h9s, hmis (13 + 9 * k) (by omega), hq2_eq]; omega)
      let s4 := s3.setReg 12 q2
      let curAcc := acc0 ++ (propPre k).flatMap pauliTermIntToNats
      have hcur_le : curAcc.length ≤ acc0.length + 504 * k := by
        dsimp only [curAcc]; rw [List.length_append, hfm14]; have := hprop_len k; omega
      let W : ℤ := ((T_s + 1 : ℕ) : ℤ) ^ 2
      let baseTerms : List PauliXZTermInt :=
        ⟨16 * (P0 : ℤ) * W, []⟩ ::
        ((realGatePauliInt P0 a2 gT q0 q1 q2).map fun tm => ⟨-(tm.coeff * W), (M_q + k, true) :: tm.ops⟩)
      have hbase_len : baseTerms.length ≤ 9 := by
        dsimp only [baseTerms]; rcases gT with _ | (_ | (_ | _)) <;> simp [realGatePauliInt]
      let blk (div : ℕ) (fs : Bool) (prefV : List (ℕ × Bool)) : List PauliXZTermInt :=
        baseTerms.map fun tm => ⟨(if fs then (-1 : ℤ) else 1) * (tm.coeff / (div : ℤ)), prefV ++ tm.ops⟩
      have hblk_len : ∀ div fs pv, ((blk div fs pv).flatMap pauliTermIntToNats).length ≤ 126 := fun div fs pv => by
        rw [hfm14]; simp only [blk, List.length_map]; omega
      -- Reusable wrapper calling `emitPropBaseBImp_run` on any state `sb` agreeing with `s4` off `r14`
      have hcall : ∀ (sb : ImpState) (ca : List ℕ) (div : ℕ) (hdiv : div = 1 ∨ div = 2 ∨ div = 4)
          (fs : Bool) (prefE : List (RExpr × ℕ)) (prefV : List (ℕ × Bool)),
          sb.out = [] → (∀ r, r ≠ 14 → sb.regs r = s4.regs r) →
          sb.regs 14 = ca.length → ca.length ≤ acc0.length + 504 * k + 378 →
          (∀ j (hj : j < xs.length), memRead sb.mem j = xs[j]) →
          (∀ j (hj : j < ca.length), memRead sb.mem (xs.length + j) = ca[j]) →
          prefE.length ≤ 2 →
          (∀ p ∈ prefE, p.1.noReg 14 = true ∧ p.1.noLoad = true ∧ p.1.steps ≤ 5 ∧ p.1.maxVal s4.regs s4.mem ≤ V ∧ (p.2 = 0 ∨ p.2 = 1)) →
          prefE.map (fun p => (p.1.eval s4.regs s4.mem, decide (p.2 = 1))) = prefV →
          ∃ sb' : ImpState,
            (emitPropBaseBImp div fs prefE).Run sb sb' 2000 V M_mem ∧
            sb'.out = [] ∧ sb'.regs 14 = (ca ++ (blk div fs prefV).flatMap pauliTermIntToNats).length ∧
            (∀ r, r ≠ 14 → sb'.regs r = s4.regs r) ∧
            (∀ j (hj : j < xs.length), memRead sb'.mem j = xs[j]) ∧
            (∀ j (hj : j < (ca ++ (blk div fs prefV).flatMap pauliTermIntToNats).length),
              memRead sb'.mem (xs.length + j) = (ca ++ (blk div fs prefV).flatMap pauliTermIntToNats)[j]) := by
        intro sb ca div hdiv fs prefE prefV hob hregb h14b hcal hmib hmob hplen hpe hpeq
        have he_eq : ∀ e : RExpr, e.noReg 14 = true → e.noLoad = true →
            e.eval sb.regs sb.mem = e.eval s4.regs s4.mem ∧ e.maxVal sb.regs sb.mem = e.maxVal s4.regs s4.mem := by
          intro e; induction e with
          | const _ => intro _ _; exact ⟨rfl, rfl⟩
          | reg r => intro h14' _; simp only [RExpr.noReg, bne_iff_ne] at h14'; have h := hregb r h14'; exact ⟨h, h⟩
          | load _ => intro _ h; simp [RExpr.noLoad] at h
          | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | mod a b iha ihb
          | eq a b iha ihb | lt a b iha ihb =>
              intro h14' hl; simp only [RExpr.noReg, RExpr.noLoad, Bool.and_eq_true] at h14' hl
              have ha := iha h14'.1 hl.1; have hb := ihb h14'.2 hl.2
              simp [RExpr.eval, RExpr.maxVal, ha.1, ha.2, hb.1, hb.2]
        obtain ⟨sb', hr, ho', h14', hregs', hlo', hhi'⟩ := emitPropBaseBImp_run div hdiv fs prefE prefV hplen
          (fun p hp => (hpe p hp).1) (fun p hp => (hpe p hp).2.1) (fun p hp => (hpe p hp).2.2.1) (fun p hp => (hpe p hp).2.2.2.2)
          sb xs.length P0 a2 M_q T_s k gT q0 q1 q2 ca V M_mem hP0_pos ha2_pos
          (by rw [hregb 1 (by decide)]; simp [s4, s3, s2, s1, ImpState.setReg, h1s])
          (by rw [hregb 2 (by decide)]; simp [s4, s3, s2, s1, ImpState.setReg, h2s])
          (by rw [hregb 3 (by decide)]; simp [s4, s3, s2, s1, ImpState.setReg, h3s])
          (by rw [hregb 8 (by decide)]; simp [s4, s3, s2, ImpState.setReg])
          (by rw [hregb 9 (by decide)]; simp [s4, s3, s2, s1, ImpState.setReg, h9s])
          (by rw [hregb 11 (by decide)]; simp [s4, s3, ImpState.setReg])
          (by rw [hregb 12 (by decide)]; simp [s4, ImpState.setReg])
          (by rw [hregb 13 (by decide)]; simp [s4, s3, s2, s1, ImpState.setReg, h13s])
          h14b (by rw [hregb 15 (by decide)]; simp [s4, s3, s2, s1, ImpState.setReg])
          (fun p hp => by rw [(he_eq p.1 (hpe p hp).1 (hpe p hp).2.1).2]; exact (hpe p hp).2.2.2.1)
          (by rw [← hpeq]; refine List.map_congr_left fun p hp => ?_; rw [(he_eq p.1 (hpe p hp).1 (hpe p hp).2.1).1])
          (by omega) (by omega) (by omega) hmob
        exact ⟨sb', hr, ho'.trans hob, h14', fun r hr => (hregs' r hr).trans (hregb r hr),
          fun j hj => (hlo' j hj).trans (hmib j hj), hhi'⟩
      let qPrevE : RExpr × ℕ := (.sub (.add (.reg 3) (.reg 9)) (.const 1), 0)
      let qNextE : RExpr × ℕ := (.add (.add (.reg 3) (.reg 9)) (.const 1), 0)
      have hqP_prop : qPrevE.1.noReg 14 = true ∧ qPrevE.1.noLoad = true ∧ qPrevE.1.steps ≤ 5 ∧
          qPrevE.1.maxVal s4.regs s4.mem ≤ V ∧ (qPrevE.2 = 0 ∨ qPrevE.2 = 1) :=
        ⟨rfl, rfl, by simp [qPrevE, RExpr.steps], by simp [qPrevE, RExpr.maxVal, RExpr.eval, s4, s3, s2, s1, ImpState.setReg, h3s, h9s]; omega, Or.inl rfl⟩
      have hqN_prop : qNextE.1.noReg 14 = true ∧ qNextE.1.noLoad = true ∧ qNextE.1.steps ≤ 5 ∧
          qNextE.1.maxVal s4.regs s4.mem ≤ V ∧ (qNextE.2 = 0 ∨ qNextE.2 = 1) :=
        ⟨rfl, rfl, by simp [qNextE, RExpr.steps], by simp [qNextE, RExpr.maxVal, RExpr.eval, s4, s3, s2, s1, ImpState.setReg, h3s, h9s]; omega, Or.inl rfl⟩
      have hqP_ev : qPrevE.1.eval s4.regs s4.mem = M_q + k - 1 := by simp [qPrevE, RExpr.eval, s4, s3, s2, s1, ImpState.setReg, h3s, h9s]
      have hqN_ev : qNextE.1.eval s4.regs s4.mem = M_q + k + 1 := by simp [qNextE, RExpr.eval, s4, s3, s2, s1, ImpState.setReg, h3s, h9s]
      have hblk_eq := snakePropStepPauliInt_eq_blocks P0 a2 M_q T_s k gT q0 q1 q2
      -- Dispatch on `k = 0` vs `0 < k` and `k + 1 < T_s` vs `¬(k + 1 < T_s)`!
      have hbranch : ∃ sb_fin : ImpState,
          (BImp.ifNz (.eq (.reg 9) (.const 0))
            (.ifNz (.lt (.add (.reg 9) (.const 1)) (.reg 4))
              (bSeq [emitPropBaseBImp 2 false [], emitPropBaseBImp 2 false [qNextE]])
              (emitPropBaseBImp 1 false []))
            (.ifNz (.lt (.add (.reg 9) (.const 1)) (.reg 4))
              (bSeq [emitPropBaseBImp 4 false [], emitPropBaseBImp 4 true [qPrevE],
                     emitPropBaseBImp 4 false [qNextE], emitPropBaseBImp 4 true [qNextE, qPrevE]])
              (bSeq [emitPropBaseBImp 2 false [], emitPropBaseBImp 2 true [qPrevE]]))).Run s4 sb_fin 8200 V M_mem ∧
          sb_fin.out = [] ∧
          sb_fin.regs 14 = (curAcc ++ (snakePropStepPauliInt P0 a2 M_q T_s k gT q0 q1 q2).flatMap pauliTermIntToNats).length ∧
          (∀ r, r ≠ 14 → sb_fin.regs r = s4.regs r) ∧
          (∀ j (hj : j < xs.length), memRead sb_fin.mem j = xs[j]) ∧
          (∀ j (hj : j < (curAcc ++ (snakePropStepPauliInt P0 a2 M_q T_s k gT q0 q1 q2).flatMap pauliTermIntToNats).length),
            memRead sb_fin.mem (xs.length + j) = (curAcc ++ (snakePropStepPauliInt P0 a2 M_q T_s k gT q0 q1 q2).flatMap pauliTermIntToNats)[j]) := by
        by_cases hk0 : k = 0 <;> by_cases hlt : k + 1 < T_s
        · obtain ⟨b1, hb1, ho1, h14_1, hregs1, hlo1, hhi1⟩ := hcall s4 curAcc 2 (Or.inr (Or.inl rfl)) false [] []
            hos (fun _ _ => rfl) (by simp [s4, s3, s2, s1, ImpState.setReg, h14s, curAcc]) (by omega) hmis hmos (by simp) (by simp) rfl
          obtain ⟨b2, hb2, ho2, h14_2, hregs2, hlo2, hhi2⟩ := hcall b1 (curAcc ++ (blk 2 false []).flatMap pauliTermIntToNats)
            2 (Or.inr (Or.inl rfl)) false [qNextE] [(M_q + k + 1, false)]
            ho1 hregs1 h14_1 (by rw [List.length_append]; have := hblk_len 2 false []; omega) hlo1 hhi1 (by simp)
            (by intro p hp; simp at hp; subst hp; exact hqN_prop) (by simp [hqN_ev])
          have hif_in := BImp.Run.ifNz_true (c := .lt (.add (.reg 9) (.const 1)) (.reg 4))
            (e := emitPropBaseBImp 1 false [])
            (by simp [RExpr.eval, s4, s3, s2, s1, ImpState.setReg, h9s, h4s, hlt])
            (by simp [RExpr.maxVal, RExpr.eval, s4, s3, s2, s1, ImpState.setReg, h9s, h4s]; omega)
            (hb1.seq (hb2.seq (BImp.Run.skip b2 V M_mem)))
          have hif_out := BImp.Run.ifNz_true (c := .eq (.reg 9) (.const 0))
            (e := .ifNz (.lt (.add (.reg 9) (.const 1)) (.reg 4))
              (bSeq [emitPropBaseBImp 4 false [], emitPropBaseBImp 4 true [qPrevE],
                     emitPropBaseBImp 4 false [qNextE], emitPropBaseBImp 4 true [qNextE, qPrevE]])
              (bSeq [emitPropBaseBImp 2 false [], emitPropBaseBImp 2 true [qPrevE]]))
            (by simp [RExpr.eval, s4, s3, s2, s1, ImpState.setReg, h9s, hk0])
            (by simp [RExpr.maxVal, s4, s3, s2, s1, ImpState.setReg, h9s, hk0]; omega) hif_in
          have heq : snakePropStepPauliInt P0 a2 M_q T_s k gT q0 q1 q2 = blk 2 false [] ++ blk 2 false [(M_q + k + 1, false)] := by
            have hlt' : 0 + 1 < T_s := by omega
            simpa [hk0, hlt', blk, baseTerms, W] using hblk_eq
          refine ⟨b2, hif_out.mono (by decide) le_rfl le_rfl, ho2,
            by rw [heq, List.flatMap_append, ← List.append_assoc]; exact h14_2, hregs2, hlo2,
            by rw [heq, List.flatMap_append, ← List.append_assoc]; exact hhi2⟩
        · obtain ⟨b1, hb1, ho1, h14_1, hregs1, hlo1, hhi1⟩ := hcall s4 curAcc 1 (Or.inl rfl) false [] []
            hos (fun _ _ => rfl) (by simp [s4, s3, s2, s1, ImpState.setReg, h14s, curAcc]) (by omega) hmis hmos (by simp) (by simp) rfl
          have hif_in := BImp.Run.ifNz_false (c := .lt (.add (.reg 9) (.const 1)) (.reg 4))
            (t := bSeq [emitPropBaseBImp 2 false [], emitPropBaseBImp 2 false [qNextE]])
            (by simp [RExpr.eval, s4, s3, s2, s1, ImpState.setReg, h9s, h4s, hlt])
            (by simp [RExpr.maxVal, RExpr.eval, s4, s3, s2, s1, ImpState.setReg, h9s, h4s]; omega) hb1
          have hif_out := BImp.Run.ifNz_true (c := .eq (.reg 9) (.const 0))
            (e := .ifNz (.lt (.add (.reg 9) (.const 1)) (.reg 4))
              (bSeq [emitPropBaseBImp 4 false [], emitPropBaseBImp 4 true [qPrevE],
                     emitPropBaseBImp 4 false [qNextE], emitPropBaseBImp 4 true [qNextE, qPrevE]])
              (bSeq [emitPropBaseBImp 2 false [], emitPropBaseBImp 2 true [qPrevE]]))
            (by simp [RExpr.eval, s4, s3, s2, s1, ImpState.setReg, h9s, hk0])
            (by simp [RExpr.maxVal, s4, s3, s2, s1, ImpState.setReg, h9s, hk0]; omega) hif_in
          have heq : snakePropStepPauliInt P0 a2 M_q T_s k gT q0 q1 q2 = blk 1 false [] := by
            have hlt' : ¬(0 + 1 < T_s) := by omega
            simpa [hk0, hlt', blk, baseTerms, W] using hblk_eq
          refine ⟨b1, hif_out.mono (by decide) le_rfl le_rfl, ho1, by rw [heq]; exact h14_1, hregs1, hlo1, by rw [heq]; exact hhi1⟩
        · obtain ⟨b1, hb1, ho1, h14_1, hregs1, hlo1, hhi1⟩ := hcall s4 curAcc 4 (Or.inr (Or.inr rfl)) false [] []
            hos (fun _ _ => rfl) (by simp [s4, s3, s2, s1, ImpState.setReg, h14s, curAcc]) (by omega) hmis hmos (by simp) (by simp) rfl
          let ca1 := curAcc ++ (blk 4 false []).flatMap pauliTermIntToNats
          obtain ⟨b2, hb2, ho2, h14_2, hregs2, hlo2, hhi2⟩ := hcall b1 ca1 4 (Or.inr (Or.inr rfl)) true [qPrevE] [(M_q + k - 1, false)]
            ho1 hregs1 h14_1 (by dsimp only [ca1]; rw [List.length_append]; have := hblk_len 4 false []; omega) hlo1 hhi1 (by simp)
            (by intro p hp; simp at hp; subst hp; exact hqP_prop) (by simp [hqP_ev])
          let ca2 := ca1 ++ (blk 4 true [(M_q + k - 1, false)]).flatMap pauliTermIntToNats
          obtain ⟨b3, hb3, ho3, h14_3, hregs3, hlo3, hhi3⟩ := hcall b2 ca2 4 (Or.inr (Or.inr rfl)) false [qNextE] [(M_q + k + 1, false)]
            ho2 hregs2 h14_2 (by simp only [ca2, ca1, List.length_append]; have := hblk_len 4 false []; have := hblk_len 4 true [(M_q + k - 1, false)]; omega)
            hlo2 hhi2 (by simp) (by intro p hp; simp at hp; subst hp; exact hqN_prop) (by simp [hqN_ev])
          let ca3 := ca2 ++ (blk 4 false [(M_q + k + 1, false)]).flatMap pauliTermIntToNats
          obtain ⟨b4, hb4, ho4, h14_4, hregs4, hlo4, hhi4⟩ := hcall b3 ca3 4 (Or.inr (Or.inr rfl)) true [qNextE, qPrevE] [(M_q + k + 1, false), (M_q + k - 1, false)]
            ho3 hregs3 h14_3 (by simp only [ca3, ca2, ca1, List.length_append]; have := hblk_len 4 false []; have := hblk_len 4 true [(M_q + k - 1, false)]; have := hblk_len 4 false [(M_q + k + 1, false)]; omega)
            hlo3 hhi3 (by simp) (by intro p hp; simp at hp; rcases hp with rfl | rfl; exact hqN_prop; exact hqP_prop) (by simp [hqN_ev, hqP_ev])
          have hif_in := BImp.Run.ifNz_true (c := .lt (.add (.reg 9) (.const 1)) (.reg 4))
            (e := bSeq [emitPropBaseBImp 2 false [], emitPropBaseBImp 2 true [qPrevE]])
            (by simp [RExpr.eval, s4, s3, s2, s1, ImpState.setReg, h9s, h4s, hlt])
            (by simp [RExpr.maxVal, RExpr.eval, s4, s3, s2, s1, ImpState.setReg, h9s, h4s]; omega)
            (hb1.seq (hb2.seq (hb3.seq (hb4.seq (BImp.Run.skip b4 V M_mem)))))
          have hif_out := BImp.Run.ifNz_false (c := .eq (.reg 9) (.const 0))
            (t := .ifNz (.lt (.add (.reg 9) (.const 1)) (.reg 4))
              (bSeq [emitPropBaseBImp 2 false [], emitPropBaseBImp 2 false [qNextE]])
              (emitPropBaseBImp 1 false []))
            (by simp [RExpr.eval, s4, s3, s2, s1, ImpState.setReg, h9s, hk0])
            (by simp [RExpr.maxVal, s4, s3, s2, s1, ImpState.setReg, h9s]; omega) hif_in
          have heq : snakePropStepPauliInt P0 a2 M_q T_s k gT q0 q1 q2 =
              blk 4 false [] ++ blk 4 true [(M_q + k - 1, false)] ++
              blk 4 false [(M_q + k + 1, false)] ++ blk 4 true [(M_q + k + 1, false), (M_q + k - 1, false)] := by
            simpa [hk0, hlt, blk, baseTerms, W] using hblk_eq
          refine ⟨b4, hif_out.mono (by decide) le_rfl le_rfl, ho4,
            by rw [heq]; simpa [ca3, ca2, ca1, List.flatMap_append, List.append_assoc] using h14_4, hregs4, hlo4,
            by rw [heq]; simpa [ca3, ca2, ca1, List.flatMap_append, List.append_assoc] using hhi4⟩
        · obtain ⟨b1, hb1, ho1, h14_1, hregs1, hlo1, hhi1⟩ := hcall s4 curAcc 2 (Or.inr (Or.inl rfl)) false [] []
            hos (fun _ _ => rfl) (by simp [s4, s3, s2, s1, ImpState.setReg, h14s, curAcc]) (by omega) hmis hmos (by simp) (by simp) rfl
          obtain ⟨b2, hb2, ho2, h14_2, hregs2, hlo2, hhi2⟩ := hcall b1 (curAcc ++ (blk 2 false []).flatMap pauliTermIntToNats)
            2 (Or.inr (Or.inl rfl)) true [qPrevE] [(M_q + k - 1, false)]
            ho1 hregs1 h14_1 (by rw [List.length_append]; have := hblk_len 2 false []; omega) hlo1 hhi1 (by simp)
            (by intro p hp; simp at hp; subst hp; exact hqP_prop) (by simp [hqP_ev])
          have hif_in := BImp.Run.ifNz_false (c := .lt (.add (.reg 9) (.const 1)) (.reg 4))
            (t := bSeq [emitPropBaseBImp 4 false [], emitPropBaseBImp 4 true [qPrevE],
                   emitPropBaseBImp 4 false [qNextE], emitPropBaseBImp 4 true [qNextE, qPrevE]])
            (by simp [RExpr.eval, s4, s3, s2, s1, ImpState.setReg, h9s, h4s, hlt])
            (by simp [RExpr.maxVal, RExpr.eval, s4, s3, s2, s1, ImpState.setReg, h9s, h4s]; omega)
            (hb1.seq (hb2.seq (BImp.Run.skip b2 V M_mem)))
          have hif_out := BImp.Run.ifNz_false (c := .eq (.reg 9) (.const 0))
            (t := .ifNz (.lt (.add (.reg 9) (.const 1)) (.reg 4))
              (bSeq [emitPropBaseBImp 2 false [], emitPropBaseBImp 2 false [qNextE]])
              (emitPropBaseBImp 1 false []))
            (by simp [RExpr.eval, s4, s3, s2, s1, ImpState.setReg, h9s, hk0])
            (by simp [RExpr.maxVal, s4, s3, s2, s1, ImpState.setReg, h9s]; omega) hif_in
          have heq : snakePropStepPauliInt P0 a2 M_q T_s k gT q0 q1 q2 = blk 2 false [] ++ blk 2 true [(M_q + k - 1, false)] := by
            simpa [hk0, hlt, blk, baseTerms, W] using hblk_eq
          refine ⟨b2, hif_out.mono (by decide) le_rfl le_rfl, ho2,
            by rw [heq, List.flatMap_append, ← List.append_assoc]; exact h14_2, hregs2, hlo2,
            by rw [heq, List.flatMap_append, ← List.append_assoc]; exact hhi2⟩
      obtain ⟨sb_fin, hbr, hob, h14b, hregsb, hlob, hhib⟩ := hbranch
      have happ : acc0 ++ (propPre (k + 1)).flatMap pauliTermIntToNats =
          curAcc ++ (snakePropStepPauliInt P0 a2 M_q T_s k gT q0 q1 q2).flatMap pauliTermIntToNats := by
        simp only [propPre, curAcc, gT, q0, q1, q2, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      have hpres : ∀ r, r ≠ 8 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → sb_fin.regs r = st.regs r := fun r h8' h11' h12' h14' h15' => by
        rw [hregsb r h14']; simp [s4, s3, s2, s1, ImpState.setReg, Function.update_of_ne, h8', h11', h12', h15']
      refine ⟨sb_fin, (hld1.seq (hld2.seq (hld3.seq (hld4.seq (hbr.seq (BImp.Run.skip sb_fin V M_mem)))))).mono (by decide) le_rfl le_rfl,
        hob,
        by simp [ImpState.setReg, hpres 1 (by decide) (by decide) (by decide) (by decide) (by decide), h1s],
        by simp [ImpState.setReg, hpres 2 (by decide) (by decide) (by decide) (by decide) (by decide), h2s],
        by simp [ImpState.setReg, hpres 3 (by decide) (by decide) (by decide) (by decide) (by decide), h3s],
        by simp [ImpState.setReg, hpres 4 (by decide) (by decide) (by decide) (by decide) (by decide), h4s],
        by simp [ImpState.setReg, hpres 6 (by decide) (by decide) (by decide) (by decide) (by decide), h6s],
        by simp [ImpState.setReg],
        by simp [ImpState.setReg, hpres 13 (by decide) (by decide) (by decide) (by decide) (by decide), h13s],
        by rw [happ]; simp [ImpState.setReg, h14b],
        fun j hj => by change memRead sb_fin.mem j = xs[j]; exact hlob j hj,
        by rw [happ]; exact hhib⟩)
  rcases hInvF with ⟨hoF, _, _, h3F, h4F, h6F, _, h13F, h14F, hmiF, hmoF⟩
  exact ⟨sf, hRunF, hoF, h3F, h4F, h6F, h13F, h14F, hprop_len T_s, hmiF, hmoF⟩

set_option maxHeartbeats 2400000 in
theorem snakeFlatToPauli6Int_polyTimeComputable : PolyTimeComputable (liftNatListFn snakeFlatToPauli6Int) := by
  let R_tot := R_total_piddock
  have hR_ge30 : 30 ≤ R_tot := thirty_le_R_total_piddock
  let C_V := 4 * (144000 * R_tot) ^ 4 + 48 * (128 * 144000 * R_tot) ^ 2 + 1000 * R_tot + 1000
  let pSteps : Polynomial ℕ := Polynomial.C 15000 * Polynomial.X + Polynomial.C (40 * C_V + 10000)
  let pBits : Polynomial ℕ := Polynomial.C 20 * Polynomial.X + Polynomial.C (C_V + 1200)
  let pMem : Polynomial ℕ := Polynomial.C 800 * Polynomial.X + Polynomial.C 200
  let valBound : ℕ → ℕ := fun L => 16 * 2 ^ (2 * (L + 1)) + C_V * (L + 1) ^ 16 + 1000
  refine bimpNatListStage_run_polyTimeComputable snakeFlatToPauli6Int (snakeToPauli6IntBImp R_tot)
    (snakeToPauli6IntBImp_ok R_tot) pSteps pBits pMem valBound
    (fun L => by
      have hpow : 2 ^ (L + 1) ≤ 2 ^ (2 * (L + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp only [valBound]; omega)
    (fun L => by simp only [pMem, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega)
    (fun L v hv => by
      have hpow1 : 1 ≤ 2 ^ (2 * (L + 1)) := Nat.one_le_pow _ _ (by decide)
      have hL16 : 1 ≤ (L + 1) ^ 16 := Nat.one_le_pow 16 (L + 1) (by omega)
      have hv' : v ≤ (C_V + 16) * 2 ^ (2 * (L + 1)) * (L + 1) ^ 16 + 1000 := by
        have h1 : 16 * 2 ^ (2 * (L + 1)) ≤ 16 * 2 ^ (2 * (L + 1)) * (L + 1) ^ 16 := Nat.le_mul_of_pos_right _ hL16
        have h2 : C_V * (L + 1) ^ 16 ≤ C_V * 2 ^ (2 * (L + 1)) * (L + 1) ^ 16 :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hpow1)
        dsimp only [valBound] at hv; linarith only [hv, h1, h2]
      have h := bitsOfNat_length_le_exp_poly hv'
      simp only [pBits, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linarith only [h])
    (fun L xs st hxs_len hxs_lt hr0 _ hout hmem _ => ?_)
  set V := valBound L
  set M_mem := pMem.eval L
  have h2L : 2 ^ L ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2L_2 : 2 ^ (L + 1) ≤ 2 ^ (2 * (L + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2L_sq : 2 ^ L * (2 ^ L + 1) ≤ 2 * 2 ^ (2 * (L + 1)) := by
    have hsq : 2 ^ L * 2 ^ L = 2 ^ (2 * L) := by rw [← Nat.pow_add]; congr 1; omega
    have hle1 : 2 ^ (2 * L) ≤ 2 ^ (2 * (L + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith only [hsq, hle1, h2L, h2L_2]
  have hVM : 16 * 2 ^ (2 * (L + 1)) + C_V * (L + 1) ^ 16 + 1000 ≤ V ∧ 800 * L + 200 ≤ M_mem := by
    constructor
    · dsimp only [V, valBound]; omega
    · simp only [M_mem, pMem, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega
  have hL_le_V : 800 * L + 200 ≤ V := by
    have hL16 : L + 1 ≤ (L + 1) ^ 16 := Nat.le_self_pow (by decide) (L + 1)
    have hCV : 1000 ≤ C_V := by dsimp only [C_V]; omega
    have hmul := Nat.mul_le_mul hCV hL16
    omega
  have h13 := BImp.Run.assign (dst := 13) (e := .reg 0) (s := st) (v := xs.length) (V := V) (M := M_mem)
    (by simp [RExpr.eval, hr0]) (by simp [RExpr.maxVal, hr0]; omega)
  let st1 := st.setReg 13 xs.length
  have h14 := BImp.Run.assign (dst := 14) (e := .const 0) (s := st1) (v := 0) (V := V) (M := M_mem)
    rfl (by simp [RExpr.maxVal])
  let st2 := st1.setReg 14 0
  rcases (by omega : xs.length ≤ 4 ∨ 5 ≤ xs.length) with hle4 | hge5
  · have hfnil : snakeFlatToPauli6Int xs = [] := by
      rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · simp at hle4; omega
    refine ⟨st2, (h13.seq (h14.seq ((BImp.Run.ifNz_false (c := .lt (.const 4) (.reg 0))
      (by simp [RExpr.eval, st2, st1, ImpState.setReg, hr0]; omega)
      (by simp [RExpr.maxVal, st2, st1, ImpState.setReg, hr0]; omega) (BImp.Run.skip st2 V M_mem)).seq (BImp.Run.skip st2 V M_mem)))).mono ?_ le_rfl le_rfl,
      hout, by simp [st2, ImpState.setReg, hfnil],
      by simp [st2, st1, ImpState.setReg, hfnil]; omega,
      by simp [st2, st1, ImpState.setReg, hfnil]; omega,
      by simp [hfnil], fun _ h => by simp [hfnil] at h⟩
    simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, RExpr.steps]; omega
  · rcases xs with _ | ⟨n, _ | ⟨L₁, _ | ⟨M_q, _ | ⟨T_s, _ | ⟨oData, rest⟩⟩⟩⟩⟩
    · simp at hge5
    · simp at hge5
    · simp at hge5
    · simp at hge5
    · simp at hge5
    · let xs_full := n :: L₁ :: M_q :: T_s :: oData :: rest
      have hxsf_len : xs_full.length ≤ L := hxs_len
      have hn_lt : n < 2 ^ L := hxs_lt n (by simp)
      have hL1_lt : L₁ < 2 ^ L := hxs_lt L₁ (by simp)
      have hMq_lt : M_q < 2 ^ L := hxs_lt M_q (by simp)
      have hTs_lt : T_s < 2 ^ L := hxs_lt T_s (by simp)
      have hoD_lt : oData < 2 ^ L := hxs_lt oData (by simp)
      have hrest_le : rest.length + 5 ≤ L := by simp only [List.length_cons] at hxs_len; omega
      have hmul_le_V : n * (L₁ + 1) ≤ V := by
        have h1 : n * (L₁ + 1) ≤ 2 ^ L * (2 ^ L + 1) := Nat.mul_le_mul hn_lt.le (by omega)
        omega
      have hld0 := BImp.Run.assign (dst := 1) (e := .load (.const 0)) (s := st2) (v := n) (V := V) (M := M_mem)
        (by simp [RExpr.eval, st2, st1, hmem 0 (by omega)])
        (by simp [RExpr.maxVal, RExpr.eval, st2, st1, hmem 0 (by omega)]; omega)
      let s3 := st2.setReg 1 n
      have hld1 := BImp.Run.assign (dst := 2) (e := .load (.const 1)) (s := s3) (v := L₁) (V := V) (M := M_mem)
        (by simp [RExpr.eval, s3, st2, st1, hmem 1 (by omega)])
        (by simp [RExpr.maxVal, RExpr.eval, s3, st2, st1, hmem 1 (by omega)]; omega)
      let s4 := s3.setReg 2 L₁
      have hld2 := BImp.Run.assign (dst := 3) (e := .load (.const 2)) (s := s4) (v := M_q) (V := V) (M := M_mem)
        (by simp [RExpr.eval, s4, s3, st2, st1, hmem 2 (by omega)])
        (by simp [RExpr.maxVal, RExpr.eval, s4, s3, st2, st1, hmem 2 (by omega)]; omega)
      let s5 := s4.setReg 3 M_q
      have hld3 := BImp.Run.assign (dst := 4) (e := .load (.const 3)) (s := s5) (v := T_s) (V := V) (M := M_mem)
        (by simp [RExpr.eval, s5, s4, s3, st2, st1, hmem 3 (by omega)])
        (by simp [RExpr.maxVal, RExpr.eval, s5, s4, s3, st2, st1, hmem 3 (by omega)]; omega)
      let s6 := s5.setReg 4 T_s
      have hld4 := BImp.Run.assign (dst := 5) (e := .load (.const 4)) (s := s6) (v := oData) (V := V) (M := M_mem)
        (by simp [RExpr.eval, s6, s5, s4, s3, st2, st1, hmem 4 (by omega)])
        (by simp [RExpr.maxVal, RExpr.eval, s6, s5, s4, s3, st2, st1, hmem 4 (by omega)]; omega)
      let s7 := s6.setReg 5 oData
      let g1 := if 0 < n then 1 else 0
      let g2 := g1 * (if 0 < L₁ then 1 else 0)
      let g3 := g2 * (if M_q = n * (L₁ + 1) then 1 else 0)
      let g4 := g3 * (if M_q < T_s + 1 then 1 else 0)
      let g5 := g4 * (if 0 < T_s then 1 else 0)
      let g6 := g5 * (if oData < M_q then 1 else 0)
      let g7 := g6 * (if 5 + 9 * T_s = xs_full.length then 1 else 0)
      have hg1 := BImp.Run.assign (dst := 15) (e := .lt (.const 0) (.reg 1)) (s := s7) (v := g1) (V := V) (M := M_mem)
        (by simp [RExpr.eval, s7, s6, s5, s4, s3, ImpState.setReg, g1])
        (by simp [RExpr.maxVal, s7, s6, s5, s4, s3, ImpState.setReg]; omega)
      let sg1 := s7.setReg 15 g1
      have hg2 := BImp.Run.assign (dst := 15) (e := .mul (.reg 15) (.lt (.const 0) (.reg 2))) (s := sg1) (v := g2) (V := V) (M := M_mem)
        (by simp [RExpr.eval, sg1, s7, s6, s5, s4, ImpState.setReg, g2])
        (by simp [RExpr.maxVal, RExpr.eval, sg1, s7, s6, s5, s4, ImpState.setReg, g1]; split_ifs <;> omega)
      let sg2 := sg1.setReg 15 g2
      have hg3 := BImp.Run.assign (dst := 15) (e := .mul (.reg 15) (.eq (.reg 3) (.mul (.reg 1) (.add (.reg 2) (.const 1))))) (s := sg2) (v := g3) (V := V) (M := M_mem)
        (by simp [RExpr.eval, sg2, sg1, s7, s6, s5, s4, s3, ImpState.setReg, g3])
        (by simp [RExpr.maxVal, RExpr.eval, sg2, sg1, s7, s6, s5, s4, s3, ImpState.setReg, g2, g1]; split_ifs <;> omega)
      let sg3 := sg2.setReg 15 g3
      have hg4 := BImp.Run.assign (dst := 15) (e := .mul (.reg 15) (.lt (.reg 3) (.add (.reg 4) (.const 1)))) (s := sg3) (v := g4) (V := V) (M := M_mem)
        (by simp [RExpr.eval, sg3, sg2, sg1, s7, s6, s5, ImpState.setReg, g4])
        (by simp [RExpr.maxVal, RExpr.eval, sg3, sg2, sg1, s7, s6, s5, ImpState.setReg, g3, g2, g1]; split_ifs <;> omega)
      let sg4 := sg3.setReg 15 g4
      have hg5 := BImp.Run.assign (dst := 15) (e := .mul (.reg 15) (.lt (.const 0) (.reg 4))) (s := sg4) (v := g5) (V := V) (M := M_mem)
        (by simp [RExpr.eval, sg4, sg3, sg2, sg1, s7, s6, ImpState.setReg, g5])
        (by simp [RExpr.maxVal, RExpr.eval, sg4, sg3, sg2, sg1, s7, s6, ImpState.setReg, g4, g3, g2, g1]; split_ifs <;> omega)
      let sg5 := sg4.setReg 15 g5
      have hg6 := BImp.Run.assign (dst := 15) (e := .mul (.reg 15) (.lt (.reg 5) (.reg 3))) (s := sg5) (v := g6) (V := V) (M := M_mem)
        (by simp [RExpr.eval, sg5, sg4, sg3, sg2, sg1, s7, s6, s5, ImpState.setReg, g6])
        (by simp [RExpr.maxVal, RExpr.eval, sg5, sg4, sg3, sg2, sg1, s7, s6, s5, ImpState.setReg, g5, g4, g3, g2, g1]; split_ifs <;> omega)
      let sg6 := sg5.setReg 15 g6
      have hg7 := BImp.Run.assign (dst := 15) (e := .mul (.reg 15) (.eq (.add (.const 5) (.mul (.const 9) (.reg 4))) (.reg 0)))
        (s := sg6) (v := g7) (V := V) (M := M_mem)
        (by simp [RExpr.eval, sg6, sg5, sg4, sg3, sg2, sg1, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, hr0, g7, xs_full])
        (by simp [RExpr.maxVal, RExpr.eval, sg6, sg5, sg4, sg3, sg2, sg1, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, hr0, g6, g5, g4, g3, g2, g1]; split_ifs <;> omega)
      let sg7 := sg6.setReg 15 g7
      let wrapPref := fun {p : BImp} {sf : ImpState} {k : ℕ} (h : p.Run sg7 sf k V M_mem) =>
        hld0.seq (hld1.seq (hld2.seq (hld3.seq (hld4.seq (hg1.seq (hg2.seq (hg3.seq (hg4.seq (hg5.seq (hg6.seq (hg7.seq h)))))))))))
      by_cases hguard : 0 < n ∧ 1 ≤ L₁ ∧ M_q = n * (L₁ + 1) ∧ M_q ≤ T_s ∧ 1 ≤ T_s ∧ oData < M_q ∧ 5 + 9 * T_s = xs_full.length
      · have hg7_1 : g7 = 1 := by
          dsimp only [g7, g6, g5, g4, g3, g2, g1]
          have h1 : 0 < n := hguard.1
          have h2 : 0 < L₁ := by omega
          have h3 : M_q = n * (L₁ + 1) := hguard.2.2.1
          have h4 : M_q < T_s + 1 := by omega
          have h5 : 0 < T_s := by omega
          have h6 : oData < M_q := hguard.2.2.2.2.2.1
          have h7 : 5 + 9 * T_s = xs_full.length := hguard.2.2.2.2.2.2
          rw [if_pos h1, if_pos h2, if_pos h3, if_pos h4, if_pos h5, if_pos h6, if_pos h7]
          try norm_num
        have hTs_le : T_s ≤ L := by omega
        have hMq_le : M_q ≤ L := by omega
        let P0 := stage1P0 T_s
        let a2 := Nat.sqrt (P0 * P0 / 2)
        let K_int := 16 * P0 * (6 * (T_s + 1) ^ 3 + 2)
        let Δ_q := stage1DeltaQ T_s
        obtain ⟨hP0_pos, ha2_pos, ha2_le, hsqrtV, hΔV, hmidV, hlog_bd⟩ := snakeToPauli6Int_valBounds L R_tot T_s hR_ge30 hTs_le
        have hV_mono : 16 * 2 ^ (L + 1) + C_V * (L + 1) ^ 16 + 1000 ≤ V := by omega
        have hsqrtV' : (P0 * P0 / 2 + 1) ^ 2 + 2 ≤ V := le_trans hsqrtV hV_mono
        have hΔV' : 2 * Δ_q + 2 ≤ V := le_trans hΔV hV_mono
        have hmidV' : 32 * P0 * (T_s + 1) ^ 2 + 32 * a2 * (T_s + 1) ^ 2 + 382000 * R_tot * (T_s + 1) ^ 3 + 100 ≤ V := le_trans hmidV hV_mono
        have hP0_V : P0 * P0 ≤ V := by
          have h2 : 2 ≤ P0 := by
            have hT1 : 1 ≤ (T_s + 1) ^ 4 := Nat.one_le_pow 4 (T_s + 1) (by omega)
            dsimp only [P0, stage1P0]; nlinarith only [hR_ge30, hT1]
          have h3 : P0 * P0 ≤ (P0 * P0 / 2 + 1) ^ 2 := by nlinarith only [h2, Nat.div_add_mod (P0 * P0) 2, Nat.mod_lt (P0 * P0) (by decide : 0 < 2)]
          omega
        have hK_V : K_int ^ 2 * 36 ≤ V := by
          have : Δ_q = 36 * K_int ^ 2 + 10 * K_int + 2 := rfl; omega
        -- Compute `P0`, `a2`, `Δ_q`, `encZ alpha1`, `encZ beta1`
        have hc1 := BImp.Run.assign (dst := 11) (e := .add (.reg 4) (.const 1)) (s := sg7) (v := T_s + 1) (V := V) (M := M_mem)
          (by simp [RExpr.eval, sg7, sg6, sg5, sg4, sg3, sg2, sg1, s7, s6, ImpState.setReg])
          (by simp [RExpr.maxVal, RExpr.eval, sg7, sg6, sg5, sg4, sg3, sg2, sg1, s7, s6, ImpState.setReg]; omega)
        let sc1 := sg7.setReg 11 (T_s + 1)
        have hc2 := BImp.Run.assign (dst := 11) (e := .mul (.reg 11) (.reg 11)) (s := sc1) (v := (T_s + 1) ^ 2) (V := V) (M := M_mem)
          (by simp [RExpr.eval, sc1, ImpState.setReg, sq])
          (by simp [RExpr.maxVal, RExpr.eval, sc1, ImpState.setReg]
              have : (T_s + 1) * (T_s + 1) ≤ (T_s + 1) ^ 3 := by nlinarith only
              have : (T_s + 1) ^ 3 ≤ 382000 * R_tot * (T_s + 1) ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
              omega)
        let sc2 := sc1.setReg 11 ((T_s + 1) ^ 2)
        have hc3 := BImp.Run.assign (dst := 6) (e := .mul (.const (144000 * R_tot)) (.mul (.reg 11) (.reg 11))) (s := sc2) (v := P0) (V := V) (M := M_mem)
          (by simp only [RExpr.eval, sc2, ImpState.setReg, Function.update_self, P0, stage1P0, R_tot]; ring)
          (by simp [RExpr.maxVal, RExpr.eval, sc2, ImpState.setReg]
              have h4 : (T_s + 1) ^ 2 * (T_s + 1) ^ 2 = (T_s + 1) ^ 4 := by ring
              have hP0_def : 144000 * R_tot * ((T_s + 1) ^ 2 * (T_s + 1) ^ 2) = P0 := by rw [h4]; rfl
              have hle3 : (T_s + 1) ^ 4 ≤ P0 := Nat.le_mul_of_pos_left _ (by omega)
              have hle1 : (T_s + 1) ^ 2 ≤ P0 := le_trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)) hle3
              have hle2 : 144000 * R_tot ≤ P0 := Nat.le_mul_of_pos_right _ (Nat.one_le_pow 4 (T_s + 1) (by omega))
              have hP0_le_V : P0 ≤ V := by nlinarith only [hP0_V, hP0_pos]
              omega)
        let sc3 := sc2.setReg 6 P0
        have hc4 := BImp.Run.assign (dst := 12) (e := .div (.mul (.reg 6) (.reg 6)) (.const 2)) (s := sc3) (v := P0 * P0 / 2) (V := V) (M := M_mem)
          (by simp [RExpr.eval, sc3, ImpState.setReg])
          (by simp [RExpr.maxVal, RExpr.eval, sc3, ImpState.setReg]
              have hP0_le_V : P0 ≤ V := by nlinarith only [hP0_V, hP0_pos]
              have : P0 * P0 / 2 ≤ P0 * P0 := Nat.div_le_self _ _
              omega)
        let sc4 := sc3.setReg 12 (P0 * P0 / 2)
        have hc5 := BImp.Run.sqrt (x := 12) (lo := 7) (hi := 8) (mid := 15) (s := sc4) (v := P0 * P0 / 2) (V := V) (M := M_mem)
          (by simp [sc4, ImpState.setReg]) hsqrtV'
        let sc5 := ((sc4.setReg 7 a2).setReg 8 0).setReg 15 0
        have hc6 := BImp.Run.assign (dst := 12)
          (e := .mul (.const 16) (.mul (.reg 6) (.add (.mul (.const 6) (.mul (.reg 11) (.add (.reg 4) (.const 1)))) (.const 2))))
          (s := sc5) (v := K_int) (V := V) (M := M_mem)
          (by simp [RExpr.eval, sc5, sc4, sc3, sc2, sc1, sg7, sg6, sg5, sg4, sg3, sg2, sg1, s7, s6, ImpState.setReg, K_int]; ring)
          (by simp [RExpr.maxVal, RExpr.eval, sc5, sc4, sc3, sc2, sc1, sg7, sg6, sg5, sg4, sg3, sg2, sg1, s7, s6, ImpState.setReg]
              have hK_le : K_int ≤ V := by have : K_int ≤ K_int ^ 2 := Nat.le_self_pow (by decide) K_int; omega
              have hP0_le : P0 ≤ V := by nlinarith only [hP0_V, hP0_pos]
              have hT3 : (T_s + 1) ^ 2 * (T_s + 1) = (T_s + 1) ^ 3 := by ring
              have h1 : 16 * (P0 * (6 * ((T_s + 1) ^ 2 * (T_s + 1)) + 2)) = K_int := by dsimp only [K_int]; rw [hT3]; ring
              have h2 : P0 * (6 * ((T_s + 1) ^ 2 * (T_s + 1)) + 2) ≤ K_int := by omega
              have h3 : 6 * ((T_s + 1) ^ 2 * (T_s + 1)) + 2 ≤ K_int := le_trans (Nat.le_mul_of_pos_left _ hP0_pos) h2
              have h4 : (T_s + 1) ^ 2 ≤ (T_s + 1) ^ 2 * (T_s + 1) := Nat.le_mul_of_pos_right _ (by omega)
              omega)
        let sc6 := sc5.setReg 12 K_int
        have hc7 := BImp.Run.assign (dst := 8)
          (e := .add (.add (.mul (.const 36) (.mul (.reg 12) (.reg 12))) (.mul (.const 10) (.reg 12))) (.const 2))
          (s := sc6) (v := Δ_q) (V := V) (M := M_mem)
          (by simp [RExpr.eval, sc6, ImpState.setReg, Δ_q, stage1DeltaQ, K_int, P0, sq])
          (by simp [RExpr.maxVal, RExpr.eval, sc6, ImpState.setReg]
              have hΔ_eq : 36 * (K_int * K_int) + 10 * K_int + 2 = Δ_q := by dsimp only [Δ_q, stage1DeltaQ, K_int, P0]; ring
              have hK_le : K_int ≤ K_int * K_int := by rw [← sq]; exact Nat.le_self_pow (by decide) K_int
              omega)
        let sc7 := sc6.setReg 8 Δ_q
        let a1E := 34000 * R_tot * (T_s + 1) ^ 3
        let b1E := 382000 * R_tot * (T_s + 1) ^ 3
        have hc8 := BImp.Run.assign (dst := 12) (e := .mul (.const (34000 * R_tot)) (.mul (.reg 11) (.add (.reg 4) (.const 1))))
          (s := sc7) (v := a1E) (V := V) (M := M_mem)
          (by simp only [RExpr.eval, sc7, sc6, sc5, sc4, sc3, sc2, sc1, sg7, sg6, sg5, sg4, sg3, sg2, sg1, s7, s6,
                ImpState.setReg, Function.update_of_ne, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, a1E]; ring)
          (by simp [RExpr.maxVal, RExpr.eval, sc7, sc6, sc5, sc4, sc3, sc2, sc1, sg7, sg6, sg5, sg4, sg3, sg2, sg1, s7, s6, ImpState.setReg]
              have hT3 : (T_s + 1) ^ 2 * (T_s + 1) = (T_s + 1) ^ 3 := by ring
              have hT1 : 1 ≤ (T_s + 1) ^ 3 := Nat.one_le_pow 3 (T_s + 1) (by omega)
              have hle1 : (T_s + 1) ^ 2 ≤ (T_s + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)
              have hle2 : 34000 * R_tot ≤ 382000 * R_tot * (T_s + 1) ^ 3 :=
                le_trans (by omega : 34000 * R_tot ≤ 382000 * R_tot) (Nat.le_mul_of_pos_right _ hT1)
              have hle3 : 34000 * R_tot * ((T_s + 1) ^ 2 * (T_s + 1)) ≤ 382000 * R_tot * (T_s + 1) ^ 3 := by
                rw [hT3]; exact Nat.mul_le_mul_right _ (by omega)
              have hle4 : (T_s + 1) ^ 3 ≤ 382000 * R_tot * (T_s + 1) ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
              omega)
        let sc8 := sc7.setReg 12 a1E
        have hc9 := BImp.Run.assign (dst := 15) (e := .mul (.const (382000 * R_tot)) (.mul (.reg 11) (.add (.reg 4) (.const 1))))
          (s := sc8) (v := b1E) (V := V) (M := M_mem)
          (by simp only [RExpr.eval, sc8, sc7, sc6, sc5, sc4, sc3, sc2, sc1, sg7, sg6, sg5, sg4, sg3, sg2, sg1, s7, s6,
                ImpState.setReg, Function.update_of_ne, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, b1E]; ring)
          (by simp [RExpr.maxVal, RExpr.eval, sc8, sc7, sc6, sc5, sc4, sc3, sc2, sc1, sg7, sg6, sg5, sg4, sg3, sg2, sg1, s7, s6, ImpState.setReg]
              have hT3 : (T_s + 1) ^ 2 * (T_s + 1) = (T_s + 1) ^ 3 := by ring
              have hT1 : 1 ≤ (T_s + 1) ^ 3 := Nat.one_le_pow 3 (T_s + 1) (by omega)
              have hle1 : (T_s + 1) ^ 2 ≤ (T_s + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)
              have hle2 : 382000 * R_tot ≤ 382000 * R_tot * (T_s + 1) ^ 3 := Nat.le_mul_of_pos_right _ hT1
              have hle3 : 382000 * R_tot * ((T_s + 1) ^ 2 * (T_s + 1)) = 382000 * R_tot * (T_s + 1) ^ 3 := by rw [hT3]
              have hle4 : (T_s + 1) ^ 3 ≤ 382000 * R_tot * (T_s + 1) ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
              omega)
        let sc9 := sc8.setReg 15 b1E
        have hsg7_r : sg7.regs 1 = n ∧ sg7.regs 3 = M_q ∧ sg7.regs 4 = T_s ∧ sg7.regs 13 = xs_full.length ∧ sg7.regs 14 = 0 := by
          simp [sg7, sg6, sg5, sg4, sg3, sg2, sg1, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, xs_full]
        have hsc9_r : sc9.regs 1 = n ∧ sc9.regs 3 = M_q ∧ sc9.regs 4 = T_s ∧ sc9.regs 6 = P0 ∧ sc9.regs 7 = a2 ∧
            sc9.regs 8 = Δ_q ∧ sc9.regs 12 = a1E ∧ sc9.regs 13 = xs_full.length ∧ sc9.regs 14 = 0 ∧ sc9.regs 15 = b1E := by
          simp [sc9, sc8, sc7, sc6, sc5, sc4, sc3, sc2, sc1, ImpState.setReg, hsg7_r]
        have ha1E_V : a1E ≤ V :=
          Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 34000 ≤ 382000)))
            (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) hmidV'))
        -- Header `[M_q + T_s, 0, a1E, b1E]`
        obtain ⟨sH, hPushH, hoH, h14H, hregsH, hloH, hhiH⟩ := pushOutList_run_append
          [.add (.reg 3) (.reg 4), .const 0, .reg 12, .reg 15] sc9 xs_full.length [] [M_q + T_s, 0, a1E, b1E] V M_mem
          hsc9_r.2.2.2.2.2.2.2.1 hsc9_r.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl | rfl
              · simp only [RExpr.maxVal, RExpr.eval, hsc9_r.2.1, hsc9_r.2.2.1, max_le_iff]
                exact ⟨⟨by linarith only [hMq_le, hL_le_V], by linarith only [hTs_le, hL_le_V]⟩, by linarith only [hMq_le, hTs_le, hL_le_V]⟩
              · simp [RExpr.maxVal]
              · simp only [RExpr.maxVal, hsc9_r.2.2.2.2.2.2.1]; exact ha1E_V
              · simp only [RExpr.maxVal, hsc9_r.2.2.2.2.2.2.2.2.2]
                exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) hmidV'))
          (by simp only [List.map_cons, List.map_nil, RExpr.eval, hsc9_r.2.1, hsc9_r.2.2.1, hsc9_r.2.2.2.2.2.2.1, hsc9_r.2.2.2.2.2.2.2.2.2])
          (by show xs_full.length + 0 + 4 ≤ V
              exact (Nat.add_le_add hxsf_len (by decide : 4 ≤ 200)).trans
                (Nat.le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left L (by decide : 0 < 800)) 200) hL_le_V))
          (by show xs_full.length + 0 + 4 ≤ M_mem
              exact (Nat.add_le_add hxsf_len (by decide : 4 ≤ 200)).trans
                (Nat.le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left L (by decide : 0 < 800)) 200) hVM.2))
          (fun _ h => nomatch h)
        -- `dataSites` loop (`q = 0..M_q-1`)
        let dsPre : ℕ → List ℕ := fun k => (List.range k).flatMap fun q => [8 * (q % n), 8 * (q / n)]
        have hds_len : ∀ k, (dsPre k).length = 2 * k := fun k => by
          induction k with | zero => simp [dsPre] | succ k ih => rw [show dsPre (k + 1) = dsPre k ++ [8 * (k % n), 8 * (k / n)] from by simp [dsPre, List.range_succ, List.flatMap_append], List.length_append, ih]; simp; omega
        let InvD : ℕ → ImpState → Prop := fun k sd =>
          sd.out = [] ∧ sd.regs 1 = n ∧ sd.regs 3 = M_q ∧ sd.regs 4 = T_s ∧ sd.regs 6 = P0 ∧ sd.regs 7 = a2 ∧
          sd.regs 8 = Δ_q ∧ sd.regs 9 = k ∧ sd.regs 13 = xs_full.length ∧ sd.regs 14 = ([M_q + T_s, 0, a1E, b1E] ++ dsPre k).length ∧
          (∀ j (hj : j < xs_full.length), memRead sd.mem j = xs_full[j]) ∧
          (∀ j (hj : j < ([M_q + T_s, 0, a1E, b1E] ++ dsPre k).length), memRead sd.mem (xs_full.length + j) = ([M_q + T_s, 0, a1E, b1E] ++ dsPre k)[j])
        obtain ⟨sD, hInvD, hRunD⟩ := BImp.Run.forLoop (i := 9) (limReg := 10) (lim := .reg 3)
          (body := pushOutList [.mul (.const 8) (.mod (.reg 9) (.reg 1)), .mul (.const 8) (.div (.reg 9) (.reg 1))])
          (s := sH) (N := M_q) (K := 60) (V := V) (M := M_mem) InvD
          (by simp [RExpr.eval, hregsH 3 (by decide), hsc9_r.2.1])
          (by simp [RExpr.maxVal, hregsH 3 (by decide), hsc9_r.2.1]; omega) (by omega)
          (⟨hoH.trans hout,
            by simp [ImpState.setReg, hregsH 1 (by decide), hsc9_r.1],
            by simp [ImpState.setReg, hregsH 3 (by decide), hsc9_r.2.1],
            by simp [ImpState.setReg, hregsH 4 (by decide), hsc9_r.2.2.1],
            by simp [ImpState.setReg, hregsH 6 (by decide), hsc9_r.2.2.2.1],
            by simp [ImpState.setReg, hregsH 7 (by decide), hsc9_r.2.2.2.2.1],
            by simp [ImpState.setReg, hregsH 8 (by decide), hsc9_r.2.2.2.2.2.1],
            by simp [ImpState.setReg],
            by simp [ImpState.setReg, hregsH 13 (by decide), hsc9_r.2.2.2.2.2.2.2.1],
            by simpa [ImpState.setReg, dsPre] using h14H,
            fun j hj => by change memRead sH.mem j = xs_full[j]; rw [hloH j hj]; exact hmem j hj, by simpa [dsPre] using hhiH⟩)
          (fun k hk sd hinv => by
            rcases hinv with ⟨hod, h1d, h3d, h4d, h6d, h7d, h8d, h9d, h13d, h14d, hmid, hmod⟩
            have hmod_le : k % n ≤ k := Nat.mod_le k n
            have hdiv_le : k / n ≤ k := Nat.div_le_self k n
            have hn_le_M : n ≤ M_q := by rw [hguard.2.2.1]; exact Nat.le_mul_of_pos_right n (by omega)
            obtain ⟨sd1, hp, ho1, h14_1, hregs1, hlo1, hhi1⟩ := pushOutList_run_append
              [.mul (.const 8) (.mod (.reg 9) (.reg 1)), .mul (.const 8) (.div (.reg 9) (.reg 1))] sd xs_full.length
              ([M_q + T_s, 0, a1E, b1E] ++ dsPre k) [8 * (k % n), 8 * (k / n)] V M_mem h13d h14d (by decide) (by decide)
              (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                  rcases he with rfl | rfl <;> (simp only [RExpr.maxVal, RExpr.eval, h9d, h1d, max_le_iff]; omega))
              (by simp [RExpr.eval, h9d, h1d]) (by simp [hds_len]; omega) (by simp [hds_len]; omega) hmod
            have happ : [M_q + T_s, 0, a1E, b1E] ++ dsPre (k + 1) = ([M_q + T_s, 0, a1E, b1E] ++ dsPre k) ++ [8 * (k % n), 8 * (k / n)] := by
              simp only [dsPre, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
            refine ⟨sd1, hp.mono (by decide) le_rfl le_rfl, ho1.trans hod,
              by simp [ImpState.setReg, hregs1 1 (by decide), h1d], by simp [ImpState.setReg, hregs1 3 (by decide), h3d],
              by simp [ImpState.setReg, hregs1 4 (by decide), h4d], by simp [ImpState.setReg, hregs1 6 (by decide), h6d],
              by simp [ImpState.setReg, hregs1 7 (by decide), h7d], by simp [ImpState.setReg, hregs1 8 (by decide), h8d],
              by simp [ImpState.setReg], by simp [ImpState.setReg, hregs1 13 (by decide), h13d],
              by rw [happ]; simp [ImpState.setReg, h14_1],
              fun j hj => by change memRead sd1.mem j = xs_full[j]; rw [hlo1 j hj]; exact hmid j hj,
              by rw [happ]; exact hhi1⟩)
        rcases hInvD with ⟨hoD, _, h3D, h4D, h6D, h7D, h8D, _, h13D, h14D, hmiD, hmoD⟩
        -- `clockSites` loop (`k = 0..T_s-1`)
        let csPre : ℕ → List ℕ := fun k => (List.range k).flatMap fun j =>
          [2 * (4 * (rest[9 * j + 1]?.getD 0) + (rest[9 * j + 2]?.getD 0 + 1) % 4),
           2 * (4 * (rest[9 * j]?.getD 0) + (rest[9 * j + 2]?.getD 0 + 1) / 4)]
        have hcs_len : ∀ k, (csPre k).length = 2 * k := fun k => by
          induction k with
          | zero => simp [csPre]
          | succ k ih =>
              rw [show csPre (k + 1) = csPre k ++
                [2 * (4 * (rest[9 * k + 1]?.getD 0) + (rest[9 * k + 2]?.getD 0 + 1) % 4),
                 2 * (4 * (rest[9 * k]?.getD 0) + (rest[9 * k + 2]?.getD 0 + 1) / 4)]
                from by simp [csPre, List.range_succ, List.flatMap_append], List.length_append, ih]
              simp; omega
        let accD := [M_q + T_s, 0, a1E, b1E] ++ dsPre M_q
        have haccD_len : accD.length = 4 + 2 * M_q := by simp [accD, hds_len]; omega
        let InvC : ℕ → ImpState → Prop := fun k sc =>
          sc.out = [] ∧ sc.regs 3 = M_q ∧ sc.regs 4 = T_s ∧ sc.regs 6 = P0 ∧ sc.regs 7 = a2 ∧
          sc.regs 8 = Δ_q ∧ sc.regs 9 = k ∧ sc.regs 13 = xs_full.length ∧ sc.regs 14 = (accD ++ csPre k).length ∧
          (∀ j (hj : j < xs_full.length), memRead sc.mem j = xs_full[j]) ∧
          (∀ j (hj : j < (accD ++ csPre k).length), memRead sc.mem (xs_full.length + j) = (accD ++ csPre k)[j])
        obtain ⟨sC, hInvC, hRunC⟩ := BImp.Run.forLoop (i := 9) (limReg := 10) (lim := .reg 4)
          (body := bSeq [
            .assign 11 (.load (.add (.const 5) (.mul (.const 9) (.reg 9)))),
            .assign 12 (.load (.add (.const 6) (.mul (.const 9) (.reg 9)))),
            .assign 15 (.load (.add (.const 7) (.mul (.const 9) (.reg 9)))),
            .assign 12 (.mul (.const 2) (.add (.mul (.const 4) (.reg 12)) (.mod (.add (.reg 15) (.const 1)) (.const 4)))),
            .assign 11 (.mul (.const 2) (.add (.mul (.const 4) (.reg 11)) (.div (.add (.reg 15) (.const 1)) (.const 4)))),
            pushOutList [.reg 12, .reg 11]
          ])
          (s := sD) (N := T_s) (K := 100) (V := V) (M := M_mem) InvC
          (by simp [RExpr.eval, h4D]) (by simp [RExpr.maxVal, h4D]; omega) (by omega)
          (⟨hoD, by simp [ImpState.setReg, h3D], by simp [ImpState.setReg, h4D], by simp [ImpState.setReg, h6D],
            by simp [ImpState.setReg, h7D], by simp [ImpState.setReg, h8D], by simp [ImpState.setReg],
            by simp [ImpState.setReg, h13D], by simpa [ImpState.setReg, accD, csPre] using h14D,
            hmiD, by simpa [accD, csPre] using hmoD⟩)
          (fun k hk sc hinv => by
            rcases hinv with ⟨hoc, h3c, h4c, h6c, h7c, h8c, h9c, h13c, h14c, hmic, hmoc⟩
            have h59 : 5 + 9 * T_s = xs_full.length := hguard.2.2.2.2.2.2
            have hrg : ∀ d (hd : d < 3), rest[9 * k + d]?.getD 0 = xs_full[5 + 9 * k + d]'(by have hk' : k < T_s := hk; omega) := fun d hd => by
              have hk' : k < T_s := hk
              change (xs_full.drop 5)[9 * k + d]?.getD 0 = xs_full[5 + 9 * k + d]'(by omega)
              rw [List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
              simp only [Option.getD_some]; congr 1; omega
            let rwv := rest[9 * k]?.getD 0; let clv := rest[9 * k + 1]?.getD 0; let slv := rest[9 * k + 2]?.getD 0
            have hrw_eq : rwv = xs_full[5 + 9 * k]'(by omega) := by simpa [rwv] using hrg 0 (by omega)
            have hcl_eq : clv = xs_full[6 + 9 * k]'(by omega) := by simpa [clv, show 5 + 9 * k + 1 = 6 + 9 * k by omega] using hrg 1 (by omega)
            have hsl_eq : slv = xs_full[7 + 9 * k]'(by omega) := by simpa [slv, show 5 + 9 * k + 2 = 7 + 9 * k by omega] using hrg 2 (by omega)
            have hrw_lt : rwv < 2 ^ L := hrw_eq ▸ hxs_lt _ (List.getElem_mem _)
            have hcl_lt : clv < 2 ^ L := hcl_eq ▸ hxs_lt _ (List.getElem_mem _)
            have hsl_lt : slv < 2 ^ L := hsl_eq ▸ hxs_lt _ (List.getElem_mem _)
            have hl1 := BImp.Run.assign (dst := 11) (e := .load (.add (.const 5) (.mul (.const 9) (.reg 9)))) (s := sc) (v := rwv) (V := V) (M := M_mem)
              (by simp [RExpr.eval, h9c, hmic (5 + 9 * k) (by omega), hrw_eq])
              (by simp [RExpr.maxVal, RExpr.eval, h9c, hmic (5 + 9 * k) (by omega), hrw_eq]; omega)
            let sc1 := sc.setReg 11 rwv
            have hl2 := BImp.Run.assign (dst := 12) (e := .load (.add (.const 6) (.mul (.const 9) (.reg 9)))) (s := sc1) (v := clv) (V := V) (M := M_mem)
              (by simp [RExpr.eval, sc1, ImpState.setReg, h9c, hmic (6 + 9 * k) (by omega), hcl_eq])
              (by simp [RExpr.maxVal, RExpr.eval, sc1, ImpState.setReg, h9c, hmic (6 + 9 * k) (by omega), hcl_eq]; omega)
            let sc2 := sc1.setReg 12 clv
            have hl3 := BImp.Run.assign (dst := 15) (e := .load (.add (.const 7) (.mul (.const 9) (.reg 9)))) (s := sc2) (v := slv) (V := V) (M := M_mem)
              (by simp [RExpr.eval, sc2, sc1, ImpState.setReg, h9c, hmic (7 + 9 * k) (by omega), hsl_eq])
              (by simp [RExpr.maxVal, RExpr.eval, sc2, sc1, ImpState.setReg, h9c, hmic (7 + 9 * k) (by omega), hsl_eq]; omega)
            let sc3 := sc2.setReg 15 slv
            let vx := 2 * (4 * clv + (slv + 1) % 4)
            let vy := 2 * (4 * rwv + (slv + 1) / 4)
            have ha1 := BImp.Run.assign (dst := 12) (e := .mul (.const 2) (.add (.mul (.const 4) (.reg 12)) (.mod (.add (.reg 15) (.const 1)) (.const 4))))
              (s := sc3) (v := vx) (V := V) (M := M_mem) (by simp [RExpr.eval, sc3, sc2, ImpState.setReg, vx])
              (by simp [RExpr.maxVal, RExpr.eval, sc3, sc2, ImpState.setReg]; have := Nat.mod_lt (slv + 1) (by decide : 0 < 4); omega)
            let sc4 := sc3.setReg 12 vx
            have ha2 := BImp.Run.assign (dst := 11) (e := .mul (.const 2) (.add (.mul (.const 4) (.reg 11)) (.div (.add (.reg 15) (.const 1)) (.const 4))))
              (s := sc4) (v := vy) (V := V) (M := M_mem) (by simp [RExpr.eval, sc4, sc3, sc2, sc1, ImpState.setReg, vy])
              (by simp [RExpr.maxVal, RExpr.eval, sc4, sc3, sc2, sc1, ImpState.setReg]; have := Nat.div_le_self (slv + 1) 4; omega)
            let sc5 := sc4.setReg 11 vy
            obtain ⟨sc6, hp, ho6, h14_6, hregs6, hlo6, hhi6⟩ := pushOutList_run_append [.reg 12, .reg 11] sc5 xs_full.length
              (accD ++ csPre k) [vx, vy] V M_mem (by simp [sc5, sc4, sc3, sc2, sc1, ImpState.setReg, h13c])
              (by simp [sc5, sc4, sc3, sc2, sc1, ImpState.setReg, h14c]) (by decide) (by decide)
              (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                  have hmod4 := Nat.mod_lt (slv + 1) (by decide : 0 < 4)
                  have hdiv4 := Nat.div_le_self (slv + 1) 4
                  rcases he with rfl | rfl <;> (simp [RExpr.maxVal, sc5, sc4, ImpState.setReg, vx, vy]; omega))
              (by simp [RExpr.eval, sc5, sc4, ImpState.setReg])
              (by simp [haccD_len, hcs_len]; omega) (by simp [haccD_len, hcs_len]; omega) hmoc
            have happ : accD ++ csPre (k + 1) = (accD ++ csPre k) ++ [vx, vy] := by
              simp only [csPre, vx, vy, rwv, clv, slv, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
            refine ⟨sc6, (hl1.seq (hl2.seq (hl3.seq (ha1.seq (ha2.seq (hp.seq (BImp.Run.skip sc6 V M_mem))))))).mono (by decide) le_rfl le_rfl,
              ho6.trans hoc,
              by simp [ImpState.setReg, hregs6 3 (by decide), sc5, sc4, sc3, sc2, sc1, h3c],
              by simp [ImpState.setReg, hregs6 4 (by decide), sc5, sc4, sc3, sc2, sc1, h4c],
              by simp [ImpState.setReg, hregs6 6 (by decide), sc5, sc4, sc3, sc2, sc1, h6c],
              by simp [ImpState.setReg, hregs6 7 (by decide), sc5, sc4, sc3, sc2, sc1, h7c],
              by simp [ImpState.setReg, hregs6 8 (by decide), sc5, sc4, sc3, sc2, sc1, h8c],
              by simp [ImpState.setReg],
              by simp [ImpState.setReg, hregs6 13 (by decide), sc5, sc4, sc3, sc2, sc1, h13c],
              by rw [happ]; simp [ImpState.setReg, h14_6],
              fun j hj => by change memRead sc6.mem j = xs_full[j]; rw [hlo6 j hj]; exact hmic j hj,
              by rw [happ]; exact hhi6⟩)
        rcases hInvC with ⟨hoC, h3C, h4C, h6C, h7C, h8C, _, h13C, h14C, hmiC, hmoC⟩
        -- `hClk` loop (`k = 0..T_s-2`)
        have hΔ_pos : 0 < Δ_q := by dsimp only [Δ_q, stage1DeltaQ]; omega
        have hencΔP : 2 * Δ_q = encZ (Δ_q : ℤ) := (encZ_ofNat Δ_q).symm
        have hencΔN : 2 * Δ_q + 1 = encZ (-(Δ_q : ℤ)) := (encZ_neg_pos hΔ_pos).symm
        have hclk15 := BImp.Run.assign (dst := 15) (e := .mul (.const 2) (.reg 8)) (s := sC) (v := 2 * Δ_q) (V := V) (M := M_mem)
          (by simp [RExpr.eval, h8C]) (by simp only [RExpr.maxVal, RExpr.eval, h8C, max_le_iff]; omega)
        let sK0 := sC.setReg 15 (2 * Δ_q)
        have hclk2 := BImp.Run.assign (dst := 2) (e := .add (.reg 15) (.const 1)) (s := sK0) (v := 2 * Δ_q + 1) (V := V) (M := M_mem)
          (by simp [RExpr.eval, sK0, ImpState.setReg]) (by simp [RExpr.maxVal, RExpr.eval, sK0, ImpState.setReg]; omega)
        let sK1 := sK0.setReg 2 (2 * Δ_q + 1)
        let accC := accD ++ csPre T_s
        have haccC_len : accC.length = 4 + 2 * M_q + 2 * T_s := by simp [accC, haccD_len, hcs_len]
        let clkPre : ℕ → List PauliXZTermInt := fun k => (List.range k).flatMap fun j =>
          [⟨(Δ_q : ℤ), []⟩, ⟨(Δ_q : ℤ), [(M_q + j, false)]⟩, ⟨-((Δ_q : ℤ)), [(M_q + j + 1, false)]⟩,
           ⟨-((Δ_q : ℤ)), [(M_q + j, false), (M_q + j + 1, false)]⟩]
        have hclk_len : ∀ k, ((clkPre k).flatMap pauliTermIntToNats).length = 56 * k := fun k => by
          induction k with
          | zero => simp [clkPre]
          | succ k ih =>
              rw [show clkPre (k + 1) = clkPre k ++
                [⟨(Δ_q : ℤ), []⟩, ⟨(Δ_q : ℤ), [(M_q + k, false)]⟩, ⟨-((Δ_q : ℤ)), [(M_q + k + 1, false)]⟩,
                 ⟨-((Δ_q : ℤ)), [(M_q + k, false), (M_q + k + 1, false)]⟩]
                from by simp [clkPre, List.range_succ, List.flatMap_append], List.flatMap_append, List.length_append, ih]
              simp [pauliTermIntToNats]; omega
        let InvK : ℕ → ImpState → Prop := fun k sk =>
          sk.out = [] ∧ sk.regs 2 = 2 * Δ_q + 1 ∧ sk.regs 3 = M_q ∧ sk.regs 4 = T_s ∧ sk.regs 6 = P0 ∧
          sk.regs 7 = a2 ∧ sk.regs 9 = k ∧ sk.regs 13 = xs_full.length ∧ sk.regs 14 = (accC ++ (clkPre k).flatMap pauliTermIntToNats).length ∧
          sk.regs 15 = 2 * Δ_q ∧
          (∀ j (hj : j < xs_full.length), memRead sk.mem j = xs_full[j]) ∧
          (∀ j (hj : j < (accC ++ (clkPre k).flatMap pauliTermIntToNats).length), memRead sk.mem (xs_full.length + j) = (accC ++ (clkPre k).flatMap pauliTermIntToNats)[j])
        obtain ⟨sK, hInvK, hRunK⟩ := BImp.Run.forLoop (i := 9) (limReg := 10) (lim := .sub (.reg 4) (.const 1))
          (body := bSeq [
            .assign 11 (.add (.reg 3) (.reg 9)),
            .assign 12 (.add (.reg 11) (.const 1)),
            emitPauliTerm14 (.reg 15) [],
            emitPauliTerm14 (.reg 15) [(.reg 11, 0)],
            emitPauliTerm14 (.reg 2) [(.reg 12, 0)],
            emitPauliTerm14 (.reg 2) [(.reg 11, 0), (.reg 12, 0)]
          ])
          (s := sK1) (N := T_s - 1) (K := 900) (V := V) (M := M_mem) InvK
          (by simp [RExpr.eval, sK1, sK0, ImpState.setReg, h4C])
          (by simp [RExpr.maxVal, RExpr.eval, sK1, sK0, ImpState.setReg, h4C]; omega) (by omega)
          (⟨hoC, by simp [sK1, ImpState.setReg], by simp [sK1, sK0, ImpState.setReg, h3C],
            by simp [sK1, sK0, ImpState.setReg, h4C], by simp [sK1, sK0, ImpState.setReg, h6C],
            by simp [sK1, sK0, ImpState.setReg, h7C], by simp [ImpState.setReg],
            by simp [sK1, sK0, ImpState.setReg, h13C], by simpa [sK1, sK0, ImpState.setReg, accC, clkPre] using h14C,
            by simp [sK1, sK0, ImpState.setReg], hmiC,
            fun j hj => by dsimp only [sK1, sK0, ImpState.setReg]; simpa [accC, clkPre] using hmoC j (by simpa [accC, clkPre] using hj)⟩)
          (fun k hk sk hinv => by
            rcases hinv with ⟨hok, h2k, h3k, h4k, h6k, h7k, h9k, h13k, h14k, h15k, hmik, hmok⟩
            have h11 := BImp.Run.assign (dst := 11) (e := .add (.reg 3) (.reg 9)) (s := sk) (v := M_q + k) (V := V) (M := M_mem)
              (by simp [RExpr.eval, h3k, h9k]) (by simp only [RExpr.maxVal, RExpr.eval, h3k, h9k, max_le_iff]; omega)
            let sk1 := sk.setReg 11 (M_q + k)
            have h12 := BImp.Run.assign (dst := 12) (e := .add (.reg 11) (.const 1)) (s := sk1) (v := M_q + k + 1) (V := V) (M := M_mem)
              (by simp [RExpr.eval, sk1, ImpState.setReg]) (by simp [RExpr.maxVal, RExpr.eval, sk1, ImpState.setReg]; omega)
            let sk2 := sk1.setReg 12 (M_q + k + 1)
            let t0 : PauliXZTermInt := ⟨(Δ_q : ℤ), []⟩
            let t1 : PauliXZTermInt := ⟨(Δ_q : ℤ), [(M_q + k, false)]⟩
            let t2 : PauliXZTermInt := ⟨-(Δ_q : ℤ), [(M_q + k + 1, false)]⟩
            let t3 : PauliXZTermInt := ⟨-(Δ_q : ℤ), [(M_q + k, false), (M_q + k + 1, false)]⟩
            have h14_len : ∀ tm : PauliXZTermInt, (pauliTermIntToNats tm).length = 14 := fun _ => rfl
            have h1V : 1 ≤ V := by linarith only [hL_le_V]
            obtain ⟨p1, hp1, ho1, h14_1, hregs1, hlo1, hhi1⟩ := emitPauliTerm14_run (.reg 15) [] sk2 xs_full.length
              (accC ++ (clkPre k).flatMap pauliTermIntToNats) t0 V M_mem
              (by simp [sk2, sk1, ImpState.setReg, h13k]) (by simp [sk2, sk1, ImpState.setReg, h14k])
              rfl rfl (by simp [RExpr.steps]) (by simp) (by simp) (by simp)
              (by simp [RExpr.maxVal, sk2, sk1, ImpState.setReg, h15k]; omega) (by simp) (by simp) h1V
              (by simp only [RExpr.eval, sk2, sk1, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, h15k]; exact hencΔP)
              (by simp [t0]) (by simp)
              (by simp [haccC_len, hclk_len]; omega) (by simp [haccC_len, hclk_len]; omega) hmok
            obtain ⟨p2, hp2, ho2, h14_2, hregs2, hlo2, hhi2⟩ := emitPauliTerm14_run (.reg 15) [(.reg 11, 0)] p1 xs_full.length _ t1 V M_mem
              (by rw [hregs1 13 (by decide)]; simp [sk2, sk1, ImpState.setReg, h13k]) h14_1
              rfl rfl (by simp [RExpr.steps]) (by simp [RExpr.noReg]) (by simp [RExpr.noLoad]) (by simp [RExpr.steps])
              (by simp [RExpr.maxVal, hregs1 15 (by decide), sk2, sk1, ImpState.setReg, h15k]; omega)
              (by intro p hp; simp at hp; subst hp; simp [RExpr.maxVal, hregs1 11 (by decide), sk2, sk1, ImpState.setReg]; omega)
              (by simp only [List.length_cons, List.length_nil]; linarith only [hL_le_V]) h1V
              (by simp only [RExpr.eval, hregs1 15 (by decide), sk2, sk1, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, h15k]; exact hencΔP)
              (by simp [RExpr.eval, hregs1 11 (by decide), sk2, sk1, ImpState.setReg, t1]) (by simp)
              (by simp [haccC_len, hclk_len, h14_len]; omega) (by simp [haccC_len, hclk_len, h14_len]; omega) hhi1
            obtain ⟨p3, hp3, ho3, h14_3, hregs3, hlo3, hhi3⟩ := emitPauliTerm14_run (.reg 2) [(.reg 12, 0)] p2 xs_full.length _ t2 V M_mem
              (by rw [hregs2 13 (by decide), hregs1 13 (by decide)]; simp [sk2, sk1, ImpState.setReg, h13k]) h14_2
              rfl rfl (by simp [RExpr.steps]) (by simp [RExpr.noReg]) (by simp [RExpr.noLoad]) (by simp [RExpr.steps])
              (by simp [RExpr.maxVal, hregs2 2 (by decide), hregs1 2 (by decide), sk2, sk1, ImpState.setReg, h2k]; omega)
              (by intro p hp; simp at hp; subst hp; simp [RExpr.maxVal, hregs2 12 (by decide), hregs1 12 (by decide), sk2, ImpState.setReg]; omega)
              (by simp only [List.length_cons, List.length_nil]; linarith only [hL_le_V]) h1V
              (by simp only [RExpr.eval, hregs2 2 (by decide), hregs1 2 (by decide), sk2, sk1, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, h2k]; exact hencΔN)
              (by simp [RExpr.eval, hregs2 12 (by decide), hregs1 12 (by decide), sk2, ImpState.setReg, t2]) (by simp)
              (by simp [haccC_len, hclk_len, h14_len]; omega) (by simp [haccC_len, hclk_len, h14_len]; omega) hhi2
            obtain ⟨p4, hp4, ho4, h14_4, hregs4, hlo4, hhi4⟩ := emitPauliTerm14_run (.reg 2) [(.reg 11, 0), (.reg 12, 0)] p3 xs_full.length _ t3 V M_mem
              (by rw [hregs3 13 (by decide), hregs2 13 (by decide), hregs1 13 (by decide)]; simp [sk2, sk1, ImpState.setReg, h13k]) h14_3
              rfl rfl (by simp [RExpr.steps]) (by simp [RExpr.noReg]) (by simp [RExpr.noLoad]) (by simp [RExpr.steps])
              (by simp [RExpr.maxVal, hregs3 2 (by decide), hregs2 2 (by decide), hregs1 2 (by decide), sk2, sk1, ImpState.setReg, h2k]; omega)
              (by intro p hp; simp at hp; rcases hp with rfl | rfl
                  · simp [RExpr.maxVal, hregs3 11 (by decide), hregs2 11 (by decide), hregs1 11 (by decide), sk2, sk1, ImpState.setReg]; omega
                  · simp [RExpr.maxVal, hregs3 12 (by decide), hregs2 12 (by decide), hregs1 12 (by decide), sk2, ImpState.setReg]; omega)
              (by simp only [List.length_cons, List.length_nil]; linarith only [hL_le_V]) h1V
              (by simp only [RExpr.eval, hregs3 2 (by decide), hregs2 2 (by decide), hregs1 2 (by decide), sk2, sk1, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, h2k]; exact hencΔN)
              (by simp [RExpr.eval, hregs3 11 (by decide), hregs2 11 (by decide), hregs1 11 (by decide),
                        hregs3 12 (by decide), hregs2 12 (by decide), hregs1 12 (by decide), sk2, sk1, ImpState.setReg, t3])
              (by simp) (by simp [haccC_len, hclk_len, h14_len]; omega) (by simp [haccC_len, hclk_len, h14_len]; omega) hhi3
            have happ : accC ++ (clkPre (k + 1)).flatMap pauliTermIntToNats =
                accC ++ (clkPre k).flatMap pauliTermIntToNats ++ pauliTermIntToNats t0 ++ pauliTermIntToNats t1 ++ pauliTermIntToNats t2 ++ pauliTermIntToNats t3 := by
              simp only [clkPre, t0, t1, t2, t3, List.range_succ, List.flatMap_append, List.flatMap_singleton,
                List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
            have hpres : ∀ r, r ≠ 11 → r ≠ 12 → r ≠ 14 → p4.regs r = sk.regs r := fun r h11' h12' h14' => by
              rw [hregs4 r h14', hregs3 r h14', hregs2 r h14', hregs1 r h14']; simp [sk2, sk1, ImpState.setReg, Function.update_of_ne, h11', h12']
            refine ⟨p4, (h11.seq (h12.seq (hp1.seq (hp2.seq (hp3.seq (hp4.seq (BImp.Run.skip p4 V M_mem))))))).mono (by decide) le_rfl le_rfl,
              ho4.trans (ho3.trans (ho2.trans (ho1.trans hok))),
              by simp [ImpState.setReg, hpres 2 (by decide) (by decide) (by decide), h2k],
              by simp [ImpState.setReg, hpres 3 (by decide) (by decide) (by decide), h3k],
              by simp [ImpState.setReg, hpres 4 (by decide) (by decide) (by decide), h4k],
              by simp [ImpState.setReg, hpres 6 (by decide) (by decide) (by decide), h6k],
              by simp [ImpState.setReg, hpres 7 (by decide) (by decide) (by decide), h7k],
              by simp [ImpState.setReg],
              by simp [ImpState.setReg, hpres 13 (by decide) (by decide) (by decide), h13k],
              by rw [happ]; simp [ImpState.setReg, h14_4],
              by simp [ImpState.setReg, hpres 15 (by decide) (by decide) (by decide), h15k],
              fun j hj => by change memRead p4.mem j = xs_full[j]; rw [hlo4 j hj, hlo3 j hj, hlo2 j hj, hlo1 j hj]; exact hmik j hj,
              by rw [happ]; exact hhi4⟩)
        rcases hInvK with ⟨hoK, _, h3K, h4K, h6K, h7K, _, h13K, h14K, _, hmiK, hmoK⟩
        -- `hJit` loop
        let accK := accC ++ (clkPre (T_s - 1)).flatMap pauliTermIntToNats
        have haccK_len : accK.length = 4 + 2 * M_q + 2 * T_s + 56 * (T_s - 1) := by simp [accK, haccC_len, hclk_len]
        have hP0W_100 : 32 * P0 * (T_s + 1) ^ 2 + 100 ≤ V := by
          have h1 : 32 * P0 * (T_s + 1) ^ 2 ≤ 32 * P0 * (T_s + 1) ^ 2 + 32 * a2 * (T_s + 1) ^ 2 + 382000 * R_tot * (T_s + 1) ^ 3 :=
            le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
          exact le_trans (Nat.add_le_add_right h1 100) hmidV'
        have ha2W_100 : 32 * a2 * (T_s + 1) ^ 2 + 100 ≤ V := by
          have h1 : 32 * a2 * (T_s + 1) ^ 2 ≤ 32 * P0 * (T_s + 1) ^ 2 + 32 * a2 * (T_s + 1) ^ 2 + 382000 * R_tot * (T_s + 1) ^ 3 :=
            le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
          exact le_trans (Nat.add_le_add_right h1 100) hmidV'
        have hT2_pos : 1 ≤ (T_s + 1) ^ 2 := Nat.one_le_pow 2 (T_s + 1) (by omega)
        have h32P0_100 : 32 * P0 + 100 ≤ V := by
          have h1 : 32 * P0 ≤ 32 * P0 * (T_s + 1) ^ 2 := Nat.le_mul_of_pos_right _ hT2_pos
          linarith only [h1, hP0W_100]
        have hTm1 : T_s - 1 ≤ T_s := Nat.sub_le T_s 1
        have h1V : 1 ≤ V := by linarith only [hL_le_V]
        obtain ⟨sJ, hRunJ, hoJ, h3J, h4J, h6J, h7J, h13J, h14J, hjit_bd, hmiJ, hmoJ⟩ :=
          snakeJitLoop_run L V M_mem xs_full rest M_q T_s P0 hxs_len hxs_lt rfl hguard.2.2.2.2.2.2.symm
            hguard.2.2.2.1 hTs_le hP0_pos (by omega) (by linarith only [h32P0_100, hTs_le, hL_le_V])
            sK accK (by rw [haccK_len]; linarith only [hxsf_len, hMq_le, hTs_le, hTm1, hL_le_V])
            (by rw [haccK_len]; linarith only [hxsf_len, hMq_le, hTs_le, hTm1, hVM.2])
            hoK h3K h4K h6K h7K h13K h14K hmiK hmoK
        -- `hProp` setup & loop
        have hW_ass := BImp.Run.assign (dst := 5) (e := .mul (.add (.reg 4) (.const 1)) (.add (.reg 4) (.const 1)))
          (s := sJ) (v := (T_s + 1) ^ 2) (V := V) (M := M_mem) (by simp [RExpr.eval, h4J, sq])
          (by simp only [RExpr.maxVal, RExpr.eval, h4J, max_le_iff]
              have : (T_s + 1) * (T_s + 1) ≤ (T_s + 1) ^ 3 := by nlinarith only
              have : (T_s + 1) ^ 3 ≤ 382000 * R_tot * (T_s + 1) ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
              omega)
        let sP1 := sJ.setReg 5 ((T_s + 1) ^ 2)
        have hPW_ass := BImp.Run.assign (dst := 1) (e := .mul (.reg 6) (.reg 5)) (s := sP1) (v := P0 * (T_s + 1) ^ 2) (V := V) (M := M_mem)
          (by simp [RExpr.eval, sP1, ImpState.setReg, h6J])
          (by simp only [RExpr.maxVal, RExpr.eval, sP1, ImpState.setReg, Function.update_of_ne, Function.update_self,
                ne_eq, Fin.reduceEq, not_false_eq_true, h6J, max_le_iff]
              have hle1 : P0 ≤ P0 * (T_s + 1) ^ 2 := Nat.le_mul_of_pos_right _ hT2_pos
              have hle2 : (T_s + 1) ^ 2 ≤ P0 * (T_s + 1) ^ 2 := Nat.le_mul_of_pos_left _ hP0_pos
              exact ⟨⟨by linarith only [hle1, hP0W_100], by linarith only [hle2, hP0W_100]⟩, by linarith only [hP0W_100]⟩)
        let sP2 := sP1.setReg 1 (P0 * (T_s + 1) ^ 2)
        have hAW_ass := BImp.Run.assign (dst := 2) (e := .mul (.reg 7) (.reg 5)) (s := sP2) (v := a2 * (T_s + 1) ^ 2) (V := V) (M := M_mem)
          (by simp [RExpr.eval, sP2, sP1, ImpState.setReg, h7J, a2])
          (by simp only [RExpr.maxVal, RExpr.eval, sP2, sP1, ImpState.setReg, Function.update_of_ne, Function.update_self,
                ne_eq, Fin.reduceEq, not_false_eq_true, h7J, max_le_iff]
              change (a2 ≤ V ∧ (T_s + 1) ^ 2 ≤ V) ∧ a2 * (T_s + 1) ^ 2 ≤ V
              have hle1 : a2 ≤ a2 * (T_s + 1) ^ 2 := Nat.le_mul_of_pos_right _ hT2_pos
              have hle2 : (T_s + 1) ^ 2 ≤ a2 * (T_s + 1) ^ 2 := Nat.le_mul_of_pos_left _ ha2_pos
              exact ⟨⟨by linarith only [hle1, ha2W_100], by linarith only [hle2, ha2W_100]⟩, by linarith only [ha2W_100]⟩)
        let sP3 := sP2.setReg 2 (a2 * (T_s + 1) ^ 2)
        let hJit := (List.range T_s).flatMap fun s =>
          if rest[9 * s + 3]?.getD 0 = 1 then snakeJitStepPauliInt P0 M_q T_s (rest[9 * s + 4]?.getD 0) s else []
        have hjit_bd' : hJit.length ≤ 8 * T_s := hjit_bd
        have hfm14 : ∀ l : List PauliXZTermInt, (l.flatMap pauliTermIntToNats).length = 14 * l.length := fun l => by
          induction l with | nil => simp | cons _ tl ih => rw [List.flatMap_cons, List.length_append, ih]; simp [pauliTermIntToNats]; omega
        let accJ := accK ++ hJit.flatMap pauliTermIntToNats
        have haccJ_len : accJ.length ≤ 4 + 2 * M_q + 2 * T_s + 56 * T_s + 112 * T_s := by
          dsimp only [accJ]; rw [List.length_append, haccK_len, hfm14]; linarith only [hjit_bd', hTm1]
        obtain ⟨sP, hRunP, hoP, h3P, h4P, h6P, h13P, h14P, hprop_bd, hmiP, hmoP⟩ :=
          snakePropLoop_run L V M_mem xs_full rest M_q T_s P0 a2 hxs_len hxs_lt rfl hguard.2.2.2.2.2.2.symm
            hguard.2.2.2.1 hTs_le hP0_pos ha2_pos
            (by have h4T : 4 * T_s ≤ 382000 * R_tot * (T_s + 1) ^ 3 := by
                  have h1' : T_s + 1 ≤ (T_s + 1) ^ 3 := Nat.le_self_pow (by decide) (T_s + 1)
                  have h2' : 4 * (T_s + 1) ≤ 382000 * R_tot * (T_s + 1) ^ 3 :=
                    Nat.mul_le_mul (by linarith only [hR_ge30]) h1'
                  linarith only [h2']
                have h2dbl : 2 * 2 ^ (L + 1) ≤ 2 ^ (2 * (L + 1)) := by
                  have h1' : 2 ^ 1 ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
                  calc 2 * 2 ^ (L + 1) ≤ 2 ^ (L + 1) * 2 ^ (L + 1) := Nat.mul_le_mul_right _ h1'
                    _ = 2 ^ (2 * (L + 1)) := by rw [← Nat.pow_add]; congr 1; omega
                have hmid' : 32 * P0 * (T_s + 1) ^ 2 + 32 * a2 * (T_s + 1) ^ 2 + 382000 * R_tot * (T_s + 1) ^ 3 + 100 ≤
                    16 * 2 ^ (L + 1) + C_V * (L + 1) ^ 16 + 1000 := hmidV
                have hnn : 0 ≤ 2 ^ (L + 1) := Nat.zero_le _
                linarith only [hmid', h4T, h2L, h2dbl, hVM.1, hnn])
            sP3 accJ (by linarith only [hxsf_len, haccJ_len, hMq_le, hTs_le, hL_le_V])
            (by linarith only [hxsf_len, haccJ_len, hMq_le, hTs_le, hVM.2]) hoJ
            (by simp [sP3, sP2, ImpState.setReg]) (by simp [sP3, ImpState.setReg])
            (by simp [sP3, sP2, sP1, ImpState.setReg, h3J]) (by simp [sP3, sP2, sP1, ImpState.setReg, h4J])
            (by simp [sP3, sP2, sP1, ImpState.setReg, h6J]) (by simp [sP3, sP2, sP1, ImpState.setReg, h13J])
            (by simp [sP3, sP2, sP1, ImpState.setReg, h14J, accJ, hJit]) hmiJ hmoJ
        -- `hOut` + patch `termCount`
        let hProp := (List.range T_s).flatMap fun t =>
          snakePropStepPauliInt P0 a2 M_q T_s t (rest[9 * t + 5]?.getD 0) (rest[9 * t + 6]?.getD 0) (rest[9 * t + 7]?.getD 0) (rest[9 * t + 8]?.getD 0)
        have hprop_bd' : hProp.length ≤ 36 * T_s := hprop_bd
        let accP := accJ ++ hProp.flatMap pauliTermIntToNats
        have haccP_len : accP.length ≤ 4 + 2 * M_q + 2 * T_s + 56 * T_s + 112 * T_s + 504 * T_s := by
          dsimp only [accP]; rw [List.length_append, hfm14]; linarith only [haccJ_len, hprop_bd']
        have h4lt : 4 < xs_full.length := by have := hguard.2.2.2.2.2.2; omega
        have hmem4 : memRead sP.mem 4 = oData := by simpa [xs_full] using hmiP 4 h4lt
        have hoD_V : oData ≤ V :=
          le_trans (le_trans hoD_lt.le (le_trans h2L h2L_2))
            (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 16))
              (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hVM.1)))
        have hMTm1 : M_q + T_s - 1 ≤ M_q + T_s := Nat.sub_le (M_q + T_s) 1
        have hMT_V : M_q + T_s - 1 ≤ V := by linarith only [hMTm1, hMq_le, hTs_le, hL_le_V]
        have hout_r1 := BImp.Run.assign (dst := 1) (e := .load (.const 4)) (s := sP) (v := oData) (V := V) (M := M_mem)
          (by simpa [RExpr.eval] using hmem4)
          (by simp only [RExpr.maxVal, RExpr.eval, hmem4, max_le_iff]; exact ⟨by linarith only [hL_le_V], hoD_V⟩)
        let sO1 := sP.setReg 1 oData
        have hout_r2 := BImp.Run.assign (dst := 2) (e := .sub (.add (.reg 3) (.reg 4)) (.const 1)) (s := sO1) (v := M_q + T_s - 1) (V := V) (M := M_mem)
          (by simp [RExpr.eval, sO1, ImpState.setReg, h3P, h4P])
          (by simp only [RExpr.maxVal, RExpr.eval, sO1, ImpState.setReg, Function.update_of_ne, ne_eq,
                Fin.reduceEq, not_false_eq_true, h3P, h4P, max_le_iff]
              exact ⟨⟨⟨⟨by linarith only [hMq_le, hL_le_V], by linarith only [hTs_le, hL_le_V]⟩,
                by linarith only [hMq_le, hTs_le, hL_le_V]⟩, h1V⟩, hMT_V⟩)
        let sO2 := sO1.setReg 2 (M_q + T_s - 1)
        have h8PV : 8 * P0 + 1 ≤ V := by linarith only [h32P0_100]
        have hout_r11 := BImp.Run.assign (dst := 11) (e := .mul (.const 8) (.reg 6)) (s := sO2) (v := 8 * P0) (V := V) (M := M_mem)
          (by simp [RExpr.eval, sO2, sO1, ImpState.setReg, h6P])
          (by simp only [RExpr.maxVal, RExpr.eval, sO2, sO1, ImpState.setReg, Function.update_of_ne, ne_eq,
                Fin.reduceEq, not_false_eq_true, h6P, max_le_iff]
              exact ⟨⟨by linarith only [hL_le_V], by linarith only [h8PV]⟩, by linarith only [h8PV]⟩)
        let sO3 := sO2.setReg 11 (8 * P0)
        have hout_r12 := BImp.Run.assign (dst := 12) (e := .add (.reg 11) (.const 1)) (s := sO3) (v := 8 * P0 + 1) (V := V) (M := M_mem)
          (by simp [RExpr.eval, sO3, ImpState.setReg])
          (by simp only [RExpr.maxVal, RExpr.eval, sO3, ImpState.setReg, Function.update_self, max_le_iff]
              exact ⟨⟨by linarith only [h8PV], by linarith only [hL_le_V]⟩, h8PV⟩)
        let sO4 := sO3.setReg 12 (8 * P0 + 1)
        have h4P_pos : 0 < 4 * P0 := Nat.mul_pos (by decide) hP0_pos
        have henc4P : 8 * P0 = encZ ((4 * P0 : ℕ) : ℤ) := by rw [encZ_ofNat]; omega
        have henc4N : 8 * P0 + 1 = encZ (-((4 * P0 : ℕ) : ℤ)) := by rw [encZ_neg_pos h4P_pos]; omega
        let o0 : PauliXZTermInt := ⟨((4 * P0 : ℕ) : ℤ), []⟩
        let o1 : PauliXZTermInt := ⟨-((4 * P0 : ℕ) : ℤ), [(M_q + T_s - 1, false)]⟩
        let o2 : PauliXZTermInt := ⟨-((4 * P0 : ℕ) : ℤ), [(oData, false)]⟩
        let o3 : PauliXZTermInt := ⟨((4 * P0 : ℕ) : ℤ), [(M_q + T_s - 1, false), (oData, false)]⟩
        have h14_len : ∀ tm : PauliXZTermInt, (pauliTermIntToNats tm).length = 14 := fun _ => rfl
        obtain ⟨q1, hq1, hoq1, h14q1, hregsq1, hloq1, hhiq1⟩ := emitPauliTerm14_run (.reg 11) [] sO4 xs_full.length accP o0 V M_mem
          (by simp [sO4, sO3, sO2, sO1, ImpState.setReg, h13P]) (by simp [sO4, sO3, sO2, sO1, ImpState.setReg, h14P, accP, hProp])
          rfl rfl (by simp [RExpr.steps]) (by simp) (by simp) (by simp)
          (by simp only [RExpr.maxVal, sO4, sO3, ImpState.setReg, Function.update_of_ne, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true]; linarith only [h8PV])
          (by simp) (by simp) h1V
          (by simp only [RExpr.eval, sO4, sO3, ImpState.setReg, Function.update_of_ne, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true]; exact henc4P)
          (by simp [o0]) (by simp)
          (by linarith only [hxsf_len, haccP_len, hMq_le, hTs_le, hL_le_V])
          (by linarith only [hxsf_len, haccP_len, hMq_le, hTs_le, hVM.2]) hmoP
        obtain ⟨q2, hq2, hoq2, h14q2, hregsq2, hloq2, hhiq2⟩ := emitPauliTerm14_run (.reg 12) [(.reg 2, 0)] q1 xs_full.length _ o1 V M_mem
          (by rw [hregsq1 13 (by decide)]; simp [sO4, sO3, sO2, sO1, ImpState.setReg, h13P]) h14q1
          rfl rfl (by simp [RExpr.steps]) (by simp [RExpr.noReg]) (by simp [RExpr.noLoad]) (by simp [RExpr.steps])
          (by simp only [RExpr.maxVal, hregsq1 12 (by decide), sO4, ImpState.setReg, Function.update_self]; exact h8PV)
          (by intro p hp; simp at hp; subst hp; simp only [RExpr.maxVal, hregsq1 2 (by decide), sO4, sO3, sO2, ImpState.setReg, Function.update_of_ne, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true]; exact hMT_V)
          (by simp only [List.length_cons, List.length_nil]; linarith only [hL_le_V]) h1V
          (by simp only [RExpr.eval, hregsq1 12 (by decide), sO4, ImpState.setReg, Function.update_self]; exact henc4N)
          (by simp [RExpr.eval, hregsq1 2 (by decide), sO4, sO3, sO2, ImpState.setReg, o1]) (by simp)
          (by rw [List.length_append, h14_len]; linarith only [hxsf_len, haccP_len, hMq_le, hTs_le, hL_le_V])
          (by rw [List.length_append, h14_len]; linarith only [hxsf_len, haccP_len, hMq_le, hTs_le, hVM.2]) hhiq1
        obtain ⟨q3, hq3, hoq3, h14q3, hregsq3, hloq3, hhiq3⟩ := emitPauliTerm14_run (.reg 12) [(.reg 1, 0)] q2 xs_full.length _ o2 V M_mem
          (by rw [hregsq2 13 (by decide), hregsq1 13 (by decide)]; simp [sO4, sO3, sO2, sO1, ImpState.setReg, h13P]) h14q2
          rfl rfl (by simp [RExpr.steps]) (by simp [RExpr.noReg]) (by simp [RExpr.noLoad]) (by simp [RExpr.steps])
          (by simp only [RExpr.maxVal, hregsq2 12 (by decide), hregsq1 12 (by decide), sO4, ImpState.setReg, Function.update_self]; exact h8PV)
          (by intro p hp; simp at hp; subst hp; simp only [RExpr.maxVal, hregsq2 1 (by decide), hregsq1 1 (by decide), sO4, sO3, sO2, sO1, ImpState.setReg, Function.update_of_ne, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true]; exact hoD_V)
          (by simp only [List.length_cons, List.length_nil]; linarith only [hL_le_V]) h1V
          (by simp only [RExpr.eval, hregsq2 12 (by decide), hregsq1 12 (by decide), sO4, ImpState.setReg, Function.update_self]; exact henc4N)
          (by simp [RExpr.eval, hregsq2 1 (by decide), hregsq1 1 (by decide), sO4, sO3, sO2, sO1, ImpState.setReg, o2]) (by simp)
          (by simp only [List.length_append, h14_len]; linarith only [hxsf_len, haccP_len, hMq_le, hTs_le, hL_le_V])
          (by simp only [List.length_append, h14_len]; linarith only [hxsf_len, haccP_len, hMq_le, hTs_le, hVM.2]) hhiq2
        obtain ⟨q4, hq4, hoq4, h14q4, hregsq4, hloq4, hhiq4⟩ := emitPauliTerm14_run (.reg 11) [(.reg 2, 0), (.reg 1, 0)] q3 xs_full.length _ o3 V M_mem
          (by rw [hregsq3 13 (by decide), hregsq2 13 (by decide), hregsq1 13 (by decide)]; simp [sO4, sO3, sO2, sO1, ImpState.setReg, h13P]) h14q3
          rfl rfl (by simp [RExpr.steps]) (by simp [RExpr.noReg]) (by simp [RExpr.noLoad]) (by simp [RExpr.steps])
          (by simp only [RExpr.maxVal, hregsq3 11 (by decide), hregsq2 11 (by decide), hregsq1 11 (by decide), sO4, sO3, ImpState.setReg, Function.update_of_ne, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true]; linarith only [h8PV])
          (by intro p hp; simp at hp; rcases hp with rfl | rfl
              · simp only [RExpr.maxVal, hregsq3 2 (by decide), hregsq2 2 (by decide), hregsq1 2 (by decide), sO4, sO3, sO2, ImpState.setReg, Function.update_of_ne, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true]; exact hMT_V
              · simp only [RExpr.maxVal, hregsq3 1 (by decide), hregsq2 1 (by decide), hregsq1 1 (by decide), sO4, sO3, sO2, sO1, ImpState.setReg, Function.update_of_ne, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true]; exact hoD_V)
          (by simp only [List.length_cons, List.length_nil]; linarith only [hL_le_V]) h1V
          (by simp only [RExpr.eval, hregsq3 11 (by decide), hregsq2 11 (by decide), hregsq1 11 (by decide), sO4, sO3, ImpState.setReg, Function.update_of_ne, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true]; exact henc4P)
          (by simp [RExpr.eval, hregsq3 2 (by decide), hregsq2 2 (by decide), hregsq1 2 (by decide),
                    hregsq3 1 (by decide), hregsq2 1 (by decide), hregsq1 1 (by decide), sO4, sO3, sO2, sO1, ImpState.setReg, o3])
          (by simp) (by simp only [List.length_append, h14_len]; linarith only [hxsf_len, haccP_len, hMq_le, hTs_le, hL_le_V])
          (by simp only [List.length_append, h14_len]; linarith only [hxsf_len, haccP_len, hMq_le, hTs_le, hVM.2]) hhiq3
        -- Exact match with `snakeFlatToGridPauliInt xs_full = some G`!
        let allTerms := clockPenaltyPauliInt Δ_q M_q T_s ++ hJit ++ hProp ++ snakeOutPauliInt P0 M_q T_s oData
        have hG_some : snakeFlatToGridPauliInt xs_full = some {
            N := M_q + T_s
            sites := ((List.range M_q).map fun q => (((4 * (q % n) : ℕ) : ℤ), ((4 * (q / n) : ℕ) : ℤ))) ++
              ((List.range T_s).map fun k =>
                (((4 * (rest[9 * k + 1]?.getD 0) + (rest[9 * k + 2]?.getD 0 + 1) % 4 : ℕ) : ℤ),
                 ((4 * (rest[9 * k]?.getD 0) + (rest[9 * k + 2]?.getD 0 + 1) / 4 : ℕ) : ℤ)))
            terms := allTerms
            alpha := (17000 * R_tot * (T_s + 1) ^ 3 : ℕ)
            beta := (191000 * R_tot * (T_s + 1) ^ 3 : ℕ) } := by
          dsimp only [snakeFlatToGridPauliInt, xs_full]
          rw [if_pos hguard]
        have hds_eq : (((List.range M_q).map fun q => (((4 * (q % n) : ℕ) : ℤ), ((4 * (q / n) : ℕ) : ℤ))).flatMap fun p => [encZ p.1, encZ p.2]) = dsPre M_q := by
          rw [List.flatMap_map]; refine List.flatMap_congr fun q _ => ?_
          simp only [encZ_ofNat, ← Nat.mul_assoc]
        have hcs_eq : (((List.range T_s).map fun k =>
              (((4 * (rest[9 * k + 1]?.getD 0) + (rest[9 * k + 2]?.getD 0 + 1) % 4 : ℕ) : ℤ),
               ((4 * (rest[9 * k]?.getD 0) + (rest[9 * k + 2]?.getD 0 + 1) / 4 : ℕ) : ℤ))).flatMap fun p => [encZ p.1, encZ p.2]) = csPre T_s := by
          rw [List.flatMap_map]; refine List.flatMap_congr fun k _ => ?_
          simp only [encZ_ofNat]
        have hout_eq_terms : snakeOutPauliInt P0 M_q T_s oData = [o0, o1, o2, o3] := by
          unfold snakeOutPauliInt; dsimp only [o0, o1, o2, o3]; push_cast; rfl
        have hq4_acc : accP ++ pauliTermIntToNats o0 ++ pauliTermIntToNats o1 ++ pauliTermIntToNats o2 ++ pauliTermIntToNats o3 =
            [M_q + T_s, 0, a1E, b1E] ++ (dsPre M_q ++ csPre T_s) ++ allTerms.flatMap pauliTermIntToNats := by
          simp only [accP, accJ, accK, accC, accD, allTerms, clockPenaltyPauliInt, clkPre, hout_eq_terms,
            List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
        have hq4_r14 : q4.regs 14 = 4 + 2 * (M_q + T_s) + 14 * allTerms.length := by
          rw [h14q4, hq4_acc]; simp only [List.length_append, List.length_cons, List.length_nil, hds_len, hcs_len, hfm14]; omega
        have hq4_r3 : q4.regs 3 = M_q := by rw [hregsq4 3 (by decide), hregsq3 3 (by decide), hregsq2 3 (by decide), hregsq1 3 (by decide)]; simp [sO4, sO3, sO2, sO1, ImpState.setReg, h3P]
        have hq4_r4 : q4.regs 4 = T_s := by rw [hregsq4 4 (by decide), hregsq3 4 (by decide), hregsq2 4 (by decide), hregsq1 4 (by decide)]; simp [sO4, sO3, sO2, sO1, ImpState.setReg, h4P]
        have hq4_r13 : q4.regs 13 = xs_full.length := by rw [hregsq4 13 (by decide), hregsq3 13 (by decide), hregsq2 13 (by decide), hregsq1 13 (by decide)]; simp [sO4, sO3, sO2, sO1, ImpState.setReg, h13P]
        have hterms_bd : allTerms.length ≤ 4 * T_s + 8 * T_s + 36 * T_s + 4 := by
          have hclk_l : (clockPenaltyPauliInt Δ_q M_q T_s).length = 4 * (T_s - 1) := by
            unfold clockPenaltyPauliInt
            have hgen : ∀ k, ((List.range k).flatMap fun j => ([⟨(Δ_q : ℤ), []⟩, ⟨(Δ_q : ℤ), [(M_q + j, false)]⟩,
                ⟨-((Δ_q : ℤ)), [(M_q + j + 1, false)]⟩, ⟨-((Δ_q : ℤ)), [(M_q + j, false), (M_q + j + 1, false)]⟩] : List PauliXZTermInt)).length = 4 * k := fun k => by
              induction k with | zero => simp | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega
            exact hgen (T_s - 1)
          simp only [allTerms, List.length_append, hclk_l, hout_eq_terms, List.length_cons, List.length_nil]
          linarith only [hjit_bd', hprop_bd', hTm1]
        have hpatch := BImp.Run.store
          (a := .add (.reg 13) (.const 1))
          (v := .div (.sub (.reg 14) (.add (.const 4) (.mul (.const 2) (.add (.reg 3) (.reg 4))))) (.const 14))
          (s := q4) (idx := xs_full.length + 1) (val := allTerms.length) (V := V) (M := M_mem)
          (by simp [RExpr.eval, hq4_r13]) (by simp only [RExpr.eval, hq4_r14, hq4_r3, hq4_r4]; omega)
          (by simp only [RExpr.maxVal, RExpr.eval, hq4_r13, max_le_iff]; exact ⟨⟨by linarith only [hxsf_len, hL_le_V], by linarith only [hL_le_V]⟩, by linarith only [hxsf_len, hL_le_V]⟩)
          (by simp only [RExpr.maxVal, RExpr.eval, hq4_r14, hq4_r3, hq4_r4, max_le_iff]
              have hsub_eq : 4 + 2 * (M_q + T_s) + 14 * allTerms.length - (4 + 2 * (M_q + T_s)) = 14 * allTerms.length := by omega
              have hdiv_eq : 14 * allTerms.length / 14 = allTerms.length := by omega
              rw [hsub_eq, hdiv_eq]
              refine ⟨⟨⟨⟨by linarith only [hMq_le, hTs_le, hterms_bd, hL_le_V], ⟨⟨by linarith only [hL_le_V], ⟨⟨by linarith only [hL_le_V], ⟨⟨by linarith only [hMq_le, hL_le_V], by linarith only [hTs_le, hL_le_V]⟩, by linarith only [hMq_le, hTs_le, hL_le_V]⟩⟩, by linarith only [hMq_le, hTs_le, hL_le_V]⟩⟩, by linarith only [hMq_le, hTs_le, hL_le_V]⟩⟩, by linarith only [hterms_bd, hTs_le, hL_le_V]⟩, by linarith only [hL_le_V]⟩, by linarith only [hterms_bd, hTs_le, hL_le_V]⟩)
          (by linarith only [hxsf_len, hVM.2])
        let sFin : ImpState := { q4 with mem := memWrite q4.mem (xs_full.length + 1) allTerms.length }
        have hbody := hc1.seq (hc2.seq (hc3.seq (hc4.seq (hc5.seq (hc6.seq (hc7.seq (hc8.seq (hc9.seq (hPushH.seq (hRunD.seq (hRunC.seq (hclk15.seq (hclk2.seq (hRunK.seq (hRunJ.seq (hW_ass.seq (hPW_ass.seq (hAW_ass.seq (hRunP.seq (hout_r1.seq (hout_r2.seq (hout_r11.seq (hout_r12.seq (hq1.seq (hq2.seq (hq3.seq (hq4.seq (hpatch.seq (BImp.Run.skip sFin V M_mem)))))))))))))))))))))))))))))
        have hif_g := BImp.Run.ifNz_true (c := .reg 15) (e := .skip) (by simp [RExpr.eval, sg7, ImpState.setReg, hg7_1])
          (by simp [RExpr.maxVal, sg7, ImpState.setReg, hg7_1]; omega) hbody
        have hif_5 := BImp.Run.ifNz_true (c := .lt (.const 4) (.reg 0)) (e := .skip)
          (by simp [RExpr.eval, st2, st1, ImpState.setReg, hr0]; try omega)
          (by simp [RExpr.maxVal, st2, st1, ImpState.setReg, hr0]; try omega) (wrapPref (hif_g.seq (BImp.Run.skip sFin V M_mem)))
        have hout_eq : snakeFlatToPauli6Int xs_full =
            [M_q + T_s, allTerms.length, a1E, b1E] ++ (dsPre M_q ++ csPre T_s) ++ allTerms.flatMap pauliTermIntToNats := by
          unfold snakeFlatToPauli6Int
          rw [hG_some]
          simp only [gridPauliIntToNatList, List.flatMap_append, hds_eq, hcs_eq, encZ_ofNat, List.append_assoc]
          have ha_eq : 2 * (17000 * R_tot * (T_s + 1) ^ 3) = a1E := by dsimp only [a1E]; ring
          have hb_eq : 2 * (191000 * R_tot * (T_s + 1) ^ 3) = b1E := by dsimp only [b1E]; ring
          rw [ha_eq, hb_eq]
        have hout_len : (snakeFlatToPauli6Int xs_full).length = 4 + 2 * (M_q + T_s) + 14 * allTerms.length := by
          rw [hout_eq]; simp only [List.length_append, List.length_cons, List.length_nil, hds_len, hcs_len, hfm14]; omega
        refine ⟨sFin, (h13.seq (h14.seq (hif_5.seq (BImp.Run.skip sFin V M_mem)))).mono ?_ le_rfl le_rfl,
          hoq4.trans (hoq3.trans (hoq2.trans (hoq1.trans hoP))),
          by change q4.regs 14 = (snakeFlatToPauli6Int xs_full).length; rw [hq4_r14, hout_len],
          by change q4.regs 13 + (snakeFlatToPauli6Int xs_full).length ≤ V; rw [hq4_r13, hout_len]; linarith only [hxsf_len, hMq_le, hTs_le, hterms_bd, hL_le_V],
          by change q4.regs 13 + (snakeFlatToPauli6Int xs_full).length ≤ M_mem; rw [hq4_r13, hout_len]; linarith only [hxsf_len, hMq_le, hTs_le, hterms_bd, hVM.2],
          by change (snakeFlatToPauli6Int xs_full).length ≤ pSteps.eval L; rw [hout_len]; simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; linarith only [hMq_le, hTs_le, hterms_bd],
          fun j hj => ?_⟩
        · simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, RExpr.steps]
          have hlog' : Nat.log 2 (P0 * P0 / 2 + 1) ≤ 10 * L + (C_V + 30) := hlog_bd
          linarith only [hMq_le, hTs_le, hTm1, hlog']
        · have h13_fin : sFin.regs 13 = xs_full.length := hq4_r13
          rw [h13_fin]
          change memRead (memWrite q4.mem (xs_full.length + 1) allTerms.length) (xs_full.length + j) = (snakeFlatToPauli6Int xs_full)[j]
          by_cases hj1 : j = 1
          · subst hj1; rw [memRead_memWrite_self]; simp [hout_eq]
          · rw [memRead_memWrite_ne q4.mem (by omega)]
            have hj' : j < (snakeFlatToPauli6Int xs_full).length := hj
            let tailL := (dsPre M_q ++ csPre T_s) ++ allTerms.flatMap pauliTermIntToNats
            have hq4_acc' : accP ++ pauliTermIntToNats o0 ++ pauliTermIntToNats o1 ++ pauliTermIntToNats o2 ++ pauliTermIntToNats o3 =
                [M_q + T_s, 0, a1E, b1E] ++ tailL := by
              rw [hq4_acc, List.append_assoc]
            have hout_eq' : snakeFlatToPauli6Int xs_full = [M_q + T_s, allTerms.length, a1E, b1E] ++ tailL := by
              rw [hout_eq, List.append_assoc]
            have hj_acc : j < (accP ++ pauliTermIntToNats o0 ++ pauliTermIntToNats o1 ++ pauliTermIntToNats o2 ++ pauliTermIntToNats o3).length := by
              rw [hq4_acc']; rw [hout_eq'] at hj'; simpa only [List.length_append, List.length_cons, List.length_nil] using hj'
            rw [hhiq4 j hj_acc]
            have hget_acc : (accP ++ pauliTermIntToNats o0 ++ pauliTermIntToNats o1 ++ pauliTermIntToNats o2 ++ pauliTermIntToNats o3)[j]'hj_acc =
                ([M_q + T_s, 0, a1E, b1E] ++ tailL)[j]'(by rw [← hq4_acc']; exact hj_acc) := by
              congr 1
            have hget_out : (snakeFlatToPauli6Int xs_full)[j]'hj' =
                ([M_q + T_s, allTerms.length, a1E, b1E] ++ tailL)[j]'(by rw [← hout_eq']; exact hj') := by
              congr 1
            rw [hget_acc, hget_out]
            by_cases hj4 : j < 4
            · have h4 : j < ([M_q + T_s, 0, a1E, b1E] : List ℕ).length := by simp; omega
              have h4' : j < ([M_q + T_s, allTerms.length, a1E, b1E] : List ℕ).length := by simp; omega
              rw [List.getElem_append_left h4, List.getElem_append_left h4']
              have : j = 0 ∨ j = 2 ∨ j = 3 := by omega
              rcases this with rfl | rfl | rfl <;> rfl
            · have h4 : ([M_q + T_s, 0, a1E, b1E] : List ℕ).length ≤ j := by simp; omega
              have h4' : ([M_q + T_s, allTerms.length, a1E, b1E] : List ℕ).length ≤ j := by simp; omega
              rw [List.getElem_append_right h4, List.getElem_append_right h4']
              congr 1
      · -- guard failed
        have hg7_0 : g7 = 0 := by
          dsimp only [g7, g6, g5, g4, g3, g2, g1]
          by_cases h1 : 0 < n <;> by_cases h2 : 1 ≤ L₁ <;> by_cases h3 : M_q = n * (L₁ + 1) <;>
            by_cases h4 : M_q ≤ T_s <;> by_cases h5 : 1 ≤ T_s <;> by_cases h6 : oData < M_q <;>
            by_cases h7 : 5 + 9 * T_s = xs_full.length
          · exact absurd ⟨h1, h2, h3, h4, h5, h6, h7⟩ hguard
          all_goals (have : (0 < L₁) ∨ ¬(0 < L₁) := by omega
                     have : (M_q < T_s + 1) ∨ ¬(M_q < T_s + 1) := by omega
                     have : (0 < T_s) ∨ ¬(0 < T_s) := by omega
                     simp_all)
        have hfnil : snakeFlatToPauli6Int xs_full = [] := by
          dsimp only [snakeFlatToPauli6Int, snakeFlatToGridPauliInt, xs_full]
          rw [if_neg hguard]
        refine ⟨sg7, ?_,
          hout, by change sg7.regs 14 = (snakeFlatToPauli6Int xs_full).length; simp [sg7, sg6, sg5, sg4, sg3, sg2, sg1, s7, s6, s5, s4, s3, st2, ImpState.setReg, hfnil],
          by change sg7.regs 13 + (snakeFlatToPauli6Int xs_full).length ≤ V; simp only [sg7, sg6, sg5, sg4, sg3, sg2, sg1, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, Function.update_of_ne, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, hfnil, List.length_nil, add_zero]; linarith only [hxs_len, hL_le_V],
          by change sg7.regs 13 + (snakeFlatToPauli6Int xs_full).length ≤ M_mem; simp only [sg7, sg6, sg5, sg4, sg3, sg2, sg1, s7, s6, s5, s4, s3, st2, st1, ImpState.setReg, Function.update_of_ne, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true, hfnil, List.length_nil, add_zero]; linarith only [hxs_len, hVM.2],
          by change (snakeFlatToPauli6Int xs_full).length ≤ pSteps.eval L; simp [hfnil],
          fun _ h => by change _ < (snakeFlatToPauli6Int xs_full).length at h; simp [hfnil] at h⟩
        dsimp only [snakeToPauli6IntBImp, bSeq]
        exact BImp.Run.of_exists_le ⟨_,
          h13.seq (h14.seq ((BImp.Run.ifNz_true (c := .lt (.const 4) (.reg 0))
            (by simp [RExpr.eval, st2, st1, ImpState.setReg, hr0]; try omega)
            (by simp [RExpr.maxVal, st2, st1, ImpState.setReg, hr0]; try omega)
            (hld0.seq (hld1.seq (hld2.seq (hld3.seq (hld4.seq (hg1.seq (hg2.seq (hg3.seq (hg4.seq (hg5.seq (hg6.seq (hg7.seq
              ((BImp.Run.ifNz_false (c := .reg 15) (by simp [RExpr.eval, sg7, ImpState.setReg, hg7_0])
                (by simp [RExpr.maxVal, sg7, ImpState.setReg, hg7_0]) (BImp.Run.skip sg7 V M_mem)).seq (BImp.Run.skip sg7 V M_mem))))))))))))))).seq (BImp.Run.skip sg7 V M_mem))),
          by simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, RExpr.steps]; linarith only⟩

/-- String-level Stage 1 compiler: unary `RawEncoding.Circuit.encode` (`gatesHT`) → binary `encNatList` (`GridPauliInt`). -/
def stage1Code (s : Str) : Str :=
  liftNatListFn (snakeFlatToPauli6Int ∘ real1DFlatToSnakeFlat ∘ realFlatTo1DFlat) (htUnaryToRealCode s)

theorem stage1Code_polyTimeComputable : PolyTimeComputable stage1Code := by
  have h12 : PolyTimeComputable (liftNatListFn (real1DFlatToSnakeFlat ∘ realFlatTo1DFlat)) :=
    liftNatListFn_comp_polyTimeComputable realFlatTo1DFlat_polyTimeComputable real1DFlatToSnakeFlat_polyTimeComputable
  have h123 : PolyTimeComputable (liftNatListFn (snakeFlatToPauli6Int ∘ (real1DFlatToSnakeFlat ∘ realFlatTo1DFlat))) :=
    liftNatListFn_comp_polyTimeComputable h12 snakeFlatToPauli6Int_polyTimeComputable
  exact polyTimeComputable_comp htUnaryToRealCode_polyTimeComputable h123

/-- Combined Stages 0 + 1 string-level compiler: `gatesG2` verifier code → binary `encNatList` (`GridPauliInt`). -/
def stage01Code (s : Str) : Str :=
  stage1Code (htCompileCode (ampFlipCodeG2 s))

theorem stage1Code_flatMap_encNat (xs : List ℕ) :
    stage1Code (xs.flatMap encNat) = encNatList (stage1Flat xs) := by
  unfold stage1Code htUnaryToRealCode liftNatListFn stage1Flat
  rw [parseAllUnary_flatMap_encNat, decNatList_encNatList]
  rfl

theorem stage01Code_encode (V : Verifier gatesG2) :
    stage01Code V.encode =
      encNatList (stage1Flat (circuitFlat (RawEncoding.eraseVerifier (htCompileVerifier (ampFlipVerifierG2 V))))) := by
  unfold stage01Code
  rw [ampFlipCodeG2_encode, htCompileCode_encode, ← RawEncoding.eraseVerifier_encode, ← circuitFlat_encode,
    stage1Code_flatMap_encNat]

theorem stage01Code_uniform : UniformOnVerifierCodes gatesG2 stage01Code := by
  intro gen V hgen hVenc
  have h1 : PolyTimeComputable (fun x => ampFlipCodeG2 (gen x)) :=
    polyTimeComputable_comp hgen ampFlipCodeG2_polyTimeComputable
  have h2 : PolyTimeComputable (fun x => htCompileCode (ampFlipCodeG2 (gen x))) :=
    htCompileCode_uniform (fun x => ampFlipCodeG2 (gen x)) (fun x => ampFlipVerifierG2 (V x)) h1
      (fun x => by rw [hVenc x, ampFlipCodeG2_encode])
  exact polyTimeComputable_comp h2 stage1Code_polyTimeComputable

end Stage1


end QMC.QMA
