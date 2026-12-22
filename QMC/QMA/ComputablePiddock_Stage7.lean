import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import QMC.QMA.PolyRAM
import QMC.QMA.GateCompilers
import QMC.QMA.QMCProblem
import QMC.Preconditions.PiddockFull
import QMC.Preconditions.PiddockGadgets
import QMC.Reduction.MainTheorem

import QMC.QMA.ComputablePiddock_Stage6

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


/-! ## Section 6: Stages 7–10 — Constructive Exact-Integer Dimer Pipeline (`GridHeisInt → RawWeightedTriInstance`) -/

section Stage7to10

open Matrix BigOperators Finset
open QAlgorithms.Complexity QMC.QMA.PolyRAM
open QMC.Spin QMC.Routing QMC.Reduction
open QMC.Preconditions.BDL QMC.Preconditions.Mediator QMC.Preconditions.SingletDimer
open QMC.Preconditions.SignedToPosTri QMC.Preconditions.SubdivideGrid
open QMC.Preconditions.CrossBoxTri QMC.Preconditions.OrthoRoute13 QMC.Preconditions.GridToSignedTri

/-! ### 6A. Exact-Integer `K_sc = 4`, `s = 2 * s0`, `ε = 1` Parallel Dimer BDL Layer -/

/-- Monotone-scale variant of `SingletDimer.parallel_dimer_bdl_simulation` specialized to `ε = 1`:
    accepts ANY integer/real upper bound `Λ` on the three `totNorm`s (`+ 1`) and ANY `s ≥ 75 Λ² + 624 Λ³ + 16 Λ + 4`,
    giving `|E_0(simHam(s²)) - E_0(targetHam)| ≤ 1` with ZERO `Real.sqrt` irrationality! -/
theorem parallel_dimer_bdl_simulation_of_le {N M : ℕ}
    (H_keep : SignedHeisHam N) (gs : Fin M → DimerGadget N) {Λ s : ℝ}
    (hΛ : max (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm)
            (parallelDimerTargetHam H_keep gs).totNorm + 1 ≤ Λ)
    (hs : 75 * Λ ^ 2 + 624 * Λ ^ 3 + 16 * Λ + 4 ≤ s) :
    |QMC.Reduction.groundEnergy (parallelDimerSimHam H_keep gs (s ^ 2)).toMatrix -
     QMC.Reduction.groundEnergy (parallelDimerTargetHam H_keep gs).toMatrix| ≤ 1 := by
  rw [parallelDimerSimHam_toMatrix]
  have hΛ_ge_vm : (parallelDimerVmHam gs).totNorm ≤ Λ := by
    have h1 := le_max_left (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm
    have h2 := le_max_left (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm)
                           (parallelDimerTargetHam H_keep gs).totNorm
    linarith
  have hΛ_ge_ve : (parallelDimerVeHam H_keep gs).totNorm ≤ Λ := by
    have h1 := le_max_right (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm
    have h2 := le_max_left (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm)
                           (parallelDimerTargetHam H_keep gs).totNorm
    linarith
  have hΛ_ge_tgt : (parallelDimerTargetHam H_keep gs).totNorm ≤ Λ := by
    have h2 := le_max_right (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm)
                            (parallelDimerTargetHam H_keep gs).totNorm
    linarith
  have hΛ_pos : 0 < Λ := by
    have h0 := (parallelDimerVmHam gs).totNorm_nonneg
    have h1 := le_max_left (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm
    have h2 := le_max_left (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm)
                           (parallelDimerTargetHam H_keep gs).totNorm
    linarith
  have hVm_norm : opNormBound (parallelDimerVmHam gs).toMatrix Λ := by
    have h0 := (parallelDimerVmHam gs).toMatrix_opNormBound
    refine ⟨hΛ_pos.le, fun v => le_trans (h0.2 v) (mul_le_mul_of_nonneg_right ?_ (vNormSq_nonneg v))⟩
    exact pow_le_pow_left₀ h0.1 hΛ_ge_vm 2
  have hVe_norm : opNormBound (parallelDimerVeHam H_keep gs).toMatrix Λ := by
    have h0 := (parallelDimerVeHam H_keep gs).toMatrix_opNormBound
    refine ⟨hΛ_pos.le, fun v => le_trans (h0.2 v) (mul_le_mul_of_nonneg_right ?_ (vNormSq_nonneg v))⟩
    exact pow_le_pow_left₀ h0.1 hΛ_ge_ve 2
  have hTgt_norm : opNormBound (parallelDimerTargetHam H_keep gs).toMatrix Λ := by
    have h0 := (parallelDimerTargetHam H_keep gs).toMatrix_opNormBound
    refine ⟨hΛ_pos.le, fun v => le_trans (h0.2 v) (mul_le_mul_of_nonneg_right ?_ (vNormSq_nonneg v))⟩
    exact pow_le_pow_left₀ h0.1 hΛ_ge_tgt 2
  have hs_ge4 : 4 ≤ s := by
    have h1 : 0 ≤ 75 * Λ ^ 2 + 624 * Λ ^ 3 := by positivity
    linarith
  have hs_pos : 0 < s := by linarith
  have hΔ1 : 1 ≤ s ^ 2 := by nlinarith
  have hsqrtΔ : Real.sqrt (s ^ 2) = s := Real.sqrt_sq hs_pos.le
  have hgap16 : 16 * Λ < Real.sqrt (s ^ 2) := by
    rw [hsqrtΔ]
    have h1 : 0 ≤ 75 * Λ ^ 2 + 624 * Λ ^ 3 := by positivity
    linarith
  have hH0_gap1 : ∀ w : Fin (2 ^ (N + 2 * M)) → ℂ,
      vNormSq ((1 - dimerEnc N M * (dimerEnc N M)ᴴ) *ᵥ w) ≤
      (star ((1 - dimerEnc N M * (dimerEnc N M)ᴴ) *ᵥ w) ⬝ᵥ
        (dimerH0 N M *ᵥ ((1 - dimerEnc N M * (dimerEnc N M)ᴴ) *ᵥ w))).re := fun w => by
    have h2 := dimerH0_gap N M w
    linarith [vNormSq_nonneg ((1 - dimerEnc N M * (dimerEnc N M)ᴴ) *ᵥ w)]
  have hVm_diag : (dimerEnc N M * (dimerEnc N M)ᴴ) * (parallelDimerVmHam gs).toMatrix *
      (dimerEnc N M * (dimerEnc N M)ᴴ) = 0 := by
    have h0 := (parallel_dimer_effective_eq H_keep gs).1
    calc (dimerEnc N M * (dimerEnc N M)ᴴ) * (parallelDimerVmHam gs).toMatrix * (dimerEnc N M * (dimerEnc N M)ᴴ)
        = dimerEnc N M * ((dimerEnc N M)ᴴ * (parallelDimerVmHam gs).toMatrix * dimerEnc N M) * (dimerEnc N M)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have herr_le : (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt (s ^ 2) ≤ 1 := by
    rw [hsqrtΔ, div_le_one hs_pos]
    linarith
  have hE_le : QMC.Reduction.groundEnergy (parallelDimerTargetHam H_keep gs).toMatrix ≤ Λ := by
    have hray := (rayleighBound_of_opNormBound hTgt_norm).2
    obtain ⟨u0, hu0⟩ := exists_unit_vec (Nat.two_pow_pos N)
    have hbdd : BddBelow { r : ℝ | ∃ u : Fin (2 ^ N) → ℂ, normSq u = 1 ∧
        rayleigh (parallelDimerTargetHam H_keep gs).toMatrix u = r } := by
      refine ⟨-Λ, ?_⟩
      rintro r ⟨u, hu1, rfl⟩
      have h1 := hray u
      rw [show vNormSq u = 1 from hu1, mul_one] at h1
      simpa [rayleigh] using (abs_le.mp h1).1
    have h1 := hray u0
    rw [show vNormSq u0 = 1 from hu0, mul_one] at h1
    exact le_trans (csInf_le hbdd ⟨u0, hu0, rfl⟩) (by simpa [rayleigh] using (abs_le.mp h1).2)
  have heff := (parallel_dimer_effective_eq H_keep gs).2
  have hexc_le : QMC.Reduction.groundEnergy ((dimerEnc N M)ᴴ * ((parallelDimerVeHam H_keep gs).toMatrix -
      (parallelDimerVmHam gs).toMatrix *
        hermFun (dimerH0_isHermitian N M) (fun x => if x < 1 / 2 then 0 else x⁻¹) *
        (parallelDimerVmHam gs).toMatrix) * dimerEnc N M) +
      (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt (s ^ 2) ≤ s ^ 2 / 2 := by
    rw [heff]
    have h1 : 16 * Λ + 4 ≤ s := by
      have : 0 ≤ 75 * Λ ^ 2 + 624 * Λ ^ 3 := by positivity
      linarith
    have h2 : Λ + 1 ≤ s ^ 2 / 2 := by nlinarith
    linarith
  have hbdl := bdl_second_order_groundEnergy (Nat.two_pow_pos (N + 2 * M)) (Nat.two_pow_pos N)
    (dimerH0_isHermitian N M) (parallelDimerVmHam gs).toMatrix_isHermitian
    (parallelDimerVeHam H_keep gs).toMatrix_isHermitian
    (dimerEnc N M) (dimerEnc_isometry N M) hΔ1 hΛ_pos.le hgap16
    (dimerEnc_proj_mul_dimerH0 N M) hH0_gap1 hVm_diag hVm_norm hVe_norm hexc_le
  rw [heff] at hbdl
  exact le_trans hbdl herr_le

/-- Universal integer weight-sum bound `W = 1 + |cs| + ∑ |e.w|` for any signed Heisenberg edge list. -/
def dimerW (cs : ℤ) (es : List (ℕ × ℕ × ℤ)) : ℕ :=
  1 + cs.natAbs + (es.map fun e => e.2.2.natAbs).sum

/-- Universal exact integer half-scale `s0` for ANY parallel dimer BDL round (`s = 2 * s0`, `Δ = 4 * s0^2`, `ε = 1`). -/
def dimerS0 (E W : ℕ) : ℕ :=
  let Λ := 100 * (E + 1) * W * W + 1
  400 * Λ * Λ * Λ

lemma dimerS0_ge_bound (E W : ℕ) :
    let Λ_nat := 100 * (E + 1) * W * W + 1
    let s0 := dimerS0 E W
    1 ≤ Λ_nat ∧ 400 ≤ s0 ∧
    75 * (Λ_nat : ℝ) ^ 2 + 624 * (Λ_nat : ℝ) ^ 3 + 16 * (Λ_nat : ℝ) + 4 ≤ ((2 * s0 : ℕ) : ℝ) := by
  intro Λ_nat s0
  have hΛ1 : 1 ≤ Λ_nat := by dsimp only [Λ_nat]; omega
  have hΛR1 : (1 : ℝ) ≤ (Λ_nat : ℝ) := by exact_mod_cast hΛ1
  have hs0_eq : s0 = 400 * Λ_nat * Λ_nat * Λ_nat := rfl
  have hΛ3_ge : 1 ≤ Λ_nat * Λ_nat * Λ_nat := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hs0_ge : 400 ≤ s0 := by
    calc 400 = 400 * 1 := by ring
      _ ≤ 400 * (Λ_nat * Λ_nat * Λ_nat) := Nat.mul_le_mul_left 400 hΛ3_ge
      _ = s0 := by rw [hs0_eq]; ring
  refine ⟨hΛ1, hs0_ge, ?_⟩
  have h2s0 : ((2 * s0 : ℕ) : ℝ) = 800 * (Λ_nat : ℝ) ^ 3 := by
    rw [hs0_eq]; push_cast; ring
  rw [h2s0]
  have h1 : (Λ_nat : ℝ) ≤ (Λ_nat : ℝ) ^ 3 := by simpa using pow_le_pow_right₀ hΛR1 (by decide : 1 ≤ 3)
  have h2 : (Λ_nat : ℝ) ^ 2 ≤ (Λ_nat : ℝ) ^ 3 := pow_le_pow_right₀ hΛR1 (by decide : 2 ≤ 3)
  have h3 : (1 : ℝ) ≤ (Λ_nat : ℝ) ^ 3 := one_le_pow₀ hΛR1
  linarith

/-- Scaling a `SignedHeisHam N` by positive integer `4` multiplies `toMatrix` and `groundEnergy` by `4`. -/
lemma signedHeisHam_smul4_groundEnergy {N : ℕ} (H : SignedHeisHam N) :
    let H4 : SignedHeisHam N := ⟨4 * H.const, H.edges.map fun e => { e with w := 4 * e.w }⟩
    H4.toMatrix = (4 : ℂ) • H.toMatrix ∧
    QMC.Reduction.groundEnergy H4.toMatrix = 4 * QMC.Reduction.groundEnergy H.toMatrix := by
  intro H4
  have hmat : H4.toMatrix = (4 : ℂ) • H.toMatrix := by
    dsimp only [H4, SignedHeisHam.toMatrix]
    have hsm : ∀ es : List (SignedHeisEdge N),
        (es.map fun e => (((4 * e.w : ℝ) : ℂ) • heisenberg N e.u e.v)).sum =
        (4 : ℂ) • (es.map fun e => (e.w : ℂ) • heisenberg N e.u e.v).sum := fun es => by
      induction es with
      | nil => simp
      | cons e tl ih =>
        simp only [List.map_cons, List.sum_cons, smul_add, ih]
        congr 1; push_cast; rw [smul_smul]
    rw [List.map_map]
    change ((4 * H.const : ℝ) : ℂ) • 1 + (H.edges.map fun e => (((4 * e.w : ℝ) : ℂ) • heisenberg N e.u e.v)).sum =
      (4 : ℂ) • ((H.const : ℂ) • 1 + (H.edges.map fun e => (e.w : ℂ) • heisenberg N e.u e.v).sum)
    rw [hsm H.edges, smul_add, Complex.ofReal_mul, Complex.ofReal_ofNat, smul_smul]
  refine ⟨hmat, ?_⟩
  rw [hmat]
  exact groundEnergy_smul_pos (Nat.two_pow_pos N) H.toMatrix (by norm_num : (0 : ℝ) < 4)

/-- Exact integer `K_sc = 4`, `ε = 1` promise-gap preservation step:
    `a + 4 ≤ b` and `|E_sim - 4 * E_in| ≤ 1` imply `a' := 4*a + 1`, `b' := 4*b - 1` satisfy
    `a' + 4 ≤ b'` and exact YES/NO spectral preservation! -/
lemma gap4_step {a b : ℤ} {E_in E_sim : ℝ}
    (hgap : a + 4 ≤ b) (herr : |E_sim - 4 * E_in| ≤ 1) :
    (4 * a + 1) + 4 ≤ (4 * b - 1) ∧
    (E_in ≤ (a : ℝ) → E_sim ≤ ((4 * a + 1 : ℤ) : ℝ)) ∧
    ((b : ℝ) ≤ E_in → ((4 * b - 1 : ℤ) : ℝ) ≤ E_sim) := by
  have ⟨hlo, hhi⟩ := abs_le.mp herr
  refine ⟨by omega, ?_, ?_⟩
  · intro hY; push_cast; linarith
  · intro hN; push_cast; linarith

/-- Exact `encZ` multiplication on encoded naturals. -/
def encZMulNat (a b : ℕ) : ℕ :=
  let m := (a / 2) * (b / 2)
  if m = 0 then 0 else 2 * m + (a % 2 + b % 2) % 2

lemma encZMulNat_eq_encZ (a b : ℕ) : encZMulNat a b = encZ (decZ a * decZ b) := by
  unfold encZMulNat decZ encZ
  set ka := a / 2; set kb := b / 2
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp only [ha, hb, show (0 : ℕ) ≠ 1 from by decide, ↓reduceIte]
  · by_cases hm : ka * kb = 0
    · rw [if_pos hm]
      have h0 : (ka : ℤ) * (kb : ℤ) = 0 := by exact_mod_cast hm
      rw [h0]; rfl
    · rw [if_neg hm]
      have hge : ¬ ((ka : ℤ) * (kb : ℤ) < 0) := not_lt.mpr (by positivity)
      rw [if_neg hge]; simp [Int.natAbs_mul]
  · by_cases hm : ka * kb = 0
    · rw [if_pos hm]
      have h0 : (ka : ℤ) * (kb : ℤ) = 0 := by exact_mod_cast hm
      have h0' : (ka : ℤ) * -(kb : ℤ) = 0 := by linarith
      rw [h0']; rfl
    · rw [if_neg hm]
      have hpos : 0 < ka * kb := Nat.pos_of_ne_zero hm
      have hneg : (ka : ℤ) * -(kb : ℤ) < 0 := by
        have : (0 : ℤ) < (ka : ℤ) * (kb : ℤ) := by exact_mod_cast hpos
        linarith
      rw [if_pos hneg]; simp [Int.natAbs_mul]
  · by_cases hm : ka * kb = 0
    · rw [if_pos hm]
      have h0 : (ka : ℤ) * (kb : ℤ) = 0 := by exact_mod_cast hm
      have h0' : -(ka : ℤ) * (kb : ℤ) = 0 := by linarith
      rw [h0']; rfl
    · rw [if_neg hm]
      have hpos : 0 < ka * kb := Nat.pos_of_ne_zero hm
      have hneg : -(ka : ℤ) * (kb : ℤ) < 0 := by
        have : (0 : ℤ) < (ka : ℤ) * (kb : ℤ) := by exact_mod_cast hpos
        linarith
      rw [if_pos hneg]; simp [Int.natAbs_mul]
  · by_cases hm : ka * kb = 0
    · rw [if_pos hm]
      have h0 : (ka : ℤ) * (kb : ℤ) = 0 := by exact_mod_cast hm
      have h0' : -(ka : ℤ) * -(kb : ℤ) = 0 := by linarith
      rw [h0']; rfl
    · rw [if_neg hm]
      have hge : ¬ (-(ka : ℤ) * -(kb : ℤ) < 0) := not_lt.mpr (by rw [neg_mul_neg]; positivity)
      rw [if_neg hge]; simp [Int.natAbs_mul]

/-- `BImp` routine computing `dst := encZMulNat aReg bReg` using scratch register `tmp`
    (`dst ≠ aReg`, `dst ≠ bReg`, `tmp ≠ dst`, `tmp ≠ aReg`, `tmp ≠ bReg`). -/
def encZMulBImp (aReg bReg dst tmp : Fin 16) : BImp :=
  bSeq [
    .assign dst (.mul (.div (.reg aReg) (.const 2)) (.div (.reg bReg) (.const 2))),
    .assign tmp (.mod (.add (.mod (.reg aReg) (.const 2)) (.mod (.reg bReg) (.const 2))) (.const 2)),
    .ifNz (.reg dst) (.assign dst (.add (.mul (.const 2) (.reg dst)) (.reg tmp))) .skip
  ]

lemma encZMulBImp_ok (aReg bReg dst tmp : Fin 16) : (encZMulBImp aReg bReg dst tmp).ok = true := by
  simp [encZMulBImp, bSeq, BImp.ok, RExpr.depth]

lemma encZMulBImp_run {aReg bReg dst tmp : Fin 16} {s : ImpState} {a b V M : ℕ}
    (hda : dst ≠ aReg) (hdb : dst ≠ bReg) (htd : tmp ≠ dst)
    (ha : s.regs aReg = a) (hb : s.regs bReg = b)
    (hV : a ≤ V ∧ b ≤ V ∧ 2 * ((a / 2) * (b / 2)) + 2 ≤ V) :
    (encZMulBImp aReg bReg dst tmp).Run s
      ((s.setReg dst (encZMulNat a b)).setReg tmp ((a % 2 + b % 2) % 2)) 35 V M := by
  set m := (a / 2) * (b / 2)
  set sg := (a % 2 + b % 2) % 2
  have hsg_le : sg ≤ 1 := by dsimp only [sg]; clear * -; omega
  obtain ⟨q1, hq1_eq, hq1_o, hq1_m, hq1_s, hq1_u⟩ := exists_setReg s dst m
  obtain ⟨q2, hq2_eq, hq2_o, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 tmp sg
  have hp1 := imp_assign_step (dst := dst) (e := .mul (.div (.reg aReg) (.const 2)) (.div (.reg bReg) (.const 2))) (V := V) (M := M) hq1_eq
    (by simp only [RExpr.eval, ha, hb, m])
    (by simp only [RExpr.maxVal, RExpr.eval, ha, hb]; (repeat' apply max_le); all_goals (clear * - hV; dsimp only [m] at *; omega))
  have hq1_ra : q1.regs aReg = a := (hq1_u aReg hda.symm).trans ha
  have hq1_rb : q1.regs bReg = b := (hq1_u bReg hdb.symm).trans hb
  have hp2 := imp_assign_step (dst := tmp) (e := .mod (.add (.mod (.reg aReg) (.const 2)) (.mod (.reg bReg) (.const 2))) (.const 2)) (V := V) (M := M) hq2_eq
    (by simp only [RExpr.eval, hq1_ra, hq1_rb, sg])
    (by simp only [RExpr.maxVal, RExpr.eval, hq1_ra, hq1_rb]; (repeat' apply max_le); all_goals (clear * - hV; omega))
  have hq2_rd : q2.regs dst = m := (hq2_u dst htd.symm).trans hq1_s
  have htarget_eq : ∀ v, (q2.setReg dst v) = ((s.setReg dst v).setReg tmp sg) := fun v => by
    rw [hq2_eq, hq1_eq]
    cases s with | mk regs mem inp out =>
      simp only [ImpState.setReg, ImpState.mk.injEq, and_true]
      funext r
      by_cases hrd : r = dst
      · subst hrd; simp [Function.update_of_ne htd.symm]
      · by_cases hrt : r = tmp
        · subst hrt; simp [Function.update_of_ne htd]
        · simp [Function.update_of_ne hrd, Function.update_of_ne hrt]
  by_cases hm0 : m = 0
  · have hq2_eq_tgt : q2 = (s.setReg dst (encZMulNat a b)).setReg tmp sg := by
      have hres : encZMulNat a b = 0 := by unfold encZMulNat; rw [if_pos hm0]
      rw [hres, hq2_eq, hq1_eq, hm0]
    have hp3 : (BImp.ifNz (.reg dst) (.assign dst (.add (.mul (.const 2) (.reg dst)) (.reg tmp))) .skip).Run q2 q2 5 V M :=
      (BImp.Run.ifNz_false (by simp [RExpr.eval, hq2_rd, hm0]) (by simp [RExpr.maxVal, hq2_rd, hm0]) (BImp.Run.skip q2 V M)).mono
        (by clear * -; simp [RExpr.steps]) le_rfl le_rfl
    rw [← hq2_eq_tgt]
    exact (hp1.seq (hp2.seq (hp3.seq (BImp.Run.skip _ V M)))).mono (by clear * -; simp [RExpr.steps]) le_rfl le_rfl
  · have hres : encZMulNat a b = 2 * m + sg := by unfold encZMulNat; rw [if_neg hm0]
    have hp3_inner : (BImp.assign dst (.add (.mul (.const 2) (.reg dst)) (.reg tmp))).Run q2 (q2.setReg dst (2 * m + sg)) 10 V M :=
      (BImp.Run.assign (by simp [RExpr.eval, hq2_rd, hq2_s])
        (by simp only [RExpr.maxVal, RExpr.eval, hq2_rd, hq2_s]; (repeat' apply max_le); all_goals (clear * - hV hsg_le; dsimp only [m] at *; omega))).mono
        (by clear * -; simp [RExpr.steps]) le_rfl le_rfl
    have hp3 : (BImp.ifNz (.reg dst) (.assign dst (.add (.mul (.const 2) (.reg dst)) (.reg tmp))) .skip).Run q2 (q2.setReg dst (2 * m + sg)) 15 V M :=
      (BImp.Run.ifNz_true (by simp [RExpr.eval, hq2_rd, hm0]) (by simp [RExpr.maxVal, hq2_rd]; clear * - hV; dsimp only [m] at *; omega) hp3_inner).mono
        (by clear * -; simp [RExpr.steps]) le_rfl le_rfl
    rw [hres, ← htarget_eq (2 * m + sg)]
    exact (hp1.seq (hp2.seq (hp3.seq (BImp.Run.skip _ V M)))).mono (by clear * -; simp [RExpr.steps]) le_rfl le_rfl

/-- Reusable `BImp` routine computing `rOut := dimerS0 rE rW` (using scratch `rTmp`; `rOut ≠ rTmp`, `rOut ≠ rE`, `rTmp ≠ rE`, `rTmp ≠ rW`). -/
def dimerS0BImp (rE rW rOut rTmp : Fin 16) : BImp :=
  bSeq [
    .assign rTmp (.mul (.const 100) (.add (.reg rE) (.const 1))),
    .assign rTmp (.mul (.reg rTmp) (.reg rW)),
    .assign rTmp (.mul (.reg rTmp) (.reg rW)),
    .assign rTmp (.add (.reg rTmp) (.const 1)),
    .assign rOut (.mul (.const 400) (.reg rTmp)),
    .assign rOut (.mul (.reg rOut) (.reg rTmp)),
    .assign rOut (.mul (.reg rOut) (.reg rTmp))
  ]

lemma dimerS0BImp_ok (rE rW rOut rTmp : Fin 16) : (dimerS0BImp rE rW rOut rTmp).ok = true := by
  simp [dimerS0BImp, bSeq, BImp.ok, RExpr.depth]

lemma dimerS0BImp_run {rE rW rOut rTmp : Fin 16} {s : ImpState} {E W V M : ℕ}
    (hTW : rTmp ≠ rW) (hOT : rOut ≠ rTmp)
    (hE : s.regs rE = E) (hW : s.regs rW = W) (hW1 : 1 ≤ W)
    (hV : dimerS0 E W + E + W + 100 ≤ V) :
    (dimerS0BImp rE rW rOut rTmp).Run s
      ((s.setReg rTmp (100 * (E + 1) * W * W + 1)).setReg rOut (dimerS0 E W)) 40 V M := by
  set Λ := 100 * (E + 1) * W * W + 1
  have hΛ1 : 1 ≤ Λ := by dsimp only [Λ]; clear * -; omega
  have hS0_eq : dimerS0 E W = 400 * Λ * Λ * Λ := rfl
  have h400Λ_le : 400 * Λ ≤ dimerS0 E W := by
    rw [hS0_eq, mul_assoc (400 * Λ) Λ Λ]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by clear * - hΛ1; omega) (by clear * - hΛ1; omega))
  have h400Λ2_le : 400 * Λ * Λ ≤ dimerS0 E W := by
    rw [hS0_eq]; exact Nat.le_mul_of_pos_right _ (by clear * - hΛ1; omega)
  have h100EW_le : 100 * (E + 1) * W ≤ Λ := by
    have h1 : 100 * (E + 1) * W ≤ 100 * (E + 1) * W * W := Nat.le_mul_of_pos_right _ (by clear * - hW1; omega)
    dsimp only [Λ]; clear * - h1; omega
  have h100E_le : 100 * (E + 1) ≤ Λ := by
    have h1 : 100 * (E + 1) ≤ 100 * (E + 1) * W := Nat.le_mul_of_pos_right _ (by clear * - hW1; omega)
    clear * - h1 h100EW_le; omega
  obtain ⟨q1, hq1_eq, _, _, hq1_s, hq1_u⟩ := exists_setReg s rTmp (100 * (E + 1))
  obtain ⟨q2, hq2_eq, _, _, hq2_s, hq2_u⟩ := exists_setReg q1 rTmp (100 * (E + 1) * W)
  obtain ⟨q3, hq3_eq, _, _, hq3_s, hq3_u⟩ := exists_setReg q2 rTmp (100 * (E + 1) * W * W)
  obtain ⟨q4, hq4_eq, _, _, hq4_s, hq4_u⟩ := exists_setReg q3 rTmp Λ
  obtain ⟨q5, hq5_eq, _, _, hq5_s, hq5_u⟩ := exists_setReg q4 rOut (400 * Λ)
  obtain ⟨q6, hq6_eq, _, _, hq6_s, hq6_u⟩ := exists_setReg q5 rOut (400 * Λ * Λ)
  obtain ⟨q7, hq7_eq, _, _, hq7_s, hq7_u⟩ := exists_setReg q6 rOut (dimerS0 E W)
  have hp1 := imp_assign_step (dst := rTmp) (e := .mul (.const 100) (.add (.reg rE) (.const 1))) (V := V) (M := M) hq1_eq
    (by simp only [RExpr.eval, hE])
    (by simp only [RExpr.maxVal, RExpr.eval, hE]; (repeat' apply max_le); all_goals (clear * - hV h400Λ_le h100E_le; omega))
  have hq1_rW : q1.regs rW = W := (hq1_u rW hTW.symm).trans hW
  have hp2 := imp_assign_step (dst := rTmp) (e := .mul (.reg rTmp) (.reg rW)) (V := V) (M := M) hq2_eq
    (by simp only [RExpr.eval, hq1_s, hq1_rW])
    (by simp only [RExpr.maxVal, RExpr.eval, hq1_s, hq1_rW]; (repeat' apply max_le); all_goals (clear * - hV h400Λ_le h100E_le h100EW_le; omega))
  have hq2_rW : q2.regs rW = W := (hq2_u rW hTW.symm).trans hq1_rW
  have hp3 := imp_assign_step (dst := rTmp) (e := .mul (.reg rTmp) (.reg rW)) (V := V) (M := M) hq3_eq
    (by simp only [RExpr.eval, hq2_s, hq2_rW])
    (by simp only [RExpr.maxVal, RExpr.eval, hq2_s, hq2_rW]; (repeat' apply max_le); all_goals (clear * - hV h400Λ_le h100EW_le; dsimp only [Λ] at h400Λ_le; omega))
  have hp4 := imp_assign_step (dst := rTmp) (e := .add (.reg rTmp) (.const 1)) (V := V) (M := M) hq4_eq
    (by simp only [RExpr.eval, hq3_s, Λ])
    (by simp only [RExpr.maxVal, RExpr.eval, hq3_s]; (repeat' apply max_le); all_goals (clear * - hV h400Λ_le; dsimp only [Λ] at h400Λ_le; omega))
  have hp5 := imp_assign_step (dst := rOut) (e := .mul (.const 400) (.reg rTmp)) (V := V) (M := M) hq5_eq
    (by simp only [RExpr.eval, hq4_s])
    (by simp only [RExpr.maxVal, RExpr.eval, hq4_s]; (repeat' apply max_le); all_goals (clear * - hV h400Λ_le; omega))
  have hq5_rT : q5.regs rTmp = Λ := (hq5_u rTmp hOT.symm).trans hq4_s
  have hp6 := imp_assign_step (dst := rOut) (e := .mul (.reg rOut) (.reg rTmp)) (V := V) (M := M) hq6_eq
    (by simp only [RExpr.eval, hq5_s, hq5_rT])
    (by simp only [RExpr.maxVal, RExpr.eval, hq5_s, hq5_rT, max_le_iff]
        have hΛ_le : Λ ≤ 400 * Λ := Nat.le_mul_of_pos_left Λ (by decide)
        exact ⟨⟨le_trans h400Λ_le (by clear * - hV; omega), le_trans (le_trans hΛ_le h400Λ_le) (by clear * - hV; omega)⟩,
          le_trans h400Λ2_le (by clear * - hV; omega)⟩)
  have hq6_rT : q6.regs rTmp = Λ := (hq6_u rTmp hOT.symm).trans hq5_rT
  have hp7 := imp_assign_step (dst := rOut) (e := .mul (.reg rOut) (.reg rTmp)) (V := V) (M := M) hq7_eq
    (by simp only [RExpr.eval, hq6_s, hq6_rT, hS0_eq])
    (by simp only [RExpr.maxVal, RExpr.eval, hq6_s, hq6_rT, ← hS0_eq, max_le_iff]
        have hΛ_le : Λ ≤ 400 * Λ := Nat.le_mul_of_pos_left Λ (by decide)
        exact ⟨⟨le_trans h400Λ2_le (by clear * - hV; omega), le_trans (le_trans hΛ_le h400Λ_le) (by clear * - hV; omega)⟩,
          by clear * - hV; omega⟩)
  have hq7_eq_tgt : q7 = (s.setReg rTmp Λ).setReg rOut (dimerS0 E W) := by
    rw [hq7_eq, hq6_eq, hq5_eq, hq4_eq, hq3_eq, hq2_eq, hq1_eq]
    cases s with | mk regs mem inp out =>
      simp only [ImpState.setReg, ImpState.mk.injEq, and_true]
      funext r
      by_cases hro : r = rOut
      · subst hro; simp
      · by_cases hrt : r = rTmp
        · subst hrt; simp [Function.update_of_ne hro]
        · simp [Function.update_of_ne hro, Function.update_of_ne hrt]
  rw [← hq7_eq_tgt]
  exact (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq (hp7.seq (BImp.Run.skip _ V M)))))))).mono
    (by clear * -; simp only [RExpr.steps]; omega) le_rfl le_rfl

/-- Reusable `BImp` validator for `GridHeisInt` (`natListToGridHeisInt? xs`):
    checks `5 ≤ xs.length`, `xs.length = 5 + 2*N + 3*E`, and `∀ j < E, u_j < v_j ∧ v_j < N`.
    Sets `r1 = 1, r2 = N, r3 = E` iff `natListToGridHeisInt? xs = some G`, else `r1 = 0, r14 = 0`. -/
def gridHeisValidateBImp : BImp :=
  bSeq [
    .assign 1 (.const 0),
    .assign 14 (.const 0),
    .ifNz (.lt (.const 4) (.reg 0))
      (bSeq [
        .assign 2 (.load (.const 0)),
        .assign 3 (.load (.const 1)),
        .assign 4 (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 3)))),
        .ifNz (.eq (.reg 0) (.reg 4))
          (bSeq [
            .assign 1 (.const 1),
            .forLoop 5 6 (.reg 3) (bSeq [
              .assign 7 (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))),
              .assign 8 (.load (.reg 7)),
              .assign 9 (.load (.add (.reg 7) (.const 1))),
              .ifNz (.lt (.reg 8) (.reg 9))
                (.ifNz (.lt (.reg 9) (.reg 2)) .skip (.assign 1 (.const 0)))
                (.assign 1 (.const 0))
            ])
          ])
          .skip
      ])
      .skip
  ]

lemma gridHeisValidateBImp_ok : gridHeisValidateBImp.ok = true := by decide

lemma natListToGridHeisInt?_eq_some {xs : List ℕ} {G : GridHeisInt}
    (h : natListToGridHeisInt? xs = some G) :
    5 ≤ xs.length ∧ xs.length = 5 + 2 * G.N + 3 * G.edges.length ∧
    xs[0]?.getD 0 = G.N ∧ xs[1]?.getD 0 = G.edges.length ∧
    decZ (xs[2]?.getD 0) = G.constShift ∧ decZ (xs[3]?.getD 0) = G.alpha ∧ decZ (xs[4]?.getD 0) = G.beta ∧
    G.sites = ((List.range G.N).map fun q => (decZ (xs[5 + 2 * q]?.getD 0), decZ (xs[5 + 2 * q + 1]?.getD 0))) ∧
    G.edges = ((List.range G.edges.length).map fun j =>
      let base := 5 + 2 * G.N + 3 * j
      (xs[base]?.getD 0, xs[base + 1]?.getD 0, decZ (xs[base + 2]?.getD 0))) ∧
    (∀ e ∈ G.edges, e.1 < e.2.1 ∧ e.2.1 < G.N) := by
  unfold natListToGridHeisInt? at h
  by_cases h5 : 5 ≤ xs.length
  · rw [dif_pos h5] at h; dsimp only at h
    by_cases hlen : xs.length = 5 + 2 * xs[0]?.getD 0 + 3 * xs[1]?.getD 0
    · rw [dif_pos hlen] at h
      split_ifs at h with hall
      injection h with hG; subst hG
      have hElen : ((List.range (xs[1]?.getD 0)).map fun j =>
          let base := 5 + 2 * (xs[0]?.getD 0) + 3 * j
          (xs[base]?.getD 0, xs[base + 1]?.getD 0, decZ (xs[base + 2]?.getD 0))).length = xs[1]?.getD 0 := by simp
      refine ⟨h5, by simpa [hElen] using hlen, rfl, hElen.symm, rfl, rfl, rfl, rfl, by simp [hElen], ?_⟩
      intro e he
      have h1 := List.all_eq_true.mp hall e he
      simpa only [decide_eq_true_eq] using h1
    · rw [dif_neg hlen] at h; cases h
  · rw [dif_neg h5] at h; cases h

lemma gridHeisValidateBImp_run {st : ImpState} {xs : List ℕ} {V M : ℕ}
    (hr0 : st.regs 0 = xs.length)
    (hmem_in : ∀ j (hj : j < xs.length), memRead st.mem j = xs[j])
    (hV_xs : ∀ x ∈ xs, 6 * x + 20 ≤ V) (hV_len : 3 * xs.length + 20 ≤ V) :
    ∃ st' : ImpState,
      gridHeisValidateBImp.Run st st' (40 * xs.length + 40) V M ∧
      st'.out = st.out ∧ st'.mem = st.mem ∧ st'.regs 0 = xs.length ∧ st'.regs 14 = 0 ∧
      match natListToGridHeisInt? xs with
      | none => st'.regs 1 = 0
      | some G => st'.regs 1 = 1 ∧ st'.regs 2 = G.N ∧ st'.regs 3 = G.edges.length := by
  have hmem_getD : ∀ j, j < xs.length → memRead st.mem j = xs[j]?.getD 0 := fun j hj => by
    rw [hmem_in j hj, List.getElem?_eq_getElem hj]; rfl
  obtain ⟨s1, hs1_eq, hs1_o, hs1_m, hs1_s, hs1_u⟩ := exists_setReg st 1 0
  obtain ⟨s2, hs2_eq, hs2_o, hs2_m, hs2_s, hs2_u⟩ := exists_setReg s1 14 0
  have hp1 := imp_assign_step (dst := 1) (e := .const 0) (V := V) (M := M) hs1_eq rfl (by simp [RExpr.maxVal])
  have hp2 := imp_assign_step (dst := 14) (e := .const 0) (V := V) (M := M) hs2_eq rfl (by simp [RExpr.maxVal])
  have hs2_r0 : s2.regs 0 = xs.length := (hs2_u 0 (ne_of_beq_false rfl)).trans ((hs1_u 0 (ne_of_beq_false rfl)).trans hr0)
  have hs2_r1 : s2.regs 1 = 0 := (hs2_u 1 (ne_of_beq_false rfl)).trans hs1_s
  have hs2_mem : s2.mem = st.mem := hs2_m.trans hs1_m
  have hs2_out : s2.out = st.out := hs2_o.trans hs1_o
  by_cases h5 : 5 ≤ xs.length
  · have hlt4 : (if 4 < xs.length then 1 else 0) ≠ 0 := by simp [show 4 < xs.length by clear * - h5; omega]
    set N := xs[0]?.getD 0
    set E := xs[1]?.getD 0
    have hN_V : 6 * N + 20 ≤ V := by
      have h := hV_xs _ (List.getElem_mem (show 0 < xs.length by clear * - h5; omega))
      dsimp only [N]; rw [List.getElem?_eq_getElem (by clear * - h5; omega), Option.getD_some]; exact h
    have hE_V : 6 * E + 20 ≤ V := by
      have h := hV_xs _ (List.getElem_mem (show 1 < xs.length by clear * - h5; omega))
      dsimp only [E]; rw [List.getElem?_eq_getElem (by clear * - h5; omega), Option.getD_some]; exact h
    obtain ⟨s3, hs3_eq, hs3_o, hs3_m, hs3_s, hs3_u⟩ := exists_setReg s2 2 N
    obtain ⟨s4, hs4_eq, hs4_o, hs4_m, hs4_s, hs4_u⟩ := exists_setReg s3 3 E
    obtain ⟨s5, hs5_eq, hs5_o, hs5_m, hs5_s, hs5_u⟩ := exists_setReg s4 4 (5 + 2 * N + 3 * E)
    have hp3 := imp_assign_step (dst := 2) (e := .load (.const 0)) (V := V) (M := M) hs3_eq
      (by simp only [RExpr.eval, hs2_mem, hmem_getD 0 (by clear * - h5; omega), N])
      (by simp only [RExpr.maxVal, RExpr.eval, hs2_mem, hmem_getD 0 (by clear * - h5; omega)]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hN_V; omega))
    have hs3_mem : s3.mem = st.mem := hs3_m.trans hs2_mem
    have hp4 := imp_assign_step (dst := 3) (e := .load (.const 1)) (V := V) (M := M) hs4_eq
      (by simp only [RExpr.eval, hs3_mem, hmem_getD 1 (by clear * - h5; omega), E])
      (by simp only [RExpr.maxVal, RExpr.eval, hs3_mem, hmem_getD 1 (by clear * - h5; omega)]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hE_V; omega))
    have hs4_r2 : s4.regs 2 = N := (hs4_u 2 (ne_of_beq_false rfl)).trans hs3_s
    have hp5 := imp_assign_step (dst := 4) (e := .add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 3)))) (V := V) (M := M) hs5_eq
      (by simp only [RExpr.eval, hs4_r2, hs4_s]; clear * -; omega)
      (by simp only [RExpr.maxVal, RExpr.eval, hs4_r2, hs4_s]; (repeat' apply max_le); all_goals (clear * - hN_V hE_V; omega))
    have hs5_r0 : s5.regs 0 = xs.length := (hs5_u 0 (ne_of_beq_false rfl)).trans ((hs4_u 0 (ne_of_beq_false rfl)).trans ((hs3_u 0 (ne_of_beq_false rfl)).trans hs2_r0))
    have hs5_r1 : s5.regs 1 = 0 := (hs5_u 1 (ne_of_beq_false rfl)).trans ((hs4_u 1 (ne_of_beq_false rfl)).trans ((hs3_u 1 (ne_of_beq_false rfl)).trans hs2_r1))
    have hs5_r2 : s5.regs 2 = N := (hs5_u 2 (ne_of_beq_false rfl)).trans hs4_r2
    have hs5_r3 : s5.regs 3 = E := (hs5_u 3 (ne_of_beq_false rfl)).trans hs4_s
    have hs5_r14 : s5.regs 14 = 0 := (hs5_u 14 (ne_of_beq_false rfl)).trans ((hs4_u 14 (ne_of_beq_false rfl)).trans ((hs3_u 14 (ne_of_beq_false rfl)).trans hs2_s))
    have hs5_mem : s5.mem = st.mem := hs5_m.trans (hs4_m.trans hs3_mem)
    have hs5_out : s5.out = st.out := hs5_o.trans (hs4_o.trans (hs3_o.trans hs2_out))
    have heq_V : (RExpr.eq (.reg 0) (.reg 4)).maxVal s5.regs s5.mem ≤ V := by
      simp only [RExpr.maxVal, RExpr.eval, hs5_r0, hs5_s]; (repeat' apply max_le); all_goals (clear * - hV_len hN_V hE_V; omega)
    by_cases hlen : xs.length = 5 + 2 * N + 3 * E
    · obtain ⟨s6, hs6_eq, hs6_o, hs6_m, hs6_s, hs6_u⟩ := exists_setReg s5 1 1
      have hp6 := imp_assign_step (dst := 1) (e := .const 1) (V := V) (M := M) hs6_eq rfl (by simp [RExpr.maxVal]; clear * - hV_len; omega)
      let allOk (k : ℕ) : Bool :=
        (List.range k).all fun j =>
          let base := 5 + 2 * N + 3 * j
          decide (xs[base]?.getD 0 < xs[base + 1]?.getD 0 ∧ xs[base + 1]?.getD 0 < N)
      let Inv (k : ℕ) (s : ImpState) : Prop :=
        s.out = st.out ∧ s.mem = st.mem ∧ s.regs 0 = xs.length ∧ s.regs 2 = N ∧ s.regs 3 = E ∧
        s.regs 5 = k ∧ s.regs 14 = 0 ∧ s.regs 1 = if allOk k then 1 else 0
      obtain ⟨sf, hsf_inv, hsf_run⟩ := BImp.Run.forLoop (i := 5) (limReg := 6) (lim := .reg 3)
        (body := bSeq [
          .assign 7 (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))),
          .assign 8 (.load (.reg 7)),
          .assign 9 (.load (.add (.reg 7) (.const 1))),
          .ifNz (.lt (.reg 8) (.reg 9))
            (.ifNz (.lt (.reg 9) (.reg 2)) .skip (.assign 1 (.const 0)))
            (.assign 1 (.const 0))])
        (s := s6) (N := E) (K := 32) (V := V) (M := M) Inv
        (by simp [RExpr.eval, hs6_u 3 (ne_of_beq_false rfl), hs5_r3])
        (by simp [RExpr.maxVal, hs6_u 3 (ne_of_beq_false rfl), hs5_r3]; clear * - hE_V; omega)
        (by clear * - hE_V; omega)
        (by refine ⟨hs6_o.trans hs5_out, hs6_m.trans hs5_mem,
              by simp [ImpState.setReg, hs6_u 0 (ne_of_beq_false rfl), hs5_r0],
              by simp [ImpState.setReg, hs6_u 2 (ne_of_beq_false rfl), hs5_r2],
              by simp [ImpState.setReg, hs6_u 3 (ne_of_beq_false rfl), hs5_r3],
              by simp [ImpState.setReg], by simp [ImpState.setReg, hs6_u 14 (ne_of_beq_false rfl), hs5_r14],
              by simp [ImpState.setReg, hs6_s, allOk]⟩)
        (fun j hj s hinv => by
          rcases hinv with ⟨ho, hm, hr0s, hr2s, hr3s, hr5s, hr14s, hr1s⟩
          set base := 5 + 2 * N + 3 * j
          set u := xs[base]?.getD 0
          set v := xs[base + 1]?.getD 0
          have hbase_lt : base + 1 < xs.length := by clear * - hlen hj; dsimp only [base]; omega
          have hVu : 6 * u + 20 ≤ V := by
            have h := hV_xs _ (List.getElem_mem (show base < xs.length by clear * - hbase_lt; omega))
            dsimp only [u]; rw [List.getElem?_eq_getElem (by clear * - hbase_lt; omega), Option.getD_some]; exact h
          have hVv : 6 * v + 20 ≤ V := by
            have h := hV_xs _ (List.getElem_mem hbase_lt)
            dsimp only [v]; rw [List.getElem?_eq_getElem hbase_lt, Option.getD_some]; exact h
          obtain ⟨q1, hq1_eq, hq1_o, hq1_m, hq1_s, hq1_u⟩ := exists_setReg s 7 base
          obtain ⟨q2, hq2_eq, hq2_o, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 8 u
          obtain ⟨q3, hq3_eq, hq3_o, hq3_m, hq3_s, hq3_u⟩ := exists_setReg q2 9 v
          have ha1 := imp_assign_step (dst := 7) (e := .add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))) (V := V) (M := M) hq1_eq
            (by simp only [RExpr.eval, hr2s, hr5s, base]; clear * -; omega)
            (by simp only [RExpr.maxVal, RExpr.eval, hr2s, hr5s]; (repeat' apply max_le); all_goals (clear * - hbase_lt hV_len; dsimp only [base] at hbase_lt; omega))
          have ha2 := imp_assign_step (dst := 8) (e := .load (.reg 7)) (V := V) (M := M) hq2_eq
            (by simp only [RExpr.eval, hq1_s, hq1_m, hm, hmem_getD base (by clear * - hbase_lt; omega), u])
            (by simp only [RExpr.maxVal, RExpr.eval, hq1_s, hq1_m, hm, hmem_getD base (by clear * - hbase_lt; omega)]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hbase_lt hV_len hVu; omega))
          have hq2_r7 : q2.regs 7 = base := (hq2_u 7 (ne_of_beq_false rfl)).trans hq1_s
          have hq2_mem : q2.mem = st.mem := hq2_m.trans (hq1_m.trans hm)
          have ha3 := imp_assign_step (dst := 9) (e := .load (.add (.reg 7) (.const 1))) (V := V) (M := M) hq3_eq
            (by simp only [RExpr.eval, hq2_r7, hq2_mem, hmem_getD (base + 1) hbase_lt, v])
            (by simp only [RExpr.maxVal, RExpr.eval, hq2_r7, hq2_mem, hmem_getD (base + 1) hbase_lt]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hbase_lt hV_len hVv; omega))
          have hq3_unt : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 9 → q3.regs r = s.regs r := fun r h7 h8 h9 =>
            (hq3_u r h9).trans ((hq2_u r h8).trans (hq1_u r h7))
          have hq3_r8 : q3.regs 8 = u := (hq3_u 8 (ne_of_beq_false rfl)).trans hq2_s
          have hq3_r9 : q3.regs 9 = v := hq3_s
          have hq3_r2 : q3.regs 2 = N := (hq3_unt 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr2s
          have hq3_r1 : q3.regs 1 = if allOk j then 1 else 0 := (hq3_unt 1 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr1s
          have hq3_mem : q3.mem = st.mem := hq3_m.trans hq2_mem
          have hq3_out : q3.out = st.out := hq3_o.trans (hq2_o.trans (hq1_o.trans ho))
          have hlt89_V : (RExpr.lt (.reg 8) (.reg 9)).maxVal q3.regs q3.mem ≤ V := by
            simp only [RExpr.maxVal, hq3_r8, hq3_r9]; (repeat' apply max_le); all_goals (clear * - hVu hVv; omega)
          have hlt92_V : (RExpr.lt (.reg 9) (.reg 2)).maxVal q3.regs q3.mem ≤ V := by
            simp only [RExpr.maxVal, hq3_r9, hq3_r2]; (repeat' apply max_le); all_goals (clear * - hVv hN_V; omega)
          have hok_step : allOk (j + 1) = (allOk j && decide (u < v ∧ v < N)) := by
            dsimp only [allOk]; rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
          by_cases huv : u < v
          · by_cases hvN : v < N
            · have hcond : decide (u < v ∧ v < N) = true := decide_eq_true ⟨huv, hvN⟩
              have hbr := BImp.Run.ifNz_true (c := .lt (.reg 8) (.reg 9)) (e := .assign 1 (.const 0)) (by simp [RExpr.eval, hq3_r8, hq3_r9, huv]) hlt89_V
                (BImp.Run.ifNz_true (c := .lt (.reg 9) (.reg 2)) (e := .assign 1 (.const 0)) (by simp [RExpr.eval, hq3_r9, hq3_r2, hvN]) hlt92_V (BImp.Run.skip q3 V M))
              refine ⟨q3, (ha1.seq (ha2.seq (ha3.seq (hbr.seq (BImp.Run.skip _ V M))))).mono (by clear * -; simp only [RExpr.steps]; omega) le_rfl le_rfl,
                hq3_out, hq3_mem,
                by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 5)]; exact (hq3_unt 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr0s,
                by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 5)]; exact hq3_r2,
                by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 5)]; exact (hq3_unt 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr3s,
                by simp [ImpState.setReg],
                by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 5)]; exact (hq3_unt 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr14s,
                by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (1 : Fin 16) ≠ 5), hq3_r1, hok_step, hcond, Bool.and_true]⟩
            · have hcond : decide (u < v ∧ v < N) = false := decide_eq_false (fun h => hvN h.2)
              obtain ⟨q4, hq4_eq, hq4_o, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 1 0
              have hbr := BImp.Run.ifNz_true (c := .lt (.reg 8) (.reg 9)) (e := .assign 1 (.const 0)) (by simp [RExpr.eval, hq3_r8, hq3_r9, huv]) hlt89_V
                (BImp.Run.ifNz_false (c := .lt (.reg 9) (.reg 2)) (t := .skip) (by simp [RExpr.eval, hq3_r9, hq3_r2, hvN]) hlt92_V
                  (imp_assign_step (dst := 1) (e := .const 0) (V := V) (M := M) hq4_eq rfl (by simp [RExpr.maxVal])))
              refine ⟨q4, (ha1.seq (ha2.seq (ha3.seq (hbr.seq (BImp.Run.skip _ V M))))).mono (by clear * -; simp only [RExpr.steps]; omega) le_rfl le_rfl,
                hq4_o.trans hq3_out, hq4_m.trans hq3_mem,
                by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 5)]; exact (hq4_u 0 (ne_of_beq_false rfl)).trans ((hq3_unt 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr0s),
                by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 5)]; exact (hq4_u 2 (ne_of_beq_false rfl)).trans hq3_r2,
                by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 5)]; exact (hq4_u 3 (ne_of_beq_false rfl)).trans ((hq3_unt 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr3s),
                by simp [ImpState.setReg],
                by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 5)]; exact (hq4_u 14 (ne_of_beq_false rfl)).trans ((hq3_unt 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr14s),
                by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (1 : Fin 16) ≠ 5), hq4_s, hok_step, hcond, Bool.and_false, Bool.false_eq_true, ↓reduceIte]⟩
          · have hcond : decide (u < v ∧ v < N) = false := decide_eq_false (fun h => huv h.1)
            obtain ⟨q4, hq4_eq, hq4_o, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 1 0
            have hbr := BImp.Run.ifNz_false (c := .lt (.reg 8) (.reg 9))
              (t := .ifNz (.lt (.reg 9) (.reg 2)) .skip (.assign 1 (.const 0)))
              (by simp [RExpr.eval, hq3_r8, hq3_r9, huv]) hlt89_V
              (imp_assign_step (dst := 1) (e := .const 0) (V := V) (M := M) hq4_eq rfl (by simp [RExpr.maxVal]))
            refine ⟨q4, (ha1.seq (ha2.seq (ha3.seq (hbr.seq (BImp.Run.skip _ V M))))).mono (by clear * -; simp only [RExpr.steps]; omega) le_rfl le_rfl,
              hq4_o.trans hq3_out, hq4_m.trans hq3_mem,
              by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 5)]; exact (hq4_u 0 (ne_of_beq_false rfl)).trans ((hq3_unt 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr0s),
              by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 5)]; exact (hq4_u 2 (ne_of_beq_false rfl)).trans hq3_r2,
              by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 5)]; exact (hq4_u 3 (ne_of_beq_false rfl)).trans ((hq3_unt 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr3s),
              by simp [ImpState.setReg],
              by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 5)]; exact (hq4_u 14 (ne_of_beq_false rfl)).trans ((hq3_unt 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr14s),
              by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (1 : Fin 16) ≠ 5), hq4_s, hok_step, hcond, Bool.and_false, Bool.false_eq_true, ↓reduceIte]⟩)
      rcases hsf_inv with ⟨ho, hm, hr0f, hr2f, hr3f, _, hr14f, hr1f⟩
      have hif2 := BImp.Run.ifNz_true (c := .eq (.reg 0) (.reg 4)) (e := .skip) (by simp [RExpr.eval, hs5_r0, hs5_s, hlen]) heq_V
        (hp6.seq (hsf_run.seq (BImp.Run.skip _ V M)))
      have hif1 := BImp.Run.ifNz_true (c := .lt (.const 4) (.reg 0)) (e := .skip) (by simp [RExpr.eval, hs2_r0, hlt4])
        (by simp only [RExpr.maxVal, hs2_r0]; (repeat' apply max_le); all_goals (clear * - hV_len; omega))
        (hp3.seq (hp4.seq (hp5.seq (hif2.seq (BImp.Run.skip _ V M)))))
      have hfull : gridHeisValidateBImp.Run st sf (40 * xs.length + 40) V M :=
        (hp1.seq (hp2.seq (hif1.seq (BImp.Run.skip _ V M)))).mono
          (by clear * - hlen; simp only [RExpr.steps]; omega) le_rfl le_rfl
      refine ⟨sf, hfull, ho, hm, hr0f, hr14f, ?_⟩
      unfold natListToGridHeisInt?
      rw [dif_pos h5]
      dsimp only
      rw [dif_pos (show xs.length = 5 + 2 * xs[0]?.getD 0 + 3 * xs[1]?.getD 0 from hlen)]
      have hall_eq : (((List.range E).map fun j =>
          let base := 5 + 2 * N + 3 * j
          (xs[base]?.getD 0, xs[base + 1]?.getD 0, decZ (xs[base + 2]?.getD 0))).all
          fun e => decide (e.1 < e.2.1 ∧ e.2.1 < N)) = allOk E := by
        rw [List.all_map]; rfl
      rw [hall_eq]
      cases hok : allOk E <;> simp [hok, hr1f, hr2f, hr3f, N, E]
    · have hdec : natListToGridHeisInt? xs = none := by
        unfold natListToGridHeisInt?; rw [dif_pos h5]; dsimp only; exact dif_neg hlen
      have hif2 := BImp.Run.ifNz_false (c := .eq (.reg 0) (.reg 4))
        (t := bSeq [
          .assign 1 (.const 1),
          .forLoop 5 6 (.reg 3) (bSeq [
            .assign 7 (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))),
            .assign 8 (.load (.reg 7)),
            .assign 9 (.load (.add (.reg 7) (.const 1))),
            .ifNz (.lt (.reg 8) (.reg 9))
              (.ifNz (.lt (.reg 9) (.reg 2)) .skip (.assign 1 (.const 0)))
              (.assign 1 (.const 0))
          ])
        ])
        (by simp [RExpr.eval, hs5_r0, hs5_s, hlen]) heq_V
        (BImp.Run.skip s5 V M)
      have hif1 := BImp.Run.ifNz_true (c := .lt (.const 4) (.reg 0)) (e := .skip) (by simp [RExpr.eval, hs2_r0, hlt4])
        (by simp only [RExpr.maxVal, hs2_r0]; (repeat' apply max_le); all_goals (clear * - hV_len; omega))
        (hp3.seq (hp4.seq (hp5.seq (hif2.seq (BImp.Run.skip _ V M)))))
      refine ⟨s5, (hp1.seq (hp2.seq (hif1.seq (BImp.Run.skip _ V M)))).mono (by clear * -; simp only [RExpr.steps]; omega) le_rfl le_rfl,
        hs5_out, hs5_mem, hs5_r0, hs5_r14, by rw [hdec]; exact hs5_r1⟩
  · have hge4 : (if 4 < xs.length then 1 else 0) = 0 := by simp [show ¬(4 < xs.length) by clear * - h5; omega]
    have hdec : natListToGridHeisInt? xs = none := by unfold natListToGridHeisInt?; rw [dif_neg h5]
    have hif := BImp.Run.ifNz_false (c := .lt (.const 4) (.reg 0))
      (t := bSeq [
        .assign 2 (.load (.const 0)),
        .assign 3 (.load (.const 1)),
        .assign 4 (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 3)))),
        .ifNz (.eq (.reg 0) (.reg 4))
          (bSeq [
            .assign 1 (.const 1),
            .forLoop 5 6 (.reg 3) (bSeq [
              .assign 7 (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5)))),
              .assign 8 (.load (.reg 7)),
              .assign 9 (.load (.add (.reg 7) (.const 1))),
              .ifNz (.lt (.reg 8) (.reg 9))
                (.ifNz (.lt (.reg 9) (.reg 2)) .skip (.assign 1 (.const 0)))
                (.assign 1 (.const 0))
            ])
          ])
          .skip
      ])
      (by simp [RExpr.eval, hs2_r0, hge4]) (by simp only [RExpr.maxVal, hs2_r0]; (repeat' apply max_le); all_goals (clear * - hV_len; omega))
      (BImp.Run.skip s2 V M)
    refine ⟨s2, (hp1.seq (hp2.seq (hif.seq (BImp.Run.skip _ V M)))).mono (by clear * -; simp only [RExpr.steps]; omega) le_rfl le_rfl,
      hs2_out, hs2_mem, hs2_r0, hs2_s, by rw [hdec]; exact hs2_r1⟩

/-! ### 6B. Stage 7 — Exact-Integer Star Split & Degree-≤ 3 Fork Reduction (`SubdivideGrid`) -/

/-- Integer grid Heisenberg Hamiltonian with distinguished hub prefix `0 .. nHub - 1`. -/
structure StarGridInt where
  N : ℕ
  sites : List Point
  edges : List (ℕ × ℕ × ℤ)
  constShift : ℤ
  alpha : ℤ
  beta : ℤ
  nHub : ℕ
deriving DecidableEq

def StarGridInt.toGridHeisInt (G : StarGridInt) : GridHeisInt where
  N := G.N
  sites := G.sites
  edges := G.edges
  constShift := G.constShift
  alpha := G.alpha
  beta := G.beta

def StarGridInt.WellFormed (G : StarGridInt) : Prop :=
  G.toGridHeisInt.WellFormed ∧ G.nHub ≤ G.N

def StarGridInt.deg (G : StarGridInt) (u : ℕ) : ℕ :=
  (G.edges.filter fun e => decide (e.1 = u ∨ e.2.1 = u)).length

/-- Star-graph invariant preserved across `starSplit` and every `forkStep` round. -/
def StarGridInt.StarInv (R : ℕ) (G : StarGridInt) : Prop :=
  ∃ hwf : G.WellFormed,
    (∀ e (he : e ∈ G.edges),
      |(G.sites[e.1]'(by have h0 : e.1 < e.2.1 ∧ e.2.1 < G.N ∧ e.2.2 ≠ 0 := hwf.1.2.2.1 e he; have hs : G.sites.length = G.N := hwf.1.1; omega)).1 -
        (G.sites[e.2.1]'(by have h0 : e.1 < e.2.1 ∧ e.2.1 < G.N ∧ e.2.2 ≠ 0 := hwf.1.2.2.1 e he; have hs : G.sites.length = G.N := hwf.1.1; omega)).1| ≤ (R : ℤ) ∧
      |(G.sites[e.1]'(by have h0 : e.1 < e.2.1 ∧ e.2.1 < G.N ∧ e.2.2 ≠ 0 := hwf.1.2.2.1 e he; have hs : G.sites.length = G.N := hwf.1.1; omega)).2 -
        (G.sites[e.2.1]'(by have h0 : e.1 < e.2.1 ∧ e.2.1 < G.N ∧ e.2.2 ≠ 0 := hwf.1.2.2.1 e he; have hs : G.sites.length = G.N := hwf.1.1; omega)).2| ≤ (R : ℤ)) ∧
    (∀ e ∈ G.edges, G.nHub ≤ e.2.1) ∧
    (∀ v, G.nHub ≤ v → (G.edges.filter fun e => decide (e.1 < G.nHub ∧ e.2.1 = v)).length ≤ 1) ∧
    (∀ v, G.nHub ≤ v → G.deg v ≤ if G.edges.any fun e => decide (e.1 < G.nHub ∧ e.2.1 = v) then 2 else 3) ∧
    (∀ q w1 w2, q < G.nHub → (∃ w, (q, w1, w) ∈ G.edges) → (∃ w, (q, w2, w) ∈ G.edges) →
      ∀ w, (w1, w2, w) ∉ G.edges) ∧
    G.alpha + 4 ≤ G.beta

/-- Canonical flat `List ℕ` encoding of `StarGridInt` (`6 + 2 * N + 3 * E` words). -/
def starGridIntToNatList (G : StarGridInt) : List ℕ :=
  [G.N, G.edges.length, encZ G.constShift, encZ G.alpha, encZ G.beta, G.nHub] ++
  (G.sites.flatMap fun p => [encZ p.1, encZ p.2]) ++
  (G.edges.flatMap fun e => [e.1, e.2.1, encZ e.2.2])

/-- Canonical flat `List ℕ` decoder for `StarGridInt`. -/
def natListToStarGridInt? (xs : List ℕ) : Option StarGridInt :=
  if _h6 : 6 ≤ xs.length then
    let N := xs[0]?.getD 0
    let E := xs[1]?.getD 0
    let nHub := xs[5]?.getD 0
    if _hlen : xs.length = 6 + 2 * N + 3 * E ∧ nHub ≤ N then
      let sites := (List.range N).map fun q =>
        (decZ (xs[6 + 2 * q]?.getD 0), decZ (xs[6 + 2 * q + 1]?.getD 0))
      let edges := (List.range E).map fun j =>
        let base := 6 + 2 * N + 3 * j
        (xs[base]?.getD 0, xs[base + 1]?.getD 0, decZ (xs[base + 2]?.getD 0))
      if edges.all fun e => decide (e.1 < e.2.1 ∧ e.2.1 < N) then
        some
          { N := N
            sites := sites
            edges := edges
            constShift := decZ (xs[2]?.getD 0)
            alpha := decZ (xs[3]?.getD 0)
            beta := decZ (xs[4]?.getD 0)
            nHub := nHub }
      else none
    else none
  else none

lemma natListToStarGridInt?_enc (G : StarGridInt) (hwf : G.WellFormed) :
    natListToStarGridInt? (starGridIntToNatList G) = some G := by
  let hdr := [G.N, G.edges.length, encZ G.constShift, encZ G.alpha, encZ G.beta, G.nHub]
  let sFlat := G.sites.flatMap fun p => [encZ p.1, encZ p.2]
  let eFlat := G.edges.flatMap fun e => [e.1, e.2.1, encZ e.2.2]
  have hs_len_G : G.sites.length = G.N := hwf.1.1
  have hs_len : sFlat.length = 2 * G.N := by
    have hgen : ∀ l : List Point, (l.flatMap fun p => [encZ p.1, encZ p.2]).length = 2 * l.length := by
      intro l; induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    dsimp only [sFlat]; rw [hgen, hs_len_G]
  have he_len : eFlat.length = 3 * G.edges.length := by
    have hgen : ∀ l : List (ℕ × ℕ × ℤ), (l.flatMap fun e => [e.1, e.2.1, encZ e.2.2]).length = 3 * l.length := by
      intro l; induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    exact hgen G.edges
  have hxs_eq : starGridIntToNatList G = hdr ++ sFlat ++ eFlat := rfl
  have hxs_len : (starGridIntToNatList G).length = 6 + 2 * G.N + 3 * G.edges.length := by
    rw [hxs_eq, List.length_append, List.length_append, hs_len, he_len]; rfl
  have hxs_assoc : starGridIntToNatList G = hdr ++ (sFlat ++ eFlat) := by rw [hxs_eq, List.append_assoc]
  have hget_hdr : ∀ k (hk : k < 6), (starGridIntToNatList G)[k]?.getD 0 = hdr[k]'hk := fun k hk => by
    have hlt : k < (starGridIntToNatList G).length := by omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_of_eq hxs_assoc hlt,
        List.getElem_append_left (by simp [hdr]; exact hk)]
  have hget_site : ∀ (q : ℕ) (hq : q < G.N),
      (starGridIntToNatList G)[6 + 2 * q]?.getD 0 = encZ (G.sites[q]'(by omega)).1 ∧
      (starGridIntToNatList G)[6 + 2 * q + 1]?.getD 0 = encZ (G.sites[q]'(by omega)).2 := by
    have hgen : ∀ (l : List Point) (q : ℕ) (hq : q < l.length),
        (l.flatMap fun p => [encZ p.1, encZ p.2])[2 * q]? = some (encZ (l[q]'hq).1) ∧
        (l.flatMap fun p => [encZ p.1, encZ p.2])[2 * q + 1]? = some (encZ (l[q]'hq).2) := by
      intro l; induction l with
      | nil => intro q hq; simp at hq
      | cons a tl ih =>
        intro q hq; cases q with
        | zero => simp [List.flatMap_cons]
        | succ q' =>
          have h1 : 2 * (q' + 1) = (2 * q') + 2 := by omega
          have h2 : 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 := by omega
          rw [h2, h1]
          simpa only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem_cons_succ] using
            ih q' (by simpa using hq)
    intro q hq
    have hq' : q < G.sites.length := by omega
    have ⟨h0, h1⟩ := hgen G.sites q hq'
    have hlt0 : 6 + 2 * q < (starGridIntToNatList G).length := by omega
    have hlt1 : 6 + 2 * q + 1 < (starGridIntToNatList G).length := by omega
    have hhdr_len : hdr.length = 6 := rfl
    constructor
    · rw [List.getElem?_eq_getElem hlt0, Option.getD_some, List.getElem_of_eq hxs_assoc hlt0,
          List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      have hidx : 6 + 2 * q - hdr.length = 2 * q := by omega
      have hs0 : sFlat[2 * q]? = some (sFlat[2 * q]'(by omega)) := List.getElem?_eq_getElem (by omega)
      simpa only [hidx] using Option.some.inj (hs0.symm.trans h0)
    · rw [List.getElem?_eq_getElem hlt1, Option.getD_some, List.getElem_of_eq hxs_assoc hlt1,
          List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      have hidx : 6 + 2 * q + 1 - hdr.length = 2 * q + 1 := by omega
      have hs1 : sFlat[2 * q + 1]? = some (sFlat[2 * q + 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
      simpa only [hidx] using Option.some.inj (hs1.symm.trans h1)
  have hget_edge : ∀ (j : ℕ) (hj : j < G.edges.length),
      (starGridIntToNatList G)[6 + 2 * G.N + 3 * j]?.getD 0 = (G.edges[j]'hj).1 ∧
      (starGridIntToNatList G)[6 + 2 * G.N + 3 * j + 1]?.getD 0 = (G.edges[j]'hj).2.1 ∧
      (starGridIntToNatList G)[6 + 2 * G.N + 3 * j + 2]?.getD 0 = encZ (G.edges[j]'hj).2.2 := by
    have hgen : ∀ (l : List (ℕ × ℕ × ℤ)) (j : ℕ) (hj : j < l.length),
        (l.flatMap fun e => [e.1, e.2.1, encZ e.2.2])[3 * j]? = some (l[j]'hj).1 ∧
        (l.flatMap fun e => [e.1, e.2.1, encZ e.2.2])[3 * j + 1]? = some (l[j]'hj).2.1 ∧
        (l.flatMap fun e => [e.1, e.2.1, encZ e.2.2])[3 * j + 2]? = some (encZ (l[j]'hj).2.2) := by
      intro l; induction l with
      | nil => intro j hj; simp at hj
      | cons a tl ih =>
        intro j hj; cases j with
        | zero => simp [List.flatMap_cons]
        | succ j' =>
          have h1 : 3 * (j' + 1) = (3 * j') + 3 := by omega
          have h2 : 3 * (j' + 1) + 1 = (3 * j' + 1) + 3 := by omega
          have h3 : 3 * (j' + 1) + 2 = (3 * j' + 2) + 3 := by omega
          rw [h3, h2, h1]
          simpa only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem_cons_succ] using
            ih j' (by simpa using hj)
    intro j hj
    have ⟨h0, h1, h2⟩ := hgen G.edges j hj
    have hpre : (hdr ++ sFlat).length = 6 + 2 * G.N := by rw [List.length_append, hs_len]; rfl
    refine ⟨?_, ?_, ?_⟩
    · have hlt : 6 + 2 * G.N + 3 * j < (starGridIntToNatList G).length := by omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_of_eq hxs_eq hlt, List.getElem_append_right (by omega)]
      have hidx : 6 + 2 * G.N + 3 * j - (hdr ++ sFlat).length = 3 * j := by omega
      have he0 : eFlat[3 * j]? = some (eFlat[3 * j]'(by omega)) := List.getElem?_eq_getElem (by omega)
      simpa only [hidx] using Option.some.inj (he0.symm.trans h0)
    · have hlt : 6 + 2 * G.N + 3 * j + 1 < (starGridIntToNatList G).length := by omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_of_eq hxs_eq hlt, List.getElem_append_right (by omega)]
      have hidx : 6 + 2 * G.N + 3 * j + 1 - (hdr ++ sFlat).length = 3 * j + 1 := by omega
      have he1 : eFlat[3 * j + 1]? = some (eFlat[3 * j + 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
      simpa only [hidx] using Option.some.inj (he1.symm.trans h1)
    · have hlt : 6 + 2 * G.N + 3 * j + 2 < (starGridIntToNatList G).length := by omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_of_eq hxs_eq hlt, List.getElem_append_right (by omega)]
      have hidx : 6 + 2 * G.N + 3 * j + 2 - (hdr ++ sFlat).length = 3 * j + 2 := by omega
      have he2 : eFlat[3 * j + 2]? = some (eFlat[3 * j + 2]'(by omega)) := List.getElem?_eq_getElem (by omega)
      simpa only [hidx] using Option.some.inj (he2.symm.trans h2)
  unfold natListToStarGridInt?
  rw [dif_pos (by omega)]
  have h0 := hget_hdr 0 (by decide); have h1 := hget_hdr 1 (by decide); have h2 := hget_hdr 2 (by decide)
  have h3 := hget_hdr 3 (by decide); have h4 := hget_hdr 4 (by decide); have h5 := hget_hdr 5 (by decide)
  simp only [hdr, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5
  simp only [h0, h1, h2, h3, h4, h5, decZ_encZ, hxs_len, hwf.2, and_self, ↓reduceDIte]
  have hsites_eq : ((List.range G.N).map fun q =>
      (decZ ((starGridIntToNatList G)[6 + 2 * q]?.getD 0),
       decZ ((starGridIntToNatList G)[6 + 2 * q + 1]?.getD 0))) = G.sites := by
    apply List.ext_getElem (by simp [hs_len_G])
    intro q hq _
    have hqN : q < G.N := by simp at hq; exact hq
    simp only [List.getElem_map, List.getElem_range]
    rw [(hget_site q hqN).1, (hget_site q hqN).2, decZ_encZ, decZ_encZ]
  have hedges_eq : ((List.range G.edges.length).map fun j =>
      let base := 6 + 2 * G.N + 3 * j
      ((starGridIntToNatList G)[base]?.getD 0, (starGridIntToNatList G)[base + 1]?.getD 0,
       decZ ((starGridIntToNatList G)[base + 2]?.getD 0))) = G.edges := by
    apply List.ext_getElem (by simp)
    intro j hj _
    have hjE : j < G.edges.length := by simp at hj; exact hj
    simp only [List.getElem_map, List.getElem_range]
    rw [(hget_edge j hjE).1, (hget_edge j hjE).2.1, (hget_edge j hjE).2.2, decZ_encZ]
  have hall : G.edges.all (fun e => decide (e.1 < e.2.1 ∧ e.2.1 < G.N)) = true :=
    List.all_eq_true.mpr fun e he => decide_eq_true ⟨(hwf.1.2.2.1 e he).1, (hwf.1.2.2.1 e he).2.1⟩
  rw [hsites_eq, hedges_eq, hall]; simp

/-- Stage 7A: Constructive exact-integer `posSub` star-splitting (`GridHeisInt → StarGridInt`). -/
def starSplitStruct (R : ℕ) (G : GridHeisInt) : StarGridInt :=
  let S : ℕ := 2 * R + 5
  let M : ℕ := G.edges.length
  let W : ℕ := dimerW G.constShift G.edges
  let s0 : ℕ := dimerS0 M W
  let selfSum : ℤ := (G.edges.map fun e => 6 * (e.2.2 * e.2.2 + 1)).sum
  let cs' : ℤ := 4 * G.constShift + ((6 * M * s0 * s0 : ℕ) : ℤ) + selfSum
  let sites' : List Point :=
    (G.sites.map fun p => ((S : ℤ) * p.1, (S : ℤ) * p.2)) ++
    (G.edges.flatMap fun e =>
      let pu := G.sites[e.1]?.getD (0, 0)
      let pv := G.sites[e.2.1]?.getD (0, 0)
      [(((S - 1 : ℕ) : ℤ) * pu.1 + pv.1, ((S - 1 : ℕ) : ℤ) * pu.2 + pv.2),
       (((S - 1 : ℕ) : ℤ) * pv.1 + pu.1, ((S - 1 : ℕ) : ℤ) * pv.2 + pu.2)])
  let edges' : List (ℕ × ℕ × ℤ) :=
    (List.range M).flatMap fun k =>
      let e := G.edges[k]?.getD (0, 0, 0)
      [(e.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * e.2.2),
       (e.2.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)),
       (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))]
  { N := G.N + 2 * M
    sites := sites'
    edges := edges'
    constShift := cs'
    alpha := 4 * G.alpha + 1
    beta := 4 * G.beta - 1
    nHub := G.N }

def starSplitFlat (R : ℕ) (xs : List ℕ) : List ℕ :=
  match natListToGridHeisInt? xs with
  | none => []
  | some G => starGridIntToNatList (starSplitStruct R G)

/-- Sum of `w_i^2` is at most `(∑ |w_i|)^2`. -/
lemma list_sum_sq_le_sq_sum (l : List ℕ) : (l.map fun x => x * x).sum ≤ l.sum * l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h : (a + tl.sum) * (a + tl.sum) = a * a + tl.sum * tl.sum + 2 * a * tl.sum := by ring
    omega

/-- Pigeonhole degree bound on a radius-`R` grid graph: every vertex has degree `≤ (2 * R + 1) ^ 2`. -/
lemma gridHeisInt_deg_le_box (R : ℕ) (G : GridHeisInt) (hwf : G.WellFormed)
    (hrad : ∀ e (he : e ∈ G.edges),
      |(G.sites[e.1]'(by have := hwf.2.2.1 e he; rw [hwf.1]; omega)).1 -
        (G.sites[e.2.1]'(by have := hwf.2.2.1 e he; rw [hwf.1]; omega)).1| ≤ (R : ℤ) ∧
      |(G.sites[e.1]'(by have := hwf.2.2.1 e he; rw [hwf.1]; omega)).2 -
        (G.sites[e.2.1]'(by have := hwf.2.2.1 e he; rw [hwf.1]; omega)).2| ≤ (R : ℤ))
    (q : ℕ) (hq : q < G.N) :
    (G.edges.filter fun e => decide (e.1 = q ∨ e.2.1 = q)).length ≤ (2 * R + 1) ^ 2 := by
  let pq := G.sites[q]'(by rw [hwf.1]; exact hq)
  let inc := G.edges.filter fun e => decide (e.1 = q ∨ e.2.1 = q)
  let other (e : ℕ × ℕ × ℤ) : ℕ := if e.1 = q then e.2.1 else e.1
  let offset (e : ℕ × ℕ × ℤ) : Fin (2 * R + 1) × Fin (2 * R + 1) :=
    let po := G.sites[other e]?.getD (0, 0)
    (⟨(po.1 - pq.1 + R).toNat % (2 * R + 1), Nat.mod_lt _ (by omega)⟩,
     ⟨(po.2 - pq.2 + R).toNat % (2 * R + 1), Nat.mod_lt _ (by omega)⟩)
  have hinc_nd : (inc.map offset).Nodup := by
    have hpair_nd : (inc.map fun e => (e.1, e.2.1)).Nodup :=
      hwf.2.2.2.sublist ((List.filter_sublist).map _)
    have hother_nd : (inc.map other).Nodup := by
      have hinc_mem : ∀ e ∈ inc, (e.1 = q ∨ e.2.1 = q) ∧ e.1 < e.2.1 ∧ e.2.1 < G.N := fun e he => by
        have hm := List.mem_filter.mp he
        exact ⟨of_decide_eq_true hm.2, (hwf.2.2.1 e hm.1).1, (hwf.2.2.1 e hm.1).2.1⟩
      rw [List.nodup_iff_injective_getElem] at hpair_nd ⊢
      intro i j hij
      have hij' : other (inc[i.val]'(by simpa using i.isLt)) = other (inc[j.val]'(by simpa using j.isLt)) := by
        simpa [List.getElem_map] using hij
      have hi := hinc_mem inc[i.val] (List.getElem_mem (by simpa using i.isLt))
      have hj := hinc_mem inc[j.val] (List.getElem_mem (by simpa using j.isLt))
      have hpeq : (inc[i.val].1, inc[i.val].2.1) = (inc[j.val].1, inc[j.val].2.1) := by
        dsimp only [other] at hij'
        by_cases h1 : (inc[i.val]'(by simpa using i.isLt)).1 = q <;> by_cases h2 : (inc[j.val]'(by simpa using j.isLt)).1 = q
        · rw [if_pos h1, if_pos h2] at hij'; exact Prod.ext (h1.trans h2.symm) hij'
        · rw [if_pos h1, if_neg h2] at hij'
          have hj2 : (inc[j.val]'(by simpa using j.isLt)).2.1 = q := hj.1.resolve_left h2
          have := hi.2.1; have := hj.2.1; omega
        · rw [if_neg h1, if_pos h2] at hij'
          have hi2 : (inc[i.val]'(by simpa using i.isLt)).2.1 = q := hi.1.resolve_left h1
          have := hi.2.1; have := hj.2.1; omega
        · rw [if_neg h1, if_neg h2] at hij'
          have hi2 : (inc[i.val]'(by simpa using i.isLt)).2.1 = q := hi.1.resolve_left h1
          have hj2 : (inc[j.val]'(by simpa using j.isLt)).2.1 = q := hj.1.resolve_left h2
          exact Prod.ext hij' (hi2.trans hj2.symm)
      have hidx := hpair_nd (a₁ := ⟨i.val, by simpa using i.isLt⟩) (a₂ := ⟨j.val, by simpa using j.isLt⟩)
        (by simpa [List.getElem_map] using hpeq)
      exact Fin.ext (Fin.mk.inj hidx)
    rw [List.nodup_iff_injective_getElem] at hother_nd ⊢
    intro i j hij
    have hi_lt : i.val < inc.length := by simpa using i.isLt
    have hj_lt : j.val < inc.length := by simpa using j.isLt
    have hij' : offset (inc[i.val]'hi_lt) = offset (inc[j.val]'hj_lt) := by
      simpa [List.getElem_map] using hij
    have ho_lt : ∀ e ∈ inc, other e < G.N := fun e he => by
      have hm := List.mem_filter.mp he; have hwf_e := hwf.2.2.1 e hm.1
      dsimp only [other]; split_ifs <;> omega
    have hdiff : ∀ e (he : e ∈ inc),
        let po := G.sites[other e]'(by rw [hwf.1]; exact ho_lt e he)
        |po.1 - pq.1| ≤ (R : ℤ) ∧ |po.2 - pq.2| ≤ (R : ℤ) := fun e he => by
      have hm := List.mem_filter.mp he
      have hr := hrad e hm.1
      have hq' := of_decide_eq_true hm.2
      dsimp only [other, pq]
      split_ifs with h1
      · subst h1; rw [abs_sub_comm (G.sites[e.2.1]'(by have := hwf.2.2.1 e hm.1; rw [hwf.1]; omega)).1,
                      abs_sub_comm (G.sites[e.2.1]'(by have := hwf.2.2.1 e hm.1; rw [hwf.1]; omega)).2]
        exact hr
      · have h2 : e.2.1 = q := hq'.resolve_left h1
        subst h2; exact hr
    have hdi := hdiff (inc[i.val]'hi_lt) (List.getElem_mem hi_lt)
    have hdj := hdiff (inc[j.val]'hj_lt) (List.getElem_mem hj_lt)
    have hoi_lt : other (inc[i.val]'hi_lt) < G.sites.length := by rw [hwf.1]; exact ho_lt _ (List.getElem_mem hi_lt)
    have hoj_lt : other (inc[j.val]'hj_lt) < G.sites.length := by rw [hwf.1]; exact ho_lt _ (List.getElem_mem hj_lt)
    have hpi_eq : G.sites[other (inc[i.val]'hi_lt)]?.getD (0, 0) = G.sites[other (inc[i.val]'hi_lt)]'hoi_lt := by
      rw [List.getElem?_eq_getElem hoi_lt]; rfl
    have hpj_eq : G.sites[other (inc[j.val]'hj_lt)]?.getD (0, 0) = G.sites[other (inc[j.val]'hj_lt)]'hoj_lt := by
      rw [List.getElem?_eq_getElem hoj_lt]; rfl
    simp only [offset, hpi_eq, hpj_eq] at hij'
    have hx := congrArg (fun p => p.1.val) hij'
    have hy := congrArg (fun p => p.2.val) hij'
    dsimp only at hx hy
    have hdi1 : |(G.sites[other (inc[i.val]'hi_lt)]'hoi_lt).1 - pq.1| ≤ (R : ℤ) := hdi.1
    have hdi2 : |(G.sites[other (inc[i.val]'hi_lt)]'hoi_lt).2 - pq.2| ≤ (R : ℤ) := hdi.2
    have hdj1 : |(G.sites[other (inc[j.val]'hj_lt)]'hoj_lt).1 - pq.1| ≤ (R : ℤ) := hdj.1
    have hdj2 : |(G.sites[other (inc[j.val]'hj_lt)]'hoj_lt).2 - pq.2| ≤ (R : ℤ) := hdj.2
    rw [Nat.mod_eq_of_lt (by rw [abs_le] at hdi1; omega), Nat.mod_eq_of_lt (by rw [abs_le] at hdj1; omega)] at hx
    rw [Nat.mod_eq_of_lt (by rw [abs_le] at hdi2; omega), Nat.mod_eq_of_lt (by rw [abs_le] at hdj2; omega)] at hy
    have hsite_eq : G.sites[other (inc[i.val]'hi_lt)]'hoi_lt = G.sites[other (inc[j.val]'hj_lt)]'hoj_lt := by
      rw [abs_le] at hdi1 hdi2 hdj1 hdj2
      exact Prod.ext (by omega) (by omega)
    have hother_eq : other (inc[i.val]'hi_lt) = other (inc[j.val]'hj_lt) :=
      (List.Nodup.getElem_inj_iff hwf.2.1).mp hsite_eq
    have hidx := hother_nd (a₁ := ⟨i.val, by simpa using hi_lt⟩) (a₂ := ⟨j.val, by simpa using hj_lt⟩)
      (by simpa [List.getElem_map] using hother_eq)
    exact Fin.ext (Fin.mk.inj hidx)
  have hcard : (inc.map offset).length ≤ Fintype.card (Fin (2 * R + 1) × Fin (2 * R + 1)) := by
    have h1 := (inc.map offset).toFinset_card_of_nodup hinc_nd
    rw [← h1]
    exact Finset.card_le_univ _
  simp only [List.length_map, Fintype.card_prod, Fintype.card_fin] at hcard
  have hsq : (2 * R + 1) ^ 2 = (2 * R + 1) * (2 * R + 1) := sq _
  exact le_trans hcard (by omega)

lemma starSplit_sites_nodup (R : ℕ) (G : GridHeisInt) (hwf : G.WellFormed)
    (hrad : ∀ e (he : e ∈ G.edges),
      |(G.sites[e.1]'(by have h0 := hwf.2.2.1 e he; have hs : G.sites.length = G.N := hwf.1; omega)).1 -
        (G.sites[e.2.1]'(by have h0 := hwf.2.2.1 e he; have hs : G.sites.length = G.N := hwf.1; omega)).1| ≤ (R : ℤ) ∧
      |(G.sites[e.1]'(by have h0 := hwf.2.2.1 e he; have hs : G.sites.length = G.N := hwf.1; omega)).2 -
        (G.sites[e.2.1]'(by have h0 := hwf.2.2.1 e he; have hs : G.sites.length = G.N := hwf.1; omega)).2| ≤ (R : ℤ))
    (sites' : List Point) (hs_len : sites'.length = G.N + 2 * G.edges.length)
    (hsite_orig : ∀ q (hq : q < G.N),
      sites'[q]'(by omega) = (((2 * R + 5 : ℕ) : ℤ) * (G.sites[q]'(by rw [hwf.1]; exact hq)).1,
                            ((2 * R + 5 : ℕ) : ℤ) * (G.sites[q]'(by rw [hwf.1]; exact hq)).2))
    (hsite_AB : ∀ k (hk : k < G.edges.length),
      let e := G.edges[k]'hk
      let pu := G.sites[e.1]'(by have := hwf.2.2.1 e (List.getElem_mem hk); rw [hwf.1]; omega)
      let pv := G.sites[e.2.1]'(by have := hwf.2.2.1 e (List.getElem_mem hk); rw [hwf.1]; omega)
      sites'[G.N + 2 * k]'(by omega) =
        (((2 * R + 5 : ℕ) : ℤ) * pu.1 + (pv.1 - pu.1), ((2 * R + 5 : ℕ) : ℤ) * pu.2 + (pv.2 - pu.2)) ∧
      sites'[G.N + 2 * k + 1]'(by omega) =
        (((2 * R + 5 : ℕ) : ℤ) * pv.1 + (pu.1 - pv.1), ((2 * R + 5 : ℕ) : ℤ) * pv.2 + (pu.2 - pv.2))) :
    sites'.Nodup := by
  set M := G.edges.length
  set S := 2 * R + 5
  have hball_eq : ∀ p₁ p₂ d₁ d₂ : Point,
      |d₁.1| ≤ (R : ℤ) → |d₁.2| ≤ (R : ℤ) → |d₂.1| ≤ (R : ℤ) → |d₂.2| ≤ (R : ℤ) →
      ((S : ℤ) * p₁.1 + d₁.1, (S : ℤ) * p₁.2 + d₁.2) = ((S : ℤ) * p₂.1 + d₂.1, (S : ℤ) * p₂.2 + d₂.2) →
      p₁ = p₂ ∧ d₁ = d₂ := fun p₁ p₂ d₁ d₂ h1x h1y h2x h2y hxy => by
    have hx := congrArg Prod.fst hxy; have hy := congrArg Prod.snd hxy; dsimp only at hx hy
    have hS : (S : ℤ) = 2 * (R : ℤ) + 5 := by dsimp only [S]; push_cast; ring
    rw [abs_le] at h1x h1y h2x h2y
    rw [hS] at hx hy
    have hpx : p₁.1 = p₂.1 := by nlinarith
    have hpy : p₁.2 = p₂.2 := by nlinarith
    exact ⟨Prod.ext hpx hpy, Prod.ext (by nlinarith) (by nlinarith)⟩
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hsite_eq_fin : ∀ x : Fin sites'.length,
      (∃ (q : ℕ) (hq : q < G.N), x.val = q ∧ sites'[x.val] = ((S : ℤ) * (G.sites[q]'(by rw [hwf.1]; exact hq)).1 + 0, (S : ℤ) * (G.sites[q]'(by rw [hwf.1]; exact hq)).2 + 0)) ∨
      (∃ (k : ℕ) (hk : k < M), x.val = G.N + 2 * k ∧
        let e := G.edges[k]'hk
        let pu := G.sites[e.1]'(by have := hwf.2.2.1 e (List.getElem_mem hk); rw [hwf.1]; omega)
        let pv := G.sites[e.2.1]'(by have := hwf.2.2.1 e (List.getElem_mem hk); rw [hwf.1]; omega)
        sites'[x.val] = ((S : ℤ) * pu.1 + (pv.1 - pu.1), (S : ℤ) * pu.2 + (pv.2 - pu.2))) ∨
      (∃ (k : ℕ) (hk : k < M), x.val = G.N + 2 * k + 1 ∧
        let e := G.edges[k]'hk
        let pu := G.sites[e.1]'(by have := hwf.2.2.1 e (List.getElem_mem hk); rw [hwf.1]; omega)
        let pv := G.sites[e.2.1]'(by have := hwf.2.2.1 e (List.getElem_mem hk); rw [hwf.1]; omega)
        sites'[x.val] = ((S : ℤ) * pv.1 + (pu.1 - pv.1), (S : ℤ) * pv.2 + (pu.2 - pv.2))) := fun x => by
    have hx_lt : x.val < G.N + 2 * M := by rw [← hs_len]; exact x.isLt
    by_cases hxN : x.val < G.N
    · left; exact ⟨x.val, hxN, rfl, by rw [hsite_orig x.val hxN]; simp⟩
    · by_cases hev : (x.val - G.N) % 2 = 0
      · right; left; refine ⟨(x.val - G.N) / 2, by clear * - hx_lt hxN; omega, by clear * - hxN hev; omega, ?_⟩
        have hx_eq : x.val = G.N + 2 * ((x.val - G.N) / 2) := by clear * - hxN hev; omega
        have hget : sites'[x.val] = sites'[G.N + 2 * ((x.val - G.N) / 2)]'(by rw [← hx_eq]; exact x.isLt) := by congr 1
        rw [hget]; exact (hsite_AB ((x.val - G.N) / 2) (by clear * - hx_lt hxN; omega)).1
      · right; right; refine ⟨(x.val - G.N) / 2, by clear * - hx_lt hxN; omega, by clear * - hxN hev; omega, ?_⟩
        have hx_eq : x.val = G.N + 2 * ((x.val - G.N) / 2) + 1 := by clear * - hxN hev; omega
        have hget : sites'[x.val] = sites'[G.N + 2 * ((x.val - G.N) / 2) + 1]'(by rw [← hx_eq]; exact x.isLt) := by congr 1
        rw [hget]; exact (hsite_AB ((x.val - G.N) / 2) (by clear * - hx_lt hxN; omega)).2
  have h0R : |(0 : ℤ)| ≤ (R : ℤ) := by simp
  have hrad_k : ∀ k (hk : k < M),
      let e := G.edges[k]'hk
      let pu := G.sites[e.1]'(by have := hwf.2.2.1 e (List.getElem_mem hk); rw [hwf.1]; omega)
      let pv := G.sites[e.2.1]'(by have := hwf.2.2.1 e (List.getElem_mem hk); rw [hwf.1]; omega)
      (|pv.1 - pu.1| ≤ (R : ℤ) ∧ |pv.2 - pu.2| ≤ (R : ℤ)) ∧
      (|pu.1 - pv.1| ≤ (R : ℤ) ∧ |pu.2 - pv.2| ≤ (R : ℤ)) := fun k hk => by
    have h := hrad (G.edges[k]'hk) (List.getElem_mem hk)
    exact ⟨⟨by rw [abs_sub_comm]; exact h.1, by rw [abs_sub_comm]; exact h.2⟩, h⟩
  have hedge_idx : ∀ {k₁ k₂ : ℕ} (hk1 : k₁ < M) (hk2 : k₂ < M),
      (G.edges[k₁]'hk1).1 = (G.edges[k₂]'hk2).1 → (G.edges[k₁]'hk1).2.1 = (G.edges[k₂]'hk2).2.1 → k₁ = k₂ := fun {k₁ k₂} hk1 hk2 h1 h2 =>
    (List.Nodup.getElem_inj_iff hwf.2.2.2 (i := k₁) (j := k₂) (hi := by simp; exact hk1) (hj := by simp; exact hk2)).mp
      (by simp only [List.getElem_map]; exact Prod.ext h1 h2)
  have hsite_inj : ∀ {a b : ℕ} (ha : a < G.sites.length) (hb : b < G.sites.length),
      G.sites[a]'ha = G.sites[b]'hb → a = b := fun ha hb h => (List.Nodup.getElem_inj_iff hwf.2.1).mp h
  have hij' : sites'[i.val] = sites'[j.val] := hij
  rcases hsite_eq_fin i with ⟨q1, hq1, hi1, hp1⟩ | ⟨k1, hk1, hi1, hp1⟩ | ⟨k1, hk1, hi1, hp1⟩ <;>
  rcases hsite_eq_fin j with ⟨q2, hq2, hj2, hp2⟩ | ⟨k2, hk2, hj2, hp2⟩ | ⟨k2, hk2, hj2, hp2⟩
  · rw [hp1, hp2] at hij'
    have hp := (hball_eq _ _ (0, 0) (0, 0) h0R h0R h0R h0R hij').1
    have hq := hsite_inj (by rw [hwf.1]; exact hq1) (by rw [hwf.1]; exact hq2) hp
    exact Fin.ext (by clear * - hi1 hj2 hq; omega)
  · rw [hp1, hp2] at hij'
    have hd := (hball_eq _ _ (0, 0) (_, _) h0R h0R (hrad_k k2 hk2).1.1 (hrad_k k2 hk2).1.2 hij').2
    have hpeq : G.sites[(G.edges[k2]'hk2).1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk2); rw [hwf.1]; omega) =
                G.sites[(G.edges[k2]'hk2).2.1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk2); rw [hwf.1]; omega) :=
      Prod.ext (by have h := congrArg Prod.fst hd; dsimp only at h; clear * - h; omega)
               (by have h := congrArg Prod.snd hd; dsimp only at h; clear * - h; omega)
    have heq := hsite_inj _ _ hpeq; have hlt := (hwf.2.2.1 _ (List.getElem_mem hk2)).1; clear * - heq hlt; omega
  · rw [hp1, hp2] at hij'
    have hd := (hball_eq _ _ (0, 0) (_, _) h0R h0R (hrad_k k2 hk2).2.1 (hrad_k k2 hk2).2.2 hij').2
    have hpeq : G.sites[(G.edges[k2]'hk2).1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk2); rw [hwf.1]; omega) =
                G.sites[(G.edges[k2]'hk2).2.1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk2); rw [hwf.1]; omega) :=
      Prod.ext (by have h := congrArg Prod.fst hd; dsimp only at h; clear * - h; omega)
               (by have h := congrArg Prod.snd hd; dsimp only at h; clear * - h; omega)
    have heq := hsite_inj _ _ hpeq; have hlt := (hwf.2.2.1 _ (List.getElem_mem hk2)).1; clear * - heq hlt; omega
  · rw [hp1, hp2] at hij'
    have hd := (hball_eq _ _ (_, _) (0, 0) (hrad_k k1 hk1).1.1 (hrad_k k1 hk1).1.2 h0R h0R hij').2
    have hpeq : G.sites[(G.edges[k1]'hk1).1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk1); rw [hwf.1]; omega) =
                G.sites[(G.edges[k1]'hk1).2.1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk1); rw [hwf.1]; omega) :=
      Prod.ext (by have h := congrArg Prod.fst hd; dsimp only at h; clear * - h; omega)
               (by have h := congrArg Prod.snd hd; dsimp only at h; clear * - h; omega)
    have heq := hsite_inj _ _ hpeq; have hlt := (hwf.2.2.1 _ (List.getElem_mem hk1)).1; clear * - heq hlt; omega
  · rw [hp1, hp2] at hij'
    obtain ⟨hp, hd⟩ := hball_eq _ _ (_, _) (_, _) (hrad_k k1 hk1).1.1 (hrad_k k1 hk1).1.2 (hrad_k k2 hk2).1.1 (hrad_k k2 hk2).1.2 hij'
    have hu : (G.edges[k1]'hk1).1 = (G.edges[k2]'hk2).1 := hsite_inj _ _ hp
    have hpeq : G.sites[(G.edges[k1]'hk1).2.1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk1); rw [hwf.1]; omega) =
                G.sites[(G.edges[k2]'hk2).2.1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk2); rw [hwf.1]; omega) :=
      Prod.ext (by have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.fst hd; dsimp only at h1 h2; clear * - h1 h2; omega)
               (by have h1 := congrArg Prod.snd hp; have h2 := congrArg Prod.snd hd; dsimp only at h1 h2; clear * - h1 h2; omega)
    have hv : (G.edges[k1]'hk1).2.1 = (G.edges[k2]'hk2).2.1 := hsite_inj _ _ hpeq
    have hk := hedge_idx hk1 hk2 hu hv; exact Fin.ext (by clear * - hi1 hj2 hk; omega)
  · rw [hp1, hp2] at hij'
    obtain ⟨hp, hd⟩ := hball_eq _ _ (_, _) (_, _) (hrad_k k1 hk1).1.1 (hrad_k k1 hk1).1.2 (hrad_k k2 hk2).2.1 (hrad_k k2 hk2).2.2 hij'
    have hu : (G.edges[k1]'hk1).1 = (G.edges[k2]'hk2).2.1 := hsite_inj _ _ hp
    have hpeq : G.sites[(G.edges[k1]'hk1).2.1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk1); rw [hwf.1]; omega) =
                G.sites[(G.edges[k2]'hk2).1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk2); rw [hwf.1]; omega) :=
      Prod.ext (by have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.fst hd; dsimp only at h1 h2; clear * - h1 h2; omega)
               (by have h1 := congrArg Prod.snd hp; have h2 := congrArg Prod.snd hd; dsimp only at h1 h2; clear * - h1 h2; omega)
    have hv : (G.edges[k1]'hk1).2.1 = (G.edges[k2]'hk2).1 := hsite_inj _ _ hpeq
    have h1 := (hwf.2.2.1 _ (List.getElem_mem hk1)).1; have h2 := (hwf.2.2.1 _ (List.getElem_mem hk2)).1; clear * - hu hv h1 h2; omega
  · rw [hp1, hp2] at hij'
    have hd := (hball_eq _ _ (_, _) (0, 0) (hrad_k k1 hk1).2.1 (hrad_k k1 hk1).2.2 h0R h0R hij').2
    have hpeq : G.sites[(G.edges[k1]'hk1).1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk1); rw [hwf.1]; omega) =
                G.sites[(G.edges[k1]'hk1).2.1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk1); rw [hwf.1]; omega) :=
      Prod.ext (by have h := congrArg Prod.fst hd; dsimp only at h; clear * - h; omega)
               (by have h := congrArg Prod.snd hd; dsimp only at h; clear * - h; omega)
    have heq := hsite_inj _ _ hpeq; have hlt := (hwf.2.2.1 _ (List.getElem_mem hk1)).1; clear * - heq hlt; omega
  · rw [hp1, hp2] at hij'
    obtain ⟨hp, hd⟩ := hball_eq _ _ (_, _) (_, _) (hrad_k k1 hk1).2.1 (hrad_k k1 hk1).2.2 (hrad_k k2 hk2).1.1 (hrad_k k2 hk2).1.2 hij'
    have hv : (G.edges[k1]'hk1).2.1 = (G.edges[k2]'hk2).1 := hsite_inj _ _ hp
    have hpeq : G.sites[(G.edges[k1]'hk1).1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk1); rw [hwf.1]; omega) =
                G.sites[(G.edges[k2]'hk2).2.1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk2); rw [hwf.1]; omega) :=
      Prod.ext (by have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.fst hd; dsimp only at h1 h2; clear * - h1 h2; omega)
               (by have h1 := congrArg Prod.snd hp; have h2 := congrArg Prod.snd hd; dsimp only at h1 h2; clear * - h1 h2; omega)
    have hu : (G.edges[k1]'hk1).1 = (G.edges[k2]'hk2).2.1 := hsite_inj _ _ hpeq
    have h1 := (hwf.2.2.1 _ (List.getElem_mem hk1)).1; have h2 := (hwf.2.2.1 _ (List.getElem_mem hk2)).1; clear * - hu hv h1 h2; omega
  · rw [hp1, hp2] at hij'
    obtain ⟨hp, hd⟩ := hball_eq _ _ (_, _) (_, _) (hrad_k k1 hk1).2.1 (hrad_k k1 hk1).2.2 (hrad_k k2 hk2).2.1 (hrad_k k2 hk2).2.2 hij'
    have hv : (G.edges[k1]'hk1).2.1 = (G.edges[k2]'hk2).2.1 := hsite_inj _ _ hp
    have hpeq : G.sites[(G.edges[k1]'hk1).1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk1); rw [hwf.1]; omega) =
                G.sites[(G.edges[k2]'hk2).1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk2); rw [hwf.1]; omega) :=
      Prod.ext (by have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.fst hd; dsimp only at h1 h2; clear * - h1 h2; omega)
               (by have h1 := congrArg Prod.snd hp; have h2 := congrArg Prod.snd hd; dsimp only at h1 h2; clear * - h1 h2; omega)
    have hu : (G.edges[k1]'hk1).1 = (G.edges[k2]'hk2).1 := hsite_inj _ _ hpeq
    have hk := hedge_idx hk1 hk2 hu hv; exact Fin.ext (by clear * - hi1 hj2 hk; omega)

lemma edgeListMat_gridHeisInt (G : GridHeisInt) (hwf : G.WellFormed) :
    edgeListMat (G.toSignedHeisHam hwf).edges =
      (G.edges.map fun e => if h : e.1 < G.N ∧ e.2.1 < G.N then
        ((e.2.2 : ℝ) : ℂ) • heisenberg G.N ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ else 0).sum := by
  unfold GridHeisInt.toSignedHeisHam edgeListMat
  rw [List.map_map]; congr 1
  apply List.ext_getElem (by simp); intro i hi _
  have hi' : i < G.edges.length := by simpa using hi
  simp only [List.getElem_map, List.getElem_attach, Function.comp_apply]
  have h0 := hwf.2.2.1 (G.edges[i]'hi') (List.getElem_mem hi')
  rw [dif_pos ⟨by clear * - h0; omega, h0.2.1⟩]

lemma flatMap_triple_sum_eq {α : Type*} [AddCommMonoid α] (M : ℕ) (g1 g2 g3 : ℕ → α) :
    (((List.range M).flatMap fun k => [g1 k, g2 k, g3 k]).sum) =
      ∑ k : Fin M, (g1 k.val + g2 k.val + g3 k.val) := by
  have hgen : ∀ l : List ℕ, (l.flatMap fun k => [g1 k, g2 k, g3 k]).sum =
      (l.map fun k => g1 k + g2 k + g3 k).sum := fun l => by
    induction l with
    | nil => simp
    | cons k tl ih => simp only [List.flatMap_cons, List.sum_append, List.sum_cons, List.sum_nil, add_zero, ih, List.map_cons, add_assoc]
  rw [hgen, ← List.sum_ofFn]
  congr 1; apply List.ext_getElem (by simp); intro k hk _; simp

lemma starSplitStruct_edges_mat (R : ℕ) (G : GridHeisInt) (hwf : G.WellFormed)
    (hwf_g' : (starSplitStruct R G).toGridHeisInt.WellFormed) :
    let G' := starSplitStruct R G
    let M := G.edges.length
    let s0 := dimerS0 M (dimerW G.constShift G.edges)
    edgeListMat (G'.toGridHeisInt.toSignedHeisHam hwf_g').edges =
      ∑ k : Fin M,
        ((((((4 * s0 : ℕ) : ℤ) * (G.edges[k.val].2.2) : ℤ) : ℝ) : ℂ) •
            heisenberg (G.N + 2 * M) ⟨(G.edges[k.val]).1, by have := hwf.2.2.1 _ (List.getElem_mem k.isLt); omega⟩ (dimerA G.N M k) +
         ((((4 * s0 : ℕ) : ℤ) : ℝ) : ℂ) •
            heisenberg (G.N + 2 * M) ⟨(G.edges[k.val]).2.1, by have := hwf.2.2.1 _ (List.getElem_mem k.isLt); omega⟩ (dimerB G.N M k) +
         ((((2 * s0 * s0 : ℕ) : ℤ) : ℝ) : ℂ) •
            heisenberg (G.N + 2 * M) (dimerA G.N M k) (dimerB G.N M k)) := by
  intro G' M s0
  rw [edgeListMat_gridHeisInt G'.toGridHeisInt hwf_g']
  let term : (ℕ × ℕ × ℤ) → Matrix (Fin (2 ^ (G.N + 2 * M))) (Fin (2 ^ (G.N + 2 * M))) ℂ :=
    fun e => if h : e.1 < G.N + 2 * M ∧ e.2.1 < G.N + 2 * M then
      ((e.2.2 : ℝ) : ℂ) • heisenberg (G.N + 2 * M) ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ else 0
  have hmap_fm : (G'.toGridHeisInt.edges.map term).sum =
      ((List.range M).flatMap fun k =>
        let e := G.edges[k]?.getD (0, 0, 0)
        [term (e.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * e.2.2),
         term (e.2.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)),
         term (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))]).sum := by
    change (((List.range M).flatMap fun k =>
      let e := G.edges[k]?.getD (0, 0, 0)
      [(e.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * e.2.2),
       (e.2.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)),
       (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))]).map term).sum = _
    rw [List.map_flatMap]; rfl
  change (G'.toGridHeisInt.edges.map term).sum = _
  rw [hmap_fm, flatMap_triple_sum_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hkM := k.isLt
  have h0 := hwf.2.2.1 (G.edges[k.val]'hkM) (List.getElem_mem hkM)
  have hget : G.edges[k.val]?.getD (0, 0, 0) = G.edges[k.val]'hkM := by rw [List.getElem?_eq_getElem hkM]; rfl
  dsimp only [term]
  rw [hget]
  have h1 : (G.edges[k.val]'hkM).1 < G.N + 2 * M ∧ G.N + 2 * k.val < G.N + 2 * M := ⟨by clear * - h0; omega, by clear * - hkM; omega⟩
  have h2 : (G.edges[k.val]'hkM).2.1 < G.N + 2 * M ∧ G.N + 2 * k.val + 1 < G.N + 2 * M := ⟨by clear * - h0; omega, by clear * - hkM; omega⟩
  have h3 : G.N + 2 * k.val < G.N + 2 * M ∧ G.N + 2 * k.val + 1 < G.N + 2 * M := ⟨by clear * - hkM; omega, by clear * - hkM; omega⟩
  rw [dif_pos h1, dif_pos h2, dif_pos h3]
  rfl

set_option maxHeartbeats 1600000 in
lemma starSplitStruct_spectral (R : ℕ) (G : GridHeisInt) (hwf : G.WellFormed)
    (hgap : G.alpha + 4 ≤ G.beta)
    (hwf_g' : (starSplitStruct R G).toGridHeisInt.WellFormed) :
    let G' := starSplitStruct R G
    (groundEnergy (G.toSignedHeisHam hwf).toMatrix ≤ (G.alpha : ℝ) →
      groundEnergy (G'.toGridHeisInt.toSignedHeisHam hwf_g').toMatrix ≤ (G'.alpha : ℝ)) ∧
    ((G.beta : ℝ) ≤ groundEnergy (G.toSignedHeisHam hwf).toMatrix →
      (G'.beta : ℝ) ≤ groundEnergy (G'.toGridHeisInt.toSignedHeisHam hwf_g').toMatrix) := by
  intro G'
  set M := G.edges.length
  set W := dimerW G.constShift G.edges
  set s0 := dimerS0 M W
  have hW1 : 1 ≤ W := by dsimp only [W, dimerW]; omega
  let H_keep : SignedHeisHam G.N := ⟨4 * (G.constShift : ℝ), []⟩
  let gs : Fin M → DimerGadget G.N := fun k =>
    let e := G.edges[k.val]
    have h0 := hwf.2.2.1 e (List.getElem_mem k.isLt)
    DimerGadget.posSub ⟨e.1, by omega⟩ ⟨e.2.1, h0.2.1⟩ (Fin.ne_of_lt h0.1) ((2 * e.2.2 : ℤ) : ℝ) (2 : ℝ)
  set Λ_nat := 100 * (M + 1) * W * W + 1
  have hsum_w_le : (G.edges.map fun e => e.2.2.natAbs).sum ≤ W := by dsimp only [W, dimerW]; omega
  have hnatAbs_cast : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := fun z => by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hsum_wR : ∑ k : Fin M, |(G.edges[k.val].2.2 : ℝ)| ≤ (W : ℝ) := by
    have h1 : ∑ k : Fin M, |(G.edges[k.val].2.2 : ℝ)| = (((G.edges.map fun e => e.2.2.natAbs).sum : ℕ) : ℝ) := by
      rw [← List.sum_ofFn]; push_cast
      congr 1; apply List.ext_getElem (by simp [M]); intro i hi _
      simp only [List.getElem_ofFn, List.getElem_map]; exact (hnatAbs_cast _).symm
    rw [h1]; exact_mod_cast hsum_w_le
  have hVm_le : (parallelDimerVmHam gs).totNorm ≤ 100 * ((M + 1 : ℕ) : ℝ) * (W : ℝ) ^ 2 := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerVmHam
    simp only [abs_zero, zero_add, List.map_flatMap]
    have hfm : ∀ l : List (Fin M),
        ((l.flatMap fun k => ((gs k).vmEdges k).map fun e => 3 * |e.w|).sum) =
        (l.map fun k => 6 * |(G.edges[k.val].2.2 : ℝ)| + 6).sum := by
      intro l; induction l with
      | nil => simp
      | cons k tl ih =>
        rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
        simp only [gs, DimerGadget.vmEdges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Int.cast_mul, Int.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
    have hmap_ofFn : ((List.finRange M).map fun k => 6 * |(G.edges[k.val].2.2 : ℝ)| + 6) =
        List.ofFn fun k : Fin M => 6 * |(G.edges[k.val].2.2 : ℝ)| + 6 := by
      apply List.ext_getElem (by simp); intro i hi _; simp
    rw [hfm (List.finRange M), hmap_ofFn, List.sum_ofFn, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hWR : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
    have hMR : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hW2 : (W : ℝ) ≤ (W : ℝ) ^ 2 := by nlinarith
    have h1W2 : (1 : ℝ) ≤ (W : ℝ) ^ 2 := by nlinarith
    have hsum_wR' : ∑ i : Fin M, |(G.edges[i.val].2.2 : ℝ)| ≤ (W : ℝ) := hsum_wR
    push_cast; nlinarith
  have hVe_le : (parallelDimerVeHam H_keep gs).totNorm ≤ 100 * ((M + 1 : ℕ) : ℝ) * (W : ℝ) ^ 2 := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerVeHam H_keep
    have hve_nil : ((List.finRange M).flatMap fun k => (gs k).veEdges) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro k _; rfl
    dsimp only; rw [hve_nil, List.nil_append, List.map_nil, List.map_nil, List.sum_nil, add_zero]
    have hself_eq : ∑ k : Fin M, (gs k).selfShift =
        ∑ k : Fin M, (6 * |(G.edges[k.val].2.2 : ℝ)| ^ 2 + 6) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [gs, DimerGadget.selfShift, Int.cast_mul, Int.cast_ofNat, sq_abs]; ring
    have hself_nn : 0 ≤ ∑ k : Fin M, (gs k).selfShift := by
      rw [hself_eq]; exact Finset.sum_nonneg fun k _ => by positivity
    have hsq_sum : ∑ k : Fin M, |(G.edges[k.val].2.2 : ℝ)| ^ 2 ≤ (W : ℝ) ^ 2 := by
      have h1 := list_sum_sq_le_sq_sum (G.edges.map fun e => e.2.2.natAbs)
      rw [List.map_map] at h1
      have h2 : ∑ k : Fin M, |(G.edges[k.val].2.2 : ℝ)| ^ 2 =
          (((G.edges.map fun e => e.2.2.natAbs * e.2.2.natAbs).sum : ℕ) : ℝ) := by
        rw [← List.sum_ofFn]; push_cast
        congr 1; apply List.ext_getElem (by simp [M]); intro i hi _
        simp only [List.getElem_ofFn, List.getElem_map, Nat.cast_mul, sq, hnatAbs_cast]
      rw [h2]
      have h3 : (G.edges.map fun e => e.2.2.natAbs * e.2.2.natAbs).sum ≤ W * W :=
        le_trans h1 (Nat.mul_le_mul hsum_w_le hsum_w_le)
      have h3R : (((G.edges.map fun e => e.2.2.natAbs * e.2.2.natAbs).sum : ℕ) : ℝ) ≤ (W : ℝ) * (W : ℝ) := by exact_mod_cast h3
      linarith [sq (W : ℝ)]
    have hcsR : |(G.constShift : ℝ)| ≤ (W : ℝ) := by
      rw [← hnatAbs_cast]; exact_mod_cast (show G.constShift.natAbs ≤ W by dsimp only [W, dimerW]; omega)
    have habs := abs_add_le (4 * (G.constShift : ℝ)) (∑ k : Fin M, (gs k).selfShift)
    rw [abs_of_nonneg hself_nn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), hself_eq,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at habs
    have hWR : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
    have hMR : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hW2 : (W : ℝ) ≤ (W : ℝ) ^ 2 := by nlinarith
    have h1W2 : (1 : ℝ) ≤ (W : ℝ) ^ 2 := by nlinarith
    have hsq_sum' : ∑ i : Fin M, |(G.edges[i.val].2.2 : ℝ)| ^ 2 ≤ (W : ℝ) ^ 2 := hsq_sum
    have hgoal : |4 * (G.constShift : ℝ) + ∑ k : Fin M, (gs k).selfShift| ≤
        4 * |(G.constShift : ℝ)| + (6 * ∑ i : Fin M, |(G.edges[i.val].2.2 : ℝ)| ^ 2 + (M : ℝ) * 6) := by
      simpa only [hself_eq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using habs
    push_cast; nlinarith
  have hTgt_le : (parallelDimerTargetHam H_keep gs).totNorm ≤ 100 * ((M + 1 : ℕ) : ℝ) * (W : ℝ) ^ 2 := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerTargetHam H_keep
    dsimp only; rw [List.nil_append, List.map_flatMap]
    have hfm : ∀ l : List (Fin M),
        ((l.flatMap fun k => (gs k).targetEdges.map fun e => 3 * |e.w|).sum) =
        (l.map fun k => 12 * |(G.edges[k.val].2.2 : ℝ)|).sum := by
      intro l; induction l with
      | nil => simp
      | cons k tl ih =>
        rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
        simp only [gs, DimerGadget.targetEdges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Int.cast_mul, Int.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
    rw [hfm (List.finRange M)]
    have hmap_sum : ((List.finRange M).map fun k => 12 * |(G.edges[k.val].2.2 : ℝ)|).sum =
        12 * ∑ k : Fin M, |(G.edges[k.val].2.2 : ℝ)| := by
      rw [Finset.mul_sum, ← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp); intro i hi _; simp
    rw [hmap_sum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hcsR : |(G.constShift : ℝ)| ≤ (W : ℝ) := by
      rw [← hnatAbs_cast]; exact_mod_cast (show G.constShift.natAbs ≤ W by dsimp only [W, dimerW]; omega)
    have hWR : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
    have hMR : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    push_cast; nlinarith
  have hΛ_bound : max (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm)
      (parallelDimerTargetHam H_keep gs).totNorm + 1 ≤ (Λ_nat : ℝ) := by
    have h1 := max_le (max_le hVm_le hVe_le) hTgt_le
    have heq : 100 * ((M + 1 : ℕ) : ℝ) * (W : ℝ) ^ 2 + 1 = (Λ_nat : ℝ) := by
      dsimp only [Λ_nat]; push_cast; ring
    linarith
  have hbdl := parallel_dimer_bdl_simulation_of_le H_keep gs hΛ_bound (dimerS0_ge_bound M W).2.2
  have htgt_mat : (parallelDimerTargetHam H_keep gs).toMatrix = (4 : ℂ) • (G.toSignedHeisHam hwf).toMatrix := by
    have h4 := (signedHeisHam_smul4_groundEnergy (G.toSignedHeisHam hwf)).1
    rw [← h4]
    unfold parallelDimerTargetHam H_keep SignedHeisHam.toMatrix GridHeisInt.toSignedHeisHam
    dsimp only; rw [List.nil_append]
    congr 1
    change edgeListMat _ = edgeListMat _
    rw [edgeListMat_flatMap_finRange]
    have h1 : ∀ k : Fin M, edgeListMat (gs k).targetEdges =
        ((4 * ((G.edges[k.val].2.2 : ℤ) : ℝ) : ℝ) : ℂ) •
          heisenberg G.N ⟨G.edges[k.val].1, by have := hwf.2.2.1 _ (List.getElem_mem k.isLt); omega⟩
                         ⟨G.edges[k.val].2.1, (hwf.2.2.1 _ (List.getElem_mem k.isLt)).2.1⟩ := fun k => by
      simp only [gs, DimerGadget.targetEdges, edgeListMat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      congr 1; push_cast; ring
    simp_rw [h1]
    dsimp only [edgeListMat]
    rw [List.map_map, ← List.sum_ofFn]; congr 1
    apply List.ext_getElem (by simp [M]); intro i hi _
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_attach, Function.comp_apply]
  have hsim_mat : (G'.toGridHeisInt.toSignedHeisHam hwf_g').toMatrix =
      (parallelDimerSimHam H_keep gs (((2 * s0 : ℕ) : ℝ) ^ 2)).toMatrix := by
    have hconst_eq : (G'.constShift : ℝ) =
        (((2 * s0 : ℕ) : ℝ) ^ 2) * (dimerH0Ham G.N M).const + (parallelDimerVeHam H_keep gs).const := by
      dsimp only [G', starSplitStruct, dimerH0Ham, parallelDimerVeHam, H_keep]
      have hself : (((G.edges.map fun e : ℕ × ℕ × ℤ => (6 * (e.2.2 * e.2.2 + 1) : ℤ)).sum : ℤ) : ℝ) = ∑ k : Fin M, (gs k).selfShift := by
        rw [← List.sum_ofFn]; push_cast
        rw [List.map_map]; congr 1
        apply List.ext_getElem (by simp [M]); intro i hi _
        simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply, gs, DimerGadget.selfShift]
        push_cast; ring
      rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_natCast, hself]
      change 4 * (G.constShift : ℝ) + ((6 * M * s0 * s0 : ℕ) : ℝ) + ∑ k : Fin M, (gs k).selfShift = _
      push_cast; ring
    have hsqrt_eq : Real.sqrt (((2 * s0 : ℕ) : ℝ) ^ 2) = ((2 * s0 : ℕ) : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
    have hedge_eq : edgeListMat (G'.toGridHeisInt.toSignedHeisHam hwf_g').edges =
        edgeListMat (parallelDimerSimHam H_keep gs (((2 * s0 : ℕ) : ℝ) ^ 2)).edges := by
      have hve_nil : (parallelDimerVeHam H_keep gs).edges = [] := by
        unfold parallelDimerVeHam H_keep
        have : ((List.finRange M).flatMap fun k => (gs k).veEdges) = [] := by
          rw [List.flatMap_eq_nil_iff]; intro k _; rfl
        simp [this]
      dsimp only [parallelDimerSimHam]; rw [hve_nil, List.append_nil, edgeListMat_append]
      have hH0_mat : edgeListMat ((dimerH0Ham G.N M).edges.map fun e => { e with w := (((2 * s0 : ℕ) : ℝ) ^ 2) * e.w }) =
          ∑ k : Fin M, ((((2 * s0 * s0 : ℕ) : ℤ) : ℝ) : ℂ) • heisenberg (G.N + 2 * M) (dimerA G.N M k) (dimerB G.N M k) := by
        dsimp only [dimerH0Ham, edgeListMat]; rw [List.map_map, List.map_map, ← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp); intro i hi _
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_finRange, Function.comp_apply]
        congr 1; push_cast; ring
      have hVm_mat : edgeListMat ((parallelDimerVmHam gs).edges.map fun e => { e with w := Real.sqrt (((2 * s0 : ℕ) : ℝ) ^ 2) * e.w }) =
          ∑ k : Fin M, (((((4 * s0 : ℕ) : ℤ) * (G.edges[k.val].2.2) : ℤ) : ℝ) : ℂ) •
              heisenberg (G.N + 2 * M) ⟨(G.edges[k.val]).1, by have := hwf.2.2.1 _ (List.getElem_mem k.isLt); omega⟩ (dimerA G.N M k) +
            ∑ k : Fin M, ((((4 * s0 : ℕ) : ℤ) : ℝ) : ℂ) •
              heisenberg (G.N + 2 * M) ⟨(G.edges[k.val]).2.1, by have := hwf.2.2.1 _ (List.getElem_mem k.isLt); omega⟩ (dimerB G.N M k) := by
        dsimp only [parallelDimerVmHam]
        rw [List.map_flatMap, edgeListMat_flatMap_finRange, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [gs, DimerGadget.vmEdges, edgeListMat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hsqrt_eq]
        congr 1
        · congr 1; push_cast; ring
        · congr 1; push_cast; ring
      rw [hH0_mat, hVm_mat, starSplitStruct_edges_mat R G hwf hwf_g', Finset.sum_add_distrib, Finset.sum_add_distrib]; abel
    unfold SignedHeisHam.toMatrix
    change ((G'.constShift : ℝ) : ℂ) • 1 + edgeListMat _ = _
    rw [hconst_eq, hedge_eq]; rfl
  rw [← hsim_mat, htgt_mat, (signedHeisHam_smul4_groundEnergy (G.toSignedHeisHam hwf)).1.symm,
      (signedHeisHam_smul4_groundEnergy (G.toSignedHeisHam hwf)).2] at hbdl
  have hgp := gap4_step hgap hbdl
  exact ⟨hgp.2.1, hgp.2.2⟩

/-- **Complete Specification of Stage 7A (`starSplitStruct` / `starSplitFlat`)**! -/
theorem starSplitStruct_spec (R : ℕ) (G : GridHeisInt) (hwf : G.WellFormed)
    (hrad : ∀ e (he : e ∈ G.edges),
      |(G.sites[e.1]'(by have := hwf.2.2.1 e he; rw [hwf.1]; omega)).1 -
        (G.sites[e.2.1]'(by have := hwf.2.2.1 e he; rw [hwf.1]; omega)).1| ≤ (R : ℤ) ∧
      |(G.sites[e.1]'(by have := hwf.2.2.1 e he; rw [hwf.1]; omega)).2 -
        (G.sites[e.2.1]'(by have := hwf.2.2.1 e he; rw [hwf.1]; omega)).2| ≤ (R : ℤ))
    (hgap : G.alpha + 4 ≤ G.beta) :
    let G' := starSplitStruct R G
    starSplitFlat R (gridHeisIntToNatList G) = starGridIntToNatList G' ∧
    G'.StarInv ((2 * R + 5) * R) ∧
    G'.N = G.N + 2 * G.edges.length ∧
    G'.edges.length = 3 * G.edges.length ∧
    (∀ q < G'.nHub, G'.deg q ≤ (2 * R + 1) ^ 2) ∧
    dimerW G'.constShift G'.edges ≤ 10 ^ 20 * ((G.edges.length + 1) * dimerW G.constShift G.edges) ^ 20 ∧
    G'.alpha.natAbs ≤ 4 * G.alpha.natAbs + 1 ∧
    G'.beta.natAbs ≤ 4 * G.beta.natAbs + 1 ∧
    ∀ hwf' : G'.toGridHeisInt.WellFormed,
      (QMC.Reduction.groundEnergy (G.toSignedHeisHam hwf).toMatrix ≤ (G.alpha : ℝ) →
        QMC.Reduction.groundEnergy (G'.toGridHeisInt.toSignedHeisHam hwf').toMatrix ≤ (G'.alpha : ℝ)) ∧
      ((G.beta : ℝ) ≤ QMC.Reduction.groundEnergy (G.toSignedHeisHam hwf).toMatrix →
        (G'.beta : ℝ) ≤ QMC.Reduction.groundEnergy (G'.toGridHeisInt.toSignedHeisHam hwf').toMatrix) := by
  intro G'
  have hflat : starSplitFlat R (gridHeisIntToNatList G) = starGridIntToNatList G' := by
    unfold starSplitFlat; rw [natListToGridHeisInt?_enc G hwf]
  set S : ℕ := 2 * R + 5
  set M : ℕ := G.edges.length
  set W : ℕ := dimerW G.constShift G.edges
  set s0 : ℕ := dimerS0 M W
  have hs0_ge : 400 ≤ s0 := (dimerS0_ge_bound M W).2.1
  have hW1 : 1 ≤ W := by dsimp only [W, dimerW]; omega
  -- 1. Site & edge lengths
  have hs_len : G'.sites.length = G.N + 2 * M := by
    have h1 : (G.edges.flatMap fun e =>
        let pu := G.sites[e.1]?.getD (0, 0); let pv := G.sites[e.2.1]?.getD (0, 0)
        [(((S - 1 : ℕ) : ℤ) * pu.1 + pv.1, ((S - 1 : ℕ) : ℤ) * pu.2 + pv.2),
         (((S - 1 : ℕ) : ℤ) * pv.1 + pu.1, ((S - 1 : ℕ) : ℤ) * pv.2 + pu.2)]).length = 2 * M := by
      have hgen : ∀ l : List (ℕ × ℕ × ℤ),
          (l.flatMap fun e =>
            let pu := G.sites[e.1]?.getD (0, 0); let pv := G.sites[e.2.1]?.getD (0, 0)
            [(((S - 1 : ℕ) : ℤ) * pu.1 + pv.1, ((S - 1 : ℕ) : ℤ) * pu.2 + pv.2),
             (((S - 1 : ℕ) : ℤ) * pv.1 + pu.1, ((S - 1 : ℕ) : ℤ) * pv.2 + pu.2)]).length = 2 * l.length := by
        intro l; induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
      exact hgen G.edges
    dsimp only [G', starSplitStruct]; rw [List.length_append, List.length_map, hwf.1, h1]
  have he_len : G'.edges.length = 3 * M := by
    have hgen : ∀ l : List ℕ, (l.flatMap fun k =>
        let e := G.edges[k]?.getD (0, 0, 0)
        [(e.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * e.2.2),
         (e.2.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)),
         (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))]).length = 3 * l.length := by
      intro l; induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    dsimp only [G', starSplitStruct]; rw [hgen, List.length_range]
  -- 2. Explicit site lookup `G'.sites[i]`
  have hsite_orig : ∀ (q : ℕ) (hq : q < G.N),
      G'.sites[q]'(by rw [hs_len]; omega) = ((S : ℤ) * (G.sites[q]'(by rw [hwf.1]; exact hq)).1,
        (S : ℤ) * (G.sites[q]'(by rw [hwf.1]; exact hq)).2) := fun q hq => by
    dsimp only [G', starSplitStruct]
    rw [List.getElem_append_left (by simp [hwf.1]; exact hq), List.getElem_map]
  have hsite_AB : ∀ (k : ℕ) (hk : k < M),
      let e := G.edges[k]'hk
      let pu := G.sites[e.1]'(by have := hwf.2.2.1 e (List.getElem_mem hk); rw [hwf.1]; omega)
      let pv := G.sites[e.2.1]'(by have := hwf.2.2.1 e (List.getElem_mem hk); rw [hwf.1]; omega)
      G'.sites[G.N + 2 * k]'(by rw [hs_len]; omega) =
        ((S : ℤ) * pu.1 + (pv.1 - pu.1), (S : ℤ) * pu.2 + (pv.2 - pu.2)) ∧
      G'.sites[G.N + 2 * k + 1]'(by rw [hs_len]; omega) =
        ((S : ℤ) * pv.1 + (pu.1 - pv.1), (S : ℤ) * pv.2 + (pu.2 - pv.2)) := by
    let pairFn : (ℕ × ℕ × ℤ) → List Point := fun e =>
      let pu := G.sites[e.1]?.getD (0, 0); let pv := G.sites[e.2.1]?.getD (0, 0)
      [(((S - 1 : ℕ) : ℤ) * pu.1 + pv.1, ((S - 1 : ℕ) : ℤ) * pu.2 + pv.2),
       (((S - 1 : ℕ) : ℤ) * pv.1 + pu.1, ((S - 1 : ℕ) : ℤ) * pv.2 + pu.2)]
    have hgen : ∀ (l : List (ℕ × ℕ × ℤ)) (k : ℕ) (hk : k < l.length),
        (l.flatMap pairFn)[2 * k]? =
          some (let e := l[k]'hk; let pu := G.sites[e.1]?.getD (0, 0); let pv := G.sites[e.2.1]?.getD (0, 0)
            (((S - 1 : ℕ) : ℤ) * pu.1 + pv.1, ((S - 1 : ℕ) : ℤ) * pu.2 + pv.2)) ∧
        (l.flatMap pairFn)[2 * k + 1]? =
          some (let e := l[k]'hk; let pu := G.sites[e.1]?.getD (0, 0); let pv := G.sites[e.2.1]?.getD (0, 0)
            (((S - 1 : ℕ) : ℤ) * pv.1 + pu.1, ((S - 1 : ℕ) : ℤ) * pv.2 + pu.2)) := by
      intro l; induction l with
      | nil => intro k hk; simp at hk
      | cons a tl ih =>
        intro k hk; cases k with
        | zero => simp [List.flatMap_cons, pairFn]
        | succ k' =>
          have h1 : 2 * (k' + 1) = (2 * k') + 2 := by omega
          have h2 : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
          rw [h2, h1]
          simpa only [List.flatMap_cons, pairFn, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem_cons_succ] using
            ih k' (by simpa using hk)
    intro k hk
    have ⟨hA, hB⟩ := hgen G.edges k hk
    have he_wf := hwf.2.2.1 (G.edges[k]'hk) (List.getElem_mem hk)
    have hpu : G.sites[(G.edges[k]'hk).1]?.getD (0, 0) = G.sites[(G.edges[k]'hk).1]'(by rw [hwf.1]; omega) := by
      rw [List.getElem?_eq_getElem (by rw [hwf.1]; omega)]; rfl
    have hpv : G.sites[(G.edges[k]'hk).2.1]?.getD (0, 0) = G.sites[(G.edges[k]'hk).2.1]'(by rw [hwf.1]; omega) := by
      rw [List.getElem?_eq_getElem (by rw [hwf.1]; omega)]; rfl
    have hS1 : ((S - 1 : ℕ) : ℤ) = (S : ℤ) - 1 := by dsimp only [S]; omega
    have hlen_f : (G.edges.flatMap pairFn).length = 2 * M := by
      have h1 := hs_len; dsimp only [G', starSplitStruct] at h1; rw [List.length_append, List.length_map, hwf.1] at h1; exact Nat.add_left_cancel h1
    constructor
    · dsimp only [G', starSplitStruct]
      rw [List.getElem_append_right (by simp [hwf.1])]
      have hget := Option.some.inj ((List.getElem?_eq_getElem (by omega : 2 * k < (G.edges.flatMap pairFn).length)).symm.trans hA)
      have hidx : G.N + 2 * k - (G.sites.map fun p => ((S : ℤ) * p.1, (S : ℤ) * p.2)).length = 2 * k := by simp [hwf.1]
      change (G.edges.flatMap pairFn)[G.N + 2 * k - (G.sites.map fun p => ((S : ℤ) * p.1, (S : ℤ) * p.2)).length]'(by omega) = _
      simp only [hidx]
      rw [hget]; dsimp only; rw [hpu, hpv, hS1]; ext <;> ring
    · dsimp only [G', starSplitStruct]
      rw [List.getElem_append_right (by simp [hwf.1]; omega)]
      have hget := Option.some.inj ((List.getElem?_eq_getElem (by omega : 2 * k + 1 < (G.edges.flatMap pairFn).length)).symm.trans hB)
      have hidx : G.N + 2 * k + 1 - (G.sites.map fun p => ((S : ℤ) * p.1, (S : ℤ) * p.2)).length = 2 * k + 1 := by simp [hwf.1]; omega
      change (G.edges.flatMap pairFn)[G.N + 2 * k + 1 - (G.sites.map fun p => ((S : ℤ) * p.1, (S : ℤ) * p.2)).length]'(by omega) = _
      simp only [hidx]
      rw [hget]; dsimp only; rw [hpu, hpv, hS1]; ext <;> ring
  -- 3. `G'.sites.Nodup` via ball separation `(S * p + d)` for `|d| ≤ R`, `S = 2 * R + 5`!
  have hsites_nd : G'.sites.Nodup :=
    starSplit_sites_nodup R G hwf hrad G'.sites hs_len hsite_orig hsite_AB
  -- 4. Edge membership, `WellFormed`, and `StarInv`
  have hmem_e : ∀ e ∈ G'.edges,
      ∃ (k : ℕ) (hk : k < M),
        let e0 := G.edges[k]'hk
        e = (e0.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * e0.2.2) ∨
        e = (e0.2.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)) ∨
        e = (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ)) := by
    intro e he
    dsimp only [G', starSplitStruct] at he
    rcases List.mem_flatMap.mp he with ⟨k, hk, hek⟩
    have hkM : k < M := List.mem_range.mp hk
    have hget : G.edges[k]?.getD (0, 0, 0) = G.edges[k]'hkM := by rw [List.getElem?_eq_getElem hkM]; rfl
    rw [hget] at hek
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hek
    exact ⟨k, hkM, hek⟩
  have hedge_valid : ∀ e ∈ G'.edges, e.1 < e.2.1 ∧ e.2.1 < G'.N ∧ e.2.2 ≠ 0 := by
    intro e he
    rcases hmem_e e he with ⟨k, hk, rfl | rfl | rfl⟩
    · have h0 := hwf.2.2.1 (G.edges[k]'hk) (List.getElem_mem hk)
      refine ⟨by dsimp only; clear * - h0; omega, by change G.N + 2 * k < G.N + 2 * M; clear * - hk; omega,
        mul_ne_zero (Int.natCast_ne_zero.mpr (by clear * - hs0_ge; omega)) h0.2.2⟩
    · have h0 := hwf.2.2.1 (G.edges[k]'hk) (List.getElem_mem hk)
      refine ⟨by dsimp only; clear * - h0; omega, by change G.N + 2 * k + 1 < G.N + 2 * M; clear * - hk; omega,
        Int.natCast_ne_zero.mpr (by clear * - hs0_ge; omega)⟩
    · refine ⟨by dsimp only; clear * -; omega, by change G.N + 2 * k + 1 < G.N + 2 * M; clear * - hk; omega,
        Int.natCast_ne_zero.mpr (by
          have h1 := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (by clear * - hs0_ge; omega : 0 < s0)) (by clear * - hs0_ge; omega : 0 < s0)
          clear * - h1; omega)⟩
  have hedge_nd : (G'.edges.map fun e => (e.1, e.2.1)).Nodup := by
    dsimp only [G', starSplitStruct]; rw [List.map_flatMap]
    have hgen : ∀ l : List ℕ, l.Nodup → (∀ k ∈ l, k < M) →
        (l.flatMap fun k =>
          let e := G.edges[k]?.getD (0, 0, 0)
          [(e.1, G.N + 2 * k), (e.2.1, G.N + 2 * k + 1), (G.N + 2 * k, G.N + 2 * k + 1)]).Nodup := by
      intro l hl hlt; induction l with
      | nil => simp
      | cons k tl ih =>
        rcases List.nodup_cons.mp hl with ⟨hk, htl⟩
        have hkM : k < M := hlt k (List.mem_cons_self ..)
        have hget : G.edges[k]?.getD (0, 0, 0) = G.edges[k]'hkM := by rw [List.getElem?_eq_getElem hkM]; rfl
        have h0 := hwf.2.2.1 (G.edges[k]'hkM) (List.getElem_mem hkM)
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
        have hdisj : ∀ p : ℕ × ℕ, (p.2 = G.N + 2 * k ∨ p.2 = G.N + 2 * k + 1) →
            p ∉ tl.flatMap (fun k' =>
              let e := G.edges[k']?.getD (0, 0, 0)
              [(e.1, G.N + 2 * k'), (e.2.1, G.N + 2 * k' + 1), (G.N + 2 * k', G.N + 2 * k' + 1)]) := by
          intro p hp hm
          rcases List.mem_flatMap.mp hm with ⟨k', hk', hp'⟩
          have hne : k ≠ k' := fun h => hk (h ▸ hk')
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
          rcases hp' with rfl | rfl | rfl <;> rcases hp with h | h <;> dsimp only at h <;> omega
        refine ⟨?_, ?_, ?_, ih htl (fun x hx => hlt x (List.mem_cons_of_mem _ hx))⟩
        · intro hm; rcases List.mem_cons.mp hm with h1 | hm
          · have := congrArg Prod.snd h1; dsimp only at this; omega
          · rcases List.mem_cons.mp hm with h2 | hm
            · have := congrArg Prod.snd h2; dsimp only at this; omega
            · exact hdisj _ (Or.inl rfl) hm
        · intro hm; rcases List.mem_cons.mp hm with h1 | hm
          · have := congrArg Prod.fst h1; dsimp only at this; rw [hget] at this; omega
          · exact hdisj _ (Or.inr rfl) hm
        · exact hdisj _ (Or.inr rfl)
    exact hgen (List.range M) List.nodup_range (fun k hk => List.mem_range.mp hk)
  have hwf' : G'.WellFormed := ⟨⟨hs_len, hsites_nd, hedge_valid, hedge_nd⟩, by dsimp only [G', starSplitStruct]; omega⟩
  have hrad' : ∀ e (he : e ∈ G'.edges),
      |(G'.sites[e.1]'(by have h0 : e.1 < e.2.1 ∧ e.2.1 < G'.N ∧ e.2.2 ≠ 0 := hwf'.1.2.2.1 e he; have hs : G'.sites.length = G'.N := hwf'.1.1; clear * - h0 hs; omega)).1 -
        (G'.sites[e.2.1]'(by have h0 : e.1 < e.2.1 ∧ e.2.1 < G'.N ∧ e.2.2 ≠ 0 := hwf'.1.2.2.1 e he; have hs : G'.sites.length = G'.N := hwf'.1.1; clear * - h0 hs; omega)).1| ≤ (((2 * R + 5) * R : ℕ) : ℤ) ∧
      |(G'.sites[e.1]'(by have h0 : e.1 < e.2.1 ∧ e.2.1 < G'.N ∧ e.2.2 ≠ 0 := hwf'.1.2.2.1 e he; have hs : G'.sites.length = G'.N := hwf'.1.1; clear * - h0 hs; omega)).2 -
        (G'.sites[e.2.1]'(by have h0 : e.1 < e.2.1 ∧ e.2.1 < G'.N ∧ e.2.2 ≠ 0 := hwf'.1.2.2.1 e he; have hs : G'.sites.length = G'.N := hwf'.1.1; clear * - h0 hs; omega)).2| ≤ (((2 * R + 5) * R : ℕ) : ℤ) := by
    intro e he
    rcases hmem_e e he with ⟨k, hk, rfl | rfl | rfl⟩
    · have h0 := hwf.2.2.1 (G.edges[k]'hk) (List.getElem_mem hk)
      have hr := hrad (G.edges[k]'hk) (List.getElem_mem hk)
      rw [hsite_orig _ (by omega), (hsite_AB k hk).1]; dsimp only
      have hx : (S : ℤ) * (G.sites[(G.edges[k]'hk).1]'(by rw [hwf.1]; omega)).1 -
          ((S : ℤ) * (G.sites[(G.edges[k]'hk).1]'(by rw [hwf.1]; omega)).1 +
           ((G.sites[(G.edges[k]'hk).2.1]'(by rw [hwf.1]; omega)).1 - (G.sites[(G.edges[k]'hk).1]'(by rw [hwf.1]; omega)).1)) =
          (G.sites[(G.edges[k]'hk).1]'(by rw [hwf.1]; omega)).1 - (G.sites[(G.edges[k]'hk).2.1]'(by rw [hwf.1]; omega)).1 := by ring
      have hy : (S : ℤ) * (G.sites[(G.edges[k]'hk).1]'(by rw [hwf.1]; omega)).2 -
          ((S : ℤ) * (G.sites[(G.edges[k]'hk).1]'(by rw [hwf.1]; omega)).2 +
           ((G.sites[(G.edges[k]'hk).2.1]'(by rw [hwf.1]; omega)).2 - (G.sites[(G.edges[k]'hk).1]'(by rw [hwf.1]; omega)).2)) =
          (G.sites[(G.edges[k]'hk).1]'(by rw [hwf.1]; omega)).2 - (G.sites[(G.edges[k]'hk).2.1]'(by rw [hwf.1]; omega)).2 := by ring
      rw [hx, hy]
      have hR_le : (R : ℤ) ≤ (((2 * R + 5) * R : ℕ) : ℤ) := by push_cast; nlinarith
      exact ⟨le_trans hr.1 hR_le, le_trans hr.2 hR_le⟩
    · have h0 := hwf.2.2.1 (G.edges[k]'hk) (List.getElem_mem hk)
      have hr := hrad (G.edges[k]'hk) (List.getElem_mem hk)
      rw [hsite_orig _ (by omega), (hsite_AB k hk).2]; dsimp only
      have hx : (S : ℤ) * (G.sites[(G.edges[k]'hk).2.1]'(by rw [hwf.1]; omega)).1 -
          ((S : ℤ) * (G.sites[(G.edges[k]'hk).2.1]'(by rw [hwf.1]; omega)).1 +
           ((G.sites[(G.edges[k]'hk).1]'(by rw [hwf.1]; omega)).1 - (G.sites[(G.edges[k]'hk).2.1]'(by rw [hwf.1]; omega)).1)) =
          -((G.sites[(G.edges[k]'hk).1]'(by rw [hwf.1]; omega)).1 - (G.sites[(G.edges[k]'hk).2.1]'(by rw [hwf.1]; omega)).1) := by ring
      have hy : (S : ℤ) * (G.sites[(G.edges[k]'hk).2.1]'(by rw [hwf.1]; omega)).2 -
          ((S : ℤ) * (G.sites[(G.edges[k]'hk).2.1]'(by rw [hwf.1]; omega)).2 +
           ((G.sites[(G.edges[k]'hk).1]'(by rw [hwf.1]; omega)).2 - (G.sites[(G.edges[k]'hk).2.1]'(by rw [hwf.1]; omega)).2)) =
          -((G.sites[(G.edges[k]'hk).1]'(by rw [hwf.1]; omega)).2 - (G.sites[(G.edges[k]'hk).2.1]'(by rw [hwf.1]; omega)).2) := by ring
      rw [hx, hy, abs_neg, abs_neg]
      have hR_le : (R : ℤ) ≤ (((2 * R + 5) * R : ℕ) : ℤ) := by push_cast; nlinarith
      exact ⟨le_trans hr.1 hR_le, le_trans hr.2 hR_le⟩
    · have hr := hrad (G.edges[k]'hk) (List.getElem_mem hk)
      rw [(hsite_AB k hk).1, (hsite_AB k hk).2]; dsimp only
      have hx : ((S : ℤ) * (G.sites[(G.edges[k]'hk).1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk); rw [hwf.1]; omega)).1 +
            ((G.sites[(G.edges[k]'hk).2.1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk); rw [hwf.1]; omega)).1 -
             (G.sites[(G.edges[k]'hk).1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk); rw [hwf.1]; omega)).1)) -
          ((S : ℤ) * (G.sites[(G.edges[k]'hk).2.1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk); rw [hwf.1]; omega)).1 +
            ((G.sites[(G.edges[k]'hk).1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk); rw [hwf.1]; omega)).1 -
             (G.sites[(G.edges[k]'hk).2.1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk); rw [hwf.1]; omega)).1)) =
          ((S : ℤ) - 2) * ((G.sites[(G.edges[k]'hk).1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk); rw [hwf.1]; omega)).1 -
            (G.sites[(G.edges[k]'hk).2.1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk); rw [hwf.1]; omega)).1) := by ring
      have hy : ((S : ℤ) * (G.sites[(G.edges[k]'hk).1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk); rw [hwf.1]; omega)).2 +
            ((G.sites[(G.edges[k]'hk).2.1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk); rw [hwf.1]; omega)).2 -
             (G.sites[(G.edges[k]'hk).1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk); rw [hwf.1]; omega)).2)) -
          ((S : ℤ) * (G.sites[(G.edges[k]'hk).2.1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk); rw [hwf.1]; omega)).2 +
            ((G.sites[(G.edges[k]'hk).1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk); rw [hwf.1]; omega)).2 -
             (G.sites[(G.edges[k]'hk).2.1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk); rw [hwf.1]; omega)).2)) =
          ((S : ℤ) - 2) * ((G.sites[(G.edges[k]'hk).1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk); rw [hwf.1]; omega)).2 -
            (G.sites[(G.edges[k]'hk).2.1]'(by have := hwf.2.2.1 _ (List.getElem_mem hk); rw [hwf.1]; omega)).2) := by ring
      rw [hx, hy, abs_mul, abs_mul, abs_of_nonneg (by dsimp only [S]; omega)]
      have hS2 : ((S : ℤ) - 2) * (R : ℤ) ≤ (((2 * R + 5) * R : ℕ) : ℤ) := by dsimp only [S]; push_cast; nlinarith
      exact ⟨le_trans (mul_le_mul_of_nonneg_left hr.1 (by dsimp only [S]; omega)) hS2,
             le_trans (mul_le_mul_of_nonneg_left hr.2 (by dsimp only [S]; omega)) hS2⟩
  have hno_hub : ∀ e ∈ G'.edges, G'.nHub ≤ e.2.1 := fun e he => by
    rcases hmem_e e he with ⟨k, hk, rfl | rfl | rfl⟩ <;> (dsimp only [G', starSplitStruct]; omega)
  -- For any non-hub `v ≥ G.N`: it is `G.N + 2*k` or `G.N + 2*k + 1` (for a single `k`), incident to AT MOST 1 hub edge and total deg ≤ 2!
  have hnonhub_filter : ∀ v, G.N ≤ v →
      (G'.edges.filter fun e => decide (e.1 < G.N ∧ e.2.1 = v)).length ≤ 1 ∧
      G'.deg v ≤ 2 := fun v hv => by
    have hgen_sub : ∀ (l : List ℕ) (p : (ℕ × ℕ × ℤ) → Bool) (f : ℕ → List (ℕ × ℕ × ℤ)),
        ((l.flatMap f).filter p).length = (l.map fun k => ((f k).filter p).length).sum := fun l p f => by
      induction l with | nil => simp | cons a tl ih => simp [List.flatMap_cons, List.filter_append, ih]
    have hsum_single : ∀ (l : List ℕ) (k0 : ℕ) (c : ℕ) (g : ℕ → ℕ),
        l.Nodup → (∀ k ∈ l, k ≠ k0 → g k = 0) → (∀ k ∈ l, g k ≤ c) → (l.map g).sum ≤ c := fun l k0 c g hnd h0 hc => by
      induction l with
      | nil => simp
      | cons a tl ih =>
        rcases List.nodup_cons.mp hnd with ⟨ha, htl⟩
        simp only [List.map_cons, List.sum_cons]
        by_cases hak : a = k0
        · subst hak
          have htl0 : (tl.map g).sum = 0 := List.sum_eq_zero (fun x hx => by
            rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
            exact h0 b (List.mem_cons_of_mem _ hb) (fun h => ha (h ▸ hb)))
          rw [htl0, add_zero]; exact hc a (List.mem_cons_self ..)
        · rw [h0 a (List.mem_cons_self ..) hak, zero_add]
          exact ih htl (fun k hk => h0 k (List.mem_cons_of_mem _ hk)) (fun k hk => hc k (List.mem_cons_of_mem _ hk))
    constructor
    · dsimp only [G', starSplitStruct]
      rw [hgen_sub]
      refine hsum_single (List.range M) ((v - G.N) / 2) 1 _ List.nodup_range ?_ ?_
      · intro k hk hne
        have hget : G.edges[k]?.getD (0, 0, 0) = G.edges[k]'(List.mem_range.mp hk) := by rw [List.getElem?_eq_getElem (List.mem_range.mp hk)]; rfl
        rw [hget]
        have h1 : G.N + 2 * k ≠ v := by omega
        have h2 : G.N + 2 * k + 1 ≠ v := by omega
        simp [h1, h2]
      · intro k hk
        have hget : G.edges[k]?.getD (0, 0, 0) = G.edges[k]'(List.mem_range.mp hk) := by rw [List.getElem?_eq_getElem (List.mem_range.mp hk)]; rfl
        rw [hget]
        by_cases h1 : G.N + 2 * k = v
        · have h2 : G.N + 2 * k + 1 ≠ v := by clear * - h1; omega
          have h0 := hwf.2.2.1 (G.edges[k]'(List.mem_range.mp hk)) (List.getElem_mem (List.mem_range.mp hk))
          have hlt1 : (G.edges[k]'(List.mem_range.mp hk)).1 < G.N := by clear * - h0; omega
          simp [h1, h2, hlt1]
        · by_cases h2 : G.N + 2 * k + 1 = v
          · have hnot : ¬ (G.N + 2 * k < G.N) := by clear * -; omega
            have h0 := hwf.2.2.1 (G.edges[k]'(List.mem_range.mp hk)) (List.getElem_mem (List.mem_range.mp hk))
            have hlt2 : (G.edges[k]'(List.mem_range.mp hk)).2.1 < G.N := h0.2.1
            simp [h1, h2, hnot, hlt2]
          · simp [h1, h2]
    · dsimp only [StarGridInt.deg, G', starSplitStruct]
      rw [hgen_sub]
      refine hsum_single (List.range M) ((v - G.N) / 2) 2 _ List.nodup_range ?_ ?_
      · intro k hk hne
        have hkM := List.mem_range.mp hk
        have hget : G.edges[k]?.getD (0, 0, 0) = G.edges[k]'hkM := by rw [List.getElem?_eq_getElem hkM]; rfl
        have h0 := hwf.2.2.1 (G.edges[k]'hkM) (List.getElem_mem hkM)
        rw [hget]
        have h1 : (G.edges[k]'hkM).1 ≠ v := by omega
        have h2 : (G.edges[k]'hkM).2.1 ≠ v := by omega
        have h3 : G.N + 2 * k ≠ v := by omega
        have h4 : G.N + 2 * k + 1 ≠ v := by omega
        simp [h1, h2, h3, h4]
      · intro k hk
        have hkM := List.mem_range.mp hk
        have hget : G.edges[k]?.getD (0, 0, 0) = G.edges[k]'hkM := by rw [List.getElem?_eq_getElem hkM]; rfl
        have h0 := hwf.2.2.1 (G.edges[k]'hkM) (List.getElem_mem hkM)
        rw [hget]
        have h1 : (G.edges[k]'hkM).1 ≠ v := by omega
        have h2 : (G.edges[k]'hkM).2.1 ≠ v := by omega
        by_cases h3 : G.N + 2 * k = v
        · have h4 : G.N + 2 * k + 1 ≠ v := by omega
          simp [h1, h2, h3, h4]
        · by_cases h4 : G.N + 2 * k + 1 = v
          · simp [h1, h2, h3, h4]
          · simp [h1, h2, h3, h4]
  have hno_tri : ∀ q w1 w2, q < G'.nHub → (∃ w, (q, w1, w) ∈ G'.edges) → (∃ w, (q, w2, w) ∈ G'.edges) →
      ∀ w, (w1, w2, w) ∉ G'.edges := by
    intro q w1 w2 hq ⟨wA, h1⟩ ⟨wB, h2⟩ wC h3
    have hqN : q < G.N := hq
    have hw1 : ∃ (k1 : ℕ) (hk1 : k1 < M),
        ((G.edges[k1]'hk1).1 = q ∧ w1 = G.N + 2 * k1) ∨ ((G.edges[k1]'hk1).2.1 = q ∧ w1 = G.N + 2 * k1 + 1) := by
      rcases hmem_e _ h1 with ⟨k1, hk1, h1' | h1' | h1'⟩ <;> simp only [Prod.mk.injEq] at h1'
      · exact ⟨k1, hk1, Or.inl ⟨h1'.1.symm, h1'.2.1⟩⟩
      · exact ⟨k1, hk1, Or.inr ⟨h1'.1.symm, h1'.2.1⟩⟩
      · omega
    have hw2 : ∃ (k2 : ℕ) (hk2 : k2 < M),
        ((G.edges[k2]'hk2).1 = q ∧ w2 = G.N + 2 * k2) ∨ ((G.edges[k2]'hk2).2.1 = q ∧ w2 = G.N + 2 * k2 + 1) := by
      rcases hmem_e _ h2 with ⟨k2, hk2, h2' | h2' | h2'⟩ <;> simp only [Prod.mk.injEq] at h2'
      · exact ⟨k2, hk2, Or.inl ⟨h2'.1.symm, h2'.2.1⟩⟩
      · exact ⟨k2, hk2, Or.inr ⟨h2'.1.symm, h2'.2.1⟩⟩
      · omega
    rcases hw1 with ⟨k1, hk1, ⟨h1u, hw1_eq⟩ | ⟨h1v, hw1_eq⟩⟩
    · rcases hmem_e _ h3 with ⟨k3, hk3, h3' | h3' | h3'⟩ <;> simp only [Prod.mk.injEq] at h3'
      · have := (hwf.2.2.1 _ (List.getElem_mem hk3)).1; have := (hwf.2.2.1 _ (List.getElem_mem hk3)).2.1; omega
      · have := (hwf.2.2.1 _ (List.getElem_mem hk3)).2.1; omega
      · have hk13 : k1 = k3 := by omega
        subst hk13
        rcases hw2 with ⟨k2, hk2, ⟨_, hw2_eq⟩ | ⟨h2v, hw2_eq⟩⟩
        · omega
        · have hk21 : k2 = k1 := by clear * - h3' hw2_eq; omega
          have h2v' : (G.edges[k1]'hk1).2.1 = q := by simpa [hk21] using h2v
          have hlt := (hwf.2.2.1 (G.edges[k1]'hk1) (List.getElem_mem hk1)).1; clear * - h1u h2v' hlt; omega
    · rcases hmem_e _ h3 with ⟨k3, hk3, h3' | h3' | h3'⟩ <;> simp only [Prod.mk.injEq] at h3'
      · have := (hwf.2.2.1 _ (List.getElem_mem hk3)).1; have := (hwf.2.2.1 _ (List.getElem_mem hk3)).2.1; omega
      · have := (hwf.2.2.1 _ (List.getElem_mem hk3)).2.1; omega
      · omega
  have hstar_inv : G'.StarInv ((2 * R + 5) * R) :=
    ⟨hwf', hrad', hno_hub,
     fun v hv => (hnonhub_filter v hv).1,
     fun v hv => le_trans (hnonhub_filter v hv).2 (by split_ifs <;> omega),
     hno_tri, by dsimp only [G', starSplitStruct]; omega⟩
  -- 5. Hub degree bound: `G'.deg q = (G.edges.filter (q ∈ e)).length ≤ (2*R+1)^2`
  have hhub_deg : ∀ q < G'.nHub, G'.deg q ≤ (2 * R + 1) ^ 2 := fun q hq => by
    have hqN : q < G.N := hq
    have hdeg_eq : G'.deg q = (G.edges.filter fun e => decide (e.1 = q ∨ e.2.1 = q)).length := by
      have hgen : ∀ (l : List ℕ), (∀ k ∈ l, k < M) →
          ((l.flatMap fun k =>
            let e := G.edges[k]?.getD (0, 0, 0)
            [(e.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * e.2.2),
             (e.2.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)),
             (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))]).filter
            fun e => decide (e.1 = q ∨ e.2.1 = q)).length =
          (l.filter fun k => let e := G.edges[k]?.getD (0, 0, 0); decide (e.1 = q ∨ e.2.1 = q)).length := by
        intro l hl; induction l with
        | nil => simp
        | cons k tl ih =>
          have hkM := hl k (List.mem_cons_self ..)
          have hget : G.edges[k]?.getD (0, 0, 0) = G.edges[k]'hkM := by rw [List.getElem?_eq_getElem hkM]; rfl
          have h0 := hwf.2.2.1 (G.edges[k]'hkM) (List.getElem_mem hkM)
          simp only [List.flatMap_cons, List.filter_append, List.length_append,
            ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)), List.filter_cons, hget]
          have h1 : G.N + 2 * k ≠ q := by omega
          have h2 : G.N + 2 * k + 1 ≠ q := by omega
          by_cases hu : (G.edges[k]'hkM).1 = q
          · have hv : (G.edges[k]'hkM).2.1 ≠ q := by omega
            simp [hu, hv, h1, h2]; omega
          · by_cases hv : (G.edges[k]'hkM).2.1 = q
            · simp [hu, hv, h1, h2]; omega
            · simp [hu, hv, h1, h2]
      dsimp only [StarGridInt.deg, G', starSplitStruct]
      rw [hgen (List.range M) (fun k hk => List.mem_range.mp hk)]
      have hmap_eq : G.edges = (List.range M).map fun k => G.edges[k]?.getD (0, 0, 0) := by
        apply List.ext_getElem (by simp [M]); intro k hk _; simp [List.getElem?_eq_getElem hk]
      conv_rhs => rw [hmap_eq]
      rw [List.filter_map, List.length_map]; rfl
    rw [hdeg_eq]; exact gridHeisInt_deg_le_box R G hwf hrad q hqN
  -- 6. Polynomial `dimerW` bound on `G'`
  have hW'_le : dimerW G'.constShift G'.edges ≤ 10 ^ 20 * ((M + 1) * W) ^ 20 := by
    have hsum_w_le : (G.edges.map fun e => e.2.2.natAbs).sum ≤ W := by dsimp only [W, dimerW]; omega
    have hcs_le : G.constShift.natAbs ≤ W := by dsimp only [W, dimerW]; omega
    have hself_le : ((G.edges.map fun e : ℕ × ℕ × ℤ => (6 * (e.2.2 * e.2.2 + 1) : ℤ)).sum).natAbs ≤ 6 * W * W + 6 * M := by
      have hgen : ∀ l : List (ℕ × ℕ × ℤ),
          ((l.map fun e : ℕ × ℕ × ℤ => (6 * (e.2.2 * e.2.2 + 1) : ℤ)).sum).natAbs ≤
          6 * (l.map fun e => e.2.2.natAbs * e.2.2.natAbs).sum + 6 * l.length := by
        intro l; induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := Int.natAbs_add_le (6 * (a.2.2 * a.2.2 + 1)) (tl.map fun e : ℕ × ℕ × ℤ => (6 * (e.2.2 * e.2.2 + 1) : ℤ)).sum
          have h2 : (6 * (a.2.2 * a.2.2 + 1) : ℤ).natAbs = 6 * (a.2.2.natAbs * a.2.2.natAbs) + 6 := by
            have hcast : ((6 * (a.2.2.natAbs * a.2.2.natAbs) + 6 : ℕ) : ℤ) = 6 * (a.2.2 * a.2.2 + 1) := by
              push_cast; rw [← sq, sq_abs, sq]; ring
            rw [← hcast, Int.natAbs_natCast]
          clear * - h1 h2 ih; omega
      have h1 := hgen G.edges
      have h2 := list_sum_sq_le_sq_sum (G.edges.map fun e => e.2.2.natAbs)
      rw [List.map_map] at h2
      have h3 : (G.edges.map fun e => e.2.2.natAbs).sum * (G.edges.map fun e => e.2.2.natAbs).sum ≤ W * W :=
        Nat.mul_le_mul hsum_w_le hsum_w_le
      have h4 : (G.edges.map fun e => e.2.2.natAbs * e.2.2.natAbs).sum ≤ W * W := le_trans h2 h3
      have h6 : 6 * (W * W) = 6 * W * W := by ring
      clear * - h1 h4 h6; omega
    have hcs'_le : G'.constShift.natAbs ≤ 4 * W + 6 * M * s0 * s0 + 6 * W * W + 6 * M := by
      have hcs_eq : G'.constShift = 4 * G.constShift + ((6 * M * s0 * s0 : ℕ) : ℤ) + (G.edges.map fun e : ℕ × ℕ × ℤ => (6 * (e.2.2 * e.2.2 + 1) : ℤ)).sum := rfl
      rw [hcs_eq]
      have h1 := Int.natAbs_add_le (4 * G.constShift + ((6 * M * s0 * s0 : ℕ) : ℤ)) (G.edges.map fun e : ℕ × ℕ × ℤ => (6 * (e.2.2 * e.2.2 + 1) : ℤ)).sum
      have h2 := Int.natAbs_add_le (4 * G.constShift) ((6 * M * s0 * s0 : ℕ) : ℤ)
      rw [Int.natAbs_mul, show (4 : ℤ).natAbs = 4 from rfl, Int.natAbs_natCast] at h2
      clear * - h1 h2 hcs_le hself_le; omega
    have hedge'_le : (G'.edges.map fun e => e.2.2.natAbs).sum ≤ 4 * s0 * W + 4 * s0 * M + 2 * M * s0 * s0 := by
      have hgen : ∀ l : List ℕ,
          ((l.flatMap fun k =>
            let e := G.edges[k]?.getD (0, 0, 0)
            [(e.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * e.2.2),
             (e.2.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)),
             (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))]).map fun e => e.2.2.natAbs).sum =
          4 * s0 * (l.map fun k => (G.edges[k]?.getD (0, 0, 0)).2.2.natAbs).sum +
          4 * s0 * l.length + 2 * l.length * s0 * s0 := by
        intro l; induction l with
        | nil => simp
        | cons k tl ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, List.length_cons, ih, Int.natAbs_mul, Int.natAbs_natCast]
          ring
      dsimp only [G', starSplitStruct]; rw [hgen (List.range M), List.length_range]
      have hmap_sum : ((List.range M).map fun k => (G.edges[k]?.getD (0, 0, 0)).2.2.natAbs).sum =
          (G.edges.map fun e => e.2.2.natAbs).sum := by
        congr 1; apply List.ext_getElem (by simp [M]); intro k hk _
        have hkM : k < M := by simpa using hk
        simp [List.getElem?_eq_getElem hkM]
      rw [hmap_sum]; have hmul := Nat.mul_le_mul_left (4 * s0) hsum_w_le; clear * - hmul; omega
    set U := (M + 1) * W
    have hU1 : 1 ≤ U := Nat.mul_pos (Nat.succ_pos M) hW1
    have hW_U : W ≤ U := Nat.le_mul_of_pos_left W (Nat.succ_pos M)
    have hM_U : M ≤ U := le_trans (Nat.le_succ M) (Nat.le_mul_of_pos_right _ hW1)
    have hΛ_le : 100 * (M + 1) * W * W + 1 ≤ 101 * U ^ 2 := by
      have h1 : (M + 1) * W * W ≤ U ^ 2 := by
        calc (M + 1) * W * W = U * W := rfl
          _ ≤ U * U := Nat.mul_le_mul_left U hW_U
          _ = U ^ 2 := (sq U).symm
      have h100 : 100 * (M + 1) * W * W = 100 * ((M + 1) * W * W) := by ring
      have h2 : 1 ≤ U ^ 2 := one_le_pow₀ hU1
      clear * - h1 h100 h2; omega
    have hs0_le : s0 ≤ 400 * (101 * U ^ 2) ^ 3 := by
      dsimp only [s0, dimerS0]
      have hpow := Nat.pow_le_pow_left hΛ_le 3
      rw [show (100 * (M + 1) * W * W + 1) ^ 3 = (100 * (M + 1) * W * W + 1) * (100 * (M + 1) * W * W + 1) * (100 * (M + 1) * W * W + 1) by ring] at hpow
      have hmul := Nat.mul_le_mul_left 400 hpow
      have hassoc : 400 * ((100 * (M + 1) * W * W + 1) * (100 * (M + 1) * W * W + 1) * (100 * (M + 1) * W * W + 1)) =
          400 * (100 * (M + 1) * W * W + 1) * (100 * (M + 1) * W * W + 1) * (100 * (M + 1) * W * W + 1) := by ring
      rwa [hassoc] at hmul
    have hs0_le' : s0 ≤ 10 ^ 9 * U ^ 6 := by
      have h1 : 400 * (101 * U ^ 2) ^ 3 = 412120400 * U ^ 6 := by ring
      have h2 : 412120400 * U ^ 6 ≤ 10 ^ 9 * U ^ 6 := Nat.mul_le_mul_right _ (by decide)
      clear * - hs0_le h1 h2; omega
    have hs02_le : s0 * s0 ≤ 10 ^ 18 * U ^ 12 := by
      have h1 := Nat.mul_le_mul hs0_le' hs0_le'
      have h2 : (10 ^ 9 * U ^ 6) * (10 ^ 9 * U ^ 6) = 10 ^ 18 * U ^ 12 := by ring
      clear * - h1 h2; omega
    have hU_pow : ∀ {a b : ℕ}, a ≤ b → U ^ a ≤ U ^ b := fun h => Nat.pow_le_pow_right hU1 h
    have hW'_raw : dimerW G'.constShift G'.edges ≤ 1 + 4 * W + 6 * (W * W) + 6 * M + 4 * (s0 * W) + 4 * (s0 * M) + 8 * M * s0 * s0 := by
      have hassoc1 : 6 * M * s0 * s0 + 2 * M * s0 * s0 = 8 * M * s0 * s0 := by ring
      have hassoc2 : 6 * W * W = 6 * (W * W) := by ring
      have hassoc3 : 4 * s0 * W = 4 * (s0 * W) := by ring
      have hassoc4 : 4 * s0 * M = 4 * (s0 * M) := by ring
      dsimp only [dimerW]; clear * - hcs'_le hedge'_le hassoc1 hassoc2 hassoc3 hassoc4; omega
    have ht1 : 1 + 4 * W + 6 * (W * W) + 6 * M ≤ 17 * U ^ 20 := by
      have h1 : 1 ≤ U ^ 20 := one_le_pow₀ hU1
      have h2 : W ≤ U ^ 20 := le_trans hW_U (by simpa using hU_pow (a := 1) (b := 20) (by decide))
      have h3 : W * W ≤ U ^ 20 := le_trans (Nat.mul_le_mul hW_U hW_U) (by rw [← sq]; exact hU_pow (by decide))
      have h4 : M ≤ U ^ 20 := le_trans hM_U (by simpa using hU_pow (a := 1) (b := 20) (by decide))
      clear * - h1 h2 h3 h4; omega
    have ht2 : 4 * (s0 * W) + 4 * (s0 * M) ≤ 8 * 10 ^ 9 * U ^ 20 := by
      have h1 : s0 * W ≤ 10 ^ 9 * U ^ 7 := by
        have := Nat.mul_le_mul hs0_le' hW_U; rw [show 10 ^ 9 * U ^ 6 * U = 10 ^ 9 * U ^ 7 by ring] at this; exact this
      have h2 : s0 * M ≤ 10 ^ 9 * U ^ 7 := by
        have := Nat.mul_le_mul hs0_le' hM_U; rw [show 10 ^ 9 * U ^ 6 * U = 10 ^ 9 * U ^ 7 by ring] at this; exact this
      have h7 : U ^ 7 ≤ U ^ 20 := hU_pow (by decide)
      have h7' : 10 ^ 9 * U ^ 7 ≤ 10 ^ 9 * U ^ 20 := Nat.mul_le_mul_left _ h7
      clear * - h1 h2 h7'; omega
    have ht3 : 8 * M * s0 * s0 ≤ 8 * 10 ^ 18 * U ^ 20 := by
      have h1 : M * (s0 * s0) ≤ U * (10 ^ 18 * U ^ 12) := Nat.mul_le_mul hM_U hs02_le
      have h2 : U * (10 ^ 18 * U ^ 12) = 10 ^ 18 * U ^ 13 := by ring
      have h3 : 10 ^ 18 * U ^ 13 ≤ 10 ^ 18 * U ^ 20 := Nat.mul_le_mul_left _ (hU_pow (by decide))
      have h4 : 8 * M * s0 * s0 = 8 * (M * (s0 * s0)) := by ring
      clear * - h1 h2 h3 h4; omega
    have hcoeff : 17 + 8 * 10 ^ 9 + 8 * 10 ^ 18 ≤ 10 ^ 20 := by decide
    have htot : 17 * U ^ 20 + 8 * 10 ^ 9 * U ^ 20 + 8 * 10 ^ 18 * U ^ 20 ≤ 10 ^ 20 * U ^ 20 := by
      rw [← add_mul, ← add_mul]; exact Nat.mul_le_mul_right _ hcoeff
    clear * - hW'_raw ht1 ht2 ht3 htot; omega
  -- 7. Spectral soundness via `starSplitStruct_spectral`!
  exact ⟨hflat, hstar_inv, rfl, he_len, hhub_deg, hW'_le,
    by dsimp only [G', starSplitStruct]; have := Int.natAbs_add_le (4 * G.alpha) 1; rw [Int.natAbs_mul, show (4 : ℤ).natAbs = 4 from rfl] at this; exact this,
    by dsimp only [G', starSplitStruct]; have := Int.natAbs_sub_le (4 * G.beta) 1; rw [Int.natAbs_mul, show (4 : ℤ).natAbs = 4 from rfl] at this; exact this,
    fun hwf_g' => starSplitStruct_spectral R G hwf hgap hwf_g'⟩

/-! #### 6B.1b: `starSplitBImp` and `starSplitFlat_polyTimeComputable` -/

lemma decZ_natAbs_eq_div2 (e : ℕ) : (decZ e).natAbs = e / 2 := by
  unfold decZ
  split_ifs <;> omega

lemma encZAddNat_le (a b : ℕ) : encZAddNat a b ≤ a + b + 2 := by
  unfold encZAddNat; dsimp only; split_ifs <;> omega

lemma encZScaleNat_le (k e : ℕ) : encZScaleNat k e ≤ k * e + 1 := by
  unfold encZScaleNat; split_ifs
  · omega
  · have h1 := Nat.mul_le_mul_left k (Nat.mul_div_le e 2)
    have h2 : k * (2 * (e / 2)) = 2 * (k * (e / 2)) := by ring
    clear * - h1 h2; omega

lemma decZ_two_mul (n : ℕ) : decZ (2 * n) = (n : ℤ) := by
  unfold decZ
  have h0 : (2 * n) % 2 = 0 := by omega
  have h1 : (2 * n) / 2 = n := by omega
  simp [h0, h1]

lemma decZ_two : decZ 2 = 1 := decZ_two_mul 1
lemma decZ_three : decZ 3 = -1 := by decide

lemma exists_setMem' (s : ImpState) (idx val : ℕ) :
    ∃ s' : ImpState, s' = { s with mem := memWrite s.mem idx val } ∧ s'.out = s.out ∧ s'.regs = s.regs ∧
      memRead s'.mem idx = val ∧ ∀ j, j ≠ idx → memRead s'.mem j = memRead s.mem j :=
  ⟨{ s with mem := memWrite s.mem idx val }, rfl, rfl, rfl,
    memRead_memWrite_self s.mem idx val, fun j hj => memRead_memWrite_ne s.mem hj val⟩

/-- Phase 1 of `starSplitBImp`: given valid `GridHeisInt` in `mem[0..r0-1]`, `r2 = N`, `r3 = E`, `r13 = r0 + 10`, `r14 = 0`,
    computes `W`, `selfSum`, `s0 = dimerS0 E W`, stores `s0, 4*s0, 2*s0*s0` in `mem[r0..r0+2]`, and emits the 6-word header. -/
def starSplitHeaderBImp : BImp :=
  bSeq [
    .assign 4 (.add (.const 1) (.div (.load (.const 2)) (.const 2))),
    .assign 7 (.const 0),
    .forLoop 5 6 (.reg 3) (bSeq [
      .assign 8 (.div (.load (.add (.const 7) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5))))) (.const 2)),
      .assign 4 (.add (.reg 4) (.reg 8)),
      .assign 7 (.add (.reg 7) (.mul (.const 6) (.add (.mul (.reg 8) (.reg 8)) (.const 1))))
    ]),
    dimerS0BImp 3 4 8 9,
    .store (.reg 0) (.reg 8),
    .store (.add (.reg 0) (.const 1)) (.mul (.const 4) (.reg 8)),
    .assign 10 (.mul (.mul (.const 2) (.reg 8)) (.reg 8)),
    .store (.add (.reg 0) (.const 2)) (.reg 10),
    .assign 11 (.mul (.const 2) (.add (.mul (.mul (.const 3) (.reg 3)) (.reg 10)) (.reg 7))),
    .assign 9 (.load (.const 2)),
    encZScaleConstBImp 4 9 10,
    encZAddBImp 10 11 12,
    .assign 9 (.load (.const 3)),
    encZScaleConstBImp 4 9 10,
    .assign 11 (.const 2),
    encZAddBImp 10 11 9,
    .assign 10 (.load (.const 4)),
    encZScaleConstBImp 4 10 11,
    .assign 4 (.const 3),
    encZAddBImp 11 4 10,
    pushOutList [
      .add (.reg 2) (.mul (.const 2) (.reg 3)),
      .mul (.const 3) (.reg 3),
      .reg 12,
      .reg 9,
      .reg 10,
      .reg 2
    ]
  ]

lemma starSplitHeaderBImp_ok : starSplitHeaderBImp.ok = true := by decide

/-- Phase 2 of `starSplitBImp`: emits `N` scaled sites and `2 * E` dimer sites. -/
def starSplitSitesBImp (R : ℕ) : BImp :=
  bSeq [
    .forLoop 5 6 (.reg 2) (bSeq [
      .assign 7 (.load (.add (.const 5) (.mul (.const 2) (.reg 5)))),
      .assign 8 (.load (.add (.const 6) (.mul (.const 2) (.reg 5)))),
      encZScaleConstBImp (2 * R + 5) 7 9,
      encZScaleConstBImp (2 * R + 5) 8 10,
      pushOutList [.reg 9, .reg 10]
    ]),
    .forLoop 5 6 (.reg 3) (bSeq [
      .assign 7 (.load (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5))))),
      .assign 8 (.load (.add (.const 6) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5))))),
      .assign 9 (.load (.add (.const 5) (.mul (.const 2) (.reg 7)))),
      .assign 10 (.load (.add (.const 5) (.mul (.const 2) (.reg 8)))),
      encZScaleConstBImp (2 * R + 4) 9 11,
      encZAddBImp 11 10 12,
      .store (.add (.reg 0) (.const 3)) (.reg 12),
      encZScaleConstBImp (2 * R + 4) 10 11,
      encZAddBImp 11 9 12,
      .store (.add (.reg 0) (.const 5)) (.reg 12),
      .assign 9 (.load (.add (.const 6) (.mul (.const 2) (.reg 7)))),
      .assign 10 (.load (.add (.const 6) (.mul (.const 2) (.reg 8)))),
      encZScaleConstBImp (2 * R + 4) 9 11,
      encZAddBImp 11 10 12,
      .store (.add (.reg 0) (.const 4)) (.reg 12),
      encZScaleConstBImp (2 * R + 4) 10 11,
      encZAddBImp 11 9 12,
      .store (.add (.reg 0) (.const 6)) (.reg 12),
      .assign 7 (.load (.add (.reg 0) (.const 3))),
      .assign 8 (.load (.add (.reg 0) (.const 4))),
      .assign 9 (.load (.add (.reg 0) (.const 5))),
      .assign 10 (.load (.add (.reg 0) (.const 6))),
      pushOutList [.reg 7, .reg 8, .reg 9, .reg 10]
    ])
  ]

lemma starSplitSitesBImp_ok (R : ℕ) : (starSplitSitesBImp R).ok = true := by
  simp [starSplitSitesBImp, bSeq, BImp.ok, BImp.writesReg, RExpr.depth, encZScaleConstBImp, encZAddBImp, pushOutList, pushOut]

/-- Phase 3 of `starSplitBImp`: emits `3 * E` edges using `mem[r0 + 1] = 4 * s0`, `mem[r0 + 2] = 2 * s0 * s0`. -/
def starSplitEdgesBImp : BImp :=
  .forLoop 5 6 (.reg 3) (bSeq [
    .assign 7 (.load (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5))))),
    .assign 8 (.load (.add (.const 6) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5))))),
    .assign 9 (.load (.add (.const 7) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5))))),
    .assign 10 (.load (.add (.reg 0) (.const 1))),
    encZScaleBImp 10 9 11,
    .assign 12 (.load (.add (.reg 0) (.const 2))),
    pushOutList [
      .reg 7,
      .add (.reg 2) (.mul (.const 2) (.reg 5)),
      .reg 11,
      .reg 8,
      .add (.add (.reg 2) (.mul (.const 2) (.reg 5))) (.const 1),
      .mul (.const 2) (.reg 10),
      .add (.reg 2) (.mul (.const 2) (.reg 5)),
      .add (.add (.reg 2) (.mul (.const 2) (.reg 5))) (.const 1),
      .mul (.const 2) (.reg 12)
    ]
  ])

lemma starSplitEdgesBImp_ok : starSplitEdgesBImp.ok = true := by decide

/-- Full `BImp` program computing `starSplitFlat R`. -/
def starSplitBImp (R : ℕ) : BImp :=
  bSeq [
    gridHeisValidateBImp,
    .assign 13 (.add (.reg 0) (.const 10)),
    .ifNz (.reg 1)
      (bSeq [starSplitHeaderBImp, starSplitSitesBImp R, starSplitEdgesBImp])
      .skip
  ]

lemma starSplitBImp_ok (R : ℕ) : (starSplitBImp R).ok = true := by
  simp [starSplitBImp, bSeq, BImp.ok, RExpr.depth, gridHeisValidateBImp_ok,
    starSplitHeaderBImp_ok, starSplitSitesBImp_ok, starSplitEdgesBImp_ok]

lemma starSplitHeaderBImp_run {st : ImpState} {xs : List ℕ} {G : GridHeisInt} {V M : ℕ}
    (hdec : natListToGridHeisInt? xs = some G)
    (hr0 : st.regs 0 = xs.length) (hr2 : st.regs 2 = G.N) (hr3 : st.regs 3 = G.edges.length)
    (hr13 : st.regs 13 = xs.length + 10) (hr14 : st.regs 14 = 0)
    (hmem_in : ∀ j (hj : j < xs.length), memRead st.mem j = xs[j])
    (hV_bound : 40 * (dimerS0 G.edges.length (dimerW G.constShift G.edges)) ^ 2 * (G.edges.length + 1) +
        40 * (dimerW G.constShift G.edges) ^ 2 + 20 * G.alpha.natAbs + 20 * G.beta.natAbs +
        20 * xs.length + 200 ≤ V)
    (hM_bound : xs.length + 20 ≤ M) :
    let G' := starSplitStruct 0 G
    let s0 := dimerS0 G.edges.length (dimerW G.constShift G.edges)
    let hdr : List ℕ := [G.N + 2 * G.edges.length, 3 * G.edges.length,
      encZ G'.constShift, encZ G'.alpha, encZ G'.beta, G.N]
    ∃ st' : ImpState,
      starSplitHeaderBImp.Run st st' (40 * G.edges.length + 450) V M ∧
      st'.out = st.out ∧
      st'.regs 0 = xs.length ∧ st'.regs 2 = G.N ∧ st'.regs 3 = G.edges.length ∧
      st'.regs 13 = xs.length + 10 ∧ st'.regs 14 = 6 ∧
      (∀ j (hj : j < xs.length), memRead st'.mem j = xs[j]) ∧
      memRead st'.mem (xs.length + 1) = 4 * s0 ∧
      memRead st'.mem (xs.length + 2) = 2 * s0 * s0 ∧
      (∀ j (hj : j < 6), memRead st'.mem (xs.length + 10 + j) = hdr[j]) := by
  intro G' s0 hdr
  obtain ⟨_, hlen, _, _, hcs_eq, ha_eq, hb_eq, _, hedges_eq, _⟩ := natListToGridHeisInt?_eq_some hdec
  set N := G.N
  set E := G.edges.length
  set W := dimerW G.constShift G.edges
  have hmem_getD : ∀ j, j < xs.length → memRead st.mem j = xs[j]?.getD 0 := fun j hj => by
    rw [hmem_in j hj, List.getElem?_eq_getElem hj]; rfl
  have hW_ge1 : 1 ≤ W := by dsimp only [W, dimerW]; omega
  have hcs_abs : G.constShift.natAbs ≤ W := by dsimp only [W, dimerW]; omega
  have hcs_xs2 : xs[2]?.getD 0 ≤ 2 * W + 1 := by
    have : (decZ (xs[2]?.getD 0)).natAbs = (xs[2]?.getD 0) / 2 := decZ_natAbs_eq_div2 _
    rw [hcs_eq] at this; clear * - this hcs_abs; omega
  have ha_xs3 : xs[3]?.getD 0 ≤ 2 * G.alpha.natAbs + 1 := by
    have : (decZ (xs[3]?.getD 0)).natAbs = (xs[3]?.getD 0) / 2 := decZ_natAbs_eq_div2 _
    rw [ha_eq] at this; clear * - this; omega
  have hb_xs4 : xs[4]?.getD 0 ≤ 2 * G.beta.natAbs + 1 := by
    have : (decZ (xs[4]?.getD 0)).natAbs = (xs[4]?.getD 0) / 2 := decZ_natAbs_eq_div2 _
    rw [hb_eq] at this; clear * - this; omega
  have hsq_sum_le : ∀ k ≤ E,
      ((List.range k).map fun j => 6 * ((xs[7 + 2 * N + 3 * j]?.getD 0 / 2) * (xs[7 + 2 * N + 3 * j]?.getD 0 / 2) + 1)).sum ≤
      6 * W * W + 6 * E := by
    intro k hk
    have h1 : ∀ l : List ℕ, (∀ j ∈ l, j < E) →
        (l.map fun j => 6 * ((xs[7 + 2 * N + 3 * j]?.getD 0 / 2) * (xs[7 + 2 * N + 3 * j]?.getD 0 / 2) + 1)).sum =
        6 * (l.map fun j => (G.edges[j]?.getD (0, 0, 0)).2.2.natAbs * (G.edges[j]?.getD (0, 0, 0)).2.2.natAbs).sum + 6 * l.length := by
      intro l hl; induction l with
      | nil => simp
      | cons j tl ih =>
        have hjE := hl j (List.mem_cons_self ..)
        have hget : G.edges[j]?.getD (0, 0, 0) = G.edges[j]'hjE := by rw [List.getElem?_eq_getElem hjE]; rfl
        have hidx : 5 + 2 * N + 3 * j + 2 = 7 + 2 * N + 3 * j := by omega
        have hej : (G.edges[j]'hjE).2.2 = decZ (xs[7 + 2 * N + 3 * j]?.getD 0) := by
          have := congrArg (fun l => l[j]?) hedges_eq
          simp only [List.getElem?_eq_getElem hjE, List.getElem?_map, List.getElem?_range hjE, Option.map_some, Option.some.injEq] at this
          rw [this, hidx]
        have hnat : (G.edges[j]?.getD (0, 0, 0)).2.2.natAbs = xs[7 + 2 * N + 3 * j]?.getD 0 / 2 := by
          rw [hget, hej, decZ_natAbs_eq_div2]
        simp only [List.map_cons, List.sum_cons, List.length_cons, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)), hnat]
        ring
    rw [h1 (List.range k) (fun j hj => lt_of_lt_of_le (List.mem_range.mp hj) hk), List.length_range]
    have hsub : ((List.range k).map fun j => (G.edges[j]?.getD (0, 0, 0)).2.2.natAbs * (G.edges[j]?.getD (0, 0, 0)).2.2.natAbs).sum ≤
        ((List.range E).map fun j => (G.edges[j]?.getD (0, 0, 0)).2.2.natAbs * (G.edges[j]?.getD (0, 0, 0)).2.2.natAbs).sum := by
      have hsplit : List.range E = List.range k ++ (List.range (E - k)).map (k + ·) := by
        have hE : E = k + (E - k) := by omega
        conv_lhs => rw [hE, List.range_add]
      rw [hsplit, List.map_append, List.sum_append]; omega
    have hmapE : ((List.range E).map fun j => (G.edges[j]?.getD (0, 0, 0)).2.2.natAbs * (G.edges[j]?.getD (0, 0, 0)).2.2.natAbs).sum =
        (G.edges.map fun e => e.2.2.natAbs * e.2.2.natAbs).sum := by
      congr 1; apply List.ext_getElem (by simp [E]); intro j hj _
      have hjE : j < E := by simpa using hj
      simp [List.getElem?_eq_getElem hjE]
    have hsq := list_sum_sq_le_sq_sum (G.edges.map fun e => e.2.2.natAbs)
    rw [List.map_map] at hsq
    have hsw : (G.edges.map fun e => e.2.2.natAbs).sum ≤ W := by dsimp only [W, dimerW]; omega
    have hww : (G.edges.map fun e => e.2.2.natAbs * e.2.2.natAbs).sum ≤ W * W := le_trans hsq (Nat.mul_le_mul hsw hsw)
    have h6 : 6 * (W * W) = 6 * W * W := by ring
    clear * - hsub hmapE hww hk h6; omega
  have hw_pref_le : ∀ k ≤ E,
      1 + xs[2]?.getD 0 / 2 + ((List.range k).map fun j => xs[7 + 2 * N + 3 * j]?.getD 0 / 2).sum ≤ W := by
    intro k hk
    have hcs2 : xs[2]?.getD 0 / 2 = G.constShift.natAbs := by rw [← decZ_natAbs_eq_div2, hcs_eq]
    have h1 : ((List.range k).map fun j => xs[7 + 2 * N + 3 * j]?.getD 0 / 2).sum ≤
        ((List.range E).map fun j => xs[7 + 2 * N + 3 * j]?.getD 0 / 2).sum := by
      have hsplit : List.range E = List.range k ++ (List.range (E - k)).map (k + ·) := by
        have hE : E = k + (E - k) := by omega
        conv_lhs => rw [hE, List.range_add]
      rw [hsplit, List.map_append, List.sum_append]; omega
    have h2 : ((List.range E).map fun j => xs[7 + 2 * N + 3 * j]?.getD 0 / 2).sum =
        (G.edges.map fun e => e.2.2.natAbs).sum := by
      congr 1; apply List.ext_getElem (by simp [E]); intro j hj _
      have hjE : j < E := by simpa using hj
      have hidx : 5 + 2 * N + 3 * j + 2 = 7 + 2 * N + 3 * j := by omega
      have hej : (G.edges[j]'hjE).2.2 = decZ (xs[7 + 2 * N + 3 * j]?.getD 0) := by
        have := congrArg (fun l => l[j]?) hedges_eq
        simp only [List.getElem?_eq_getElem hjE, List.getElem?_map, List.getElem?_range hjE, Option.map_some, Option.some.injEq] at this
        rw [this, hidx]
      simp only [List.getElem_map, List.getElem_range, hej, decZ_natAbs_eq_div2]
    dsimp only [W, dimerW]; clear * - hcs2 h1 h2; omega
  have hW_eq_full : 1 + xs[2]?.getD 0 / 2 + ((List.range E).map fun j => xs[7 + 2 * N + 3 * j]?.getD 0 / 2).sum = W := by
    have hcs2 : xs[2]?.getD 0 / 2 = G.constShift.natAbs := by rw [← decZ_natAbs_eq_div2, hcs_eq]
    have h2 : ((List.range E).map fun j => xs[7 + 2 * N + 3 * j]?.getD 0 / 2).sum =
        (G.edges.map fun e => e.2.2.natAbs).sum := by
      congr 1; apply List.ext_getElem (by simp [E]); intro j hj _
      have hjE : j < E := by simpa using hj
      have hidx : 5 + 2 * N + 3 * j + 2 = 7 + 2 * N + 3 * j := by omega
      have hej : (G.edges[j]'hjE).2.2 = decZ (xs[7 + 2 * N + 3 * j]?.getD 0) := by
        have := congrArg (fun l => l[j]?) hedges_eq
        simp only [List.getElem?_eq_getElem hjE, List.getElem?_map, List.getElem?_range hjE, Option.map_some, Option.some.injEq] at this
        rw [this, hidx]
      simp only [List.getElem_map, List.getElem_range, hej, decZ_natAbs_eq_div2]
    dsimp only [W, dimerW]; rw [hcs2, h2]
  have hself_eq_full : (((List.range E).map fun j => 6 * ((xs[7 + 2 * N + 3 * j]?.getD 0 / 2) * (xs[7 + 2 * N + 3 * j]?.getD 0 / 2) + 1)).sum : ℤ) =
      (G.edges.map fun e : ℕ × ℕ × ℤ => (6 * (e.2.2 * e.2.2 + 1) : ℤ)).sum := by
    push_cast; congr 1; apply List.ext_getElem (by simp [E]); intro j hj _
    have hjE : j < E := by simpa using hj
    have hidx : 5 + 2 * N + 3 * j + 2 = 7 + 2 * N + 3 * j := by omega
    have hej : (G.edges[j]'hjE).2.2 = decZ (xs[7 + 2 * N + 3 * j]?.getD 0) := by
      have := congrArg (fun l => l[j]?) hedges_eq
      simp only [List.getElem?_eq_getElem hjE, List.getElem?_map, List.getElem?_range hjE, Option.map_some, Option.some.injEq] at this
      rw [this, hidx]
    simp only [List.getElem_map, List.getElem_range, hej, ← decZ_natAbs_eq_div2]
    push_cast; rw [← sq, sq_abs, sq]
  have hW_le_W2 : W ≤ W * W := Nat.le_mul_of_pos_right W hW_ge1
  have hW2_eq : W ^ 2 = W * W := sq W
  have hs0_ge400 : 400 ≤ s0 := (dimerS0_ge_bound E W).2.1
  have hs0_le_s02 : s0 ≤ s0 * s0 := Nat.le_mul_of_pos_right s0 (by clear * - hs0_ge400; omega)
  have hs02_eq : s0 ^ 2 = s0 * s0 := sq s0
  -- Step 1: r4 := 1 + mem[2]/2, r7 := 0
  obtain ⟨s1, hs1_eq, hs1_o, hs1_m, hs1_s, hs1_u⟩ := exists_setReg st 4 (1 + xs[2]?.getD 0 / 2)
  obtain ⟨s2, hs2_eq, hs2_o, hs2_m, hs2_s, hs2_u⟩ := exists_setReg s1 7 0
  have hp1 := imp_assign_step (dst := 4) (e := .add (.const 1) (.div (.load (.const 2)) (.const 2))) (V := V) (M := M) hs1_eq
    (by simp [RExpr.eval, hmem_getD 2 (by clear * - hlen; omega)])
    (by simp only [RExpr.maxVal, RExpr.eval, hmem_getD 2 (by clear * - hlen; omega)]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hcs_xs2 hW_le_W2 hW2_eq hV_bound; omega))
  have hp2 := imp_assign_step (dst := 7) (e := .const 0) (V := V) (M := M) hs2_eq rfl (by simp [RExpr.maxVal])
  -- Step 2: loop computing W in r4 and selfSum in r7
  let prefW (k : ℕ) : ℕ := 1 + xs[2]?.getD 0 / 2 + ((List.range k).map fun j => xs[7 + 2 * N + 3 * j]?.getD 0 / 2).sum
  let prefSelf (k : ℕ) : ℕ := ((List.range k).map fun j => 6 * ((xs[7 + 2 * N + 3 * j]?.getD 0 / 2) * (xs[7 + 2 * N + 3 * j]?.getD 0 / 2) + 1)).sum
  let Inv (k : ℕ) (s : ImpState) : Prop :=
    s.out = st.out ∧ s.mem = st.mem ∧ s.regs 0 = xs.length ∧ s.regs 2 = N ∧ s.regs 3 = E ∧
    s.regs 13 = xs.length + 10 ∧ s.regs 14 = 0 ∧ s.regs 5 = k ∧ s.regs 4 = prefW k ∧ s.regs 7 = prefSelf k
  obtain ⟨s3, hs3_inv, hs3_run⟩ := BImp.Run.forLoop (i := 5) (limReg := 6) (lim := .reg 3)
    (body := bSeq [
      .assign 8 (.div (.load (.add (.const 7) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5))))) (.const 2)),
      .assign 4 (.add (.reg 4) (.reg 8)),
      .assign 7 (.add (.reg 7) (.mul (.const 6) (.add (.mul (.reg 8) (.reg 8)) (.const 1))))])
    (s := s2) (N := E) (K := 32) (V := V) (M := M) Inv
    (by simp [RExpr.eval, hs2_u 3 (ne_of_beq_false rfl), hs1_u 3 (ne_of_beq_false rfl), hr3, E])
    (by simp only [RExpr.maxVal, hs2_u 3 (ne_of_beq_false rfl), hs1_u 3 (ne_of_beq_false rfl), hr3]; clear * - hlen hV_bound; omega)
    (by clear * - hlen hV_bound; omega)
    (by refine ⟨hs2_o.trans hs1_o, hs2_m.trans hs1_m,
          by simp [ImpState.setReg, hs2_u 0 (ne_of_beq_false rfl), hs1_u 0 (ne_of_beq_false rfl), hr0],
          by simp [ImpState.setReg, hs2_u 2 (ne_of_beq_false rfl), hs1_u 2 (ne_of_beq_false rfl), hr2, N],
          by simp [ImpState.setReg, hs2_u 3 (ne_of_beq_false rfl), hs1_u 3 (ne_of_beq_false rfl), hr3, E],
          by simp [ImpState.setReg, hs2_u 13 (ne_of_beq_false rfl), hs1_u 13 (ne_of_beq_false rfl), hr13],
          by simp [ImpState.setReg, hs2_u 14 (ne_of_beq_false rfl), hs1_u 14 (ne_of_beq_false rfl), hr14],
          by simp [ImpState.setReg],
          by simp [ImpState.setReg, hs2_u 4 (ne_of_beq_false rfl), hs1_s, prefW],
          by simp [ImpState.setReg, hs2_s, prefSelf]⟩)
    (fun j hj s hinv => by
      rcases hinv with ⟨ho, hm, hr0s, hr2s, hr3s, hr13s, hr14s, hr5s, hr4s, hr7s⟩
      set idx := 7 + 2 * N + 3 * j
      set wnat := xs[idx]?.getD 0 / 2
      have hidx_lt : idx < xs.length := by clear * - hlen hj; dsimp only [idx, N, E] at *; omega
      have hw_next : prefW (j + 1) = prefW j + wnat := by
        dsimp only [prefW, wnat, idx]; rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
      have hself_next : prefSelf (j + 1) = prefSelf j + 6 * (wnat * wnat + 1) := by
        dsimp only [prefSelf, wnat, idx]; rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
      have hW_j1 : prefW (j + 1) ≤ W := hw_pref_le (j + 1) (by clear * - hj; omega)
      have hS_j1 : prefSelf (j + 1) ≤ 6 * W * W + 6 * E := hsq_sum_le (j + 1) (by clear * - hj; omega)
      have hxs_idx : xs[idx]?.getD 0 ≤ 2 * W + 1 := by clear * - hw_next hW_j1; dsimp only [wnat] at *; omega
      obtain ⟨q1, hq1_eq, hq1_o, hq1_m, hq1_s, hq1_u⟩ := exists_setReg s 8 wnat
      obtain ⟨q2, hq2_eq, hq2_o, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 4 (prefW j + wnat)
      obtain ⟨q3, hq3_eq, hq3_o, hq3_m, hq3_s, hq3_u⟩ := exists_setReg q2 7 (prefSelf j + 6 * (wnat * wnat + 1))
      have hidx_eq : 7 + (2 * N + 3 * j) = idx := by dsimp only [idx]; omega
      have ha1 := imp_assign_step (dst := 8) (e := .div (.load (.add (.const 7) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5))))) (.const 2)) (V := V) (M := M) hq1_eq
        (by simp [RExpr.eval, hm, hr2s, hr5s, hidx_eq, hmem_getD idx hidx_lt, wnat])
        (by simp only [RExpr.maxVal, RExpr.eval, hm, hr2s, hr5s, hidx_eq, hmem_getD idx hidx_lt]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hidx_lt hxs_idx hW_le_W2 hW2_eq hV_bound; dsimp only [idx] at hidx_lt; omega))
      have hq1_r4 : q1.regs 4 = prefW j := (hq1_u 4 (ne_of_beq_false rfl)).trans hr4s
      have ha2 := imp_assign_step (dst := 4) (e := .add (.reg 4) (.reg 8)) (V := V) (M := M) hq2_eq
        (by simp [RExpr.eval, hq1_r4, hq1_s])
        (by simp only [RExpr.maxVal, RExpr.eval, hq1_r4, hq1_s]; (repeat' apply max_le); all_goals (clear * - hw_next hW_j1 hW_le_W2 hW2_eq hV_bound; omega))
      have hq2_r7 : q2.regs 7 = prefSelf j := (hq2_u 7 (ne_of_beq_false rfl)).trans ((hq1_u 7 (ne_of_beq_false rfl)).trans hr7s)
      have hq2_r8 : q2.regs 8 = wnat := (hq2_u 8 (ne_of_beq_false rfl)).trans hq1_s
      have hwnat2_le : wnat * wnat + 1 ≤ W * W + E := by
        have h1 : 6 * (wnat * wnat + 1) ≤ 6 * W * W + 6 * E := by clear * - hself_next hS_j1; omega
        have h6 : 6 * W * W = 6 * (W * W) := by ring
        clear * - h1 h6; omega
      have hwnat_le : wnat ≤ W := by clear * - hw_next hW_j1; omega
      have h6_eq : 6 * W * W = 6 * (W * W) := by ring
      have ha3 := imp_assign_step (dst := 7) (e := .add (.reg 7) (.mul (.const 6) (.add (.mul (.reg 8) (.reg 8)) (.const 1)))) (V := V) (M := M) hq3_eq
        (by simp [RExpr.eval, hq2_r7, hq2_r8])
        (by
          have hw_V : wnat ≤ V := by clear * - hwnat_le hW_le_W2 hW2_eq hV_bound; omega
          have hw2_V : wnat * wnat + 1 ≤ V := by clear * - hwnat2_le hW2_eq hlen hV_bound; omega
          have htot_V : prefSelf j + 6 * (wnat * wnat + 1) ≤ V := by clear * - hself_next hS_j1 h6_eq hW2_eq hlen hV_bound; omega
          simp only [RExpr.maxVal, RExpr.eval, hq2_r7, hq2_r8]
          (repeat' apply max_le) <;> (clear * - hw_V hw2_V htot_V hV_bound; omega))
      have hq3_unt : ∀ r : Fin 16, r ≠ 8 → r ≠ 4 → r ≠ 7 → q3.regs r = s.regs r := fun r h8 h4 h7 =>
        (hq3_u r h7).trans ((hq2_u r h4).trans (hq1_u r h8))
      refine ⟨q3, (ha1.seq (ha2.seq (ha3.seq (BImp.Run.skip _ V M)))).mono (by clear * -; simp only [RExpr.steps]; omega) le_rfl le_rfl,
        hq3_o.trans (hq2_o.trans (hq1_o.trans ho)), hq3_m.trans (hq2_m.trans (hq1_m.trans hm)),
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 5)]; exact (hq3_unt 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr0s,
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 5)]; exact (hq3_unt 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr2s,
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 5)]; exact (hq3_unt 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr3s,
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 5)]; exact (hq3_unt 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr13s,
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 5)]; exact (hq3_unt 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr14s,
        by simp [ImpState.setReg],
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (4 : Fin 16) ≠ 5), hq3_u 4 (ne_of_beq_false rfl), hq2_s, hw_next],
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (7 : Fin 16) ≠ 5), hq3_s, hself_next]⟩)
  rcases hs3_inv with ⟨hs3_o, hs3_m, hs3_r0, hs3_r2, hs3_r3, hs3_r13, hs3_r14, _, hs3_r4, hs3_r7⟩
  have hs3_r4W : s3.regs 4 = W := hs3_r4.trans hW_eq_full
  set selfNat := prefSelf E
  have hselfNat_le : selfNat ≤ 6 * W * W + 6 * E := hsq_sum_le E le_rfl
  -- Step 3: dimerS0BImp 3 4 8 9
  have hV_bound' : 40 * (s0 ^ 2 * (E + 1)) + 40 * W ^ 2 + 20 * G.alpha.natAbs + 20 * G.beta.natAbs + 20 * xs.length + 200 ≤ V := by
    have h40 : 40 * (s0 ^ 2 * (E + 1)) = 40 * s0 ^ 2 * (E + 1) := by ring
    change 40 * s0 ^ 2 * (E + 1) + 40 * W ^ 2 + 20 * G.alpha.natAbs + 20 * G.beta.natAbs + 20 * xs.length + 200 ≤ V at hV_bound
    clear * - h40 hV_bound; omega
  have hs0_V : s0 + E + W + 100 ≤ V := by
    have hmul : s0 ^ 2 ≤ s0 ^ 2 * (E + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos E)
    clear * - hs0_le_s02 hs02_eq hmul hW_le_W2 hW2_eq hlen hV_bound'; omega
  have hs4_run := dimerS0BImp_run (rE := 3) (rW := 4) (rOut := 8) (rTmp := 9) (s := s3) (V := V) (M := M)
    (ne_of_beq_false rfl) (ne_of_beq_false rfl) hs3_r3 hs3_r4W hW_ge1 hs0_V
  set s4 := (s3.setReg 9 (100 * (E + 1) * W * W + 1)).setReg 8 s0
  have hs4_o : s4.out = s3.out := rfl
  have hs4_m : s4.mem = s3.mem := rfl
  have hs4_r8 : s4.regs 8 = s0 := by simp [s4, ImpState.setReg]
  have hs4_unt : ∀ r : Fin 16, r ≠ 8 → r ≠ 9 → s4.regs r = s3.regs r := fun r h8 h9 => by
    simp [s4, ImpState.setReg, Function.update_of_ne h8, Function.update_of_ne h9]
  -- Step 4: store s0, 4*s0, 2*s0*s0 at mem[r0..r0+2]
  have hs4_r0 : s4.regs 0 = xs.length := (hs4_unt 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hs3_r0
  have hs4_r2 : s4.regs 2 = N := (hs4_unt 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hs3_r2
  have hs4_r3 : s4.regs 3 = E := (hs4_unt 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hs3_r3
  have hs4_r7 : s4.regs 7 = selfNat := (hs4_unt 7 (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hs3_r7
  have hs4_r13 : s4.regs 13 = xs.length + 10 := (hs4_unt 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hs3_r13
  have hs4_r14 : s4.regs 14 = 0 := (hs4_unt 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hs3_r14
  have h10s02_V : 20 * ((E + 1) * (s0 * s0)) ≤ V := by
    have hmul : (E + 1) * (s0 * s0) = s0 ^ 2 * (E + 1) := by ring
    clear * - hmul hV_bound'; omega
  have h4s0_V : 4 * s0 ≤ V := by
    have h1 : 1 * (s0 * s0) ≤ (E + 1) * (s0 * s0) := Nat.mul_le_mul_right _ (Nat.succ_pos E)
    clear * - hs0_le_s02 h1 h10s02_V; omega
  have h2s02_V : 2 * s0 * s0 ≤ V := by
    have h1 : 1 * (s0 * s0) ≤ (E + 1) * (s0 * s0) := Nat.mul_le_mul_right _ (Nat.succ_pos E)
    have h2 : 2 * s0 * s0 = 2 * (s0 * s0) := by ring
    clear * - h1 h2 h10s02_V; omega
  obtain ⟨s5, hs5_eq, hs5_o, hs5_r, hs5_ms, hs5_mu⟩ := exists_setMem' s4 xs.length s0
  obtain ⟨s6, hs6_eq, hs6_o, hs6_r, hs6_ms, hs6_mu⟩ := exists_setMem' s5 (xs.length + 1) (4 * s0)
  obtain ⟨s7, hs7_eq, hs7_o, hs7_m, hs7_s, hs7_u⟩ := exists_setReg s6 10 (2 * s0 * s0)
  obtain ⟨s8, hs8_eq, hs8_o, hs8_r, hs8_ms, hs8_mu⟩ := exists_setMem' s7 (xs.length + 2) (2 * s0 * s0)
  have hp_st0 := imp_store_step (a := .reg 0) (v := .reg 8) (V := V) (M := M) hs5_eq
    (by simp [RExpr.eval, hs4_r0]) (by simp [RExpr.eval, hs4_r8])
    (by simp [RExpr.maxVal, hs4_r0]; clear * - hV_bound; omega)
    (by simp [RExpr.maxVal, hs4_r8]; clear * - hs0_V; omega) (by clear * - hM_bound; omega)
  have hp_st1 := imp_store_step (a := .add (.reg 0) (.const 1)) (v := .mul (.const 4) (.reg 8)) (V := V) (M := M) hs6_eq
    (by simp [RExpr.eval, hs5_r, hs4_r0]) (by simp [RExpr.eval, hs5_r, hs4_r8])
    (by simp only [RExpr.maxVal, RExpr.eval, hs5_r, hs4_r0]; (repeat' apply max_le); all_goals (clear * - hV_bound; omega))
    (by simp only [RExpr.maxVal, RExpr.eval, hs5_r, hs4_r8]; (repeat' apply max_le); all_goals (clear * - h4s0_V hs0_V hV_bound; omega))
    (by clear * - hM_bound; omega)
  have hp_a10 := imp_assign_step (dst := 10) (e := .mul (.mul (.const 2) (.reg 8)) (.reg 8)) (V := V) (M := M) hs7_eq
    (by simp [RExpr.eval, hs6_r, hs5_r, hs4_r8])
    (by simp only [RExpr.maxVal, RExpr.eval, hs6_r, hs5_r, hs4_r8]; (repeat' apply max_le); all_goals (clear * - h2s02_V h4s0_V hs0_V hV_bound; omega))
  have hp_st2 := imp_store_step (a := .add (.reg 0) (.const 2)) (v := .reg 10) (V := V) (M := M) hs8_eq
    (by simp [RExpr.eval, hs7_u 0 (ne_of_beq_false rfl), hs6_r, hs5_r, hs4_r0]) (by simp [RExpr.eval, hs7_s])
    (by simp only [RExpr.maxVal, RExpr.eval, hs7_u 0 (ne_of_beq_false rfl), hs6_r, hs5_r, hs4_r0]; (repeat' apply max_le); all_goals (clear * - hV_bound; omega))
    (by simp [RExpr.maxVal, hs7_s]; exact h2s02_V) (by clear * - hM_bound; omega)
  -- Track memory at s8
  have hs8_mem_in : ∀ j (hj : j < xs.length), memRead s8.mem j = xs[j] := fun j hj => by
    rw [hs8_mu j (by clear * - hj; omega), hs7_m, hs6_mu j (by clear * - hj; omega),
        hs5_mu j (by clear * - hj; omega), hs4_m, hs3_m]; exact hmem_in j hj
  have hs8_mem_getD : ∀ j, j < xs.length → memRead s8.mem j = xs[j]?.getD 0 := fun j hj => by
    rw [hs8_mem_in j hj, List.getElem?_eq_getElem hj]; rfl
  have hs8_m1 : memRead s8.mem (xs.length + 1) = 4 * s0 := by
    rw [hs8_mu _ (by omega), hs7_m, hs6_ms]
  have hs8_m2 : memRead s8.mem (xs.length + 2) = 2 * s0 * s0 := hs8_ms
  have hs8_r0 : s8.regs 0 = xs.length := by rw [hs8_r, hs7_u 0 (ne_of_beq_false rfl), hs6_r, hs5_r, hs4_r0]
  have hs8_r2 : s8.regs 2 = N := by rw [hs8_r, hs7_u 2 (ne_of_beq_false rfl), hs6_r, hs5_r, hs4_r2]
  have hs8_r3 : s8.regs 3 = E := by rw [hs8_r, hs7_u 3 (ne_of_beq_false rfl), hs6_r, hs5_r, hs4_r3]
  have hs8_r7 : s8.regs 7 = selfNat := by rw [hs8_r, hs7_u 7 (ne_of_beq_false rfl), hs6_r, hs5_r, hs4_r7]
  have hs8_r10 : s8.regs 10 = 2 * s0 * s0 := by rw [hs8_r, hs7_s]
  have hs8_r13 : s8.regs 13 = xs.length + 10 := by rw [hs8_r, hs7_u 13 (ne_of_beq_false rfl), hs6_r, hs5_r, hs4_r13]
  have hs8_r14 : s8.regs 14 = 0 := by rw [hs8_r, hs7_u 14 (ne_of_beq_false rfl), hs6_r, hs5_r, hs4_r14]
  have hs8_out : s8.out = st.out := by rw [hs8_o, hs7_o, hs6_o, hs5_o, hs4_o, hs3_o]
  -- Step 5: compute cs' in r12, alpha' in r9, beta' in r10
  set addCs : ℕ := 6 * E * s0 * s0 + selfNat
  have haddCs_eq : 3 * E * (2 * s0 * s0) + selfNat = addCs := by dsimp only [addCs]; ring
  have haddCs_V : 2 * addCs + 10 * W + 10 ≤ V := by
    have h6E : 6 * E * s0 * s0 ≤ 6 * ((E + 1) * (s0 * s0)) := by
      have : E * (s0 * s0) ≤ (E + 1) * (s0 * s0) := Nat.mul_le_mul_right _ (Nat.le_succ E)
      have h1 : 6 * E * s0 * s0 = 6 * (E * (s0 * s0)) := by ring
      clear * - this h1; omega
    have hmul : (E + 1) * (s0 * s0) = s0 ^ 2 * (E + 1) := by ring
    have h6W : 6 * W * W = 6 * (W ^ 2) := by rw [sq]; ring
    clear * - h6E hmul h6W hselfNat_le hW_le_W2 hW2_eq hlen hV_bound'; dsimp only [addCs]; omega
  obtain ⟨s9, hs9_eq, hs9_o, hs9_m, hs9_s, hs9_u⟩ := exists_setReg s8 11 (2 * addCs)
  obtain ⟨s10, hs10_eq, hs10_o, hs10_m, hs10_s, hs10_u⟩ := exists_setReg s9 9 (xs[2]?.getD 0)
  have h3E_eq : 3 * E * (2 * s0 * s0) = 6 * E * s0 * s0 := by ring
  have hp_a11 := imp_assign_step (dst := 11) (e := .mul (.const 2) (.add (.mul (.mul (.const 3) (.reg 3)) (.reg 10)) (.reg 7))) (V := V) (M := M) hs9_eq
    (by simp [RExpr.eval, hs8_r3, hs8_r10, hs8_r7, haddCs_eq])
    (by simp only [RExpr.maxVal, RExpr.eval, hs8_r3, hs8_r10, hs8_r7, haddCs_eq, h3E_eq]; (repeat' apply max_le); all_goals (clear * - haddCs_V h2s02_V hlen hV_bound'; dsimp only [addCs] at haddCs_V; omega))
  have hp_a9 := imp_assign_step (dst := 9) (e := .load (.const 2)) (V := V) (M := M) hs10_eq
    (by simp [RExpr.eval, hs9_m, hs8_mem_getD 2 (by clear * - hlen; omega)])
    (by simp only [RExpr.maxVal, RExpr.eval, hs9_m, hs8_mem_getD 2 (by clear * - hlen; omega)]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hcs_xs2 hW_le_W2 hW2_eq hV_bound; omega))
  have hp_sc_cs := encZScaleConstBImp_run (k := 4) (src := 9) (dst := 10) (s := s10) (V := V) (M := M)
    hs10_s (by (repeat' apply max_le); all_goals (clear * - hcs_xs2 hW_le_W2 hW2_eq hV_bound; omega))
  set s11 := s10.setReg 10 (encZScaleNat 4 (xs[2]?.getD 0))
  have hs11_r10 : s11.regs 10 = encZScaleNat 4 (xs[2]?.getD 0) := by simp [s11, ImpState.setReg]
  have hs11_r11 : s11.regs 11 = 2 * addCs := by
    simp [s11, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (11 : Fin 16) ≠ 10), hs10_u 11 (ne_of_beq_false rfl), hs9_s]
  have hsc_cs_le : encZScaleNat 4 (xs[2]?.getD 0) ≤ 8 * W + 5 := by
    have := encZScaleNat_le 4 (xs[2]?.getD 0); clear * - this hcs_xs2; omega
  have hp_add_cs := encZAddBImp_run (aReg := 10) (bReg := 11) (dst := 12) (s := s11) (V := V) (M := M)
    hs11_r10 hs11_r11 (by clear * - hsc_cs_le haddCs_V; omega)
  set s12 := s11.setReg 12 (encZAddNat (encZScaleNat 4 (xs[2]?.getD 0)) (2 * addCs))
  have hcs'_eq : encZAddNat (encZScaleNat 4 (xs[2]?.getD 0)) (2 * addCs) = encZ G'.constShift := by
    rw [encZAddNat_eq_encZ, decZ_encZScaleNat, decZ_two_mul, hcs_eq]
    congr 1; dsimp only [G', starSplitStruct, addCs, E, W, s0]
    push_cast; rw [hself_eq_full]; ring
  -- alpha' in r9
  obtain ⟨s13, hs13_eq, hs13_o, hs13_m, hs13_s, hs13_u⟩ := exists_setReg s12 9 (xs[3]?.getD 0)
  have hs12_mem : s12.mem = s8.mem := by simp [s12, s11, ImpState.setReg, hs10_m, hs9_m]
  have hp_a9' := imp_assign_step (dst := 9) (e := .load (.const 3)) (V := V) (M := M) hs13_eq
    (by simp [RExpr.eval, hs12_mem, hs8_mem_getD 3 (by clear * - hlen; omega)])
    (by simp only [RExpr.maxVal, RExpr.eval, hs12_mem, hs8_mem_getD 3 (by clear * - hlen; omega)]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - ha_xs3 hV_bound; omega))
  have hp_sc_a := encZScaleConstBImp_run (k := 4) (src := 9) (dst := 10) (s := s13) (V := V) (M := M)
    hs13_s (by (repeat' apply max_le); all_goals (clear * - ha_xs3 hV_bound; omega))
  set s14 := s13.setReg 10 (encZScaleNat 4 (xs[3]?.getD 0))
  obtain ⟨s15, hs15_eq, hs15_o, hs15_m, hs15_s, hs15_u⟩ := exists_setReg s14 11 2
  have hp_a11' := imp_assign_step (dst := 11) (e := .const 2) (V := V) (M := M) hs15_eq rfl (by simp [RExpr.maxVal]; clear * - hV_bound; omega)
  have hsc_a_le : encZScaleNat 4 (xs[3]?.getD 0) ≤ 8 * G.alpha.natAbs + 5 := by
    have := encZScaleNat_le 4 (xs[3]?.getD 0); clear * - this ha_xs3; omega
  have hs15_r10 : s15.regs 10 = encZScaleNat 4 (xs[3]?.getD 0) := by
    rw [hs15_u 10 (ne_of_beq_false rfl)]; simp [s14, ImpState.setReg]
  have hp_add_a := encZAddBImp_run (aReg := 10) (bReg := 11) (dst := 9) (s := s15) (V := V) (M := M)
    hs15_r10 hs15_s (by clear * - hsc_a_le hV_bound; omega)
  set s16 := s15.setReg 9 (encZAddNat (encZScaleNat 4 (xs[3]?.getD 0)) 2)
  have ha'_eq : encZAddNat (encZScaleNat 4 (xs[3]?.getD 0)) 2 = encZ G'.alpha := by
    rw [encZAddNat_eq_encZ, decZ_encZScaleNat, decZ_two, ha_eq]; rfl
  -- beta' in r10
  have hs16_mem : s16.mem = s8.mem := by simp [s16, hs15_m, s14, ImpState.setReg, hs13_m, hs12_mem]
  obtain ⟨s17, hs17_eq, hs17_o, hs17_m, hs17_s, hs17_u⟩ := exists_setReg s16 10 (xs[4]?.getD 0)
  have hp_a10' := imp_assign_step (dst := 10) (e := .load (.const 4)) (V := V) (M := M) hs17_eq
    (by simp [RExpr.eval, hs16_mem, hs8_mem_getD 4 (by clear * - hlen; omega)])
    (by simp only [RExpr.maxVal, RExpr.eval, hs16_mem, hs8_mem_getD 4 (by clear * - hlen; omega)]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hb_xs4 hV_bound; omega))
  have hp_sc_b := encZScaleConstBImp_run (k := 4) (src := 10) (dst := 11) (s := s17) (V := V) (M := M)
    hs17_s (by (repeat' apply max_le); all_goals (clear * - hb_xs4 hV_bound; omega))
  set s18 := s17.setReg 11 (encZScaleNat 4 (xs[4]?.getD 0))
  obtain ⟨s19, hs19_eq, hs19_o, hs19_m, hs19_s, hs19_u⟩ := exists_setReg s18 4 3
  have hp_a4' := imp_assign_step (dst := 4) (e := .const 3) (V := V) (M := M) hs19_eq rfl (by simp [RExpr.maxVal]; clear * - hV_bound; omega)
  have hsc_b_le : encZScaleNat 4 (xs[4]?.getD 0) ≤ 8 * G.beta.natAbs + 5 := by
    have := encZScaleNat_le 4 (xs[4]?.getD 0); clear * - this hb_xs4; omega
  have hs19_r11 : s19.regs 11 = encZScaleNat 4 (xs[4]?.getD 0) := by
    rw [hs19_u 11 (ne_of_beq_false rfl)]; simp [s18, ImpState.setReg]
  have hp_add_b := encZAddBImp_run (aReg := 11) (bReg := 4) (dst := 10) (s := s19) (V := V) (M := M)
    hs19_r11 hs19_s (by clear * - hsc_b_le hV_bound; omega)
  set s20 := s19.setReg 10 (encZAddNat (encZScaleNat 4 (xs[4]?.getD 0)) 3)
  have hb'_eq : encZAddNat (encZScaleNat 4 (xs[4]?.getD 0)) 3 = encZ G'.beta := by
    rw [encZAddNat_eq_encZ, decZ_encZScaleNat, decZ_three, hb_eq]
    exact congrArg encZ (by dsimp only [G', starSplitStruct]; omega)
  -- Step 6: push 6 header words
  have hs20_r0 : s20.regs 0 = xs.length := by
    simp only [s20, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 10)]
    rw [hs19_u 0 (ne_of_beq_false rfl)]; simp only [s18, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 11)]
    rw [hs17_u 0 (ne_of_beq_false rfl)]; simp only [s16, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 9)]
    rw [hs15_u 0 (ne_of_beq_false rfl)]; simp only [s14, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 10)]
    rw [hs13_u 0 (ne_of_beq_false rfl)]; simp only [s12, s11, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 12), Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 10)]
    rw [hs10_u 0 (ne_of_beq_false rfl), hs9_u 0 (ne_of_beq_false rfl), hs8_r0]
  have hs20_r2 : s20.regs 2 = N := by
    simp only [s20, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 10)]
    rw [hs19_u 2 (ne_of_beq_false rfl)]; simp only [s18, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 11)]
    rw [hs17_u 2 (ne_of_beq_false rfl)]; simp only [s16, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 9)]
    rw [hs15_u 2 (ne_of_beq_false rfl)]; simp only [s14, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 10)]
    rw [hs13_u 2 (ne_of_beq_false rfl)]; simp only [s12, s11, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 12), Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 10)]
    rw [hs10_u 2 (ne_of_beq_false rfl), hs9_u 2 (ne_of_beq_false rfl), hs8_r2]
  have hs20_r3 : s20.regs 3 = E := by
    simp only [s20, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 10)]
    rw [hs19_u 3 (ne_of_beq_false rfl)]; simp only [s18, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 11)]
    rw [hs17_u 3 (ne_of_beq_false rfl)]; simp only [s16, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 9)]
    rw [hs15_u 3 (ne_of_beq_false rfl)]; simp only [s14, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 10)]
    rw [hs13_u 3 (ne_of_beq_false rfl)]; simp only [s12, s11, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 12), Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 10)]
    rw [hs10_u 3 (ne_of_beq_false rfl), hs9_u 3 (ne_of_beq_false rfl), hs8_r3]
  have hs20_r13 : s20.regs 13 = xs.length + 10 := by
    simp only [s20, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 10)]
    rw [hs19_u 13 (ne_of_beq_false rfl)]; simp only [s18, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 11)]
    rw [hs17_u 13 (ne_of_beq_false rfl)]; simp only [s16, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 9)]
    rw [hs15_u 13 (ne_of_beq_false rfl)]; simp only [s14, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 10)]
    rw [hs13_u 13 (ne_of_beq_false rfl)]; simp only [s12, s11, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 12), Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 10)]
    rw [hs10_u 13 (ne_of_beq_false rfl), hs9_u 13 (ne_of_beq_false rfl), hs8_r13]
  have hs20_r14 : s20.regs 14 = 0 := by
    simp only [s20, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 10)]
    rw [hs19_u 14 (ne_of_beq_false rfl)]; simp only [s18, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 11)]
    rw [hs17_u 14 (ne_of_beq_false rfl)]; simp only [s16, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 9)]
    rw [hs15_u 14 (ne_of_beq_false rfl)]; simp only [s14, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 10)]
    rw [hs13_u 14 (ne_of_beq_false rfl)]; simp only [s12, s11, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 12), Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 10)]
    rw [hs10_u 14 (ne_of_beq_false rfl), hs9_u 14 (ne_of_beq_false rfl), hs8_r14]
  have hs20_r12 : s20.regs 12 = encZ G'.constShift := by
    simp only [s20, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (12 : Fin 16) ≠ 10)]
    rw [hs19_u 12 (ne_of_beq_false rfl)]; simp only [s18, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (12 : Fin 16) ≠ 11)]
    rw [hs17_u 12 (ne_of_beq_false rfl)]; simp only [s16, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (12 : Fin 16) ≠ 9)]
    rw [hs15_u 12 (ne_of_beq_false rfl)]; simp only [s14, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (12 : Fin 16) ≠ 10)]
    rw [hs13_u 12 (ne_of_beq_false rfl)]; simp only [s12, ImpState.setReg, Function.update_self, hcs'_eq]
  have hs20_r9 : s20.regs 9 = encZ G'.alpha := by
    simp only [s20, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (9 : Fin 16) ≠ 10)]
    rw [hs19_u 9 (ne_of_beq_false rfl)]; simp only [s18, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (9 : Fin 16) ≠ 11)]
    rw [hs17_u 9 (ne_of_beq_false rfl)]; simp only [s16, ImpState.setReg, Function.update_self, ha'_eq]
  have hs20_r10 : s20.regs 10 = encZ G'.beta := by simp [s20, ImpState.setReg, hb'_eq]
  have hs20_mem : s20.mem = s8.mem := by simp [s20, hs19_m, s18, ImpState.setReg, hs17_m, hs16_mem]
  have hs20_out : s20.out = st.out := by
    simp only [s20, ImpState.setReg, hs19_o, s18, hs17_o, s16, hs15_o, s14, hs13_o, s12, s11, hs10_o, hs9_o, hs8_out]
  have hcs'_V : encZ G'.constShift ≤ V := by
    rw [← hcs'_eq]; have := encZAddNat_le (encZScaleNat 4 (xs[2]?.getD 0)) (2 * addCs); clear * - this hsc_cs_le haddCs_V; omega
  have ha'_V : encZ G'.alpha ≤ V := by
    rw [← ha'_eq]; have := encZAddNat_le (encZScaleNat 4 (xs[3]?.getD 0)) 2; clear * - this hsc_a_le hV_bound; omega
  have hb'_V : encZ G'.beta ≤ V := by
    rw [← hb'_eq]; have := encZAddNat_le (encZScaleNat 4 (xs[4]?.getD 0)) 3; clear * - this hsc_b_le hV_bound; omega
  obtain ⟨sf, hsf_run, hsf_o, hsf_r14, hsf_regs, hsf_lo, hsf_hi⟩ :=
    pushOutList_run_append
      [.add (.reg 2) (.mul (.const 2) (.reg 3)), .mul (.const 3) (.reg 3), .reg 12, .reg 9, .reg 10, .reg 2]
      s20 (xs.length + 10) [] hdr V M hs20_r13 hs20_r14
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl|rfl|rfl|rfl|rfl|rfl
          · simp only [RExpr.maxVal, RExpr.eval, hs20_r2, hs20_r3]; (repeat' apply max_le); all_goals (clear * - hlen hV_bound; omega)
          · simp only [RExpr.maxVal, RExpr.eval, hs20_r3]; (repeat' apply max_le); all_goals (clear * - hlen hV_bound; omega)
          · simp [RExpr.maxVal, hs20_r12]; exact hcs'_V
          · simp [RExpr.maxVal, hs20_r9]; exact ha'_V
          · simp [RExpr.maxVal, hs20_r10]; exact hb'_V
          · simp [RExpr.maxVal, hs20_r2]; clear * - hlen hV_bound; omega)
      (by simp [RExpr.eval, hs20_r2, hs20_r3, hs20_r12, hs20_r9, hs20_r10, hdr, N, E])
      (by simp; clear * - hV_bound; omega) (by simp; clear * - hM_bound; omega)
      (fun j hj => by simp at hj)
  have hfull : starSplitHeaderBImp.Run st sf (40 * E + 450) V M :=
    (hp1.seq (hp2.seq (hs3_run.seq (hs4_run.seq (hp_st0.seq (hp_st1.seq (hp_a10.seq (hp_st2.seq (hp_a11.seq (hp_a9.seq
      (hp_sc_cs.seq (hp_add_cs.seq (hp_a9'.seq (hp_sc_a.seq (hp_a11'.seq (hp_add_a.seq (hp_a10'.seq (hp_sc_b.seq (hp_a4'.seq
        (hp_add_b.seq (hsf_run.seq (BImp.Run.skip _ V M)))))))))))))))))))))).mono
      (by clear * -; simp only [RExpr.steps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) le_rfl le_rfl
  refine ⟨sf, hfull, hsf_o.trans hs20_out,
    (hsf_regs 0 (ne_of_beq_false rfl)).trans hs20_r0,
    (hsf_regs 2 (ne_of_beq_false rfl)).trans hs20_r2,
    (hsf_regs 3 (ne_of_beq_false rfl)).trans hs20_r3,
    (hsf_regs 13 (ne_of_beq_false rfl)).trans hs20_r13,
    by simpa [hdr] using hsf_r14,
    fun j hj => by rw [hsf_lo j (by clear * - hj; omega), hs20_mem]; exact hs8_mem_in j hj,
    by rw [hsf_lo _ (by omega), hs20_mem]; exact hs8_m1,
    by rw [hsf_lo _ (by omega), hs20_mem]; exact hs8_m2,
    fun j hj => by simpa [hdr] using hsf_hi j (by simpa [hdr] using hj)⟩

lemma starSplitSitesBImp_run {R : ℕ} {st : ImpState} {xs : List ℕ} {G : GridHeisInt} {acc : List ℕ} {V M : ℕ}
    (hdec : natListToGridHeisInt? xs = some G)
    (hr0 : st.regs 0 = xs.length) (hr2 : st.regs 2 = G.N) (hr3 : st.regs 3 = G.edges.length)
    (hr13 : st.regs 13 = xs.length + 10) (hr14 : st.regs 14 = acc.length)
    (hmem_in : ∀ j (hj : j < xs.length), memRead st.mem j = xs[j])
    (hmem_s1 : memRead st.mem (xs.length + 1) = 4 * dimerS0 G.edges.length (dimerW G.constShift G.edges))
    (hmem_s2 : memRead st.mem (xs.length + 2) = 2 * dimerS0 G.edges.length (dimerW G.constShift G.edges) * dimerS0 G.edges.length (dimerW G.constShift G.edges))
    (hmem_out : ∀ j (hj : j < acc.length), memRead st.mem (xs.length + 10 + j) = acc[j])
    (hV_xs : ∀ x ∈ xs, (4 * R + 16) * x + 20 ≤ V)
    (hV_out : xs.length + 10 + acc.length + 2 * G.N + 4 * G.edges.length ≤ V)
    (hM_out : xs.length + 10 + acc.length + 2 * G.N + 4 * G.edges.length ≤ M) :
    let G' := starSplitStruct R G
    let sitesSeg : List ℕ := G'.sites.flatMap fun p => [encZ p.1, encZ p.2]
    ∃ st' : ImpState,
      (starSplitSitesBImp R).Run st st' (150 * G.N + 500 * G.edges.length + 40) V M ∧
      st'.out = st.out ∧
      st'.regs 0 = xs.length ∧ st'.regs 2 = G.N ∧ st'.regs 3 = G.edges.length ∧
      st'.regs 13 = xs.length + 10 ∧ st'.regs 14 = (acc ++ sitesSeg).length ∧
      (∀ j (hj : j < xs.length), memRead st'.mem j = xs[j]) ∧
      memRead st'.mem (xs.length + 1) = 4 * dimerS0 G.edges.length (dimerW G.constShift G.edges) ∧
      memRead st'.mem (xs.length + 2) = 2 * dimerS0 G.edges.length (dimerW G.constShift G.edges) * dimerS0 G.edges.length (dimerW G.constShift G.edges) ∧
      (∀ j (hj : j < (acc ++ sitesSeg).length), memRead st'.mem (xs.length + 10 + j) = (acc ++ sitesSeg)[j]) := by
  intro G' sitesSeg
  obtain ⟨_, hlen, _, _, _, _, _, hsites_eq, hedges_eq, hedges_wf⟩ := natListToGridHeisInt?_eq_some hdec
  set N := G.N
  set E := G.edges.length
  set S := 2 * R + 5
  set origSeg : List ℕ := (G.sites.map fun p => ((S : ℤ) * p.1, (S : ℤ) * p.2)).flatMap fun p => [encZ p.1, encZ p.2]
  set abSeg : List ℕ := (G.edges.flatMap fun e =>
    let pu := G.sites[e.1]?.getD (0, 0); let pv := G.sites[e.2.1]?.getD (0, 0)
    [(((S - 1 : ℕ) : ℤ) * pu.1 + pv.1, ((S - 1 : ℕ) : ℤ) * pu.2 + pv.2),
     (((S - 1 : ℕ) : ℤ) * pv.1 + pu.1, ((S - 1 : ℕ) : ℤ) * pv.2 + pu.2)]).flatMap fun p => [encZ p.1, encZ p.2]
  have hsitesSeg_eq : sitesSeg = origSeg ++ abSeg := by
    dsimp only [sitesSeg, G', starSplitStruct, origSeg, abSeg, S]; rw [List.flatMap_append]
  have hxs_V : ∀ j, j < xs.length → (4 * R + 16) * (xs[j]?.getD 0) + 20 ≤ V := fun j hj => by
    have h := hV_xs _ (List.getElem_mem hj)
    rw [List.getElem?_eq_getElem hj, Option.getD_some]; exact h
  have hsite_get : ∀ q (hq : q < N),
      G.sites[q]?.getD (0, 0) = (decZ (xs[5 + 2 * q]?.getD 0), decZ (xs[6 + 2 * q]?.getD 0)) := fun q hq => by
    rw [hsites_eq, List.getElem?_map, List.getElem?_range hq]; simp [show 5 + 2 * q + 1 = 6 + 2 * q by omega]
  have hedge_get : ∀ k (hk : k < E),
      G.edges[k]?.getD (0, 0, 0) = (xs[5 + 2 * N + 3 * k]?.getD 0, xs[6 + 2 * N + 3 * k]?.getD 0, decZ (xs[7 + 2 * N + 3 * k]?.getD 0)) ∧
      xs[5 + 2 * N + 3 * k]?.getD 0 < xs[6 + 2 * N + 3 * k]?.getD 0 ∧ xs[6 + 2 * N + 3 * k]?.getD 0 < N := fun k hk => by
    have h1 : G.edges[k]?.getD (0, 0, 0) = (xs[5 + 2 * N + 3 * k]?.getD 0, xs[6 + 2 * N + 3 * k]?.getD 0, decZ (xs[7 + 2 * N + 3 * k]?.getD 0)) := by
      rw [hedges_eq, List.getElem?_map, List.getElem?_range hk]
      simp [show 5 + 2 * N + 3 * k + 1 = 6 + 2 * N + 3 * k by omega, show 5 + 2 * N + 3 * k + 2 = 7 + 2 * N + 3 * k by omega]
    have hmem : G.edges[k]'hk ∈ G.edges := List.getElem_mem hk
    have hwf := hedges_wf _ hmem
    have h2 : G.edges[k]'hk = G.edges[k]?.getD (0, 0, 0) := by rw [List.getElem?_eq_getElem hk]; rfl
    rw [h2, h1] at hwf; exact ⟨h1, hwf.1, hwf.2⟩
  -- Loop 1: emit `origSeg`
  let origPref (k : ℕ) : List ℕ :=
    (List.range k).flatMap fun q => [encZScaleNat S (xs[5 + 2 * q]?.getD 0), encZScaleNat S (xs[6 + 2 * q]?.getD 0)]
  have horigPref_len : ∀ k, (origPref k).length = 2 * k := fun k => by
    induction k with
    | zero => simp [origPref]
    | succ k ih => simp [origPref, List.range_succ, List.flatMap_append, ih]; omega
  have horigPref_full : origPref N = origSeg := by
    dsimp only [origPref, origSeg]
    rw [hsites_eq, List.map_map, List.flatMap_map]
    congr 1; funext q
    simp only [Function.comp_apply, List.cons.injEq, and_true]
    exact ⟨encZScaleNat_eq_encZ S _, by rw [show 5 + 2 * q + 1 = 6 + 2 * q by omega]; exact encZScaleNat_eq_encZ S _⟩
  let Inv1 (k : ℕ) (s : ImpState) : Prop :=
    s.out = st.out ∧ s.regs 0 = xs.length ∧ s.regs 2 = N ∧ s.regs 3 = E ∧
    s.regs 13 = xs.length + 10 ∧ s.regs 5 = k ∧ s.regs 14 = (acc ++ origPref k).length ∧
    (∀ j (hj : j < xs.length), memRead s.mem j = xs[j]) ∧
    memRead s.mem (xs.length + 1) = 4 * dimerS0 E (dimerW G.constShift G.edges) ∧
    memRead s.mem (xs.length + 2) = 2 * dimerS0 E (dimerW G.constShift G.edges) * dimerS0 E (dimerW G.constShift G.edges) ∧
    (∀ j (hj : j < (acc ++ origPref k).length), memRead s.mem (xs.length + 10 + j) = (acc ++ origPref k)[j])
  obtain ⟨s1, hs1_inv, hs1_run⟩ := BImp.Run.forLoop (i := 5) (limReg := 6) (lim := .reg 2)
    (body := bSeq [
      .assign 7 (.load (.add (.const 5) (.mul (.const 2) (.reg 5)))),
      .assign 8 (.load (.add (.const 6) (.mul (.const 2) (.reg 5)))),
      encZScaleConstBImp (2 * R + 5) 7 9,
      encZScaleConstBImp (2 * R + 5) 8 10,
      pushOutList [.reg 9, .reg 10]])
    (s := st) (N := N) (K := 140) (V := V) (M := M) Inv1
    (by simp [RExpr.eval, hr2, N]) (by simp [RExpr.maxVal, hr2]; clear * - hlen hV_out; omega)
    (by clear * - hlen hV_out; omega)
    (by refine ⟨rfl, hr0, hr2, hr3, hr13, by simp [ImpState.setReg], by simp [ImpState.setReg, hr14, origPref],
          hmem_in, hmem_s1, hmem_s2, by simpa [ImpState.setReg, origPref] using hmem_out⟩)
    (fun q hq s hinv => by
      rcases hinv with ⟨ho, hr0s, hr2s, hr3s, hr13s, hr5s, hr14s, hm_in, hm_s1, hm_s2, hm_out⟩
      have hm_getD : ∀ j, j < xs.length → memRead s.mem j = xs[j]?.getD 0 := fun j hj => by
        rw [hm_in j hj, List.getElem?_eq_getElem hj]; rfl
      have hi1 : 5 + 2 * q < xs.length := by clear * - hlen hq; omega
      have hi2 : 6 + 2 * q < xs.length := by clear * - hlen hq; omega
      have hVx : (4 * R + 16) * (xs[5 + 2 * q]?.getD 0) + 20 ≤ V := hxs_V _ hi1
      have hVy : (4 * R + 16) * (xs[6 + 2 * q]?.getD 0) + 20 ≤ V := hxs_V _ hi2
      have hx_le_V : xs[5 + 2 * q]?.getD 0 + 2 ≤ V := by
        have := Nat.le_mul_of_pos_left (xs[5 + 2 * q]?.getD 0) (by omega : 0 < 4 * R + 16); clear * - this hVx; omega
      have hy_le_V : xs[6 + 2 * q]?.getD 0 + 2 ≤ V := by
        have := Nat.le_mul_of_pos_left (xs[6 + 2 * q]?.getD 0) (by omega : 0 < 4 * R + 16); clear * - this hVy; omega
      have hS_le_V : S ≤ V := by
        have h1 := hxs_V 0 (by clear * - hlen; omega)
        have h0 : xs[0]?.getD 0 = N := by obtain ⟨_, _, h0, _, _, _, _, _, _, _⟩ := natListToGridHeisInt?_eq_some hdec; exact h0
        have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hq
        have := Nat.le_mul_of_pos_right (4 * R + 16) (h0 ▸ hNpos)
        dsimp only [S]; clear * - this h1; omega
      obtain ⟨q1, hq1_eq, hq1_o, hq1_m, hq1_s, hq1_u⟩ := exists_setReg s 7 (xs[5 + 2 * q]?.getD 0)
      obtain ⟨q2, hq2_eq, hq2_o, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 8 (xs[6 + 2 * q]?.getD 0)
      have ha1 := imp_assign_step (dst := 7) (e := .load (.add (.const 5) (.mul (.const 2) (.reg 5)))) (V := V) (M := M) hq1_eq
        (by simp [RExpr.eval, hr5s, hm_getD _ hi1])
        (by simp only [RExpr.maxVal, RExpr.eval, hr5s, hm_getD _ hi1]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hi1 hx_le_V hV_out; omega))
      have ha2 := imp_assign_step (dst := 8) (e := .load (.add (.const 6) (.mul (.const 2) (.reg 5)))) (V := V) (M := M) hq2_eq
        (by simp [RExpr.eval, hq1_m, hq1_u 5 (ne_of_beq_false rfl), hr5s, hm_getD _ hi2])
        (by simp only [RExpr.maxVal, RExpr.eval, hq1_m, hq1_u 5 (ne_of_beq_false rfl), hr5s, hm_getD _ hi2]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hi2 hy_le_V hV_out; omega))
      have hq2_r7 : q2.regs 7 = xs[5 + 2 * q]?.getD 0 := (hq2_u 7 (ne_of_beq_false rfl)).trans hq1_s
      have hS_mul_x : 2 * (S * (xs[5 + 2 * q]?.getD 0 / 2)) + 2 ≤ V := by
        have h1 := Nat.mul_le_mul_left S (Nat.mul_div_le (xs[5 + 2 * q]?.getD 0) 2)
        have h2 : S * (2 * (xs[5 + 2 * q]?.getD 0 / 2)) = 2 * (S * (xs[5 + 2 * q]?.getD 0 / 2)) := by ring
        have h3 : S * xs[5 + 2 * q]?.getD 0 ≤ (4 * R + 16) * xs[5 + 2 * q]?.getD 0 := Nat.mul_le_mul_right _ (by dsimp only [S]; omega)
        clear * - h1 h2 h3 hVx; omega
      have hS_mul_y : 2 * (S * (xs[6 + 2 * q]?.getD 0 / 2)) + 2 ≤ V := by
        have h1 := Nat.mul_le_mul_left S (Nat.mul_div_le (xs[6 + 2 * q]?.getD 0) 2)
        have h2 : S * (2 * (xs[6 + 2 * q]?.getD 0 / 2)) = 2 * (S * (xs[6 + 2 * q]?.getD 0 / 2)) := by ring
        have h3 : S * xs[6 + 2 * q]?.getD 0 ≤ (4 * R + 16) * xs[6 + 2 * q]?.getD 0 := Nat.mul_le_mul_right _ (by dsimp only [S]; omega)
        clear * - h1 h2 h3 hVy; omega
      have hsc1 := encZScaleConstBImp_run (k := S) (src := 7) (dst := 9) (s := q2) (V := V) (M := M)
        hq2_r7 (by (repeat' apply max_le); all_goals (clear * - hS_mul_x hS_le_V hx_le_V; omega))
      set q3 := q2.setReg 9 (encZScaleNat S (xs[5 + 2 * q]?.getD 0))
      have hq3_r8 : q3.regs 8 = xs[6 + 2 * q]?.getD 0 := by simp [q3, ImpState.setReg, hq2_s]
      have hsc2 := encZScaleConstBImp_run (k := S) (src := 8) (dst := 10) (s := q3) (V := V) (M := M)
        hq3_r8 (by (repeat' apply max_le); all_goals (clear * - hS_mul_y hS_le_V hy_le_V; omega))
      set q4 := q3.setReg 10 (encZScaleNat S (xs[6 + 2 * q]?.getD 0))
      have hscx_le : encZScaleNat S (xs[5 + 2 * q]?.getD 0) ≤ V := by
        have h1 := encZScaleNat_le S (xs[5 + 2 * q]?.getD 0)
        have h2 : S * xs[5 + 2 * q]?.getD 0 ≤ (4 * R + 16) * xs[5 + 2 * q]?.getD 0 := Nat.mul_le_mul_right _ (by dsimp only [S]; omega)
        clear * - h1 h2 hVx; omega
      have hscy_le : encZScaleNat S (xs[6 + 2 * q]?.getD 0) ≤ V := by
        have h1 := encZScaleNat_le S (xs[6 + 2 * q]?.getD 0)
        have h2 : S * xs[6 + 2 * q]?.getD 0 ≤ (4 * R + 16) * xs[6 + 2 * q]?.getD 0 := Nat.mul_le_mul_right _ (by dsimp only [S]; omega)
        clear * - h1 h2 hVy; omega
      have hq4_unt : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → q4.regs r = s.regs r := fun r h7 h8 h9 h10 => by
        simp only [q4, q3, ImpState.setReg, Function.update_of_ne h10, Function.update_of_ne h9]
        exact (hq2_u r h8).trans (hq1_u r h7)
      have hq4_mem : q4.mem = s.mem := by simp [q4, q3, ImpState.setReg, hq2_m, hq1_m]
      have hq4_out : q4.out = st.out := by simp [q4, q3, ImpState.setReg, hq2_o, hq1_o, ho]
      have hq4_r9 : q4.regs 9 = encZScaleNat S (xs[5 + 2 * q]?.getD 0) := by simp [q4, q3, ImpState.setReg]
      have hq4_r10 : q4.regs 10 = encZScaleNat S (xs[6 + 2 * q]?.getD 0) := by simp [q4, ImpState.setReg]
      obtain ⟨q5, hq5_run, hq5_o, hq5_r14, hq5_regs, hq5_lo, hq5_hi⟩ :=
        pushOutList_run_append [.reg 9, .reg 10] q4 (xs.length + 10) (acc ++ origPref q)
          [encZScaleNat S (xs[5 + 2 * q]?.getD 0), encZScaleNat S (xs[6 + 2 * q]?.getD 0)] V M
          ((hq4_unt 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr13s)
          ((hq4_unt 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr14s)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl <;> rfl)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl <;> rfl)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl
              · simp [RExpr.maxVal, hq4_r9]; exact hscx_le
              · simp [RExpr.maxVal, hq4_r10]; exact hscy_le)
          (by simp [RExpr.eval, hq4_r9, hq4_r10])
          (by simp [List.length_append, horigPref_len]; clear * - hq hV_out; omega)
          (by simp [List.length_append, horigPref_len]; clear * - hq hM_out; omega)
          (by rw [hq4_mem]; exact hm_out)
      have hpref_next : acc ++ origPref (q + 1) = (acc ++ origPref q) ++ [encZScaleNat S (xs[5 + 2 * q]?.getD 0), encZScaleNat S (xs[6 + 2 * q]?.getD 0)] := by
        dsimp only [origPref]; rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      refine ⟨q5, (ha1.seq (ha2.seq (hsc1.seq (hsc2.seq (hq5_run.seq (BImp.Run.skip _ V M)))))).mono (by clear * -; simp only [RExpr.steps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) le_rfl le_rfl,
        hq5_o.trans hq4_out,
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 5)]; exact (hq5_regs 0 (ne_of_beq_false rfl)).trans ((hq4_unt 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr0s),
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 5)]; exact (hq5_regs 2 (ne_of_beq_false rfl)).trans ((hq4_unt 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr2s),
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 5)]; exact (hq5_regs 3 (ne_of_beq_false rfl)).trans ((hq4_unt 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr3s),
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 5)]; exact (hq5_regs 13 (ne_of_beq_false rfl)).trans ((hq4_unt 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr13s),
        by simp [ImpState.setReg],
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 5), hq5_r14, hpref_next],
        fun j hj => by simp only [ImpState.setReg]; rw [hq5_lo j (by clear * - hj; omega), hq4_mem]; exact hm_in j hj,
        by simp only [ImpState.setReg]; rw [hq5_lo _ (by omega), hq4_mem]; exact hm_s1,
        by simp only [ImpState.setReg]; rw [hq5_lo _ (by omega), hq4_mem]; exact hm_s2,
        fun j hj => by simp only [ImpState.setReg]; simpa only [hpref_next] using hq5_hi j (by rwa [← hpref_next])⟩)
  rcases hs1_inv with ⟨hs1_o, hs1_r0, hs1_r2, hs1_r3, hs1_r13, _, hs1_r14, hs1_in, hs1_s1, hs1_s2, hs1_out⟩
  rw [horigPref_full] at hs1_r14 hs1_out
  -- Loop 2: emit `abSeg`
  let abWord (k : ℕ) : List ℕ :=
    let u := xs[5 + 2 * N + 3 * k]?.getD 0
    let v := xs[6 + 2 * N + 3 * k]?.getD 0
    let ux := xs[5 + 2 * u]?.getD 0; let vx := xs[5 + 2 * v]?.getD 0
    let uy := xs[6 + 2 * u]?.getD 0; let vy := xs[6 + 2 * v]?.getD 0
    [encZAddNat (encZScaleNat (2 * R + 4) ux) vx,
     encZAddNat (encZScaleNat (2 * R + 4) uy) vy,
     encZAddNat (encZScaleNat (2 * R + 4) vx) ux,
     encZAddNat (encZScaleNat (2 * R + 4) vy) uy]
  let abPref (k : ℕ) : List ℕ := (List.range k).flatMap abWord
  have habPref_len : ∀ k, (abPref k).length = 4 * k := fun k => by
    induction k with
    | zero => simp [abPref]
    | succ k ih => simp [abPref, abWord, List.range_succ, List.flatMap_append, ih]; omega
  have habPref_full : abPref E = abSeg := by
    dsimp only [abPref, abSeg]
    have hG_map : G.edges = (List.range E).map fun k => G.edges[k]?.getD (0, 0, 0) := by
      apply List.ext_getElem (by simp [E]); intro k hk _; simp [List.getElem?_eq_getElem (by simpa using hk)]
    conv_rhs => rw [hG_map]
    rw [List.flatMap_map, List.flatMap_assoc]
    have hgen : ∀ l : List ℕ, (∀ k ∈ l, k < E) →
        l.flatMap abWord =
        l.flatMap (fun k =>
          let e := G.edges[k]?.getD (0, 0, 0)
          let pu := G.sites[e.1]?.getD (0, 0); let pv := G.sites[e.2.1]?.getD (0, 0)
          ([(((S - 1 : ℕ) : ℤ) * pu.1 + pv.1, ((S - 1 : ℕ) : ℤ) * pu.2 + pv.2),
            (((S - 1 : ℕ) : ℤ) * pv.1 + pu.1, ((S - 1 : ℕ) : ℤ) * pv.2 + pu.2)]).flatMap fun p => [encZ p.1, encZ p.2]) := by
      intro l hl; induction l with
      | nil => simp
      | cons k tl ih =>
        rw [List.flatMap_cons, List.flatMap_cons, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
        congr 1
        have ⟨heq, huv, hvN⟩ := hedge_get k (hl k (List.mem_cons_self ..))
        have hpu := hsite_get _ (lt_trans huv hvN)
        have hpv := hsite_get _ hvN
        have hS1 : S - 1 = 2 * R + 4 := by dsimp only [S]; omega
        simp only [abWord, heq, hpu, hpv, hS1, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          encZAddNat_eq_encZ, decZ_encZScaleNat]
    exact hgen (List.range E) (fun k hk => List.mem_range.mp hk)
  let Inv2 (k : ℕ) (s : ImpState) : Prop :=
    s.out = st.out ∧ s.regs 0 = xs.length ∧ s.regs 2 = N ∧ s.regs 3 = E ∧
    s.regs 13 = xs.length + 10 ∧ s.regs 5 = k ∧ s.regs 14 = (acc ++ origSeg ++ abPref k).length ∧
    (∀ j (hj : j < xs.length), memRead s.mem j = xs[j]) ∧
    memRead s.mem (xs.length + 1) = 4 * dimerS0 E (dimerW G.constShift G.edges) ∧
    memRead s.mem (xs.length + 2) = 2 * dimerS0 E (dimerW G.constShift G.edges) * dimerS0 E (dimerW G.constShift G.edges) ∧
    (∀ j (hj : j < (acc ++ origSeg ++ abPref k).length), memRead s.mem (xs.length + 10 + j) = (acc ++ origSeg ++ abPref k)[j])
  obtain ⟨s2, hs2_inv, hs2_run⟩ := BImp.Run.forLoop (i := 5) (limReg := 6) (lim := .reg 3)
    (body := bSeq [
      .assign 7 (.load (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5))))),
      .assign 8 (.load (.add (.const 6) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5))))),
      .assign 9 (.load (.add (.const 5) (.mul (.const 2) (.reg 7)))),
      .assign 10 (.load (.add (.const 5) (.mul (.const 2) (.reg 8)))),
      encZScaleConstBImp (2 * R + 4) 9 11,
      encZAddBImp 11 10 12,
      .store (.add (.reg 0) (.const 3)) (.reg 12),
      encZScaleConstBImp (2 * R + 4) 10 11,
      encZAddBImp 11 9 12,
      .store (.add (.reg 0) (.const 5)) (.reg 12),
      .assign 9 (.load (.add (.const 6) (.mul (.const 2) (.reg 7)))),
      .assign 10 (.load (.add (.const 6) (.mul (.const 2) (.reg 8)))),
      encZScaleConstBImp (2 * R + 4) 9 11,
      encZAddBImp 11 10 12,
      .store (.add (.reg 0) (.const 4)) (.reg 12),
      encZScaleConstBImp (2 * R + 4) 10 11,
      encZAddBImp 11 9 12,
      .store (.add (.reg 0) (.const 6)) (.reg 12),
      .assign 7 (.load (.add (.reg 0) (.const 3))),
      .assign 8 (.load (.add (.reg 0) (.const 4))),
      .assign 9 (.load (.add (.reg 0) (.const 5))),
      .assign 10 (.load (.add (.reg 0) (.const 6))),
      pushOutList [.reg 7, .reg 8, .reg 9, .reg 10]])
    (s := s1) (N := E) (K := 480) (V := V) (M := M) Inv2
    (by simp [RExpr.eval, hs1_r3, E]) (by simp [RExpr.maxVal, hs1_r3]; clear * - hlen hV_out; omega)
    (by clear * - hlen hV_out; omega)
    (by refine ⟨hs1_o, by simp [ImpState.setReg, hs1_r0], by simp [ImpState.setReg, hs1_r2], by simp [ImpState.setReg, hs1_r3],
          by simp [ImpState.setReg, hs1_r13], by simp [ImpState.setReg], by simp [ImpState.setReg, hs1_r14, abPref],
          hs1_in, hs1_s1, hs1_s2, by simpa [ImpState.setReg, abPref] using hs1_out⟩)
    (fun k hk s hinv => by
      rcases hinv with ⟨ho, hr0s, hr2s, hr3s, hr13s, hr5s, hr14s, hm_in, hm_s1, hm_s2, hm_out⟩
      have hm_getD : ∀ j, j < xs.length → memRead s.mem j = xs[j]?.getD 0 := fun j hj => by
        rw [hm_in j hj, List.getElem?_eq_getElem hj]; rfl
      set u := xs[5 + 2 * N + 3 * k]?.getD 0
      set v := xs[6 + 2 * N + 3 * k]?.getD 0
      have ⟨_, huv, hvN⟩ := hedge_get k hk
      have huN : u < N := lt_trans huv hvN
      set ux := xs[5 + 2 * u]?.getD 0; set vx := xs[5 + 2 * v]?.getD 0
      set uy := xs[6 + 2 * u]?.getD 0; set vy := xs[6 + 2 * v]?.getD 0
      have h5k : 5 + 2 * N + 3 * k < xs.length := by clear * - hlen hk; omega
      have h6k : 6 + 2 * N + 3 * k < xs.length := by clear * - hlen hk; omega
      have h5u : 5 + 2 * u < xs.length := by clear * - hlen huN; omega
      have h6u : 6 + 2 * u < xs.length := by clear * - hlen huN; omega
      have h5v : 5 + 2 * v < xs.length := by clear * - hlen hvN; omega
      have h6v : 6 + 2 * v < xs.length := by clear * - hlen hvN; omega
      have hVux := hxs_V _ h5u; have hVvx := hxs_V _ h5v
      have hVuy := hxs_V _ h6u; have hVvy := hxs_V _ h6v
      have hsc_bnd : ∀ a b, (4 * R + 16) * a + 20 ≤ V → (4 * R + 16) * b + 20 ≤ V →
          max (2 * ((2 * R + 4) * (a / 2)) + 2) (max (2 * R + 4) (a + 2)) ≤ V ∧
          encZScaleNat (2 * R + 4) a + b + 4 ≤ V ∧
          encZAddNat (encZScaleNat (2 * R + 4) a) b ≤ V := fun a b hVa hVb => by
        have h2R4_V : 2 * R + 4 ≤ V := by
          have h1 := hxs_V 0 (by clear * - hlen; omega)
          have h0 : xs[0]?.getD 0 = N := by obtain ⟨_, _, h0, _, _, _, _, _, _, _⟩ := natListToGridHeisInt?_eq_some hdec; exact h0
          have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hvN
          have := Nat.le_mul_of_pos_right (4 * R + 16) (h0 ▸ hNpos)
          clear * - this h1; omega
        have ha_V : a + 2 ≤ V := by
          have := Nat.le_mul_of_pos_left a (by omega : 0 < 4 * R + 16); clear * - this hVa; omega
        have h2mul : 2 * ((2 * R + 4) * (a / 2)) ≤ (2 * R + 8) * a := by
          have h1 := Nat.mul_le_mul_left (2 * R + 4) (Nat.mul_div_le a 2)
          have h2 : (2 * R + 4) * (2 * (a / 2)) = 2 * ((2 * R + 4) * (a / 2)) := by ring
          have h3 : (2 * R + 4) * a ≤ (2 * R + 8) * a := Nat.mul_le_mul_right a (by omega)
          clear * - h1 h2 h3; omega
        have hsc : encZScaleNat (2 * R + 4) a ≤ (2 * R + 8) * a + 1 := by
          have h1 := encZScaleNat_le (2 * R + 4) a
          have h2 : (2 * R + 4) * a ≤ (2 * R + 8) * a := Nat.mul_le_mul_right a (by omega)
          clear * - h1 h2; omega
        have h3 : (2 * R + 8) * a + (2 * R + 8) * b + 20 ≤ V := by
          have ha2 : 2 * ((2 * R + 8) * a) = (4 * R + 16) * a := by ring
          have hb2 : 2 * ((2 * R + 8) * b) = (4 * R + 16) * b := by ring
          clear * - ha2 hb2 hVa hVb; omega
        have hb1 : b ≤ (2 * R + 8) * b := Nat.le_mul_of_pos_left b (by omega)
        have hsum : encZScaleNat (2 * R + 4) a + b + 4 ≤ V := by clear * - hsc h3 hb1; omega
        refine ⟨by (repeat' apply max_le); all_goals (clear * - h2mul h3 h2R4_V ha_V; omega),
          hsum, le_trans (encZAddNat_le _ _) (by clear * - hsum; omega)⟩
      -- Load u, v, ux, vx
      obtain ⟨p1, hp1_eq, hp1_o, hp1_m, hp1_s, hp1_u⟩ := exists_setReg s 7 u
      obtain ⟨p2, hp2_eq, hp2_o, hp2_m, hp2_s, hp2_u⟩ := exists_setReg p1 8 v
      obtain ⟨p3, hp3_eq, hp3_o, hp3_m, hp3_s, hp3_u⟩ := exists_setReg p2 9 ux
      obtain ⟨p4, hp4_eq, hp4_o, hp4_m, hp4_s, hp4_u⟩ := exists_setReg p3 10 vx
      have h5k_eq : 5 + (2 * N + 3 * k) = 5 + 2 * N + 3 * k := by omega
      have h6k_eq : 6 + (2 * N + 3 * k) = 6 + 2 * N + 3 * k := by omega
      have ha1 := imp_assign_step (dst := 7) (e := .load (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5))))) (V := V) (M := M) hp1_eq
        (by simp [RExpr.eval, hr2s, hr5s, h5k_eq, hm_getD _ h5k, u])
        (by simp only [RExpr.maxVal, RExpr.eval, hr2s, hr5s, h5k_eq, hm_getD _ h5k]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - h5k huN hlen hV_out; omega))
      have ha2 := imp_assign_step (dst := 8) (e := .load (.add (.const 6) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5))))) (V := V) (M := M) hp2_eq
        (by simp [RExpr.eval, hp1_m, hp1_u 2 (ne_of_beq_false rfl), hp1_u 5 (ne_of_beq_false rfl), hr2s, hr5s, h6k_eq, hm_getD _ h6k, v])
        (by simp only [RExpr.maxVal, RExpr.eval, hp1_m, hp1_u 2 (ne_of_beq_false rfl), hp1_u 5 (ne_of_beq_false rfl), hr2s, hr5s, h6k_eq, hm_getD _ h6k]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - h6k hvN hlen hV_out; omega))
      have hp2_mem : p2.mem = s.mem := hp2_m.trans hp1_m
      have hp2_r7 : p2.regs 7 = u := (hp2_u 7 (ne_of_beq_false rfl)).trans hp1_s
      have hux_V : ux ≤ V := by have := Nat.le_mul_of_pos_left ux (by omega : 0 < 4 * R + 16); change (4 * R + 16) * ux + 20 ≤ V at hVux; clear * - this hVux; omega
      have hvx_V : vx ≤ V := by have := Nat.le_mul_of_pos_left vx (by omega : 0 < 4 * R + 16); change (4 * R + 16) * vx + 20 ≤ V at hVvx; clear * - this hVvx; omega
      have huy_V : uy ≤ V := by have := Nat.le_mul_of_pos_left uy (by omega : 0 < 4 * R + 16); change (4 * R + 16) * uy + 20 ≤ V at hVuy; clear * - this hVuy; omega
      have hvy_V : vy ≤ V := by have := Nat.le_mul_of_pos_left vy (by omega : 0 < 4 * R + 16); change (4 * R + 16) * vy + 20 ≤ V at hVvy; clear * - this hVvy; omega
      have ha3 := imp_assign_step (dst := 9) (e := .load (.add (.const 5) (.mul (.const 2) (.reg 7)))) (V := V) (M := M) hp3_eq
        (by simp [RExpr.eval, hp2_mem, hp2_r7, hm_getD _ h5u, ux])
        (by simp only [RExpr.maxVal, RExpr.eval, hp2_mem, hp2_r7, hm_getD _ h5u]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - h5u hux_V hV_out; omega))
      have hp3_mem : p3.mem = s.mem := hp3_m.trans hp2_mem
      have hp3_r8 : p3.regs 8 = v := (hp3_u 8 (ne_of_beq_false rfl)).trans hp2_s
      have ha4 := imp_assign_step (dst := 10) (e := .load (.add (.const 5) (.mul (.const 2) (.reg 8)))) (V := V) (M := M) hp4_eq
        (by simp [RExpr.eval, hp3_mem, hp3_r8, hm_getD _ h5v, vx])
        (by simp only [RExpr.maxVal, RExpr.eval, hp3_mem, hp3_r8, hm_getD _ h5v]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - h5v hvx_V hV_out; omega))
      have hp4_r9 : p4.regs 9 = ux := (hp4_u 9 (ne_of_beq_false rfl)).trans hp3_s
      have hp4_r0 : p4.regs 0 = xs.length := (hp4_u 0 (ne_of_beq_false rfl)).trans ((hp3_u 0 (ne_of_beq_false rfl)).trans ((hp2_u 0 (ne_of_beq_false rfl)).trans ((hp1_u 0 (ne_of_beq_false rfl)).trans hr0s)))
      -- Ax → mem[r0+3], Bx → mem[r0+5]
      set ax := encZAddNat (encZScaleNat (2 * R + 4) ux) vx
      set bx := encZAddNat (encZScaleNat (2 * R + 4) vx) ux
      have hsc_ax := encZScaleConstBImp_run (k := 2 * R + 4) (src := 9) (dst := 11) (s := p4) (V := V) (M := M)
        hp4_r9 (hsc_bnd ux vx hVux hVvx).1
      set p5 := p4.setReg 11 (encZScaleNat (2 * R + 4) ux)
      have hadd_ax := encZAddBImp_run (aReg := 11) (bReg := 10) (dst := 12) (s := p5) (V := V) (M := M)
        (by simp [p5, ImpState.setReg]) (by simp [p5, ImpState.setReg, hp4_s]) (hsc_bnd ux vx hVux hVvx).2.1
      set p6 := p5.setReg 12 ax
      have hp6_r0 : p6.regs 0 = xs.length := by simp [p6, p5, ImpState.setReg, hp4_r0]
      obtain ⟨p7, hp7_eq, hp7_o, hp7_r, hp7_ms, hp7_mu⟩ := exists_setMem' p6 (xs.length + 3) ax
      have hst_ax := imp_store_step (a := .add (.reg 0) (.const 3)) (v := .reg 12) (V := V) (M := M) hp7_eq
        (by simp [RExpr.eval, hp6_r0]) (by simp [RExpr.eval, p6, ImpState.setReg])
        (by simp only [RExpr.maxVal, RExpr.eval, hp6_r0]; (repeat' apply max_le); all_goals (clear * - hV_out; omega))
        (by simp [RExpr.maxVal, p6, ImpState.setReg]; exact (hsc_bnd ux vx hVux hVvx).2.2) (by clear * - hM_out; omega)
      have hp7_r10 : p7.regs 10 = vx := by rw [hp7_r]; simp [p6, p5, ImpState.setReg, hp4_s]
      have hp7_r9 : p7.regs 9 = ux := by rw [hp7_r]; simp [p6, p5, ImpState.setReg, hp4_r9]
      have hp7_r0 : p7.regs 0 = xs.length := by rw [hp7_r]; exact hp6_r0
      have hsc_bx := encZScaleConstBImp_run (k := 2 * R + 4) (src := 10) (dst := 11) (s := p7) (V := V) (M := M)
        hp7_r10 (hsc_bnd vx ux hVvx hVux).1
      set p8 := p7.setReg 11 (encZScaleNat (2 * R + 4) vx)
      have hadd_bx := encZAddBImp_run (aReg := 11) (bReg := 9) (dst := 12) (s := p8) (V := V) (M := M)
        (by simp [p8, ImpState.setReg]) (by simp [p8, ImpState.setReg, hp7_r9]) (hsc_bnd vx ux hVvx hVux).2.1
      set p9 := p8.setReg 12 bx
      have hp9_r0 : p9.regs 0 = xs.length := by simp [p9, p8, ImpState.setReg, hp7_r0]
      obtain ⟨p10, hp10_eq, hp10_o, hp10_r, hp10_ms, hp10_mu⟩ := exists_setMem' p9 (xs.length + 5) bx
      have hst_bx := imp_store_step (a := .add (.reg 0) (.const 5)) (v := .reg 12) (V := V) (M := M) hp10_eq
        (by simp [RExpr.eval, hp9_r0]) (by simp [RExpr.eval, p9, ImpState.setReg])
        (by simp only [RExpr.maxVal, RExpr.eval, hp9_r0]; (repeat' apply max_le); all_goals (clear * - hV_out; omega))
        (by simp [RExpr.maxVal, p9, ImpState.setReg]; exact (hsc_bnd vx ux hVvx hVux).2.2) (by clear * - hM_out; omega)
      -- Load uy, vy; Ay → mem[r0+4], By → mem[r0+6]
      have hp10_mem_in : ∀ j, j < xs.length → memRead p10.mem j = xs[j]?.getD 0 := fun j hj => by
        rw [hp10_mu j (by clear * - hj; omega)]; simp only [p9, p8, ImpState.setReg]
        rw [hp7_mu j (by clear * - hj; omega)]; simp only [p6, p5, ImpState.setReg, hp4_m, hp3_mem]; exact hm_getD j hj
      have hp7_r7 : p7.regs 7 = u := by rw [hp7_r]; simp [p6, p5, ImpState.setReg, hp4_u 7 (ne_of_beq_false rfl), hp3_u 7 (ne_of_beq_false rfl), hp2_r7]
      have hp7_r8 : p7.regs 8 = v := by rw [hp7_r]; simp [p6, p5, ImpState.setReg, hp4_u 8 (ne_of_beq_false rfl), hp3_r8]
      have hp10_r7 : p10.regs 7 = u := by rw [hp10_r]; simp [p9, p8, ImpState.setReg, hp7_r7]
      have hp10_r8 : p10.regs 8 = v := by rw [hp10_r]; simp [p9, p8, ImpState.setReg, hp7_r8]
      have hp10_r0 : p10.regs 0 = xs.length := by rw [hp10_r]; simp [p9, p8, ImpState.setReg, hp7_r0]
      obtain ⟨p11, hp11_eq, hp11_o, hp11_m, hp11_s, hp11_u⟩ := exists_setReg p10 9 uy
      obtain ⟨p12, hp12_eq, hp12_o, hp12_m, hp12_s, hp12_u⟩ := exists_setReg p11 10 vy
      have ha5 := imp_assign_step (dst := 9) (e := .load (.add (.const 6) (.mul (.const 2) (.reg 7)))) (V := V) (M := M) hp11_eq
        (by simp [RExpr.eval, hp10_r7, hp10_mem_in _ h6u, uy])
        (by simp only [RExpr.maxVal, RExpr.eval, hp10_r7, hp10_mem_in _ h6u]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - h6u huy_V hV_out; omega))
      have ha6 := imp_assign_step (dst := 10) (e := .load (.add (.const 6) (.mul (.const 2) (.reg 8)))) (V := V) (M := M) hp12_eq
        (by simp [RExpr.eval, hp11_m, hp11_u 8 (ne_of_beq_false rfl), hp10_r8, hp10_mem_in _ h6v, vy])
        (by simp only [RExpr.maxVal, RExpr.eval, hp11_m, hp11_u 8 (ne_of_beq_false rfl), hp10_r8, hp10_mem_in _ h6v]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - h6v hvy_V hV_out; omega))
      have hp12_r9 : p12.regs 9 = uy := (hp12_u 9 (ne_of_beq_false rfl)).trans hp11_s
      have hp12_r0 : p12.regs 0 = xs.length := (hp12_u 0 (ne_of_beq_false rfl)).trans ((hp11_u 0 (ne_of_beq_false rfl)).trans hp10_r0)
      set ay := encZAddNat (encZScaleNat (2 * R + 4) uy) vy
      set by_ := encZAddNat (encZScaleNat (2 * R + 4) vy) uy
      have hsc_ay := encZScaleConstBImp_run (k := 2 * R + 4) (src := 9) (dst := 11) (s := p12) (V := V) (M := M)
        hp12_r9 (hsc_bnd uy vy hVuy hVvy).1
      set p13 := p12.setReg 11 (encZScaleNat (2 * R + 4) uy)
      have hadd_ay := encZAddBImp_run (aReg := 11) (bReg := 10) (dst := 12) (s := p13) (V := V) (M := M)
        (by simp [p13, ImpState.setReg]) (by simp [p13, ImpState.setReg, hp12_s]) (hsc_bnd uy vy hVuy hVvy).2.1
      set p14 := p13.setReg 12 ay
      have hp14_r0 : p14.regs 0 = xs.length := by simp [p14, p13, ImpState.setReg, hp12_r0]
      obtain ⟨p15, hp15_eq, hp15_o, hp15_r, hp15_ms, hp15_mu⟩ := exists_setMem' p14 (xs.length + 4) ay
      have hst_ay := imp_store_step (a := .add (.reg 0) (.const 4)) (v := .reg 12) (V := V) (M := M) hp15_eq
        (by simp [RExpr.eval, hp14_r0]) (by simp [RExpr.eval, p14, ImpState.setReg])
        (by simp only [RExpr.maxVal, RExpr.eval, hp14_r0]; (repeat' apply max_le); all_goals (clear * - hV_out; omega))
        (by simp [RExpr.maxVal, p14, ImpState.setReg]; exact (hsc_bnd uy vy hVuy hVvy).2.2) (by clear * - hM_out; omega)
      have hp15_r10 : p15.regs 10 = vy := by rw [hp15_r]; simp [p14, p13, ImpState.setReg, hp12_s]
      have hp15_r9 : p15.regs 9 = uy := by rw [hp15_r]; simp [p14, p13, ImpState.setReg, hp12_r9]
      have hp15_r0 : p15.regs 0 = xs.length := by rw [hp15_r]; exact hp14_r0
      have hsc_by := encZScaleConstBImp_run (k := 2 * R + 4) (src := 10) (dst := 11) (s := p15) (V := V) (M := M)
        hp15_r10 (hsc_bnd vy uy hVvy hVuy).1
      set p16 := p15.setReg 11 (encZScaleNat (2 * R + 4) vy)
      have hadd_by := encZAddBImp_run (aReg := 11) (bReg := 9) (dst := 12) (s := p16) (V := V) (M := M)
        (by simp [p16, ImpState.setReg]) (by simp [p16, ImpState.setReg, hp15_r9]) (hsc_bnd vy uy hVvy hVuy).2.1
      set p17 := p16.setReg 12 by_
      have hp17_r0 : p17.regs 0 = xs.length := by simp [p17, p16, ImpState.setReg, hp15_r0]
      obtain ⟨p18, hp18_eq, hp18_o, hp18_r, hp18_ms, hp18_mu⟩ := exists_setMem' p17 (xs.length + 6) by_
      have hst_by := imp_store_step (a := .add (.reg 0) (.const 6)) (v := .reg 12) (V := V) (M := M) hp18_eq
        (by simp [RExpr.eval, hp17_r0]) (by simp [RExpr.eval, p17, ImpState.setReg])
        (by simp only [RExpr.maxVal, RExpr.eval, hp17_r0]; (repeat' apply max_le); all_goals (clear * - hV_out; omega))
        (by simp [RExpr.maxVal, p17, ImpState.setReg]; exact (hsc_bnd vy uy hVvy hVuy).2.2) (by clear * - hM_out; omega)
      -- Reload ax, ay, bx, by_ into r7, r8, r9, r10 and pushOutList
      have hp18_m3 : memRead p18.mem (xs.length + 3) = ax := by
        rw [hp18_mu _ (by omega)]; simp only [p17, p16, ImpState.setReg]; rw [hp15_mu _ (by omega)]
        simp only [p14, p13, ImpState.setReg, hp12_m, hp11_m]; rw [hp10_mu _ (by omega)]
        simp only [p9, p8, ImpState.setReg]; exact hp7_ms
      have hp18_m4 : memRead p18.mem (xs.length + 4) = ay := by
        rw [hp18_mu _ (by omega)]; simp only [p17, p16, ImpState.setReg]; exact hp15_ms
      have hp18_m5 : memRead p18.mem (xs.length + 5) = bx := by
        rw [hp18_mu _ (by omega)]; simp only [p17, p16, ImpState.setReg]; rw [hp15_mu _ (by omega)]
        simp only [p14, p13, ImpState.setReg, hp12_m, hp11_m]; exact hp10_ms
      have hp18_m6 : memRead p18.mem (xs.length + 6) = by_ := hp18_ms
      have hp18_mem_other : ∀ j, j ≠ xs.length + 3 → j ≠ xs.length + 4 → j ≠ xs.length + 5 → j ≠ xs.length + 6 →
          memRead p18.mem j = memRead s.mem j := fun j h3 h4 h5 h6 => by
        rw [hp18_mu j h6]; simp only [p17, p16, ImpState.setReg]; rw [hp15_mu j h4]
        simp only [p14, p13, ImpState.setReg, hp12_m, hp11_m]; rw [hp10_mu j h5]
        simp only [p9, p8, ImpState.setReg]; rw [hp7_mu j h3]
        simp only [p6, p5, ImpState.setReg, hp4_m, hp3_mem]
      have hp18_unt : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → p18.regs r = s.regs r := fun r h7 h8 h9 h10 h11 h12 => by
        rw [hp18_r]; simp only [p17, p16, ImpState.setReg, Function.update_of_ne h12, Function.update_of_ne h11]
        rw [hp15_r]; simp only [p14, p13, ImpState.setReg, Function.update_of_ne h12, Function.update_of_ne h11]
        rw [hp12_u r h10, hp11_u r h9, hp10_r]
        simp only [p9, p8, ImpState.setReg, Function.update_of_ne h12, Function.update_of_ne h11]
        rw [hp7_r]; simp only [p6, p5, ImpState.setReg, Function.update_of_ne h12, Function.update_of_ne h11]
        exact (hp4_u r h10).trans ((hp3_u r h9).trans ((hp2_u r h8).trans (hp1_u r h7)))
      have hp18_r0 : p18.regs 0 = xs.length := (hp18_unt 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr0s
      obtain ⟨p19, hp19_eq, hp19_o, hp19_m, hp19_s, hp19_u⟩ := exists_setReg p18 7 ax
      obtain ⟨p20, hp20_eq, hp20_o, hp20_m, hp20_s, hp20_u⟩ := exists_setReg p19 8 ay
      obtain ⟨p21, hp21_eq, hp21_o, hp21_m, hp21_s, hp21_u⟩ := exists_setReg p20 9 bx
      obtain ⟨p22, hp22_eq, hp22_o, hp22_m, hp22_s, hp22_u⟩ := exists_setReg p21 10 by_
      have hld3 := imp_assign_step (dst := 7) (e := .load (.add (.reg 0) (.const 3))) (V := V) (M := M) hp19_eq
        (by simp [RExpr.eval, hp18_r0, hp18_m3])
        (by simp only [RExpr.maxVal, RExpr.eval, hp18_r0, hp18_m3]; (repeat' apply max_le); all_goals (change _ ≤ V; have := (hsc_bnd ux vx hVux hVvx).2.2; clear * - this hV_out; omega))
      have hld4 := imp_assign_step (dst := 8) (e := .load (.add (.reg 0) (.const 4))) (V := V) (M := M) hp20_eq
        (by simp [RExpr.eval, hp19_m, hp19_u 0 (ne_of_beq_false rfl), hp18_r0, hp18_m4])
        (by simp only [RExpr.maxVal, RExpr.eval, hp19_m, hp19_u 0 (ne_of_beq_false rfl), hp18_r0, hp18_m4]; (repeat' apply max_le); all_goals (change _ ≤ V; have := (hsc_bnd uy vy hVuy hVvy).2.2; clear * - this hV_out; omega))
      have hld5 := imp_assign_step (dst := 9) (e := .load (.add (.reg 0) (.const 5))) (V := V) (M := M) hp21_eq
        (by simp [RExpr.eval, hp20_m, hp19_m, hp20_u 0 (ne_of_beq_false rfl), hp19_u 0 (ne_of_beq_false rfl), hp18_r0, hp18_m5])
        (by simp only [RExpr.maxVal, RExpr.eval, hp20_m, hp19_m, hp20_u 0 (ne_of_beq_false rfl), hp19_u 0 (ne_of_beq_false rfl), hp18_r0, hp18_m5]; (repeat' apply max_le); all_goals (change _ ≤ V; have := (hsc_bnd vx ux hVvx hVux).2.2; clear * - this hV_out; omega))
      have hld6 := imp_assign_step (dst := 10) (e := .load (.add (.reg 0) (.const 6))) (V := V) (M := M) hp22_eq
        (by simp [RExpr.eval, hp21_m, hp20_m, hp19_m, hp21_u 0 (ne_of_beq_false rfl), hp20_u 0 (ne_of_beq_false rfl), hp19_u 0 (ne_of_beq_false rfl), hp18_r0, hp18_m6])
        (by simp only [RExpr.maxVal, RExpr.eval, hp21_m, hp20_m, hp19_m, hp21_u 0 (ne_of_beq_false rfl), hp20_u 0 (ne_of_beq_false rfl), hp19_u 0 (ne_of_beq_false rfl), hp18_r0, hp18_m6]; (repeat' apply max_le); all_goals (change _ ≤ V; have := (hsc_bnd vy uy hVvy hVuy).2.2; clear * - this hV_out; omega))
      have hp22_unt : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → p22.regs r = s.regs r := fun r h7 h8 h9 h10 h11 h12 =>
        (hp22_u r h10).trans ((hp21_u r h9).trans ((hp20_u r h8).trans ((hp19_u r h7).trans (hp18_unt r h7 h8 h9 h10 h11 h12))))
      have hp22_mem : p22.mem = p18.mem := hp22_m.trans (hp21_m.trans (hp20_m.trans hp19_m))
      have hp22_r7 : p22.regs 7 = ax := (hp22_u 7 (ne_of_beq_false rfl)).trans ((hp21_u 7 (ne_of_beq_false rfl)).trans ((hp20_u 7 (ne_of_beq_false rfl)).trans hp19_s))
      have hp22_r8 : p22.regs 8 = ay := (hp22_u 8 (ne_of_beq_false rfl)).trans ((hp21_u 8 (ne_of_beq_false rfl)).trans hp20_s)
      have hp22_r9 : p22.regs 9 = bx := (hp22_u 9 (ne_of_beq_false rfl)).trans hp21_s
      have hp22_r10 : p22.regs 10 = by_ := hp22_s
      have hp22_out : p22.out = st.out := by
        rw [hp22_o, hp21_o, hp20_o, hp19_o, hp18_o]; simp only [p17, p16, ImpState.setReg]
        rw [hp15_o]; simp only [p14, p13, ImpState.setReg]; rw [hp12_o, hp11_o, hp10_o]
        simp only [p9, p8, ImpState.setReg]; rw [hp7_o]; simp only [p6, p5, ImpState.setReg]
        rw [hp4_o, hp3_o, hp2_o, hp1_o, ho]
      have horig_len : origSeg.length = 2 * N := by rw [← horigPref_full]; exact horigPref_len N
      obtain ⟨p23, hp23_run, hp23_o, hp23_r14, hp23_regs, hp23_lo, hp23_hi⟩ :=
        pushOutList_run_append [.reg 7, .reg 8, .reg 9, .reg 10] p22 (xs.length + 10) (acc ++ origSeg ++ abPref k)
          [ax, ay, bx, by_] V M
          ((hp22_unt 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr13s)
          ((hp22_unt 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr14s)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl <;> rfl)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl <;> rfl)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl
              · simp [RExpr.maxVal, hp22_r7]; exact (hsc_bnd ux vx hVux hVvx).2.2
              · simp [RExpr.maxVal, hp22_r8]; exact (hsc_bnd uy vy hVuy hVvy).2.2
              · simp [RExpr.maxVal, hp22_r9]; exact (hsc_bnd vx ux hVvx hVux).2.2
              · simp [RExpr.maxVal, hp22_r10]; exact (hsc_bnd vy uy hVvy hVuy).2.2)
          (by simp [RExpr.eval, hp22_r7, hp22_r8, hp22_r9, hp22_r10])
          (by simp [List.length_append, horig_len, habPref_len]; clear * - hk hV_out; omega)
          (by simp [List.length_append, horig_len, habPref_len]; clear * - hk hM_out; omega)
          (fun j hj => by rw [hp22_mem, hp18_mem_other _ (by omega) (by omega) (by omega) (by omega)]; exact hm_out j hj)
      have hab_next : acc ++ origSeg ++ abPref (k + 1) = (acc ++ origSeg ++ abPref k) ++ [ax, ay, bx, by_] := by
        simp only [abPref, abWord, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, u, v, ux, vx, uy, vy, ax, ay, bx, by_]
      have hbody_run : (bSeq [
        .assign 7 (.load (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5))))),
        .assign 8 (.load (.add (.const 6) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5))))),
        .assign 9 (.load (.add (.const 5) (.mul (.const 2) (.reg 7)))),
        .assign 10 (.load (.add (.const 5) (.mul (.const 2) (.reg 8)))),
        encZScaleConstBImp (2 * R + 4) 9 11, encZAddBImp 11 10 12, .store (.add (.reg 0) (.const 3)) (.reg 12),
        encZScaleConstBImp (2 * R + 4) 10 11, encZAddBImp 11 9 12, .store (.add (.reg 0) (.const 5)) (.reg 12),
        .assign 9 (.load (.add (.const 6) (.mul (.const 2) (.reg 7)))),
        .assign 10 (.load (.add (.const 6) (.mul (.const 2) (.reg 8)))),
        encZScaleConstBImp (2 * R + 4) 9 11, encZAddBImp 11 10 12, .store (.add (.reg 0) (.const 4)) (.reg 12),
        encZScaleConstBImp (2 * R + 4) 10 11, encZAddBImp 11 9 12, .store (.add (.reg 0) (.const 6)) (.reg 12),
        .assign 7 (.load (.add (.reg 0) (.const 3))), .assign 8 (.load (.add (.reg 0) (.const 4))),
        .assign 9 (.load (.add (.reg 0) (.const 5))), .assign 10 (.load (.add (.reg 0) (.const 6))),
        pushOutList [.reg 7, .reg 8, .reg 9, .reg 10]]).Run s p23 480 V M :=
        (ha1.seq (ha2.seq (ha3.seq (ha4.seq (hsc_ax.seq (hadd_ax.seq (hst_ax.seq (hsc_bx.seq (hadd_bx.seq (hst_bx.seq
          (ha5.seq (ha6.seq (hsc_ay.seq (hadd_ay.seq (hst_ay.seq (hsc_by.seq (hadd_by.seq (hst_by.seq
            (hld3.seq (hld4.seq (hld5.seq (hld6.seq (hp23_run.seq (BImp.Run.skip _ V M)))))))))))))))))))))))).mono
          (by clear * -; simp only [RExpr.steps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) le_rfl le_rfl
      refine ⟨p23, hbody_run, hp23_o.trans hp22_out,
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 5)]; exact (hp23_regs 0 (ne_of_beq_false rfl)).trans ((hp22_unt 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr0s),
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 5)]; exact (hp23_regs 2 (ne_of_beq_false rfl)).trans ((hp22_unt 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr2s),
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 5)]; exact (hp23_regs 3 (ne_of_beq_false rfl)).trans ((hp22_unt 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr3s),
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 5)]; exact (hp23_regs 13 (ne_of_beq_false rfl)).trans ((hp22_unt 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr13s),
        by simp [ImpState.setReg],
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 5), hp23_r14, hab_next],
        fun j hj => by simp only [ImpState.setReg]; rw [hp23_lo j (by clear * - hj; omega), hp22_mem, hp18_mem_other j (by clear * - hj; omega) (by clear * - hj; omega) (by clear * - hj; omega) (by clear * - hj; omega)]; exact hm_in j hj,
        by simp only [ImpState.setReg]; rw [hp23_lo _ (by omega), hp22_mem, hp18_mem_other _ (by omega) (by omega) (by omega) (by omega)]; exact hm_s1,
        by simp only [ImpState.setReg]; rw [hp23_lo _ (by omega), hp22_mem, hp18_mem_other _ (by omega) (by omega) (by omega) (by omega)]; exact hm_s2,
        fun j hj => by simp only [ImpState.setReg]; simpa only [hab_next] using hp23_hi j (by rwa [← hab_next])⟩)
  rcases hs2_inv with ⟨hs2_o, hs2_r0, hs2_r2, hs2_r3, hs2_r13, _, hs2_r14, hs2_in, hs2_s1, hs2_s2, hs2_out⟩
  rw [habPref_full, List.append_assoc, ← hsitesSeg_eq] at hs2_r14 hs2_out
  have hfull : (starSplitSitesBImp R).Run st s2 (150 * N + 500 * E + 40) V M :=
    (hs1_run.seq (hs2_run.seq (BImp.Run.skip _ V M))).mono (by clear * -; simp only [RExpr.steps]; omega) le_rfl le_rfl
  exact ⟨s2, hfull, hs2_o, hs2_r0, hs2_r2, hs2_r3, hs2_r13, hs2_r14, hs2_in, hs2_s1, hs2_s2, hs2_out⟩

lemma starSplitEdgesBImp_run {R : ℕ} {st : ImpState} {xs : List ℕ} {G : GridHeisInt} {acc : List ℕ} {V M : ℕ}
    (hdec : natListToGridHeisInt? xs = some G)
    (hr0 : st.regs 0 = xs.length) (hr2 : st.regs 2 = G.N) (hr3 : st.regs 3 = G.edges.length)
    (hr13 : st.regs 13 = xs.length + 10) (hr14 : st.regs 14 = acc.length)
    (hmem_in : ∀ j (hj : j < xs.length), memRead st.mem j = xs[j])
    (hmem_s1 : memRead st.mem (xs.length + 1) = 4 * dimerS0 G.edges.length (dimerW G.constShift G.edges))
    (hmem_s2 : memRead st.mem (xs.length + 2) = 2 * dimerS0 G.edges.length (dimerW G.constShift G.edges) * dimerS0 G.edges.length (dimerW G.constShift G.edges))
    (hmem_out : ∀ j (hj : j < acc.length), memRead st.mem (xs.length + 10 + j) = acc[j])
    (hV_bound : 20 * dimerS0 G.edges.length (dimerW G.constShift G.edges) * (dimerW G.constShift G.edges) +
        20 * (dimerS0 G.edges.length (dimerW G.constShift G.edges)) ^ 2 +
        xs.length + 10 + acc.length + 10 * G.edges.length + 2 * G.N + 100 ≤ V)
    (hM_out : xs.length + 10 + acc.length + 9 * G.edges.length ≤ M) :
    let G' := starSplitStruct R G
    let edgesSeg : List ℕ := G'.edges.flatMap fun e => [e.1, e.2.1, encZ e.2.2]
    ∃ st' : ImpState,
      starSplitEdgesBImp.Run st st' (200 * G.edges.length + 30) V M ∧
      st'.out = st.out ∧
      st'.regs 13 = xs.length + 10 ∧ st'.regs 14 = (acc ++ edgesSeg).length ∧
      (∀ j (hj : j < (acc ++ edgesSeg).length), memRead st'.mem (xs.length + 10 + j) = (acc ++ edgesSeg)[j]) := by
  intro G' edgesSeg
  obtain ⟨_, hlen, _, _, _, _, _, _, hedges_eq, hedges_wf⟩ := natListToGridHeisInt?_eq_some hdec
  set N := G.N
  set E := G.edges.length
  set W := dimerW G.constShift G.edges
  set s0 := dimerS0 E W
  have hW1 : 1 ≤ W := by dsimp only [W, dimerW]; omega
  have hs0_ge : 400 ≤ s0 := (dimerS0_ge_bound E W).2.1
  have hs02_eq : s0 ^ 2 = s0 * s0 := sq s0
  let eWord (k : ℕ) : List ℕ :=
    let u := xs[5 + 2 * N + 3 * k]?.getD 0
    let v := xs[6 + 2 * N + 3 * k]?.getD 0
    let ew := xs[7 + 2 * N + 3 * k]?.getD 0
    [u, N + 2 * k, encZScaleNat (4 * s0) ew,
     v, N + 2 * k + 1, 2 * (4 * s0),
     N + 2 * k, N + 2 * k + 1, 2 * (2 * s0 * s0)]
  let ePref (k : ℕ) : List ℕ := (List.range k).flatMap eWord
  have hePref_len : ∀ k, (ePref k).length = 9 * k := fun k => by
    induction k with
    | zero => simp [ePref]
    | succ k ih => simp [ePref, eWord, List.range_succ, List.flatMap_append, ih]; omega
  have hePref_full : ePref E = edgesSeg := by
    dsimp only [ePref, edgesSeg, G', starSplitStruct]
    rw [List.flatMap_assoc]
    have hgen : ∀ l : List ℕ, (∀ k ∈ l, k < E) →
        l.flatMap eWord =
        l.flatMap (fun k =>
          let e := G.edges[k]?.getD (0, 0, 0)
          ([(e.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * e.2.2),
            (e.2.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)),
            (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))]).flatMap fun e => [e.1, e.2.1, encZ e.2.2]) := by
      intro l hl; induction l with
      | nil => simp
      | cons k tl ih =>
        rw [List.flatMap_cons, List.flatMap_cons, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
        congr 1
        have hkE := hl k (List.mem_cons_self ..)
        have heq : G.edges[k]?.getD (0, 0, 0) = (xs[5 + 2 * N + 3 * k]?.getD 0, xs[6 + 2 * N + 3 * k]?.getD 0, decZ (xs[7 + 2 * N + 3 * k]?.getD 0)) := by
          rw [hedges_eq, List.getElem?_map, List.getElem?_range hkE]
          simp [show 5 + 2 * N + 3 * k + 1 = 6 + 2 * N + 3 * k by omega, show 5 + 2 * N + 3 * k + 2 = 7 + 2 * N + 3 * k by omega]
        simp only [eWord, heq, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          encZScaleNat_eq_encZ, encZ_ofNat]
        rfl
    exact hgen (List.range E) (fun k hk => List.mem_range.mp hk)
  let Inv (k : ℕ) (s : ImpState) : Prop :=
    s.out = st.out ∧ s.regs 0 = xs.length ∧ s.regs 2 = N ∧ s.regs 3 = E ∧
    s.regs 13 = xs.length + 10 ∧ s.regs 5 = k ∧ s.regs 14 = (acc ++ ePref k).length ∧
    (∀ j (hj : j < xs.length), memRead s.mem j = xs[j]) ∧
    memRead s.mem (xs.length + 1) = 4 * s0 ∧
    memRead s.mem (xs.length + 2) = 2 * s0 * s0 ∧
    (∀ j (hj : j < (acc ++ ePref k).length), memRead s.mem (xs.length + 10 + j) = (acc ++ ePref k)[j])
  obtain ⟨sf, hsf_inv, hsf_run⟩ := BImp.Run.forLoop (i := 5) (limReg := 6) (lim := .reg 3)
    (body := bSeq [
      .assign 7 (.load (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5))))),
      .assign 8 (.load (.add (.const 6) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5))))),
      .assign 9 (.load (.add (.const 7) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5))))),
      .assign 10 (.load (.add (.reg 0) (.const 1))),
      encZScaleBImp 10 9 11,
      .assign 12 (.load (.add (.reg 0) (.const 2))),
      pushOutList [
        .reg 7, .add (.reg 2) (.mul (.const 2) (.reg 5)), .reg 11,
        .reg 8, .add (.add (.reg 2) (.mul (.const 2) (.reg 5))) (.const 1), .mul (.const 2) (.reg 10),
        .add (.reg 2) (.mul (.const 2) (.reg 5)), .add (.add (.reg 2) (.mul (.const 2) (.reg 5))) (.const 1), .mul (.const 2) (.reg 12)]])
    (s := st) (N := E) (K := 185) (V := V) (M := M) Inv
    (by simp [RExpr.eval, hr3, E]) (by simp [RExpr.maxVal, hr3]; clear * - hlen hV_bound; omega)
    (by clear * - hlen hV_bound; omega)
    (by refine ⟨rfl, hr0, hr2, hr3, hr13, by simp [ImpState.setReg], by simp [ImpState.setReg, hr14, ePref],
          hmem_in, hmem_s1, hmem_s2, by simpa [ImpState.setReg, ePref] using hmem_out⟩)
    (fun k hk s hinv => by
      rcases hinv with ⟨ho, hr0s, hr2s, hr3s, hr13s, hr5s, hr14s, hm_in, hm_s1, hm_s2, hm_out⟩
      have hm_getD : ∀ j, j < xs.length → memRead s.mem j = xs[j]?.getD 0 := fun j hj => by
        rw [hm_in j hj, List.getElem?_eq_getElem hj]; rfl
      set u := xs[5 + 2 * N + 3 * k]?.getD 0
      set v := xs[6 + 2 * N + 3 * k]?.getD 0
      set ew := xs[7 + 2 * N + 3 * k]?.getD 0
      have h5k : 5 + 2 * N + 3 * k < xs.length := by clear * - hlen hk; omega
      have h6k : 6 + 2 * N + 3 * k < xs.length := by clear * - hlen hk; omega
      have h7k : 7 + 2 * N + 3 * k < xs.length := by clear * - hlen hk; omega
      have heq_k : G.edges[k]'hk = (u, v, decZ ew) := by
        have h1 : G.edges[k]? = some (u, v, decZ ew) := by
          rw [hedges_eq, List.getElem?_map, List.getElem?_range hk]
          simp [u, v, ew, show 5 + 2 * N + 3 * k + 1 = 6 + 2 * N + 3 * k by omega, show 5 + 2 * N + 3 * k + 2 = 7 + 2 * N + 3 * k by omega]
        rw [List.getElem?_eq_getElem hk] at h1; exact Option.some.inj h1
      have hwf_k := hedges_wf (G.edges[k]'hk) (List.getElem_mem hk)
      rw [heq_k] at hwf_k; dsimp only at hwf_k
      have hew_W : ew / 2 ≤ W := by
        have h1 : (decZ ew).natAbs ≤ (G.edges.map fun e => e.2.2.natAbs).sum := by
          have hmem : (decZ ew).natAbs ∈ G.edges.map fun e => e.2.2.natAbs :=
            List.mem_map.mpr ⟨G.edges[k]'hk, List.getElem_mem hk, by rw [heq_k]⟩
          exact List.le_sum_of_mem hmem
        rw [decZ_natAbs_eq_div2] at h1
        dsimp only [W, dimerW]; clear * - h1; omega
      have hew_le : ew ≤ 2 * W + 1 := by clear * - hew_W; omega
      have h4s0ew_V : 4 * s0 * ew + 2 ≤ V := by
        have h1 : 4 * s0 * ew ≤ 4 * s0 * (2 * W + 1) := Nat.mul_le_mul_left (4 * s0) hew_le
        have h2 : 4 * s0 * (2 * W + 1) = 8 * (s0 * W) + 4 * s0 := by ring
        have h3 : s0 ≤ s0 * W := Nat.le_mul_of_pos_right s0 hW1
        have h4 : 20 * s0 * W = 20 * (s0 * W) := by ring
        clear * - h1 h2 h3 h4 hV_bound; omega
      have hew_V : ew + 2 ≤ V := by
        have h1 : 1 * ew ≤ 4 * s0 * ew := Nat.mul_le_mul_right ew (by clear * - hs0_ge; omega)
        clear * - h1 h4s0ew_V; omega
      have hsc_le : encZScaleNat (4 * s0) ew ≤ V := le_trans (encZScaleNat_le _ _) (by clear * - h4s0ew_V; omega)
      have hs0_le_W : s0 ≤ s0 * W := Nat.le_mul_of_pos_right s0 hW1
      have h4s0_V : 8 * s0 ≤ V := by
        have h4 : 20 * s0 * W = 20 * (s0 * W) := by ring
        clear * - hs0_le_W h4 hV_bound; omega
      have h4s02_V : 4 * s0 * s0 ≤ V := by
        have h4 : 20 * (s0 ^ 2) = 20 * (s0 * s0) := by rw [sq]
        have h5 : 4 * s0 * s0 = 4 * (s0 * s0) := by ring
        clear * - h4 h5 hV_bound; omega
      obtain ⟨q1, hq1_eq, hq1_o, hq1_m, hq1_s, hq1_u⟩ := exists_setReg s 7 u
      obtain ⟨q2, hq2_eq, hq2_o, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 8 v
      obtain ⟨q3, hq3_eq, hq3_o, hq3_m, hq3_s, hq3_u⟩ := exists_setReg q2 9 ew
      obtain ⟨q4, hq4_eq, hq4_o, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 10 (4 * s0)
      have h5k_eq : 5 + (2 * N + 3 * k) = 5 + 2 * N + 3 * k := by omega
      have h6k_eq : 6 + (2 * N + 3 * k) = 6 + 2 * N + 3 * k := by omega
      have h7k_eq : 7 + (2 * N + 3 * k) = 7 + 2 * N + 3 * k := by omega
      have ha1 := imp_assign_step (dst := 7) (e := .load (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5))))) (V := V) (M := M) hq1_eq
        (by simp [RExpr.eval, hr2s, hr5s, h5k_eq, hm_getD _ h5k, u])
        (by simp only [RExpr.maxVal, RExpr.eval, hr2s, hr5s, h5k_eq, hm_getD _ h5k]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - h5k hwf_k hlen hV_bound; omega))
      have ha2 := imp_assign_step (dst := 8) (e := .load (.add (.const 6) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5))))) (V := V) (M := M) hq2_eq
        (by simp [RExpr.eval, hq1_m, hq1_u 2 (ne_of_beq_false rfl), hq1_u 5 (ne_of_beq_false rfl), hr2s, hr5s, h6k_eq, hm_getD _ h6k, v])
        (by simp only [RExpr.maxVal, RExpr.eval, hq1_m, hq1_u 2 (ne_of_beq_false rfl), hq1_u 5 (ne_of_beq_false rfl), hr2s, hr5s, h6k_eq, hm_getD _ h6k]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - h6k hwf_k hlen hV_bound; omega))
      have hq2_mem : q2.mem = s.mem := hq2_m.trans hq1_m
      have ha3 := imp_assign_step (dst := 9) (e := .load (.add (.const 7) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 5))))) (V := V) (M := M) hq3_eq
        (by simp [RExpr.eval, hq2_mem, hq2_u 2 (ne_of_beq_false rfl), hq1_u 2 (ne_of_beq_false rfl), hq2_u 5 (ne_of_beq_false rfl), hq1_u 5 (ne_of_beq_false rfl), hr2s, hr5s, h7k_eq, hm_getD _ h7k, ew])
        (by simp only [RExpr.maxVal, RExpr.eval, hq2_mem, hq2_u 2 (ne_of_beq_false rfl), hq1_u 2 (ne_of_beq_false rfl), hq2_u 5 (ne_of_beq_false rfl), hq1_u 5 (ne_of_beq_false rfl), hr2s, hr5s, h7k_eq, hm_getD _ h7k]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - h7k hew_V hV_bound; omega))
      have hq3_mem : q3.mem = s.mem := hq3_m.trans hq2_mem
      have hq3_r0 : q3.regs 0 = xs.length := (hq3_u 0 (ne_of_beq_false rfl)).trans ((hq2_u 0 (ne_of_beq_false rfl)).trans ((hq1_u 0 (ne_of_beq_false rfl)).trans hr0s))
      have ha4 := imp_assign_step (dst := 10) (e := .load (.add (.reg 0) (.const 1))) (V := V) (M := M) hq4_eq
        (by simp [RExpr.eval, hq3_mem, hq3_r0, hm_s1])
        (by simp only [RExpr.maxVal, RExpr.eval, hq3_mem, hq3_r0, hm_s1]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - h4s0_V hV_bound; omega))
      have hq4_r9 : q4.regs 9 = ew := (hq4_u 9 (ne_of_beq_false rfl)).trans hq3_s
      have hsc_V : max (2 * (4 * s0 * (ew / 2)) + 2) (max (4 * s0) (ew + 2)) ≤ V := by
        have h1 := Nat.mul_le_mul_left (4 * s0) (Nat.mul_div_le ew 2)
        have h2 : 4 * s0 * (2 * (ew / 2)) = 2 * (4 * s0 * (ew / 2)) := by ring
        (repeat' apply max_le); all_goals (clear * - h1 h2 h4s0ew_V h4s0_V hew_V; omega)
      have hsc := encZScaleBImp_run (kReg := 10) (src := 9) (dst := 11) (s := q4) (V := V) (M := M)
        hq4_s hq4_r9 hsc_V
      set q5 := q4.setReg 11 (encZScaleNat (4 * s0) ew)
      have hq5_mem : q5.mem = s.mem := by simp [q5, ImpState.setReg, hq4_m, hq3_mem]
      have hq5_r0 : q5.regs 0 = xs.length := by simp [q5, ImpState.setReg, hq4_u 0 (ne_of_beq_false rfl), hq3_r0]
      obtain ⟨q6, hq6_eq, hq6_o, hq6_m, hq6_s, hq6_u⟩ := exists_setReg q5 12 (2 * s0 * s0)
      have h2s02_V : 2 * s0 * s0 ≤ V := by
        have h2 : 2 * s0 * s0 = 2 * (s0 * s0) := by ring
        have h4 : 4 * s0 * s0 = 4 * (s0 * s0) := by ring
        clear * - h2 h4 h4s02_V; omega
      have ha5 := imp_assign_step (dst := 12) (e := .load (.add (.reg 0) (.const 2))) (V := V) (M := M) hq6_eq
        (by simp [RExpr.eval, hq5_mem, hq5_r0, hm_s2])
        (by simp only [RExpr.maxVal, RExpr.eval, hq5_mem, hq5_r0, hm_s2]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - h2s02_V hV_bound; omega))
      have hq6_unt : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → q6.regs r = s.regs r := fun r h7 h8 h9 h10 h11 h12 => by
        rw [hq6_u r h12]; simp only [q5, ImpState.setReg, Function.update_of_ne h11]
        exact (hq4_u r h10).trans ((hq3_u r h9).trans ((hq2_u r h8).trans (hq1_u r h7)))
      have hq6_mem : q6.mem = s.mem := hq6_m.trans hq5_mem
      have hq6_out : q6.out = st.out := by rw [hq6_o]; simp only [q5, ImpState.setReg]; rw [hq4_o, hq3_o, hq2_o, hq1_o, ho]
      have hq6_r2 : q6.regs 2 = N := (hq6_unt 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr2s
      have hq6_r5 : q6.regs 5 = k := (hq6_unt 5 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr5s
      have hq6_r7 : q6.regs 7 = u := (hq6_u 7 (ne_of_beq_false rfl)).trans (by simp [q5, ImpState.setReg, hq4_u 7 (ne_of_beq_false rfl), hq3_u 7 (ne_of_beq_false rfl), hq2_u 7 (ne_of_beq_false rfl), hq1_s])
      have hq6_r8 : q6.regs 8 = v := (hq6_u 8 (ne_of_beq_false rfl)).trans (by simp [q5, ImpState.setReg, hq4_u 8 (ne_of_beq_false rfl), hq3_u 8 (ne_of_beq_false rfl), hq2_s])
      have hq6_r10 : q6.regs 10 = 4 * s0 := (hq6_u 10 (ne_of_beq_false rfl)).trans (by simp [q5, ImpState.setReg, hq4_s])
      have hq6_r11 : q6.regs 11 = encZScaleNat (4 * s0) ew := (hq6_u 11 (ne_of_beq_false rfl)).trans (by simp [q5, ImpState.setReg])
      obtain ⟨q7, hq7_run, hq7_o, hq7_r14, hq7_regs, hq7_lo, hq7_hi⟩ :=
        pushOutList_run_append
          [.reg 7, .add (.reg 2) (.mul (.const 2) (.reg 5)), .reg 11,
           .reg 8, .add (.add (.reg 2) (.mul (.const 2) (.reg 5))) (.const 1), .mul (.const 2) (.reg 10),
           .add (.reg 2) (.mul (.const 2) (.reg 5)), .add (.add (.reg 2) (.mul (.const 2) (.reg 5))) (.const 1), .mul (.const 2) (.reg 12)]
          q6 (xs.length + 10) (acc ++ ePref k) (eWord k) V M
          ((hq6_unt 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr13s)
          ((hq6_unt 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr14s)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
          (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · simp [RExpr.maxVal, hq6_r7]; clear * - hwf_k hV_bound; omega
              · simp only [RExpr.maxVal, RExpr.eval, hq6_r2, hq6_r5]; (repeat' apply max_le); all_goals (clear * - hk hV_bound; omega)
              · simp [RExpr.maxVal, hq6_r11]; exact hsc_le
              · simp [RExpr.maxVal, hq6_r8]; clear * - hwf_k hV_bound; omega
              · simp only [RExpr.maxVal, RExpr.eval, hq6_r2, hq6_r5]; (repeat' apply max_le); all_goals (clear * - hk hV_bound; omega)
              · simp only [RExpr.maxVal, RExpr.eval, hq6_r10]; (repeat' apply max_le); all_goals (clear * - h4s0_V hs0_ge; omega)
              · simp only [RExpr.maxVal, RExpr.eval, hq6_r2, hq6_r5]; (repeat' apply max_le); all_goals (clear * - hk hV_bound; omega)
              · simp only [RExpr.maxVal, RExpr.eval, hq6_r2, hq6_r5]; (repeat' apply max_le); all_goals (clear * - hk hV_bound; omega)
              · simp only [RExpr.maxVal, RExpr.eval, hq6_s, max_le_iff]
                have h4 : 2 * (2 * s0 * s0) = 4 * s0 * s0 := by ring
                exact ⟨⟨by clear * - hV_bound; omega, h2s02_V⟩, by clear * - h4 h4s02_V; omega⟩)
          (by simp [RExpr.eval, hq6_r2, hq6_r5, hq6_r7, hq6_r8, hq6_r10, hq6_r11, hq6_s, eWord, u, v, ew])
          (by simp [List.length_append, hePref_len]; clear * - hk hV_bound; omega)
          (by simp [List.length_append, hePref_len]; clear * - hk hM_out; omega)
          (by rw [hq6_mem]; exact hm_out)
      have he_next : acc ++ ePref (k + 1) = (acc ++ ePref k) ++ eWord k := by
        dsimp only [ePref]; rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      refine ⟨q7, (ha1.seq (ha2.seq (ha3.seq (ha4.seq (hsc.seq (ha5.seq (hq7_run.seq (BImp.Run.skip _ V M)))))))).mono
          (by clear * -; simp only [RExpr.steps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) le_rfl le_rfl,
        hq7_o.trans hq6_out,
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 5)]; exact (hq7_regs 0 (ne_of_beq_false rfl)).trans ((hq6_unt 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr0s),
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 5)]; exact (hq7_regs 2 (ne_of_beq_false rfl)).trans ((hq6_unt 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr2s),
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 5)]; exact (hq7_regs 3 (ne_of_beq_false rfl)).trans ((hq6_unt 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr3s),
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 5)]; exact (hq7_regs 13 (ne_of_beq_false rfl)).trans ((hq6_unt 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr13s),
        by simp [ImpState.setReg],
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 5), hq7_r14, he_next],
        fun j hj => by simp only [ImpState.setReg]; rw [hq7_lo j (by clear * - hj; omega), hq6_mem]; exact hm_in j hj,
        by simp only [ImpState.setReg]; rw [hq7_lo _ (by omega), hq6_mem]; exact hm_s1,
        by simp only [ImpState.setReg]; rw [hq7_lo _ (by omega), hq6_mem]; exact hm_s2,
        fun j hj => by simp only [ImpState.setReg]; simpa only [he_next] using hq7_hi j (by rwa [← he_next])⟩)
  rcases hsf_inv with ⟨hsf_o, _, _, _, hsf_r13, _, hsf_r14, _, _, _, hsf_out⟩
  rw [hePref_full] at hsf_r14 hsf_out
  exact ⟨sf, hsf_run.mono (by clear * -; simp only [RExpr.steps]; omega) le_rfl le_rfl, hsf_o, hsf_r13, hsf_r14, hsf_out⟩

/-- **Polynomial-time TM2 computability of Stage 7A (`starSplitFlat R`)**! -/
theorem starSplitFlat_polyTimeComputable (R : ℕ) :
    PolyTimeComputable (liftNatListFn (starSplitFlat R)) := by
  let pSteps : Polynomial ℕ := Polynomial.C 1000 * Polynomial.X + Polynomial.C 1000
  let pMem : Polynomial ℕ := Polynomial.C 10 * Polynomial.X + Polynomial.C 100
  let pBits : Polynomial ℕ := Polynomial.C 60 * Polynomial.X + Polynomial.C (R + 210)
  let valBound : ℕ → ℕ := fun L => 2 ^ (60 * L + R + 200)
  have hpow2 : ∀ {a b : ℕ}, a ≤ b → 2 ^ a ≤ 2 ^ b := fun h => Nat.pow_le_pow_right (by decide) h
  refine bimpNatListStage_run_polyTimeComputable (starSplitFlat R) (starSplitBImp R)
    (starSplitBImp_ok R) pSteps pBits pMem valBound
    (fun L => by
      have h1 : 2 ^ (L + 1) ≤ 2 ^ (60 * L + R + 190) := hpow2 (by omega)
      have h2 : 2 ^ (60 * L + R + 200) = 1024 * 2 ^ (60 * L + R + 190) := by
        rw [show 60 * L + R + 200 = (60 * L + R + 190) + 10 by omega, pow_add]; ring
      have h3 : 2 ≤ 2 ^ (60 * L + R + 190) := le_trans (by decide : 2 ≤ 2 ^ 1) (hpow2 (by omega))
      dsimp only [valBound]; clear * - h1 h2 h3; omega)
    (fun L => by simp [pMem]; omega)
    (fun L v hv => by
      have hlt : v < 2 ^ (60 * L + R + 201) := lt_of_le_of_lt hv (Nat.pow_lt_pow_right (by decide) (by omega))
      have hb := bitsOfNat_length_le_of_lt_two_pow hlt
      simp only [pBits, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      clear * - hb; omega)
    (fun L xs st hlen hlt hr0 _ hout hmem _ => by
      set V := valBound L
      set M := pMem.eval L
      have hM_eq : M = 10 * L + 100 := by simp [M, pMem]
      have hS_eq : pSteps.eval L = 1000 * L + 1000 := by simp [pSteps]
      have hL_pow : L ≤ 2 ^ L := le_of_lt Nat.lt_two_pow_self
      have hV10 : V = 1024 * 2 ^ (60 * L + R + 190) := by
        dsimp only [V, valBound]; rw [show 60 * L + R + 200 = (60 * L + R + 190) + 10 by omega, pow_add]; ring
      have hB200 : 200 ≤ 2 ^ (60 * L + R + 190) := le_trans (by decide : 200 ≤ 2 ^ 8) (hpow2 (by omega))
      have hV_xs_gen : ∀ x ∈ xs, (4 * R + 16) * x + 20 ≤ V := fun x hx => by
        have hxL := hlt x hx
        have h4R : 4 * R + 16 ≤ 2 ^ (R + 5) := by
          have hR : R < 2 ^ R := Nat.lt_two_pow_self
          have h5 : 2 ^ (R + 5) = 32 * 2 ^ R := by rw [pow_add]; ring
          clear * - hR h5; omega
        have hmul : (4 * R + 16) * x ≤ 2 ^ (L + R + 5) := by
          have := Nat.mul_le_mul h4R (le_of_lt hxL)
          rw [← pow_add, show R + 5 + L = L + R + 5 by omega] at this; exact this
        have hpow : 2 ^ (L + R + 5) ≤ 2 ^ (60 * L + R + 190) := hpow2 (by omega)
        clear * - hmul hpow hV10 hB200; omega
      obtain ⟨s1, hs1_run, hs1_o, hs1_m, hs1_r0, hs1_r14, hs1_res⟩ :=
        gridHeisValidateBImp_run (V := V) (M := M) hr0 hmem
          (fun x hx => le_trans (by have := Nat.mul_le_mul_right x (by omega : 6 ≤ 4 * R + 16); omega) (hV_xs_gen x hx))
          (by
            have h1 : 3 * xs.length + 20 ≤ 3 * 2 ^ L + 20 := by clear * - hlen hL_pow; omega
            have h3 : 2 ^ L ≤ 2 ^ (60 * L + R + 190) := hpow2 (by omega)
            clear * - h1 h3 hV10 hB200; omega)
      obtain ⟨s2, hs2_eq, hs2_o, hs2_m, hs2_s, hs2_u⟩ := exists_setReg s1 13 (xs.length + 10)
      have hp_r13 := imp_assign_step (dst := 13) (e := .add (.reg 0) (.const 10)) (V := V) (M := M) hs2_eq
        (by simp [RExpr.eval, hs1_r0])
        (by simp only [RExpr.maxVal, RExpr.eval, hs1_r0]; (repeat' apply max_le); all_goals (
          have h1 : xs.length + 10 ≤ 2 ^ L + 10 := by clear * - hlen hL_pow; omega
          have h2 : 2 ^ L ≤ 2 ^ (60 * L + R + 190) := hpow2 (by omega)
          clear * - h1 h2 hV10 hB200; omega))
      cases hdec : natListToGridHeisInt? xs with
      | none =>
        rw [hdec] at hs1_res
        have hflat_nil : starSplitFlat R xs = [] := by unfold starSplitFlat; rw [hdec]
        have hs2_r1 : s2.regs 1 = 0 := (hs2_u 1 (ne_of_beq_false rfl)).trans hs1_res
        have hif := BImp.Run.ifNz_false (c := .reg 1)
          (t := bSeq [starSplitHeaderBImp, starSplitSitesBImp R, starSplitEdgesBImp])
          (by simp [RExpr.eval, hs2_r1]) (by simp [RExpr.maxVal, hs2_r1]) (BImp.Run.skip s2 V M)
        have hfull : (starSplitBImp R).Run st s2 (pSteps.eval L) V M :=
          (hs1_run.seq (hp_r13.seq (hif.seq (BImp.Run.skip _ V M)))).mono
            (by clear * - hlen hS_eq; simp only [RExpr.steps]; omega) le_rfl le_rfl
        refine ⟨s2, hfull, hs2_o.trans (hs1_o.trans hout),
          by rw [hs2_u 14 (ne_of_beq_false rfl), hs1_r14, hflat_nil]; rfl,
          by rw [hs2_s, hflat_nil]; simp only [List.length_nil, add_zero]
             have h1 : xs.length + 10 ≤ 2 ^ L + 10 := by clear * - hlen hL_pow; omega
             have h2 : 2 ^ L ≤ 2 ^ (60 * L + R + 190) := hpow2 (by omega)
             clear * - h1 h2 hV10 hB200; omega,
          by rw [hs2_s, hflat_nil]; simp only [List.length_nil, add_zero]; clear * - hlen hM_eq; omega,
          by rw [hflat_nil]; simp, fun j hj => by rw [hflat_nil] at hj; simp at hj⟩
      | some G =>
        rw [hdec] at hs1_res
        rcases hs1_res with ⟨hs1_r1, hs1_r2, hs1_r3⟩
        have hflat_eq : starSplitFlat R xs = starGridIntToNatList (starSplitStruct R G) := by
          unfold starSplitFlat; rw [hdec]
        obtain ⟨_, hlenG, _, _, hcs_eq, ha_eq, hb_eq, hsites_eq, hedges_eq, _⟩ := natListToGridHeisInt?_eq_some hdec
        set N := G.N; set E := G.edges.length; set W := dimerW G.constShift G.edges; set s0 := dimerS0 E W
        have hlen_NE : 2 * N + 3 * E ≤ L := by clear * - hlenG hlen; omega
        have hW_pow : W ≤ 2 ^ (2 * L + 2) := by
          have hcs_lt : G.constShift.natAbs < 2 ^ L := by
            have h1 := hlt _ (List.getElem_mem (show 2 < xs.length by clear * - hlenG; omega))
            have h2 : G.constShift.natAbs = xs[2]?.getD 0 / 2 := by rw [← decZ_natAbs_eq_div2, hcs_eq]
            rw [List.getElem?_eq_getElem (by clear * - hlenG; omega), Option.getD_some] at h2
            clear * - h1 h2; omega
          have he_sum_le : (G.edges.map fun e => e.2.2.natAbs).sum ≤ E * 2 ^ L := by
            have h1 : ∀ e ∈ G.edges, e.2.2.natAbs ≤ 2 ^ L := fun e he => by
              rw [hedges_eq] at he; rcases List.mem_map.mp he with ⟨j, hj, rfl⟩
              have hjE := List.mem_range.mp hj
              have hidx : 5 + 2 * N + 3 * j + 2 < xs.length := by clear * - hlenG hjE; omega
              have hx := hlt _ (List.getElem_mem hidx)
              rw [decZ_natAbs_eq_div2, List.getElem?_eq_getElem hidx, Option.getD_some]; clear * - hx; omega
            have h2 := List.sum_le_card_nsmul (G.edges.map fun e => e.2.2.natAbs) (2 ^ L)
              (fun x hx => by rcases List.mem_map.mp hx with ⟨e, he, rfl⟩; exact h1 e he)
            simpa [E] using h2
          have h1L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
          have hEL : E + 2 ≤ 2 ^ (L + 2) := by
            have h1 : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
            clear * - hlen_NE hL_pow h1L h1; omega
          have hmul : (E + 2) * 2 ^ L ≤ 2 ^ (2 * L + 2) := by
            have := Nat.mul_le_mul_right (2 ^ L) hEL
            rw [← pow_add, show L + 2 + L = 2 * L + 2 by omega] at this; exact this
          have hW_le : W ≤ (E + 2) * 2 ^ L := by
            have h2 : (E + 2) * 2 ^ L = E * 2 ^ L + 2 ^ L + 2 ^ L := by ring
            dsimp only [W, dimerW]; clear * - hcs_lt he_sum_le h1L h2; omega
          exact le_trans hW_le hmul
        have hs0_pow : s0 ≤ 2 ^ (18 * L + 80) := by
          have h1L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
          have hE1 : E + 1 ≤ 2 ^ (L + 1) := by
            have h1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_add]; ring
            clear * - hlen_NE hL_pow h1L h1; omega
          have hΛ : 100 * (E + 1) * W * W + 1 ≤ 2 ^ (6 * L + 20) := by
            have h1 : 100 * (E + 1) * W * W ≤ 128 * 2 ^ (L + 1) * 2 ^ (2 * L + 2) * 2 ^ (2 * L + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by decide) hE1) hW_pow) hW_pow
            have h2 : 128 * 2 ^ (L + 1) * 2 ^ (2 * L + 2) * 2 ^ (2 * L + 2) = 2 ^ (5 * L + 12) := by
              rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_add, ← pow_add, ← pow_add]
              rw [show 7 + (L + 1) + (2 * L + 2) + (2 * L + 2) = 5 * L + 12 by clear * -; omega]
            have h3 : 2 ^ (5 * L + 12) ≤ 2 ^ (6 * L + 19) := hpow2 (by omega)
            have h4 : 2 ^ (6 * L + 20) = 2 ^ (6 * L + 19) * 2 := by rw [show 6 * L + 20 = (6 * L + 19) + 1 by omega, pow_succ]
            have h5 : 1 ≤ 2 ^ (6 * L + 19) := Nat.one_le_two_pow
            clear * - h1 h2 h3 h4 h5; omega
          have hpow := Nat.pow_le_pow_left hΛ 3
          have h3 : (2 ^ (6 * L + 20)) ^ 3 = 2 ^ (18 * L + 60) := by
            rw [← pow_mul, show (6 * L + 20) * 3 = 18 * L + 60 by clear * -; omega]
          have h400_le : 400 ≤ 2 ^ 20 := le_trans (by decide : 400 ≤ 2 ^ 9) (hpow2 (by omega))
          have h4 : 400 * 2 ^ (18 * L + 60) ≤ 2 ^ (18 * L + 80) := by
            have := Nat.mul_le_mul_right (2 ^ (18 * L + 60)) h400_le
            rw [← pow_add, show 20 + (18 * L + 60) = 18 * L + 80 by omega] at this; exact this
          have hassoc : s0 = 400 * (100 * (E + 1) * W * W + 1) ^ 3 := by dsimp only [s0, dimerS0]; ring
          rw [hassoc]; exact le_trans (Nat.mul_le_mul_left 400 (by rwa [h3] at hpow)) h4
        have ha_lt : G.alpha.natAbs < 2 ^ L := by
          have h1 := hlt _ (List.getElem_mem (show 3 < xs.length by clear * - hlenG; omega))
          have h2 : G.alpha.natAbs = xs[3]?.getD 0 / 2 := by rw [← decZ_natAbs_eq_div2, ha_eq]
          rw [List.getElem?_eq_getElem (by clear * - hlenG; omega), Option.getD_some] at h2; clear * - h1 h2; omega
        have hb_lt : G.beta.natAbs < 2 ^ L := by
          have h1 := hlt _ (List.getElem_mem (show 4 < xs.length by clear * - hlenG; omega))
          have h2 : G.beta.natAbs = xs[4]?.getD 0 / 2 := by rw [← decZ_natAbs_eq_div2, hb_eq]
          rw [List.getElem?_eq_getElem (by clear * - hlenG; omega), Option.getD_some] at h2; clear * - h1 h2; omega
        have hbig_V : 40 * s0 ^ 2 * (E + 1) + 40 * W ^ 2 + 20 * G.alpha.natAbs + 20 * G.beta.natAbs + 20 * xs.length + 200 ≤ V := by
          have h1L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
          have hE1 : E + 1 ≤ 2 ^ (L + 1) := by
            have h1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_add]; ring
            clear * - hlen_NE hL_pow h1L h1; omega
          have hs02 : s0 ^ 2 ≤ 2 ^ (36 * L + 160) := by
            have := Nat.pow_le_pow_left hs0_pow 2; rw [← pow_mul] at this
            simpa [show (18 * L + 80) * 2 = 36 * L + 160 by omega] using this
          have h1 : 40 * s0 ^ 2 * (E + 1) ≤ 2 ^ (37 * L + 170) := by
            have := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 40 ≤ 2 ^ 9) hs02) hE1
            rw [← pow_add, ← pow_add, show 9 + (36 * L + 160) + (L + 1) = 37 * L + 170 by omega] at this; exact this
          have h2 : 40 * W ^ 2 ≤ 2 ^ (4 * L + 15) := by
            have hW2 := Nat.pow_le_pow_left hW_pow 2; rw [← pow_mul] at hW2
            have := Nat.mul_le_mul (by decide : 40 ≤ 2 ^ 11) hW2
            rw [← pow_add, show 11 + (2 * L + 2) * 2 = 4 * L + 15 by omega] at this; exact this
          have hp1 : 2 ^ (37 * L + 170) ≤ 2 ^ (60 * L + R + 190) := hpow2 (by omega)
          have hp2 : 2 ^ (4 * L + 15) ≤ 2 ^ (60 * L + R + 190) := hpow2 (by omega)
          have hp3 : 2 ^ L ≤ 2 ^ (60 * L + R + 190) := hpow2 (by omega)
          clear * - h1 h2 hp1 hp2 hp3 hV10 hB200 ha_lt hb_lt hlen hL_pow; omega
        -- Run Phase 1 (header), Phase 2 (sites), Phase 3 (edges)
        obtain ⟨s3, hs3_run, hs3_o, hs3_r0, hs3_r2, hs3_r3, hs3_r13, hs3_r14, hs3_in, hs3_s1, hs3_s2, hs3_out⟩ :=
          starSplitHeaderBImp_run (V := V) (M := M) hdec
            ((hs2_u 0 (ne_of_beq_false rfl)).trans hs1_r0)
            ((hs2_u 2 (ne_of_beq_false rfl)).trans hs1_r2)
            ((hs2_u 3 (ne_of_beq_false rfl)).trans hs1_r3)
            hs2_s ((hs2_u 14 (ne_of_beq_false rfl)).trans hs1_r14)
            (fun j hj => by rw [hs2_m, hs1_m]; exact hmem j hj)
            hbig_V (by clear * - hlen hM_eq; omega)
        set hdr : List ℕ := [N + 2 * E, 3 * E, encZ (starSplitStruct 0 G).constShift, encZ (starSplitStruct 0 G).alpha, encZ (starSplitStruct 0 G).beta, N]
        have hhdr_eq : hdr = [N + 2 * E, 3 * E, encZ (starSplitStruct R G).constShift, encZ (starSplitStruct R G).alpha, encZ (starSplitStruct R G).beta, N] := rfl
        obtain ⟨s4, hs4_run, hs4_o, hs4_r0, hs4_r2, hs4_r3, hs4_r13, hs4_r14, hs4_in, hs4_s1, hs4_s2, hs4_out⟩ :=
          starSplitSitesBImp_run (R := R) (acc := hdr) (V := V) (M := M) hdec hs3_r0 hs3_r2 hs3_r3 hs3_r13
            (by simpa [hdr] using hs3_r14) hs3_in hs3_s1 hs3_s2 (by simpa [hdr] using hs3_out)
            hV_xs_gen (by simp only [hdr, List.length_cons, List.length_nil]; clear * - hlenG hbig_V; omega)
            (by simp only [hdr, List.length_cons, List.length_nil]; clear * - hlen hlen_NE hM_eq; omega)
        set sitesSeg := (starSplitStruct R G).sites.flatMap fun p => [encZ p.1, encZ p.2]
        have hsitesSeg_len : sitesSeg.length = 2 * N + 4 * E := by
          dsimp only [sitesSeg, starSplitStruct]
          have hflat2 : ∀ l : List Point, (l.flatMap fun p => [encZ p.1, encZ p.2]).length = 2 * l.length := fun l => by
            induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
          have hsites_len : G.sites.length = N := by rw [hsites_eq]; simp [N]
          have hpair_len : ∀ l : List (ℕ × ℕ × ℤ),
              (l.flatMap fun e =>
                let pu := G.sites[e.1]?.getD (0, 0); let pv := G.sites[e.2.1]?.getD (0, 0)
                [(((2 * R + 5 - 1 : ℕ) : ℤ) * pu.1 + pv.1, ((2 * R + 5 - 1 : ℕ) : ℤ) * pu.2 + pv.2),
                 (((2 * R + 5 - 1 : ℕ) : ℤ) * pv.1 + pu.1, ((2 * R + 5 - 1 : ℕ) : ℤ) * pv.2 + pu.2)]).length = 2 * l.length := fun l => by
            induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
          rw [hflat2, List.length_append, List.length_map, hsites_len, hpair_len]; dsimp only [E]; omega
        have hV_e : 20 * s0 * W + 20 * s0 ^ 2 + xs.length + 10 + (hdr ++ sitesSeg).length + 10 * E + 2 * N + 100 ≤ V := by
          have hs0W_le : 20 * s0 * W ≤ 2 ^ (20 * L + 90) := by
            have := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 20 ≤ 2 ^ 8) hs0_pow) hW_pow
            rw [← pow_add, ← pow_add, show 8 + (18 * L + 80) + (2 * L + 2) = 20 * L + 90 by omega] at this; exact this
          have hs02_le : 20 * s0 ^ 2 ≤ 2 ^ (36 * L + 168) := by
            have h1 := Nat.pow_le_pow_left hs0_pow 2; rw [← pow_mul] at h1
            have := Nat.mul_le_mul (by decide : 20 ≤ 2 ^ 8) h1
            rw [← pow_add, show 8 + (18 * L + 80) * 2 = 36 * L + 168 by omega] at this; exact this
          have hp1 : 2 ^ (20 * L + 90) ≤ 2 ^ (60 * L + R + 190) := hpow2 (by omega)
          have hp2 : 2 ^ (36 * L + 168) ≤ 2 ^ (60 * L + R + 190) := hpow2 (by omega)
          have hp3 : 2 ^ L ≤ 2 ^ (60 * L + R + 190) := hpow2 (by omega)
          simp only [List.length_append, hsitesSeg_len, hdr, List.length_cons, List.length_nil]
          clear * - hs0W_le hs02_le hp1 hp2 hp3 hV10 hB200 hlen hlen_NE hL_pow; omega
        obtain ⟨s5, hs5_run, hs5_o, hs5_r13, hs5_r14, hs5_out⟩ :=
          starSplitEdgesBImp_run (R := R) (acc := hdr ++ sitesSeg) (V := V) (M := M) hdec hs4_r0 hs4_r2 hs4_r3 hs4_r13 hs4_r14
            hs4_in hs4_s1 hs4_s2 hs4_out hV_e
            (by simp only [List.length_append, hsitesSeg_len, hdr, List.length_cons, List.length_nil]; clear * - hlen hlen_NE hM_eq; omega)
        have hout_list_eq : (hdr ++ sitesSeg) ++ ((starSplitStruct R G).edges.flatMap fun e => [e.1, e.2.1, encZ e.2.2]) =
            starSplitFlat R xs := by
          rw [hflat_eq, hhdr_eq]; unfold starGridIntToNatList
          have he_len' : (starSplitStruct R G).edges.length = 3 * E := by
            dsimp only [starSplitStruct]; have hgen : ∀ l : List ℕ,
              (l.flatMap fun k => let e := G.edges[k]?.getD (0, 0, 0)
                [(e.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * e.2.2),
                 (e.2.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)),
                 (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))]).length = 3 * l.length := fun l => by
              induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
            rw [hgen, List.length_range]
          simp only [he_len', List.append_assoc]; rfl
        have hlen_out : (starSplitFlat R xs).length ≤ 6 + 2 * N + 13 * E := by
          rw [← hout_list_eq, List.length_append, List.length_append, hsitesSeg_len]
          have he_flat : ((starSplitStruct R G).edges.flatMap fun e => [e.1, e.2.1, encZ e.2.2]).length = 9 * E := by
            have h3 : ∀ l : List (ℕ × ℕ × ℤ), (l.flatMap fun e => [e.1, e.2.1, encZ e.2.2]).length = 3 * l.length := fun l => by
              induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
            rw [h3]; dsimp only [starSplitStruct]
            have hgen : ∀ l : List ℕ,
              (l.flatMap fun k => let e := G.edges[k]?.getD (0, 0, 0)
                [(e.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * e.2.2),
                 (e.2.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)),
                 (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))]).length = 3 * l.length := fun l => by
              induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
            rw [hgen, List.length_range]; omega
          simp only [he_flat, hdr, List.length_cons, List.length_nil]; omega
        have hs2_r1 : s2.regs 1 = 1 := (hs2_u 1 (ne_of_beq_false rfl)).trans hs1_r1
        have hif := BImp.Run.ifNz_true (c := .reg 1) (e := .skip)
          (by simp [RExpr.eval, hs2_r1]) (by simp [RExpr.maxVal, hs2_r1]; clear * - hbig_V; omega)
          (hs3_run.seq (hs4_run.seq (hs5_run.seq (BImp.Run.skip _ V M))))
        have hfull : (starSplitBImp R).Run st s5 (pSteps.eval L) V M :=
          (hs1_run.seq (hp_r13.seq (hif.seq (BImp.Run.skip _ V M)))).mono
            (by clear * - hlen hlen_NE hS_eq; simp only [RExpr.steps]; omega) le_rfl le_rfl
        refine ⟨s5, hfull, hs5_o.trans (hs4_o.trans (hs3_o.trans (hs2_o.trans (hs1_o.trans hout)))),
          by rw [hs5_r14, hout_list_eq],
          by rw [hs5_r13]; clear * - hlenG hlen_out hbig_V; omega,
          by rw [hs5_r13]; clear * - hlen hlen_NE hlen_out hM_eq; omega,
          by clear * - hlen hlen_NE hlen_out hS_eq; omega,
          fun j hj => by rw [hs5_r13]; simpa only [← hout_list_eq] using hs5_out j (by rwa [hout_list_eq])⟩)

/-! ### 6B.2: Stage 7B (`forkStepStruct` / `forkStepFlat` / `stage7Flat`) — Hub Degree Halving -/

/-- One step of the linear-time hub-edge pairing scan. -/
def forkPairStep (nHub : ℕ)
    (acc : (ℕ → Option (ℕ × ℤ)) × List (ℕ × ℕ × ℤ) × List (ℕ × ℕ × ℤ × ℕ × ℤ))
    (e : ℕ × ℕ × ℤ) :
    (ℕ → Option (ℕ × ℤ)) × List (ℕ × ℕ × ℤ) × List (ℕ × ℕ × ℤ × ℕ × ℤ) :=
  let (pend, keepRev, pairsRev) := acc
  if e.1 < nHub then
    match pend e.1 with
    | none => (Function.update pend e.1 (some (e.2.1, e.2.2)), keepRev, pairsRev)
    | some (v0, w0) =>
        let pr := if v0 < e.2.1 then (e.1, v0, w0, e.2.1, e.2.2) else (e.1, e.2.1, e.2.2, v0, w0)
        (Function.update pend e.1 none, keepRev, pr :: pairsRev)
  else
    (pend, e :: keepRev, pairsRev)

/-- Linear-time pairing of edges incident to hubs `< nHub`: returns `(keep, pairs)` where
    `keep` contains all non-hub edges plus at most one leftover edge per hub `q < nHub`,
    and each `(q, i0, w0, i1, w1) ∈ pairs` pairs two edges `(q, i0, w0), (q, i1, w1)` with `i0 ≤ i1`. -/
def forkPairScan (nHub : ℕ) (edges : List (ℕ × ℕ × ℤ)) :
    List (ℕ × ℕ × ℤ) × List (ℕ × ℕ × ℤ × ℕ × ℤ) :=
  let (pend, keepRev, pairsRev) := edges.foldl (forkPairStep nHub) (fun _ => none, [], [])
  let flush : List (ℕ × ℕ × ℤ) :=
    (List.range nHub).filterMap fun q => (pend q).map fun vw => (q, vw.1, vw.2)
  (keepRev.reverse ++ flush, pairsRev.reverse)

lemma forkPairScan_spec (nHub : ℕ) (edges : List (ℕ × ℕ × ℤ)) :
    let res := forkPairScan nHub edges
    let keep := res.1
    let pairs := res.2
    (keep ++ pairs.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)]).Perm edges ∧
    (∀ pr ∈ pairs, pr.1 < nHub ∧ pr.2.1 ≤ pr.2.2.2.1) ∧
    (∀ q < nHub, (keep.filter fun e => decide (e.1 = q)).length ≤ 1) ∧
    (∀ q, nHub ≤ q → (keep.filter fun e => decide (e.1 = q)).length = (edges.filter fun e => decide (e.1 = q)).length) ∧
    (∀ q < nHub,
      (pairs.filter fun pr => decide (pr.1 = q)).length + (keep.filter fun e => decide (e.1 = q)).length =
      ((edges.filter fun e => decide (e.1 = q)).length + 1) / 2) := by
  let flushOf (pend : ℕ → Option (ℕ × ℤ)) : List (ℕ × ℕ × ℤ) :=
    (List.range nHub).filterMap fun q => (pend q).map fun vw => (q, vw.1, vw.2)
  have hflush_set : ∀ (pend : ℕ → Option (ℕ × ℤ)) (q0 : ℕ) (hq0 : q0 < nHub) (vw : ℕ × ℤ),
      pend q0 = none →
      (flushOf (Function.update pend q0 (some vw))).Perm ((q0, vw.1, vw.2) :: flushOf pend) := by
    intro pend q0 hq0 vw hp0
    have hgen : ∀ (l : List ℕ), l.Nodup →
        (l.filterMap fun q => (Function.update pend q0 (some vw) q).map fun p => (q, p.1, p.2)).Perm
        (if q0 ∈ l then (q0, vw.1, vw.2) :: l.filterMap (fun q => (pend q).map fun p => (q, p.1, p.2))
         else l.filterMap fun q => (pend q).map fun p => (q, p.1, p.2)) := by
      intro l hnd; induction l with
      | nil => simp
      | cons a tl ih =>
        rcases List.nodup_cons.mp hnd with ⟨ha, htl⟩
        by_cases haq : a = q0
        · subst haq
          have htl_eq : tl.filterMap (fun q => (Function.update pend a (some vw) q).map fun p => (q, p.1, p.2)) =
              tl.filterMap (fun q => (pend q).map fun p => (q, p.1, p.2)) :=
            List.filterMap_congr fun q hq => by rw [Function.update_of_ne (fun h : q = a => ha (h ▸ hq))]
          simp [List.filterMap_cons, hp0, htl_eq]
        · have ih' := ih htl
          simp only [List.mem_cons, Ne.symm haq, false_or, List.filterMap_cons, Function.update_of_ne haq]
          cases hp : pend a with
          | none => simpa using ih'
          | some p =>
            by_cases hm : q0 ∈ tl
            · simp only [hm, ↓reduceIte] at ih' ⊢; exact (ih'.cons _).trans (List.Perm.swap _ _ _)
            · simp only [hm, ↓reduceIte] at ih' ⊢; exact ih'.cons _
    have h := hgen (List.range nHub) List.nodup_range
    simpa [List.mem_range.mpr hq0] using h
  have hflush_clear : ∀ (pend : ℕ → Option (ℕ × ℤ)) (q0 : ℕ) (hq0 : q0 < nHub) (vw : ℕ × ℤ),
      pend q0 = some vw →
      ((q0, vw.1, vw.2) :: flushOf (Function.update pend q0 none)).Perm (flushOf pend) := by
    intro pend q0 hq0 vw hp0
    have hpend_eq : Function.update (Function.update pend q0 none) q0 (some vw) = pend := by
      funext q; by_cases h : q = q0
      · subst h; simp [hp0]
      · simp [Function.update_of_ne h]
    have h := hflush_set (Function.update pend q0 none) q0 hq0 vw (Function.update_self ..)
    rw [hpend_eq] at h
    exact h.symm
  have hflush_filter : ∀ (pend : ℕ → Option (ℕ × ℤ)) (q : ℕ),
      ((flushOf pend).filter fun e => decide (e.1 = q)).length =
        if q < nHub ∧ (pend q).isSome then 1 else 0 := by
    intro pend q
    have hgen : ∀ (l : List ℕ), l.Nodup →
        ((l.filterMap fun r => (pend r).map fun vw => (r, vw.1, vw.2)).filter fun e => decide (e.1 = q)).length =
          if q ∈ l ∧ (pend q).isSome then 1 else 0 := by
      intro l hnd; induction l with
      | nil => simp
      | cons a tl ih =>
        rcases List.nodup_cons.mp hnd with ⟨ha, htl⟩
        have ih' := ih htl
        simp only [List.filterMap_cons]
        by_cases haq : a = q
        · subst haq
          have hnot : ¬(a ∈ tl ∧ (pend a).isSome) := fun h => ha h.1
          rw [if_neg hnot] at ih'
          cases hp : pend a with
          | none => simp [hp, ih']
          | some vw => simp [hp, ih']
        · have hite : (if q ∈ a :: tl ∧ (pend q).isSome then 1 else 0) = (if q ∈ tl ∧ (pend q).isSome then 1 else 0) := by
            simp [Ne.symm haq]
          rw [hite]
          cases hp : pend a with
          | none => simpa using ih'
          | some vw => simp [haq, ih']
    simpa [flushOf, List.mem_range] using hgen (List.range nHub) List.nodup_range
  -- Main foldl invariant!
  let Inv (es : List (ℕ × ℕ × ℤ))
      (acc : (ℕ → Option (ℕ × ℤ)) × List (ℕ × ℕ × ℤ) × List (ℕ × ℕ × ℤ × ℕ × ℤ)) : Prop :=
    let (pend, keepRev, pairsRev) := acc
    ((keepRev.reverse ++ flushOf pend) ++
      pairsRev.reverse.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)]).Perm es ∧
    (∀ e ∈ keepRev, nHub ≤ e.1) ∧
    (∀ pr ∈ pairsRev, pr.1 < nHub ∧ pr.2.1 ≤ pr.2.2.2.1)
  have hinv_init : Inv [] (fun _ => none, [], []) := by
    refine ⟨?_, by simp, by simp⟩
    have hnil : flushOf (fun _ => none) = [] := by
      dsimp only [flushOf]; rw [List.filterMap_eq_nil_iff]; intro q _; simp
    simp [hnil]
  have hinv_step : ∀ (es : List (ℕ × ℕ × ℤ)) acc (e : ℕ × ℕ × ℤ),
      Inv es acc → Inv (es ++ [e]) (forkPairStep nHub acc e) := by
    intro es ⟨pend, keepRev, pairsRev⟩ e ⟨hperm, hkeep, hpairs⟩
    unfold forkPairStep; dsimp only
    by_cases he : e.1 < nHub
    · rw [if_pos he]
      cases hp : pend e.1 with
      | none =>
        refine ⟨?_, hkeep, hpairs⟩
        have hf := hflush_set pend e.1 he (e.2.1, e.2.2) hp
        have h1 : ((keepRev.reverse ++ flushOf (Function.update pend e.1 (some (e.2.1, e.2.2)))) ++
            pairsRev.reverse.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)]).Perm
            ((keepRev.reverse ++ ((e.1, e.2.1, e.2.2) :: flushOf pend)) ++
            pairsRev.reverse.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)]) :=
          (List.Perm.append_left _ hf).append_right _
        have h2 : ((keepRev.reverse ++ ((e.1, e.2.1, e.2.2) :: flushOf pend)) ++
            pairsRev.reverse.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)]).Perm
            (((keepRev.reverse ++ flushOf pend) ++
            pairsRev.reverse.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)]) ++ [e]) := by
          have he_eq : (e.1, e.2.1, e.2.2) = e := rfl
          rw [he_eq]
          exact (List.Perm.append_right _ List.perm_middle).trans
            (List.perm_append_singleton e _).symm
        exact (h1.trans h2).trans (hperm.append_right _)
      | some vw =>
        rcases vw with ⟨v0, w0⟩
        set pr := if v0 < e.2.1 then (e.1, v0, w0, e.2.1, e.2.2) else (e.1, e.2.1, e.2.2, v0, w0)
        refine ⟨?_, hkeep, ?_⟩
        · have hf := hflush_clear pend e.1 he (v0, w0) hp
          have hpr_perm : [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)].Perm [(e.1, v0, w0), e] := by
            dsimp only [pr]; split_ifs
            · exact List.Perm.refl _
            · exact List.Perm.swap _ _ _
          have hrev : (pr :: pairsRev).reverse.flatMap (fun p => [(p.1, p.2.1, p.2.2.1), (p.1, p.2.2.2.1, p.2.2.2.2)]) =
              (pairsRev.reverse.flatMap fun p => [(p.1, p.2.1, p.2.2.1), (p.1, p.2.2.2.1, p.2.2.2.2)]) ++
                [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)] := by
            simp [List.reverse_cons, List.flatMap_append]
          rw [hrev]
          have h1 : ((keepRev.reverse ++ flushOf (Function.update pend e.1 none)) ++
              ((pairsRev.reverse.flatMap fun p => [(p.1, p.2.1, p.2.2.1), (p.1, p.2.2.2.1, p.2.2.2.2)]) ++
                [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)])).Perm
              (((keepRev.reverse ++ ((e.1, v0, w0) :: flushOf (Function.update pend e.1 none))) ++
                pairsRev.reverse.flatMap fun p => [(p.1, p.2.1, p.2.2.1), (p.1, p.2.2.2.1, p.2.2.2.2)]) ++ [e]) := by
            have ha := List.Perm.append_left (keepRev.reverse ++ flushOf (Function.update pend e.1 none))
              (List.Perm.append_left (pairsRev.reverse.flatMap fun p => [(p.1, p.2.1, p.2.2.1), (p.1, p.2.2.2.1, p.2.2.2.2)]) hpr_perm)
            refine ha.trans ?_
            have hb : ((keepRev.reverse ++ flushOf (Function.update pend e.1 none)) ++
                ((pairsRev.reverse.flatMap fun p => [(p.1, p.2.1, p.2.2.1), (p.1, p.2.2.2.1, p.2.2.2.2)]) ++
                  [(e.1, v0, w0), e])).Perm
                (((keepRev.reverse ++ flushOf (Function.update pend e.1 none)) ++
                  pairsRev.reverse.flatMap fun p => [(p.1, p.2.1, p.2.2.1), (p.1, p.2.2.2.1, p.2.2.2.2)]) ++
                  [(e.1, v0, w0)] ++ [e]) := by
              simp only [List.append_assoc]; exact List.Perm.refl _
            refine hb.trans (List.Perm.append_right [e] ?_)
            have hc := List.perm_append_singleton (e.1, v0, w0)
              ((keepRev.reverse ++ flushOf (Function.update pend e.1 none)) ++
                pairsRev.reverse.flatMap fun p => [(p.1, p.2.1, p.2.2.1), (p.1, p.2.2.2.1, p.2.2.2.2)])
            exact hc.trans (List.Perm.append_right _ List.perm_middle.symm)
          have h2 : (((keepRev.reverse ++ ((e.1, v0, w0) :: flushOf (Function.update pend e.1 none))) ++
              pairsRev.reverse.flatMap fun p => [(p.1, p.2.1, p.2.2.1), (p.1, p.2.2.2.1, p.2.2.2.2)]) ++ [e]).Perm
              (((keepRev.reverse ++ flushOf pend) ++
                pairsRev.reverse.flatMap fun p => [(p.1, p.2.1, p.2.2.1), (p.1, p.2.2.2.1, p.2.2.2.2)]) ++ [e]) :=
            ((List.Perm.append_left _ hf).append_right _).append_right _
          exact (h1.trans h2).trans (hperm.append_right _)
        · intro p hp_mem; rcases List.mem_cons.mp hp_mem with rfl | htl
          · split_ifs <;> exact ⟨he, by dsimp only; omega⟩
          · exact hpairs p htl
    · rw [if_neg he]
      refine ⟨?_, ?_, hpairs⟩
      · simp only [List.reverse_cons]
        have h1 : (((keepRev.reverse ++ [e]) ++ flushOf pend) ++
            pairsRev.reverse.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)]).Perm
            (((keepRev.reverse ++ flushOf pend) ++
            pairsRev.reverse.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)]) ++ [e]) := by
          have ha : ((keepRev.reverse ++ [e]) ++ flushOf pend).Perm (e :: (keepRev.reverse ++ flushOf pend)) := by
            rw [List.append_assoc]; exact List.perm_middle
          exact (ha.append_right _).trans (List.perm_append_singleton e _).symm
        exact h1.trans (hperm.append_right _)
      · intro x hx; rcases List.mem_cons.mp hx with rfl | htl
        · omega
        · exact hkeep x htl
  have hfold : ∀ (l pref : List (ℕ × ℕ × ℤ)) acc, Inv pref acc →
      Inv (pref ++ l) (l.foldl (forkPairStep nHub) acc) := by
    intro l; induction l with
    | nil => intro pref acc h; simpa using h
    | cons a tl ih =>
      intro pref acc h
      have h1 := ih (pref ++ [a]) (forkPairStep nHub acc a) (hinv_step pref acc a h)
      simpa [List.foldl_cons, List.append_assoc] using h1
  have hfin := hfold edges [] (fun _ => none, [], []) hinv_init
  simp only [List.nil_append] at hfin
  rcases hres_eq : edges.foldl (forkPairStep nHub) (fun _ => none, [], []) with ⟨pend, keepRev, pairsRev⟩
  rw [hres_eq] at hfin
  rcases hfin with ⟨hperm, hkeep_nh, hpairs_ok⟩
  have hkeep_def : (forkPairScan nHub edges).1 = keepRev.reverse ++ flushOf pend := by
    unfold forkPairScan; rw [hres_eq]
  have hpairs_def : (forkPairScan nHub edges).2 = pairsRev.reverse := by
    unfold forkPairScan; rw [hres_eq]
  dsimp only; rw [hkeep_def, hpairs_def]
  have hflat_filter : ∀ (ps : List (ℕ × ℕ × ℤ × ℕ × ℤ)) (q : ℕ),
      ((ps.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)]).filter fun e => decide (e.1 = q)).length =
      2 * (ps.filter fun pr => decide (pr.1 = q)).length := by
    intro ps q; induction ps with
    | nil => simp
    | cons pr tl ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, ih, List.filter_cons]
      by_cases hq : pr.1 = q <;> simp [hq]; omega
  refine ⟨hperm, fun pr hpr => hpairs_ok pr (List.mem_reverse.mp hpr), ?_, ?_, ?_⟩
  · intro q hq
    have hkr : (keepRev.reverse.filter fun e => decide (e.1 = q)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he; have := hkeep_nh e (List.mem_reverse.mp he); simp; omega
    rw [List.filter_append, List.length_append, hkr, zero_add, hflush_filter]
    split_ifs <;> omega
  · intro q hq
    have hpf : (pairsRev.reverse.filter fun pr => decide (pr.1 = q)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro pr hpr; have := (hpairs_ok pr (List.mem_reverse.mp hpr)).1; simp; omega
    have hfl := hperm.filter (fun e => decide (e.1 = q))
    have hlen_f := hfl.length_eq
    rw [List.filter_append, List.length_append, hflat_filter, hpf] at hlen_f
    omega
  · intro q hq
    have hkr : (keepRev.reverse.filter fun e => decide (e.1 = q)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he; have := hkeep_nh e (List.mem_reverse.mp he); simp; omega
    have hkf : ((keepRev.reverse ++ flushOf pend).filter fun e => decide (e.1 = q)).length ≤ 1 := by
      rw [List.filter_append, List.length_append, hkr, zero_add, hflush_filter]; split_ifs <;> omega
    have hlen_f := (hperm.filter (fun e => decide (e.1 = q))).length_eq
    rw [List.filter_append, List.length_append, hflat_filter] at hlen_f
    omega

/-- Stage 7B (`forkStepStruct`): one parallel `DimerGadget.fork` round on `StarGridInt`
    with mod-5 site placement, exact-integer `K_sc = 4`, `s = 2 * s0`, `ε = 1`. -/
def forkStepStruct (G : StarGridInt) : StarGridInt :=
  let (keep, pairs) := forkPairScan G.nHub G.edges
  let M := pairs.length
  let W := dimerW G.constShift G.edges
  let s0 := dimerS0 M W
  let selfSum : ℤ := (pairs.map fun pr => 6 * (pr.2.2.1 * pr.2.2.1 + pr.2.2.2.2 * pr.2.2.2.2 + 1)).sum
  let origSites : List Point := G.sites.map fun p => (5 * p.1, 5 * p.2)
  let dimerSites : List Point := pairs.flatMap fun pr =>
    let p0 := G.sites[pr.2.1]?.getD (0, 0)
    [(5 * p0.1 + 1, 5 * p0.2), (5 * p0.1 + 2, 5 * p0.2)]
  let keepEdges' : List (ℕ × ℕ × ℤ) := keep.map fun e => (e.1, e.2.1, 4 * e.2.2)
  let forkEdges' : List (ℕ × ℕ × ℤ) := (List.range M).flatMap fun k =>
    let pr := pairs[k]?.getD (0, 0, 0, 0, 0)
    let q := pr.1; let i0 := pr.2.1; let w0 := pr.2.2.1; let i1 := pr.2.2.2.1; let w1 := pr.2.2.2.2
    [(i0, i1, 4 * w0 * w1),
     (i0, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * w0),
     (i1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * w1),
     (q, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)),
     (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))]
  { N := G.N + 2 * M
    nHub := G.nHub
    sites := origSites ++ dimerSites
    edges := keepEdges' ++ forkEdges'
    constShift := 4 * G.constShift + ((6 * M * s0 * s0 : ℕ) : ℤ) + selfSum
    alpha := 4 * G.alpha + 1
    beta := 4 * G.beta - 1 }

/-- Flat `List ℕ → List ℕ` version of Stage 7B (`forkStepFlat`). -/
def forkStepFlat (xs : List ℕ) : List ℕ :=
  match natListToStarGridInt? xs with
  | none => []
  | some G => starGridIntToNatList (forkStepStruct G)

/-- Full Stage 7 (`starSplit` + `deg3Rounds R` parallel `fork` rounds). -/
def stage7Struct (R : ℕ) (G : GridHeisInt) : StarGridInt :=
  forkStepStruct^[deg3Rounds R] (starSplitStruct R G)

/-- Flat `List ℕ → List ℕ` version of Stage 7. -/
def stage7Flat (R : ℕ) : List ℕ → List ℕ :=
  forkStepFlat^[deg3Rounds R] ∘ starSplitFlat R

lemma flatMap_five_sum_eq {α : Type*} [AddCommMonoid α] (M : ℕ) (g1 g2 g3 g4 g5 : ℕ → α) :
    (((List.range M).flatMap fun k => [g1 k, g2 k, g3 k, g4 k, g5 k]).sum) =
      ∑ k : Fin M, (g1 k.val + g2 k.val + g3 k.val + g4 k.val + g5 k.val) := by
  have hgen : ∀ l : List ℕ, (l.flatMap fun k => [g1 k, g2 k, g3 k, g4 k, g5 k]).sum =
      (l.map fun k => g1 k + g2 k + g3 k + g4 k + g5 k).sum := fun l => by
    induction l with
    | nil => simp
    | cons k tl ih => simp only [List.flatMap_cons, List.sum_append, List.sum_cons, List.sum_nil, add_zero, ih, List.map_cons, add_assoc]
  rw [hgen, ← List.sum_ofFn]
  congr 1; apply List.ext_getElem (by simp); intro k hk _; simp

/-- Disjointness and exact endpoint properties of `forkPairScan` under `StarInv R`. -/
lemma forkPairScan_starInv {R : ℕ} {G : StarGridInt} (hinv : G.StarInv R) :
    let keep := (forkPairScan G.nHub G.edges).1
    let pairs := (forkPairScan G.nHub G.edges).2
    let M := pairs.length
    -- 1. Permutation & length identity
    (keep ++ pairs.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)]).Perm G.edges ∧
    keep.length + 2 * M = G.edges.length ∧
    -- 2. Every pair `(q, i0, w0, i1, w1)` has valid distinct endpoints with `q < nHub ≤ i0 < i1 < N` and nonzero weights
    (∀ pr ∈ pairs,
      (pr.1, pr.2.1, pr.2.2.1) ∈ G.edges ∧ (pr.1, pr.2.2.2.1, pr.2.2.2.2) ∈ G.edges ∧
      pr.1 < G.nHub ∧ G.nHub ≤ pr.2.1 ∧ pr.2.1 < pr.2.2.2.1 ∧ pr.2.2.2.1 < G.N ∧
      pr.2.2.1 ≠ 0 ∧ pr.2.2.2.2 ≠ 0) ∧
    -- 3. All paired non-hubs `{i0_k, i1_k}` across all `k : Fin M` are pairwise disjoint
    (∀ k1 k2 : Fin M, k1 ≠ k2 →
      pairs[k1.val].2.1 ≠ pairs[k2.val].2.1 ∧ pairs[k1.val].2.1 ≠ pairs[k2.val].2.2.2.1 ∧
      pairs[k1.val].2.2.2.1 ≠ pairs[k2.val].2.1 ∧ pairs[k1.val].2.2.2.1 ≠ pairs[k2.val].2.2.2.1) ∧
    -- 4. No paired non-hub is incident to ANY hub edge in `keep`
    (∀ pr ∈ pairs, ∀ e ∈ keep, e.1 < G.nHub → e.2.1 ≠ pr.2.1 ∧ e.2.1 ≠ pr.2.2.2.1) := by
  intro keep pairs M
  have hwf := hinv.1.1
  obtain ⟨hperm, hpairs_ord, _, _, _⟩ := forkPairScan_spec G.nHub G.edges
  have hlen_eq : keep.length + 2 * M = G.edges.length := by
    have h1 := hperm.length_eq
    have hfm : ∀ l : List (ℕ × ℕ × ℤ × ℕ × ℤ),
        (l.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)]).length = 2 * l.length := fun l => by
      induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    rw [List.length_append, hfm] at h1; exact h1
  have hnd_edges : G.edges.Nodup := List.Nodup.of_map (fun e => (e.1, e.2.1)) hwf.2.2.2
  have hnd_all : (keep ++ pairs.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)]).Nodup :=
    hperm.nodup_iff.mpr hnd_edges
  have hnd_flat : (pairs.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)]).Nodup :=
    (List.nodup_append.mp hnd_all).2.1
  have hpairs_mem : ∀ pr ∈ pairs,
      (pr.1, pr.2.1, pr.2.2.1) ∈ G.edges ∧ (pr.1, pr.2.2.2.1, pr.2.2.2.2) ∈ G.edges := fun pr hpr =>
    ⟨hperm.subset (List.mem_append_right _ (List.mem_flatMap.mpr ⟨pr, hpr, List.mem_cons_self ..⟩)),
     hperm.subset (List.mem_append_right _ (List.mem_flatMap.mpr ⟨pr, hpr, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩))⟩
  -- Uniqueness of hub edge incident to a non-hub `v ≥ G.nHub`!
  have hhub_uniq : ∀ {e1 e2 : ℕ × ℕ × ℤ}, e1 ∈ G.edges → e2 ∈ G.edges →
      e1.1 < G.nHub → e2.1 < G.nHub → e1.2.1 = e2.2.1 → e1 = e2 := fun {e1 e2} he1 he2 h1 h2 hv => by
    have hfl := hinv.2.2.2.1 e1.2.1 (hinv.2.2.1 e1 he1)
    by_contra hne
    have hm1 : e1 ∈ G.edges.filter (fun e => decide (e.1 < G.nHub ∧ e.2.1 = e1.2.1)) :=
      List.mem_filter.mpr ⟨he1, decide_eq_true ⟨h1, rfl⟩⟩
    have hm2 : e2 ∈ G.edges.filter (fun e => decide (e.1 < G.nHub ∧ e.2.1 = e1.2.1)) :=
      List.mem_filter.mpr ⟨he2, decide_eq_true ⟨h2, hv.symm⟩⟩
    have hnd_f := hnd_edges.filter (fun e => decide (e.1 < G.nHub ∧ e.2.1 = e1.2.1))
    obtain ⟨a, tl, hEq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hm1)
    rw [hEq] at hfl hm1 hm2 hnd_f
    have htl_nil : tl = [] := by simp only [List.length_cons] at hfl; exact List.eq_nil_of_length_eq_zero (by omega)
    subst htl_nil; simp at hm1 hm2; exact hne (hm1.trans hm2.symm)
  have hpairs_valid : ∀ pr ∈ pairs,
      (pr.1, pr.2.1, pr.2.2.1) ∈ G.edges ∧ (pr.1, pr.2.2.2.1, pr.2.2.2.2) ∈ G.edges ∧
      pr.1 < G.nHub ∧ G.nHub ≤ pr.2.1 ∧ pr.2.1 < pr.2.2.2.1 ∧ pr.2.2.2.1 < G.N ∧
      pr.2.2.1 ≠ 0 ∧ pr.2.2.2.2 ≠ 0 := fun pr hpr => by
    have ⟨hm1, hm2⟩ := hpairs_mem pr hpr
    have ⟨hq, hle⟩ := hpairs_ord pr hpr
    have h1 := hwf.2.2.1 _ hm1; have h2 := hwf.2.2.1 _ hm2
    have hnh1 := hinv.2.2.1 _ hm1
    have hne : pr.2.1 ≠ pr.2.2.2.1 := fun heq => by
      have he_eq : (pr.1, pr.2.1, pr.2.2.1) = (pr.1, pr.2.2.2.1, pr.2.2.2.2) :=
        hhub_uniq hm1 hm2 hq hq heq
      have hnd_pr := (List.nodup_flatMap.mp hnd_flat).1 pr hpr
      simp [he_eq] at hnd_pr
    exact ⟨hm1, hm2, hq, hnh1, lt_of_le_of_ne hle hne, h2.2.1, h1.2.2, h2.2.2⟩
  -- FlatMap pairwise disjointness by index!
  have hflat_disj : ∀ k1 k2 : Fin M, k1 ≠ k2 →
      let p1 := pairs[k1.val]; let p2 := pairs[k2.val]
      ∀ e ∈ [(p1.1, p1.2.1, p1.2.2.1), (p1.1, p1.2.2.2.1, p1.2.2.2.2)],
        e ∉ [(p2.1, p2.2.1, p2.2.2.1), (p2.1, p2.2.2.2.1, p2.2.2.2.2)] := by
    have hpw : pairs.Pairwise (fun a b => List.Disjoint [(a.1, a.2.1, a.2.2.1), (a.1, a.2.2.2.1, a.2.2.2.2)]
        [(b.1, b.2.1, b.2.2.1), (b.1, b.2.2.2.1, b.2.2.2.2)]) := (List.nodup_flatMap.mp hnd_flat).2
    have hpw_idx := List.pairwise_iff_getElem.mp hpw
    intro k1 k2 hne p1 p2 e he1 he2
    by_cases hlt : k1.val < k2.val
    · exact hpw_idx k1.val k2.val k1.isLt k2.isLt hlt he1 he2
    · have hgt : k2.val < k1.val := by have := Fin.val_ne_of_ne hne; omega
      exact hpw_idx k2.val k1.val k2.isLt k1.isLt hgt he2 he1
  have hdisj : ∀ k1 k2 : Fin M, k1 ≠ k2 →
      pairs[k1.val].2.1 ≠ pairs[k2.val].2.1 ∧ pairs[k1.val].2.1 ≠ pairs[k2.val].2.2.2.1 ∧
      pairs[k1.val].2.2.2.1 ≠ pairs[k2.val].2.1 ∧ pairs[k1.val].2.2.2.1 ≠ pairs[k2.val].2.2.2.1 := fun k1 k2 hne => by
    have hv1 := hpairs_valid pairs[k1.val] (List.getElem_mem k1.isLt)
    have hv2 := hpairs_valid pairs[k2.val] (List.getElem_mem k2.isLt)
    have hd := hflat_disj k1 k2 hne
    refine ⟨fun h => hd _ (List.mem_cons_self ..) (by rw [hhub_uniq hv1.1 hv2.1 hv1.2.2.1 hv2.2.2.1 h]; exact List.mem_cons_self ..),
      fun h => hd _ (List.mem_cons_self ..) (by rw [hhub_uniq hv1.1 hv2.2.1 hv1.2.2.1 hv2.2.2.1 h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      fun h => hd _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by rw [hhub_uniq hv1.2.1 hv2.1 hv1.2.2.1 hv2.2.2.1 h]; exact List.mem_cons_self ..),
      fun h => hd _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by rw [hhub_uniq hv1.2.1 hv2.2.1 hv1.2.2.1 hv2.2.2.1 h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
  have hno_keep : ∀ pr ∈ pairs, ∀ e ∈ keep, e.1 < G.nHub → e.2.1 ≠ pr.2.1 ∧ e.2.1 ≠ pr.2.2.2.1 := fun pr hpr e he hq => by
    have hv := hpairs_valid pr hpr
    have he_G : e ∈ G.edges := hperm.subset (List.mem_append_left _ he)
    have hdisj_ka := (List.nodup_append.mp hnd_all).2.2
    refine ⟨fun h => hdisj_ka e he _ (List.mem_flatMap.mpr ⟨pr, hpr, List.mem_cons_self ..⟩) (hhub_uniq he_G hv.1 hq hv.2.2.1 h),
            fun h => hdisj_ka e he _ (List.mem_flatMap.mpr ⟨pr, hpr, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩) (hhub_uniq he_G hv.2.1 hq hv.2.2.1 h)⟩
  exact ⟨hperm, hlen_eq, hpairs_valid, hdisj, hno_keep⟩

def forkKeepHam {R : ℕ} (G : StarGridInt) (hinv : G.StarInv R) : SignedHeisHam G.N :=
  let keep := (forkPairScan G.nHub G.edges).1
  have hkeep_sub : ∀ e ∈ keep, e ∈ G.edges := fun e he => (forkPairScan_starInv hinv).1.subset (List.mem_append_left _ he)
  ⟨4 * (G.constShift : ℝ),
   keep.attach.map fun ⟨e, he⟩ =>
     have h0 : e.1 < e.2.1 ∧ e.2.1 < G.N ∧ e.2.2 ≠ 0 := hinv.1.1.2.2.1 e (hkeep_sub e he)
     { u := ⟨e.1, by clear * - h0; omega⟩, v := ⟨e.2.1, h0.2.1⟩, hne := Fin.ne_of_lt h0.1, w := 4 * (e.2.2 : ℝ) }⟩

def forkGadgets {R : ℕ} (G : StarGridInt) (hinv : G.StarInv R) :
    Fin (forkPairScan G.nHub G.edges).2.length → DimerGadget G.N := fun k =>
  let pairs := (forkPairScan G.nHub G.edges).2
  let pr := pairs[k.val]'k.isLt
  have hv := (forkPairScan_starInv hinv).2.2.1 pr (List.getElem_mem k.isLt)
  DimerGadget.fork ⟨pr.2.1, by clear * - hv; omega⟩ ⟨pr.2.2.2.1, hv.2.2.2.2.2.1⟩ ⟨pr.1, by clear * - hv; omega⟩
    (Fin.ne_of_lt hv.2.2.2.2.1) (Fin.ne_of_gt (show pr.1 < pr.2.1 by clear * - hv; omega))
    (Fin.ne_of_gt (show pr.1 < pr.2.2.2.1 by clear * - hv; omega))
    ((2 * pr.2.2.1 : ℤ) : ℝ) ((2 * pr.2.2.2.2 : ℤ) : ℝ) (2 : ℝ)

lemma forkStepStruct_totNorms {R : ℕ} (G : StarGridInt) (hinv : G.StarInv R) :
    max (max (parallelDimerVmHam (forkGadgets G hinv)).totNorm (parallelDimerVeHam (forkKeepHam G hinv) (forkGadgets G hinv)).totNorm)
      (parallelDimerTargetHam (forkKeepHam G hinv) (forkGadgets G hinv)).totNorm + 1 ≤
      ((100 * ((forkPairScan G.nHub G.edges).2.length + 1) * dimerW G.constShift G.edges * dimerW G.constShift G.edges + 1 : ℕ) : ℝ) := by
  let keep := (forkPairScan G.nHub G.edges).1
  let pairs := (forkPairScan G.nHub G.edges).2
  let M := pairs.length
  let W := dimerW G.constShift G.edges
  let H_keep := forkKeepHam G hinv
  let gs := forkGadgets G hinv
  change max (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm)
    (parallelDimerTargetHam H_keep gs).totNorm + 1 ≤ ((100 * (M + 1) * W * W + 1 : ℕ) : ℝ)
  obtain ⟨hperm, _, _, _, _⟩ := forkPairScan_starInv hinv
  have hW1 : 1 ≤ W := by dsimp only [W, dimerW]; omega
  have hnatAbs_cast : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := fun z => by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hsum_split : (keep.map fun e => e.2.2.natAbs).sum +
      (pairs.map fun pr => pr.2.2.1.natAbs + pr.2.2.2.2.natAbs).sum =
      (G.edges.map fun e => e.2.2.natAbs).sum := by
    have h1 := (hperm.map (fun e : ℕ × ℕ × ℤ => e.2.2.natAbs)).sum_eq
    rw [List.map_append, List.sum_append, List.map_flatMap] at h1
    have hfm : ∀ l : List (ℕ × ℕ × ℤ × ℕ × ℤ),
        (l.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)].map fun e => e.2.2.natAbs).sum =
        (l.map fun pr => pr.2.2.1.natAbs + pr.2.2.2.2.natAbs).sum := fun l => by
      induction l with | nil => simp | cons a tl ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]; simp
    rwa [hfm] at h1
  have hsum_all_le : (G.edges.map fun e => e.2.2.natAbs).sum ≤ W := by dsimp only [W, dimerW]; omega
  have hkeep_wR : (keep.map fun e => |(e.2.2 : ℝ)|).sum ≤ (W : ℝ) := by
    have h1 : (keep.map fun e => |(e.2.2 : ℝ)|).sum = (((keep.map fun e => e.2.2.natAbs).sum : ℕ) : ℝ) := by
      push_cast; congr 1; apply List.ext_getElem (by simp); intro i hi _; simp [hnatAbs_cast]
    rw [h1]; exact_mod_cast (show (keep.map fun e => e.2.2.natAbs).sum ≤ W by omega)
  have hpairs_wR : ∑ k : Fin M, (|((pairs[k.val]'k.isLt).2.2.1 : ℝ)| + |((pairs[k.val]'k.isLt).2.2.2.2 : ℝ)|) ≤ (W : ℝ) := by
    have h1 : ∑ k : Fin M, (|((pairs[k.val]'k.isLt).2.2.1 : ℝ)| + |((pairs[k.val]'k.isLt).2.2.2.2 : ℝ)|) =
        (((pairs.map fun pr => pr.2.2.1.natAbs + pr.2.2.2.2.natAbs).sum : ℕ) : ℝ) := by
      rw [← List.sum_ofFn]; push_cast; congr 1; apply List.ext_getElem (by simp [M]); intro i hi _
      simp [hnatAbs_cast]
    rw [h1]; exact_mod_cast (show (pairs.map fun pr => pr.2.2.1.natAbs + pr.2.2.2.2.natAbs).sum ≤ W by omega)
  have hpairs_sq_le : ∑ k : Fin M, (|((pairs[k.val]'k.isLt).2.2.1 : ℝ)| ^ 2 + |((pairs[k.val]'k.isLt).2.2.2.2 : ℝ)| ^ 2) ≤ (W : ℝ) ^ 2 := by
    have hsq := list_sum_sq_le_sq_sum (pairs.flatMap fun pr => [pr.2.2.1.natAbs, pr.2.2.2.2.natAbs])
    have hfm1 : ∀ l : List (ℕ × ℕ × ℤ × ℕ × ℤ),
        (l.flatMap fun pr => [pr.2.2.1.natAbs, pr.2.2.2.2.natAbs]).sum =
        (l.map fun pr => pr.2.2.1.natAbs + pr.2.2.2.2.natAbs).sum := fun l => by
      induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    have hfm2 : ∀ l : List (ℕ × ℕ × ℤ × ℕ × ℤ),
        ((l.flatMap fun pr => [pr.2.2.1.natAbs, pr.2.2.2.2.natAbs]).map fun x => x * x).sum =
        (l.map fun pr => pr.2.2.1.natAbs * pr.2.2.1.natAbs + pr.2.2.2.2.natAbs * pr.2.2.2.2.natAbs).sum := fun l => by
      induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    rw [hfm1, hfm2] at hsq
    have hle : (pairs.map fun pr => pr.2.2.1.natAbs * pr.2.2.1.natAbs + pr.2.2.2.2.natAbs * pr.2.2.2.2.natAbs).sum ≤ W * W :=
      le_trans hsq (Nat.mul_le_mul (by omega) (by omega))
    have hcast : ∑ k : Fin M, (|((pairs[k.val]'k.isLt).2.2.1 : ℝ)| ^ 2 + |((pairs[k.val]'k.isLt).2.2.2.2 : ℝ)| ^ 2) =
        (((pairs.map fun pr => pr.2.2.1.natAbs * pr.2.2.1.natAbs + pr.2.2.2.2.natAbs * pr.2.2.2.2.natAbs).sum : ℕ) : ℝ) := by
      rw [← List.sum_ofFn]; push_cast; congr 1; apply List.ext_getElem (by simp [M]); intro i hi _
      simp only [List.getElem_ofFn, List.getElem_map, Nat.cast_add, Nat.cast_mul, sq, hnatAbs_cast]
    rw [hcast]; have hR : (((pairs.map fun pr => pr.2.2.1.natAbs * pr.2.2.1.natAbs + pr.2.2.2.2.natAbs * pr.2.2.2.2.natAbs).sum : ℕ) : ℝ) ≤ (W : ℝ) * (W : ℝ) := by exact_mod_cast hle
    linarith [sq (W : ℝ)]
  have hpairs_prod_le : ∑ k : Fin M, (|((pairs[k.val]'k.isLt).2.2.1 : ℝ)| * |((pairs[k.val]'k.isLt).2.2.2.2 : ℝ)|) ≤ (W : ℝ) ^ 2 := by
    have hterm : ∀ k : Fin M, |((pairs[k.val]'k.isLt).2.2.1 : ℝ)| * |((pairs[k.val]'k.isLt).2.2.2.2 : ℝ)| ≤
        |((pairs[k.val]'k.isLt).2.2.1 : ℝ)| ^ 2 + |((pairs[k.val]'k.isLt).2.2.2.2 : ℝ)| ^ 2 := fun k => by
      nlinarith [sq_nonneg (|((pairs[k.val]'k.isLt).2.2.1 : ℝ)| - |((pairs[k.val]'k.isLt).2.2.2.2 : ℝ)|)]
    exact le_trans (Finset.sum_le_sum fun k _ => hterm k) hpairs_sq_le
  have hcsR : |(G.constShift : ℝ)| ≤ (W : ℝ) := by
    rw [← hnatAbs_cast]; exact_mod_cast (show G.constShift.natAbs ≤ W by dsimp only [W, dimerW]; omega)
  have hWR : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
  have hMR : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hW2 : (W : ℝ) ≤ (W : ℝ) ^ 2 := by nlinarith
  have h1W2 : (1 : ℝ) ≤ (W : ℝ) ^ 2 := by nlinarith
  have hfm_gen : ∀ (l : List (Fin M)) (f : Fin M → List ℝ), (l.flatMap f).sum = (l.map fun k => (f k).sum).sum := fun l f => by
    induction l with | nil => simp | cons k tl ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
  have hVm_le : (parallelDimerVmHam gs).totNorm ≤ 100 * ((M + 1 : ℕ) : ℝ) * (W : ℝ) ^ 2 := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerVmHam
    rw [abs_zero, zero_add, List.map_flatMap, hfm_gen]
    have hvm_k : ∀ k : Fin M, (((gs k).vmEdges k).map fun e => 3 * |e.w|).sum =
        6 * (|((pairs[k.val]'k.isLt).2.2.1 : ℝ)| + |((pairs[k.val]'k.isLt).2.2.2.2 : ℝ)|) + 6 := fun k => by
      simp only [gs, forkGadgets, DimerGadget.vmEdges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Int.cast_mul, Int.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    have hmap_eq : ((List.finRange M).map fun k => (((gs k).vmEdges k).map fun e => 3 * |e.w|).sum) =
        List.ofFn fun k : Fin M => 6 * (|((pairs[k.val]'k.isLt).2.2.1 : ℝ)| + |((pairs[k.val]'k.isLt).2.2.2.2 : ℝ)|) + 6 := by
      apply List.ext_getElem (by simp only [List.length_map, List.length_finRange, List.length_ofFn])
      intro i hi _
      have hiM : i < M := by simpa only [List.length_map, List.length_finRange] using hi
      rw [List.getElem_map, List.getElem_finRange, List.getElem_ofFn]; exact hvm_k ⟨i, hiM⟩
    rw [hmap_eq, List.sum_ofFn, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast; nlinarith
  have hkeep_norm : ∀ (n' : ℕ) (g : SignedHeisEdge G.N → SignedHeisEdge n'), (∀ e, (g e).w = e.w) →
      ((H_keep.edges.map g).map fun e => 3 * |e.w|).sum = 12 * (keep.map fun e => |(e.2.2 : ℝ)|).sum := fun n' g hg => by
    unfold H_keep forkKeepHam; dsimp only; rw [List.map_map, List.map_map, ← List.sum_map_mul_left]
    congr 1; apply List.ext_getElem (by simp [keep]); intro i hi _
    simp only [List.getElem_map, List.getElem_attach, Function.comp_apply, hg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring
  have hVe_le : (parallelDimerVeHam H_keep gs).totNorm ≤ 100 * ((M + 1 : ℕ) : ℝ) * (W : ℝ) ^ 2 := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerVeHam
    dsimp only; rw [List.map_append, List.map_append, List.sum_append, hkeep_norm _ SignedHeisEdge.liftOrig (fun _ => rfl),
      List.map_flatMap, List.map_flatMap, hfm_gen]
    have hve_k : ∀ k : Fin M, (((gs k).veEdges.map (SignedHeisEdge.liftOrig (M := M))).map fun e => 3 * |e.w|).sum =
        12 * (|((pairs[k.val]'k.isLt).2.2.1 : ℝ)| * |((pairs[k.val]'k.isLt).2.2.2.2 : ℝ)|) := fun k => by
      simp only [gs, forkGadgets, DimerGadget.veEdges, SignedHeisEdge.liftOrig, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, Int.cast_mul, Int.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    have hve_map : ((List.finRange M).map fun k => (((gs k).veEdges.map (SignedHeisEdge.liftOrig (M := M))).map fun e => 3 * |e.w|).sum) =
        List.ofFn fun k : Fin M => 12 * (|((pairs[k.val]'k.isLt).2.2.1 : ℝ)| * |((pairs[k.val]'k.isLt).2.2.2.2 : ℝ)|) := by
      apply List.ext_getElem (by simp only [List.length_map, List.length_finRange, List.length_ofFn])
      intro i hi _
      have hiM : i < M := by simpa only [List.length_map, List.length_finRange] using hi
      rw [List.getElem_map, List.getElem_finRange, List.getElem_ofFn]; exact hve_k ⟨i, hiM⟩
    rw [hve_map, List.sum_ofFn, ← Finset.mul_sum]
    have hself_eq : ∑ k : Fin M, (gs k).selfShift =
        6 * ∑ k : Fin M, (|((pairs[k.val]'k.isLt).2.2.1 : ℝ)| ^ 2 + |((pairs[k.val]'k.isLt).2.2.2.2 : ℝ)| ^ 2) + (M : ℝ) * 6 := by
      have h1 : ∀ k : Fin M, (gs k).selfShift = 6 * (|((pairs[k.val]'k.isLt).2.2.1 : ℝ)| ^ 2 + |((pairs[k.val]'k.isLt).2.2.2.2 : ℝ)| ^ 2) + 6 := fun k => by
        simp only [gs, forkGadgets, DimerGadget.selfShift, Int.cast_mul, Int.cast_ofNat, sq_abs]; ring
      simp_rw [h1]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hself_nn : 0 ≤ ∑ k : Fin M, (gs k).selfShift := by
      rw [hself_eq]; have : 0 ≤ ∑ k : Fin M, (|((pairs[k.val]'k.isLt).2.2.1 : ℝ)| ^ 2 + |((pairs[k.val]'k.isLt).2.2.2.2 : ℝ)| ^ 2) :=
        Finset.sum_nonneg fun k _ => by positivity
      linarith
    have hHconst : H_keep.const = 4 * (G.constShift : ℝ) := rfl
    rw [hHconst]
    have habs : |4 * (G.constShift : ℝ) + ∑ k : Fin M, (gs k).selfShift| ≤
        4 * |(G.constShift : ℝ)| + (6 * ∑ k : Fin M, (|((pairs[k.val]'k.isLt).2.2.1 : ℝ)| ^ 2 + |((pairs[k.val]'k.isLt).2.2.2.2 : ℝ)| ^ 2) + (M : ℝ) * 6) := by
      have h := abs_add_le (4 * (G.constShift : ℝ)) (∑ k : Fin M, (gs k).selfShift)
      rw [abs_of_nonneg hself_nn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
      linarith [hself_eq]
    push_cast; nlinarith
  have hTgt_le : (parallelDimerTargetHam H_keep gs).totNorm ≤ 100 * ((M + 1 : ℕ) : ℝ) * (W : ℝ) ^ 2 := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerTargetHam
    dsimp only; rw [List.map_append, List.sum_append, List.map_flatMap, hfm_gen]
    have hkn : (H_keep.edges.map fun e => 3 * |e.w|).sum = 12 * (keep.map fun e => |(e.2.2 : ℝ)|).sum := by
      simpa [List.map_id] using hkeep_norm G.N id (fun _ => rfl)
    have htgt_k : ∀ k : Fin M, ((gs k).targetEdges.map fun e => 3 * |e.w|).sum =
        12 * (|((pairs[k.val]'k.isLt).2.2.1 : ℝ)| + |((pairs[k.val]'k.isLt).2.2.2.2 : ℝ)|) := fun k => by
      simp only [gs, forkGadgets, DimerGadget.targetEdges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Int.cast_mul, Int.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    have htgt_map : ((List.finRange M).map fun k => ((gs k).targetEdges.map fun e => 3 * |e.w|).sum) =
        List.ofFn fun k : Fin M => 12 * (|((pairs[k.val]'k.isLt).2.2.1 : ℝ)| + |((pairs[k.val]'k.isLt).2.2.2.2 : ℝ)|) := by
      apply List.ext_getElem (by simp only [List.length_map, List.length_finRange, List.length_ofFn])
      intro i hi _
      have hiM : i < M := by simpa only [List.length_map, List.length_finRange] using hi
      rw [List.getElem_map, List.getElem_finRange, List.getElem_ofFn]; exact htgt_k ⟨i, hiM⟩
    have hHconst : H_keep.const = 4 * (G.constShift : ℝ) := rfl
    rw [hHconst, hkn, htgt_map, List.sum_ofFn, ← Finset.mul_sum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    push_cast; nlinarith
  have h1 := max_le (max_le hVm_le hVe_le) hTgt_le
  push_cast at h1 ⊢; nlinarith [sq (W : ℝ)]

lemma forkStepStruct_spectral {R : ℕ} (G : StarGridInt) (hinv : G.StarInv R)
    (hgap : G.alpha + 4 ≤ G.beta)
    (hwf_g' : (forkStepStruct G).toGridHeisInt.WellFormed) :
    let G' := forkStepStruct G
    (groundEnergy (G.toGridHeisInt.toSignedHeisHam hinv.1.1).toMatrix ≤ (G.alpha : ℝ) →
      groundEnergy (G'.toGridHeisInt.toSignedHeisHam hwf_g').toMatrix ≤ (G'.alpha : ℝ)) ∧
    ((G.beta : ℝ) ≤ groundEnergy (G.toGridHeisInt.toSignedHeisHam hinv.1.1).toMatrix →
      (G'.beta : ℝ) ≤ groundEnergy (G'.toGridHeisInt.toSignedHeisHam hwf_g').toMatrix) := by
  intro G'
  have hwf := hinv.1.1
  have hE_wf : ∀ e ∈ G.edges, e.1 < e.2.1 ∧ e.2.1 < G.N ∧ e.2.2 ≠ 0 := hwf.2.2.1
  set keep := (forkPairScan G.nHub G.edges).1
  set pairs := (forkPairScan G.nHub G.edges).2
  set M := pairs.length
  set W := dimerW G.constShift G.edges
  set s0 := dimerS0 M W
  obtain ⟨hperm, _, hpairs_valid, _, _⟩ := forkPairScan_starInv hinv
  have hkeep_sub : ∀ e ∈ keep, e ∈ G.edges := fun e he => hperm.subset (List.mem_append_left _ he)
  let H_keep := forkKeepHam G hinv
  let gs := forkGadgets G hinv
  have hbdl := parallel_dimer_bdl_simulation_of_le H_keep gs (forkStepStruct_totNorms G hinv) (dimerS0_ge_bound M W).2.2
  -- Show `(parallelDimerTargetHam H_keep gs).toMatrix = (4 : ℂ) • (G.toGridHeisInt.toSignedHeisHam hwf).toMatrix`
  have htgt_mat : (parallelDimerTargetHam H_keep gs).toMatrix = (4 : ℂ) • (G.toGridHeisInt.toSignedHeisHam hwf).toMatrix := by
    have h4 := (signedHeisHam_smul4_groundEnergy (G.toGridHeisInt.toSignedHeisHam hwf)).1
    rw [← h4]
    unfold parallelDimerTargetHam H_keep forkKeepHam SignedHeisHam.toMatrix
    dsimp only; congr 1
    change edgeListMat (_ ++ _) = edgeListMat _
    rw [edgeListMat_append, edgeListMat_flatMap_finRange]
    let termN : (ℕ × ℕ × ℤ) → Matrix (Fin (2 ^ G.N)) (Fin (2 ^ G.N)) ℂ :=
      fun e => if h : e.1 < G.N ∧ e.2.1 < G.N then ((4 * (e.2.2 : ℝ) : ℝ) : ℂ) • heisenberg G.N ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ else 0
    have hkeep_mat : edgeListMat (forkKeepHam G hinv).edges = (keep.map termN).sum := by
      unfold forkKeepHam edgeListMat; dsimp only; rw [List.map_map]; congr 1; apply List.ext_getElem (by simp [keep]); intro i hi _
      have hi' : i < keep.length := by simpa [keep] using hi
      have h0 := hE_wf (keep[i]'hi') (hkeep_sub _ (List.getElem_mem hi'))
      simp only [List.getElem_map, List.getElem_attach, Function.comp_apply, termN]
      rw [dif_pos ⟨by clear * - h0; omega, h0.2.1⟩]
    have hpair_mat : ∑ k : Fin M, edgeListMat (gs k).targetEdges =
        ((pairs.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)]).map termN).sum := by
      have hfm : ∀ l : List (ℕ × ℕ × ℤ × ℕ × ℤ),
          ((l.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)]).map termN).sum =
          (l.map fun pr => termN (pr.1, pr.2.1, pr.2.2.1) + termN (pr.1, pr.2.2.2.1, pr.2.2.2.2)).sum := fun l => by
        induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih, add_assoc]
      rw [hfm, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [M]); intro k hk _
      have hkM : k < M := by simpa using hk
      have hv := hpairs_valid (pairs[k]'hkM) (List.getElem_mem hkM)
      simp only [List.getElem_ofFn, List.getElem_map, gs, forkGadgets, DimerGadget.targetEdges, edgeListMat,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, termN]
      rw [dif_pos ⟨by clear * - hv; omega, by clear * - hv; omega⟩, dif_pos ⟨by clear * - hv; omega, hv.2.2.2.2.2.1⟩]
      rw [heisenberg_symm (u := ⟨(pairs[k]'hkM).2.1, by clear * - hv; omega⟩) (v := ⟨(pairs[k]'hkM).1, by clear * - hv; omega⟩)
            (Fin.ne_of_gt (show (⟨(pairs[k]'hkM).1, by clear * - hv; omega⟩ : Fin G.N) < ⟨(pairs[k]'hkM).2.1, by clear * - hv; omega⟩ from by simp only [Fin.lt_def]; clear * - hv; omega)),
          heisenberg_symm (u := ⟨(pairs[k]'hkM).2.2.2.1, hv.2.2.2.2.2.1⟩) (v := ⟨(pairs[k]'hkM).1, by clear * - hv; omega⟩)
            (Fin.ne_of_gt (show (⟨(pairs[k]'hkM).1, by clear * - hv; omega⟩ : Fin G.N) < ⟨(pairs[k]'hkM).2.2.2.1, hv.2.2.2.2.2.1⟩ from by simp only [Fin.lt_def]; clear * - hv; omega))]
      exact congrArg₂ (· + ·) (congrArg (· • _) (by push_cast; ring)) (congrArg (· • _) (by push_cast; ring))
    have hG_mat : edgeListMat ((G.toGridHeisInt.toSignedHeisHam hwf).edges.map fun e => { e with w := 4 * e.w }) =
        (G.edges.map termN).sum := by
      unfold GridHeisInt.toSignedHeisHam edgeListMat; rw [List.map_map, List.map_map]; congr 1
      apply List.ext_getElem (by simp [StarGridInt.toGridHeisInt]); intro i hi _
      have hi' : i < G.edges.length := by simpa [StarGridInt.toGridHeisInt] using hi
      have h0 := hE_wf (G.edges[i]'hi') (List.getElem_mem hi')
      simp only [List.getElem_map, List.getElem_attach, Function.comp_apply, termN]
      rw [dif_pos ⟨by clear * - h0; omega, h0.2.1⟩]; rfl
    change edgeListMat (forkKeepHam G hinv).edges + _ = _
    rw [hkeep_mat, hpair_mat, hG_mat, ← List.sum_append, ← List.map_append]
    exact (hperm.map termN).sum_eq
  -- Show `(G'.toGridHeisInt.toSignedHeisHam hwf_g').toMatrix = (parallelDimerSimHam H_keep gs (((2 * s0 : ℕ) : ℝ) ^ 2)).toMatrix`
  have hsim_mat : (G'.toGridHeisInt.toSignedHeisHam hwf_g').toMatrix =
      (parallelDimerSimHam H_keep gs (((2 * s0 : ℕ) : ℝ) ^ 2)).toMatrix := by
    have hconst_eq : (G'.constShift : ℝ) =
        (((2 * s0 : ℕ) : ℝ) ^ 2) * (dimerH0Ham G.N M).const + (parallelDimerVeHam H_keep gs).const := by
      dsimp only [G', forkStepStruct, dimerH0Ham, parallelDimerVeHam, H_keep, forkKeepHam]
      have hself : (((pairs.map fun pr => (6 * (pr.2.2.1 * pr.2.2.1 + pr.2.2.2.2 * pr.2.2.2.2 + 1) : ℤ)).sum : ℤ) : ℝ) =
          ∑ k : Fin M, (gs k).selfShift := by
        rw [← List.sum_ofFn]; push_cast; rw [List.map_map]; congr 1
        apply List.ext_getElem (by simp [M]); intro i hi _
        simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply, gs, forkGadgets, DimerGadget.selfShift]
        push_cast; ring
      change ((4 * G.constShift + ((6 * M * s0 * s0 : ℕ) : ℤ) +
        (pairs.map fun pr => (6 * (pr.2.2.1 * pr.2.2.1 + pr.2.2.2.2 * pr.2.2.2.2 + 1) : ℤ)).sum : ℤ) : ℝ) = _
      rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_natCast, hself]
      push_cast; ring
    have hsqrt_eq : Real.sqrt (((2 * s0 : ℕ) : ℝ) ^ 2) = ((2 * s0 : ℕ) : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
    have hedge_eq : edgeListMat (G'.toGridHeisInt.toSignedHeisHam hwf_g').edges =
        edgeListMat (parallelDimerSimHam H_keep gs (((2 * s0 : ℕ) : ℝ) ^ 2)).edges := by
      let termM : (ℕ × ℕ × ℤ) → Matrix (Fin (2 ^ (G.N + 2 * M))) (Fin (2 ^ (G.N + 2 * M))) ℂ :=
        fun e => if h : e.1 < G.N + 2 * M ∧ e.2.1 < G.N + 2 * M then
          ((e.2.2 : ℝ) : ℂ) • heisenberg (G.N + 2 * M) ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ else 0
      rw [edgeListMat_gridHeisInt G'.toGridHeisInt hwf_g']
      have hG'_split : (G'.toGridHeisInt.edges.map termM).sum =
          ((keep.map fun e => (e.1, e.2.1, 4 * e.2.2)).map termM).sum +
          ∑ k : Fin M, (
            ((((4 * (pairs[k.val]'k.isLt).2.2.1 * (pairs[k.val]'k.isLt).2.2.2.2 : ℤ) : ℝ) : ℂ) •
              heisenberg (G.N + 2 * M) ⟨(pairs[k.val]'k.isLt).2.1, by have h := hpairs_valid (pairs[k.val]'k.isLt) (List.getElem_mem k.isLt); clear * - h; omega⟩
                                       ⟨(pairs[k.val]'k.isLt).2.2.2.1, by have h := hpairs_valid (pairs[k.val]'k.isLt) (List.getElem_mem k.isLt); clear * - h; omega⟩) +
            (((((4 * s0 : ℕ) : ℤ) * (pairs[k.val]'k.isLt).2.2.1 : ℤ) : ℝ) : ℂ) •
              heisenberg (G.N + 2 * M) ⟨(pairs[k.val]'k.isLt).2.1, by have h := hpairs_valid (pairs[k.val]'k.isLt) (List.getElem_mem k.isLt); clear * - h; omega⟩ (dimerA G.N M k) +
            (((((4 * s0 : ℕ) : ℤ) * (pairs[k.val]'k.isLt).2.2.2.2 : ℤ) : ℝ) : ℂ) •
              heisenberg (G.N + 2 * M) ⟨(pairs[k.val]'k.isLt).2.2.2.1, by have h := hpairs_valid (pairs[k.val]'k.isLt) (List.getElem_mem k.isLt); clear * - h; omega⟩ (dimerA G.N M k) +
            ((((4 * s0 : ℕ) : ℤ) : ℝ) : ℂ) •
              heisenberg (G.N + 2 * M) ⟨(pairs[k.val]'k.isLt).1, by have h := hpairs_valid (pairs[k.val]'k.isLt) (List.getElem_mem k.isLt); clear * - h; omega⟩ (dimerB G.N M k) +
            ((((2 * s0 * s0 : ℕ) : ℤ) : ℝ) : ℂ) •
              heisenberg (G.N + 2 * M) (dimerA G.N M k) (dimerB G.N M k)) := by
        have hed : G'.toGridHeisInt.edges = (keep.map fun e => (e.1, e.2.1, 4 * e.2.2)) ++
            (List.range M).flatMap fun k =>
              let pr := pairs[k]?.getD (0, 0, 0, 0, 0)
              [(pr.2.1, pr.2.2.2.1, 4 * pr.2.2.1 * pr.2.2.2.2),
               (pr.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.1),
               (pr.2.2.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.2.2),
               (pr.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)),
               (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))] := rfl
        rw [hed, List.map_append, List.sum_append]; congr 1
        rw [List.map_flatMap]
        change ((List.range M).flatMap fun k =>
          let pr := pairs[k]?.getD (0, 0, 0, 0, 0)
          [termM (pr.2.1, pr.2.2.2.1, 4 * pr.2.2.1 * pr.2.2.2.2),
           termM (pr.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.1),
           termM (pr.2.2.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.2.2),
           termM (pr.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)),
           termM (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))]).sum = _
        rw [flatMap_five_sum_eq]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hkM := k.isLt
        have hv := hpairs_valid (pairs[k.val]'hkM) (List.getElem_mem hkM)
        have hget : pairs[k.val]?.getD (0, 0, 0, 0, 0) = pairs[k.val]'hkM := by rw [List.getElem?_eq_getElem hkM]; rfl
        dsimp only [termM]; rw [hget]
        rw [dif_pos ⟨by clear * - hv; omega, by clear * - hv; omega⟩, dif_pos ⟨by clear * - hv; omega, by clear * - hkM; omega⟩,
            dif_pos ⟨by clear * - hv; omega, by clear * - hkM; omega⟩, dif_pos ⟨by clear * - hv; omega, by clear * - hkM; omega⟩,
            dif_pos ⟨by clear * - hkM; omega, by clear * - hkM; omega⟩]
        rfl
      dsimp only [parallelDimerSimHam]
      rw [edgeListMat_append, edgeListMat_append]
      have hH0_mat : edgeListMat ((dimerH0Ham G.N M).edges.map fun e => { e with w := (((2 * s0 : ℕ) : ℝ) ^ 2) * e.w }) =
          ∑ k : Fin M, ((((2 * s0 * s0 : ℕ) : ℤ) : ℝ) : ℂ) • heisenberg (G.N + 2 * M) (dimerA G.N M k) (dimerB G.N M k) := by
        dsimp only [dimerH0Ham, edgeListMat]; rw [List.map_map, List.map_map, ← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp); intro i hi _
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_finRange, Function.comp_apply]
        exact congrArg (· • _) (by push_cast; ring)
      have hVm_mat : edgeListMat ((parallelDimerVmHam gs).edges.map fun e => { e with w := Real.sqrt (((2 * s0 : ℕ) : ℝ) ^ 2) * e.w }) =
          ∑ k : Fin M, (
            (((((4 * s0 : ℕ) : ℤ) * (pairs[k.val]'k.isLt).2.2.1 : ℤ) : ℝ) : ℂ) •
              heisenberg (G.N + 2 * M) ⟨(pairs[k.val]'k.isLt).2.1, by have h := hpairs_valid (pairs[k.val]'k.isLt) (List.getElem_mem k.isLt); clear * - h; omega⟩ (dimerA G.N M k) +
            (((((4 * s0 : ℕ) : ℤ) * (pairs[k.val]'k.isLt).2.2.2.2 : ℤ) : ℝ) : ℂ) •
              heisenberg (G.N + 2 * M) ⟨(pairs[k.val]'k.isLt).2.2.2.1, by have h := hpairs_valid (pairs[k.val]'k.isLt) (List.getElem_mem k.isLt); clear * - h; omega⟩ (dimerA G.N M k) +
            ((((4 * s0 : ℕ) : ℤ) : ℝ) : ℂ) •
              heisenberg (G.N + 2 * M) ⟨(pairs[k.val]'k.isLt).1, by have h := hpairs_valid (pairs[k.val]'k.isLt) (List.getElem_mem k.isLt); clear * - h; omega⟩ (dimerB G.N M k)) := by
        dsimp only [parallelDimerVmHam]; rw [List.map_flatMap, edgeListMat_flatMap_finRange]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [gs, forkGadgets, DimerGadget.vmEdges, edgeListMat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hsqrt_eq, origEmb]
        rw [← add_assoc]
        exact congrArg₂ (· + ·)
          (congrArg₂ (· + ·) (congrArg (· • _) (by push_cast; ring)) (congrArg (· • _) (by push_cast; ring)))
          (congrArg (· • _) (by push_cast; ring))
      have hVe_mat : edgeListMat (parallelDimerVeHam H_keep gs).edges =
          ((keep.map fun e => (e.1, e.2.1, 4 * e.2.2)).map termM).sum +
          ∑ k : Fin M, ((((4 * (pairs[k.val]'k.isLt).2.2.1 * (pairs[k.val]'k.isLt).2.2.2.2 : ℤ) : ℝ) : ℂ) •
              heisenberg (G.N + 2 * M) ⟨(pairs[k.val]'k.isLt).2.1, by have h := hpairs_valid (pairs[k.val]'k.isLt) (List.getElem_mem k.isLt); clear * - h; omega⟩
                                       ⟨(pairs[k.val]'k.isLt).2.2.2.1, by have h := hpairs_valid (pairs[k.val]'k.isLt) (List.getElem_mem k.isLt); clear * - h; omega⟩) := by
        unfold parallelDimerVeHam H_keep forkKeepHam; dsimp only
        rw [List.map_append, edgeListMat_append]; congr 1
        · unfold edgeListMat; rw [List.map_map, List.map_map, List.map_map]; congr 1
          apply List.ext_getElem (by simp [keep]); intro i hi _
          have hi' : i < keep.length := by simpa [keep] using hi
          have h0 := hE_wf (keep[i]'hi') (hkeep_sub _ (List.getElem_mem hi'))
          simp only [List.getElem_map, List.getElem_attach, Function.comp_apply, SignedHeisEdge.liftOrig, origEmb, termM]
          rw [dif_pos ⟨by clear * - h0; omega, by clear * - h0; omega⟩]
          exact congrArg (· • _) (by push_cast; ring)
        · rw [List.map_flatMap, edgeListMat_flatMap_finRange]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [gs, forkGadgets, DimerGadget.veEdges, edgeListMat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            SignedHeisEdge.liftOrig, origEmb]
          exact congrArg (· • _) (by push_cast; ring)
      change (G'.toGridHeisInt.edges.map termM).sum = _
      rw [hG'_split, hH0_mat, hVm_mat, hVe_mat]
      simp only [Finset.sum_add_distrib]; abel
    unfold SignedHeisHam.toMatrix
    change ((G'.constShift : ℝ) : ℂ) • 1 + edgeListMat _ = _
    rw [hconst_eq, hedge_eq]; rfl
  rw [← hsim_mat, htgt_mat, (signedHeisHam_smul4_groundEnergy (G.toGridHeisInt.toSignedHeisHam hwf)).1.symm,
      (signedHeisHam_smul4_groundEnergy (G.toGridHeisInt.toSignedHeisHam hwf)).2] at hbdl
  have hgp := gap4_step hgap hbdl
  exact ⟨hgp.2.1, hgp.2.2⟩

lemma forkStepStruct_dimerW {R : ℕ} (G : StarGridInt) (hinv : G.StarInv R) :
    dimerW (forkStepStruct G).constShift (forkStepStruct G).edges ≤
      10 ^ 20 * ((G.edges.length + 1) * dimerW G.constShift G.edges) ^ 20 := by
  set G' := forkStepStruct G
  set keep := (forkPairScan G.nHub G.edges).1
  set pairs := (forkPairScan G.nHub G.edges).2
  set M := pairs.length
  set E := G.edges.length
  set W := dimerW G.constShift G.edges
  set s0 := dimerS0 M W
  have hW1 : 1 ≤ W := by dsimp only [W, dimerW]; omega
  obtain ⟨hperm, hlen_eq, _, _, _⟩ := forkPairScan_starInv hinv
  have hsum_split : (keep.map fun e => e.2.2.natAbs).sum +
      (pairs.map fun pr => pr.2.2.1.natAbs + pr.2.2.2.2.natAbs).sum =
      (G.edges.map fun e => e.2.2.natAbs).sum := by
    have h1 := (hperm.map (fun e : ℕ × ℕ × ℤ => e.2.2.natAbs)).sum_eq
    rw [List.map_append, List.sum_append, List.map_flatMap] at h1
    have hfm : ∀ l : List (ℕ × ℕ × ℤ × ℕ × ℤ),
        (l.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)].map fun e => e.2.2.natAbs).sum =
        (l.map fun pr => pr.2.2.1.natAbs + pr.2.2.2.2.natAbs).sum := fun l => by
      induction l with | nil => simp | cons _ tl ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]; simp
    rwa [hfm] at h1
  have hsum_all_le : (G.edges.map fun e => e.2.2.natAbs).sum ≤ W := by dsimp only [W, dimerW]; omega
  have hcs_le : G.constShift.natAbs ≤ W := by dsimp only [W, dimerW]; omega
  have hsq_pairs : (pairs.map fun pr => pr.2.2.1.natAbs * pr.2.2.1.natAbs + pr.2.2.2.2.natAbs * pr.2.2.2.2.natAbs).sum ≤ W * W := by
    have hsq := list_sum_sq_le_sq_sum (pairs.flatMap fun pr => [pr.2.2.1.natAbs, pr.2.2.2.2.natAbs])
    have hfm1 : ∀ l : List (ℕ × ℕ × ℤ × ℕ × ℤ), (l.flatMap fun pr => [pr.2.2.1.natAbs, pr.2.2.2.2.natAbs]).sum =
        (l.map fun pr => pr.2.2.1.natAbs + pr.2.2.2.2.natAbs).sum := fun l => by
      induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    have hfm2 : ∀ l : List (ℕ × ℕ × ℤ × ℕ × ℤ), ((l.flatMap fun pr => [pr.2.2.1.natAbs, pr.2.2.2.2.natAbs]).map fun x => x * x).sum =
        (l.map fun pr => pr.2.2.1.natAbs * pr.2.2.1.natAbs + pr.2.2.2.2.natAbs * pr.2.2.2.2.natAbs).sum := fun l => by
      induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    rw [hfm1, hfm2] at hsq
    exact le_trans hsq (Nat.mul_le_mul (by omega) (by omega))
  have hprod_pairs : (pairs.map fun pr => pr.2.2.1.natAbs * pr.2.2.2.2.natAbs).sum ≤ W * W := by
    have hle : ∀ l : List (ℕ × ℕ × ℤ × ℕ × ℤ),
        (l.map fun pr => pr.2.2.1.natAbs * pr.2.2.2.2.natAbs).sum ≤
        (l.map fun pr => pr.2.2.1.natAbs * pr.2.2.1.natAbs + pr.2.2.2.2.natAbs * pr.2.2.2.2.natAbs).sum := fun l => by
      induction l with | nil => simp | cons pr tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : pr.2.2.1.natAbs * pr.2.2.2.2.natAbs ≤ pr.2.2.1.natAbs * pr.2.2.1.natAbs + pr.2.2.2.2.natAbs * pr.2.2.2.2.natAbs := by
          by_cases h : pr.2.2.1.natAbs ≤ pr.2.2.2.2.natAbs
          · exact le_trans (Nat.mul_le_mul_right _ h) (Nat.le_add_left _ _)
          · exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
        omega
    exact le_trans (hle pairs) hsq_pairs
  have hself_le : ((pairs.map fun pr => (6 * (pr.2.2.1 * pr.2.2.1 + pr.2.2.2.2 * pr.2.2.2.2 + 1) : ℤ)).sum).natAbs ≤
      6 * (W * W) + 6 * M := by
    have hgen : ∀ l : List (ℕ × ℕ × ℤ × ℕ × ℤ),
        ((l.map fun pr => (6 * (pr.2.2.1 * pr.2.2.1 + pr.2.2.2.2 * pr.2.2.2.2 + 1) : ℤ)).sum).natAbs ≤
        6 * (l.map fun pr => pr.2.2.1.natAbs * pr.2.2.1.natAbs + pr.2.2.2.2.natAbs * pr.2.2.2.2.natAbs).sum + 6 * l.length := fun l => by
      induction l with | nil => simp | cons pr tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := Int.natAbs_add_le (6 * (pr.2.2.1 * pr.2.2.1 + pr.2.2.2.2 * pr.2.2.2.2 + 1))
          (tl.map fun pr => (6 * (pr.2.2.1 * pr.2.2.1 + pr.2.2.2.2 * pr.2.2.2.2 + 1) : ℤ)).sum
        have h2 : (6 * (pr.2.2.1 * pr.2.2.1 + pr.2.2.2.2 * pr.2.2.2.2 + 1) : ℤ).natAbs =
            6 * (pr.2.2.1.natAbs * pr.2.2.1.natAbs + pr.2.2.2.2.natAbs * pr.2.2.2.2.natAbs) + 6 := by
          have hcast : ((6 * (pr.2.2.1.natAbs * pr.2.2.1.natAbs + pr.2.2.2.2.natAbs * pr.2.2.2.2.natAbs) + 6 : ℕ) : ℤ) =
              6 * (pr.2.2.1 * pr.2.2.1 + pr.2.2.2.2 * pr.2.2.2.2 + 1) := by
            push_cast; rw [← sq, ← sq, sq_abs, sq_abs, sq, sq]; ring
          rw [← hcast, Int.natAbs_natCast]
        clear * - h1 h2 ih; omega
    have h1 := hgen pairs; clear * - h1 hsq_pairs; omega
  have hcs'_le : G'.constShift.natAbs ≤ 4 * W + 6 * M * s0 * s0 + 6 * (W * W) + 6 * M := by
    have hcs_eq : G'.constShift = 4 * G.constShift + ((6 * M * s0 * s0 : ℕ) : ℤ) +
        (pairs.map fun pr => (6 * (pr.2.2.1 * pr.2.2.1 + pr.2.2.2.2 * pr.2.2.2.2 + 1) : ℤ)).sum := rfl
    rw [hcs_eq]
    have h1 := Int.natAbs_add_le (4 * G.constShift + ((6 * M * s0 * s0 : ℕ) : ℤ))
      (pairs.map fun pr => (6 * (pr.2.2.1 * pr.2.2.1 + pr.2.2.2.2 * pr.2.2.2.2 + 1) : ℤ)).sum
    have h2 := Int.natAbs_add_le (4 * G.constShift) ((6 * M * s0 * s0 : ℕ) : ℤ)
    rw [Int.natAbs_mul, show (4 : ℤ).natAbs = 4 from rfl, Int.natAbs_natCast] at h2
    clear * - h1 h2 hcs_le hself_le; omega
  have hedge'_le : (G'.edges.map fun e => e.2.2.natAbs).sum ≤ 4 * W + 4 * (W * W) + 4 * (s0 * W) + 4 * (s0 * M) + 2 * M * s0 * s0 := by
    dsimp only [G', forkStepStruct]; rw [List.map_append, List.sum_append, List.map_map]
    have hkeep_s : (keep.map ((fun e : ℕ × ℕ × ℤ => e.2.2.natAbs) ∘ fun e => (e.1, e.2.1, 4 * e.2.2))).sum =
        4 * (keep.map fun e => e.2.2.natAbs).sum := by
      rw [← List.sum_map_mul_left]; congr 1; apply List.ext_getElem (by simp); intro i hi _
      simp only [List.getElem_map, Function.comp_apply, Int.natAbs_mul, show (4 : ℤ).natAbs = 4 from rfl]
    have hfork_s : ∀ l : List ℕ,
        ((l.flatMap fun k =>
          let pr := pairs[k]?.getD (0, 0, 0, 0, 0)
          [(pr.2.1, pr.2.2.2.1, 4 * pr.2.2.1 * pr.2.2.2.2),
           (pr.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.1),
           (pr.2.2.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.2.2),
           (pr.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)),
           (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))]).map fun e => e.2.2.natAbs).sum =
        4 * (l.map fun k => (pairs[k]?.getD (0, 0, 0, 0, 0)).2.2.1.natAbs * (pairs[k]?.getD (0, 0, 0, 0, 0)).2.2.2.2.natAbs).sum +
        4 * s0 * (l.map fun k => (pairs[k]?.getD (0, 0, 0, 0, 0)).2.2.1.natAbs + (pairs[k]?.getD (0, 0, 0, 0, 0)).2.2.2.2.natAbs).sum +
        4 * s0 * l.length + 2 * l.length * s0 * s0 := fun l => by
      induction l with | nil => simp | cons k tl ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, List.length_cons, ih, Int.natAbs_mul, Int.natAbs_natCast,
          show (4 : ℤ).natAbs = 4 from rfl]; ring
    rw [hkeep_s, hfork_s, List.length_range]
    have hmap1 : ((List.range M).map fun k => (pairs[k]?.getD (0, 0, 0, 0, 0)).2.2.1.natAbs * (pairs[k]?.getD (0, 0, 0, 0, 0)).2.2.2.2.natAbs).sum =
        (pairs.map fun pr => pr.2.2.1.natAbs * pr.2.2.2.2.natAbs).sum := by
      congr 1; apply List.ext_getElem (by simp [M]); intro k hk _; simp [List.getElem?_eq_getElem (by simpa using hk)]
    have hmap2 : ((List.range M).map fun k => (pairs[k]?.getD (0, 0, 0, 0, 0)).2.2.1.natAbs + (pairs[k]?.getD (0, 0, 0, 0, 0)).2.2.2.2.natAbs).sum =
        (pairs.map fun pr => pr.2.2.1.natAbs + pr.2.2.2.2.natAbs).sum := by
      congr 1; apply List.ext_getElem (by simp [M]); intro k hk _; simp [List.getElem?_eq_getElem (by simpa using hk)]
    rw [hmap1, hmap2]
    have hm1 := Nat.mul_le_mul_left (4 * s0) (show (pairs.map fun pr => pr.2.2.1.natAbs + pr.2.2.2.2.natAbs).sum ≤ W by omega)
    have hm2 := Nat.mul_le_mul_left 4 (show (keep.map fun e => e.2.2.natAbs).sum ≤ W by omega)
    have hm3 := Nat.mul_le_mul_left 4 hprod_pairs
    have ha1 : 4 * s0 * W = 4 * (s0 * W) := by ring
    have ha2 : 4 * s0 * M = 4 * (s0 * M) := by ring
    rw [ha1] at hm1
    rw [ha2]
    dsimp only [M, pairs] at *; clear * - hm1 hm2 hm3; omega
  set U := (E + 1) * W
  have hM_le_E : M ≤ E := by dsimp only [M, E, pairs] at *; clear * - hlen_eq; omega
  have hU1 : 1 ≤ U := Nat.mul_pos (Nat.succ_pos E) hW1
  have hW_U : W ≤ U := Nat.le_mul_of_pos_left W (Nat.succ_pos E)
  have hM_U : M ≤ U := le_trans (by clear * - hM_le_E; omega) (Nat.le_mul_of_pos_right _ hW1)
  have hΛ_le : 100 * (M + 1) * W * W + 1 ≤ 101 * U ^ 2 := by
    have h1 : (M + 1) * W * W ≤ U ^ 2 := by
      calc (M + 1) * W * W ≤ (E + 1) * W * W := Nat.mul_le_mul_right W (Nat.mul_le_mul_right W (by clear * - hM_le_E; omega))
        _ = U * W := rfl
        _ ≤ U * U := Nat.mul_le_mul_left U hW_U
        _ = U ^ 2 := (sq U).symm
    have h100 : 100 * (M + 1) * W * W = 100 * ((M + 1) * W * W) := by ring
    have h2 : 1 ≤ U ^ 2 := one_le_pow₀ hU1
    clear * - h1 h100 h2; omega
  have hs0_le' : s0 ≤ 10 ^ 9 * U ^ 6 := by
    have hpow := Nat.pow_le_pow_left hΛ_le 3
    rw [show (100 * (M + 1) * W * W + 1) ^ 3 = (100 * (M + 1) * W * W + 1) * (100 * (M + 1) * W * W + 1) * (100 * (M + 1) * W * W + 1) by ring] at hpow
    have hmul := Nat.mul_le_mul_left 400 hpow
    have hassoc : 400 * ((100 * (M + 1) * W * W + 1) * (100 * (M + 1) * W * W + 1) * (100 * (M + 1) * W * W + 1)) = s0 := by dsimp only [s0, dimerS0]; ring
    have h1 : 400 * (101 * U ^ 2) ^ 3 = 412120400 * U ^ 6 := by ring
    have h2 : 412120400 * U ^ 6 ≤ 10 ^ 9 * U ^ 6 := Nat.mul_le_mul_right _ (by decide)
    clear * - hmul hassoc h1 h2; omega
  have hs02_le : s0 * s0 ≤ 10 ^ 18 * U ^ 12 := by
    have h1 := Nat.mul_le_mul hs0_le' hs0_le'
    have h2 : (10 ^ 9 * U ^ 6) * (10 ^ 9 * U ^ 6) = 10 ^ 18 * U ^ 12 := by ring
    clear * - h1 h2; omega
  have hU_pow : ∀ {a b : ℕ}, a ≤ b → U ^ a ≤ U ^ b := fun h => Nat.pow_le_pow_right hU1 h
  have hW'_raw : dimerW G'.constShift G'.edges ≤ 1 + 8 * W + 10 * (W * W) + 6 * M + 4 * (s0 * W) + 4 * (s0 * M) + 8 * M * s0 * s0 := by
    have hassoc1 : 6 * M * s0 * s0 + 2 * M * s0 * s0 = 8 * M * s0 * s0 := by ring
    dsimp only [dimerW]; clear * - hcs'_le hedge'_le hassoc1; omega
  have ht1 : 1 + 8 * W + 10 * (W * W) + 6 * M ≤ 25 * U ^ 20 := by
    have h1 : 1 ≤ U ^ 20 := one_le_pow₀ hU1
    have h2 : W ≤ U ^ 20 := le_trans hW_U (by simpa using hU_pow (a := 1) (b := 20) (by decide))
    have h3 : W * W ≤ U ^ 20 := le_trans (Nat.mul_le_mul hW_U hW_U) (by rw [← sq]; exact hU_pow (by decide))
    have h4 : M ≤ U ^ 20 := le_trans hM_U (by simpa using hU_pow (a := 1) (b := 20) (by decide))
    clear * - h1 h2 h3 h4; omega
  have ht2 : 4 * (s0 * W) + 4 * (s0 * M) ≤ 8 * 10 ^ 9 * U ^ 20 := by
    have h1 : s0 * W ≤ 10 ^ 9 * U ^ 7 := by
      have := Nat.mul_le_mul hs0_le' hW_U; rw [show 10 ^ 9 * U ^ 6 * U = 10 ^ 9 * U ^ 7 by ring] at this; exact this
    have h2 : s0 * M ≤ 10 ^ 9 * U ^ 7 := by
      have := Nat.mul_le_mul hs0_le' hM_U; rw [show 10 ^ 9 * U ^ 6 * U = 10 ^ 9 * U ^ 7 by ring] at this; exact this
    have h7' : 10 ^ 9 * U ^ 7 ≤ 10 ^ 9 * U ^ 20 := Nat.mul_le_mul_left _ (hU_pow (by decide))
    clear * - h1 h2 h7'; omega
  have ht3 : 8 * M * s0 * s0 ≤ 8 * 10 ^ 18 * U ^ 20 := by
    have h1 : M * (s0 * s0) ≤ U * (10 ^ 18 * U ^ 12) := Nat.mul_le_mul hM_U hs02_le
    have h2 : U * (10 ^ 18 * U ^ 12) = 10 ^ 18 * U ^ 13 := by ring
    have h3 : 10 ^ 18 * U ^ 13 ≤ 10 ^ 18 * U ^ 20 := Nat.mul_le_mul_left _ (hU_pow (by decide))
    have h4 : 8 * M * s0 * s0 = 8 * (M * (s0 * s0)) := by ring
    clear * - h1 h2 h3 h4; omega
  have hcoeff : 25 + 8 * 10 ^ 9 + 8 * 10 ^ 18 ≤ 10 ^ 20 := by decide
  have htot : 25 * U ^ 20 + 8 * 10 ^ 9 * U ^ 20 + 8 * 10 ^ 18 * U ^ 20 ≤ 10 ^ 20 * U ^ 20 := by
    rw [← add_mul, ← add_mul]; exact Nat.mul_le_mul_right _ hcoeff
  clear * - hW'_raw ht1 ht2 ht3 htot; omega

lemma forkStepStruct_wf_rad {R : ℕ} (G : StarGridInt) (hinv : G.StarInv R) :
    let G' := forkStepStruct G
    ∃ hwf' : G'.WellFormed,
      (∀ e (he : e ∈ G'.edges),
        |(G'.sites[e.1]'(by have h0 : e.1 < e.2.1 ∧ e.2.1 < G'.N ∧ e.2.2 ≠ 0 := hwf'.1.2.2.1 e he; have hs : G'.sites.length = G'.N := hwf'.1.1; clear * - h0 hs; omega)).1 -
          (G'.sites[e.2.1]'(by have h0 : e.1 < e.2.1 ∧ e.2.1 < G'.N ∧ e.2.2 ≠ 0 := hwf'.1.2.2.1 e he; have hs : G'.sites.length = G'.N := hwf'.1.1; clear * - h0 hs; omega)).1| ≤ ((10 * R + 2 : ℕ) : ℤ) ∧
        |(G'.sites[e.1]'(by have h0 : e.1 < e.2.1 ∧ e.2.1 < G'.N ∧ e.2.2 ≠ 0 := hwf'.1.2.2.1 e he; have hs : G'.sites.length = G'.N := hwf'.1.1; clear * - h0 hs; omega)).2 -
          (G'.sites[e.2.1]'(by have h0 : e.1 < e.2.1 ∧ e.2.1 < G'.N ∧ e.2.2 ≠ 0 := hwf'.1.2.2.1 e he; have hs : G'.sites.length = G'.N := hwf'.1.1; clear * - h0 hs; omega)).2| ≤ ((10 * R + 2 : ℕ) : ℤ)) := by
  intro G'
  have hwf := hinv.1.1
  have hsG : G.sites.length = G.N := hwf.1
  have hN_nh : G.nHub ≤ G.N := hinv.1.2
  have hE_wf : ∀ e ∈ G.edges, e.1 < e.2.1 ∧ e.2.1 < G.N ∧ e.2.2 ≠ 0 := hwf.2.2.1
  have hrad := hinv.2.1
  set keep := (forkPairScan G.nHub G.edges).1
  set pairs := (forkPairScan G.nHub G.edges).2
  set M := pairs.length
  set W := dimerW G.constShift G.edges
  set s0 := dimerS0 M W
  have hs0_ge : 400 ≤ s0 := (dimerS0_ge_bound M W).2.1
  obtain ⟨hperm, hlen_eq, hpairs_valid, hdisj, hno_keep⟩ := forkPairScan_starInv hinv
  have hkeep_sub : ∀ e ∈ keep, e ∈ G.edges := fun e he => hperm.subset (List.mem_append_left _ he)
  -- 2. Lengths & site formulas
  have hs_len : G'.sites.length = G.N + 2 * M := by
    have hfm : ∀ l : List (ℕ × ℕ × ℤ × ℕ × ℤ),
        (l.flatMap fun pr => let p0 := G.sites[pr.2.1]?.getD (0, 0); [(5 * p0.1 + 1, 5 * p0.2), (5 * p0.1 + 2, 5 * p0.2)]).length = 2 * l.length := fun l => by
      induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    dsimp only [G', forkStepStruct]; rw [List.length_append, List.length_map, hsG, hfm]
  have hsite_orig : ∀ q (hq : q < G.N),
      G'.sites[q]'(by rw [hs_len]; omega) = (5 * (G.sites[q]'(by rw [hsG]; exact hq)).1, 5 * (G.sites[q]'(by rw [hsG]; exact hq)).2) := fun q hq => by
    dsimp only [G', forkStepStruct]; rw [List.getElem_append_left (by simp only [List.length_map, hsG]; exact hq)]; simp
  have hsite_AB : ∀ k (hk : k < M),
      let p0 := G.sites[pairs[k].2.1]'(by have := hpairs_valid _ (List.getElem_mem hk); rw [hsG]; omega)
      G'.sites[G.N + 2 * k]'(by rw [hs_len]; omega) = (5 * p0.1 + 1, 5 * p0.2) ∧
      G'.sites[G.N + 2 * k + 1]'(by rw [hs_len]; omega) = (5 * p0.1 + 2, 5 * p0.2) := by
    let pairFn : (ℕ × ℕ × ℤ × ℕ × ℤ) → List Point := fun pr =>
      let p0 := G.sites[pr.2.1]?.getD (0, 0); [(5 * p0.1 + 1, 5 * p0.2), (5 * p0.1 + 2, 5 * p0.2)]
    have hgen : ∀ (l : List (ℕ × ℕ × ℤ × ℕ × ℤ)) (k : ℕ) (hk : k < l.length),
        (l.flatMap pairFn)[2 * k]? = some (let p0 := G.sites[(l[k]'hk).2.1]?.getD (0, 0); (5 * p0.1 + 1, 5 * p0.2)) ∧
        (l.flatMap pairFn)[2 * k + 1]? = some (let p0 := G.sites[(l[k]'hk).2.1]?.getD (0, 0); (5 * p0.1 + 2, 5 * p0.2)) := by
      intro l; induction l with
      | nil => intro k hk; simp at hk
      | cons a tl ih =>
        intro k hk; cases k with
        | zero => simp [List.flatMap_cons, pairFn]
        | succ k' =>
          have h1 : 2 * (k' + 1) = (2 * k') + 2 := by omega
          have h2 : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
          rw [h2, h1]; simpa only [List.flatMap_cons, pairFn, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem_cons_succ] using ih k' (by simpa using hk)
    intro k hk
    have ⟨hA, hB⟩ := hgen pairs k hk
    have hv := hpairs_valid (pairs[k]'hk) (List.getElem_mem hk)
    have hp0 : G.sites[(pairs[k]'hk).2.1]?.getD (0, 0) = G.sites[(pairs[k]'hk).2.1]'(by rw [hsG]; omega) := by
      rw [List.getElem?_eq_getElem (by rw [hsG]; omega)]; rfl
    have hlen_f : (pairs.flatMap pairFn).length = 2 * M := by
      have h1 := hs_len; dsimp only [G', forkStepStruct] at h1; rw [List.length_append, List.length_map, hsG] at h1; exact Nat.add_left_cancel h1
    constructor
    · dsimp only [G', forkStepStruct]; rw [List.getElem_append_right (by simp only [List.length_map, hsG]; omega)]
      have hget := Option.some.inj ((List.getElem?_eq_getElem (by omega : 2 * k < (pairs.flatMap pairFn).length)).symm.trans hA)
      have hidx : G.N + 2 * k - (G.sites.map fun p => (5 * p.1, 5 * p.2)).length = 2 * k := by simp only [List.length_map, hsG]; omega
      change (pairs.flatMap pairFn)[G.N + 2 * k - (G.sites.map fun p => (5 * p.1, 5 * p.2)).length]'(by simp only [List.length_map, hsG, hlen_f]; omega) = _
      simp only [hidx, hget, hp0]
    · dsimp only [G', forkStepStruct]; rw [List.getElem_append_right (by simp only [List.length_map, hsG]; omega)]
      have hget := Option.some.inj ((List.getElem?_eq_getElem (by omega : 2 * k + 1 < (pairs.flatMap pairFn).length)).symm.trans hB)
      have hidx : G.N + 2 * k + 1 - (G.sites.map fun p => (5 * p.1, 5 * p.2)).length = 2 * k + 1 := by simp only [List.length_map, hsG]; omega
      change (pairs.flatMap pairFn)[G.N + 2 * k + 1 - (G.sites.map fun p => (5 * p.1, 5 * p.2)).length]'(by simp only [List.length_map, hsG, hlen_f]; omega) = _
      simp only [hidx, hget, hp0]
  -- 3. `G'.sites.Nodup` via mod-5 congruence on x-coordinate!
  have hsites_nd : G'.sites.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hsite_inj : ∀ {a b : ℕ} (ha : a < G.sites.length) (hb : b < G.sites.length),
        G.sites[a]'ha = G.sites[b]'hb → a = b := fun ha hb h => (List.Nodup.getElem_inj_iff hwf.2.1).mp h
    have hcls : ∀ x : Fin G'.sites.length,
        (∃ (q : ℕ) (hq : q < G.N), x.val = q ∧ G'.sites[x.val] = (5 * (G.sites[q]'(by rw [hsG]; exact hq)).1, 5 * (G.sites[q]'(by rw [hsG]; exact hq)).2)) ∨
        (∃ (k : ℕ) (hk : k < M), x.val = G.N + 2 * k ∧
          let p0 := G.sites[(pairs[k]'hk).2.1]'(by have := hpairs_valid _ (List.getElem_mem hk); rw [hsG]; omega)
          G'.sites[x.val] = (5 * p0.1 + 1, 5 * p0.2)) ∨
        (∃ (k : ℕ) (hk : k < M), x.val = G.N + 2 * k + 1 ∧
          let p0 := G.sites[(pairs[k]'hk).2.1]'(by have := hpairs_valid _ (List.getElem_mem hk); rw [hsG]; omega)
          G'.sites[x.val] = (5 * p0.1 + 2, 5 * p0.2)) := fun x => by
      have hx_lt : x.val < G.N + 2 * M := by rw [← hs_len]; exact x.isLt
      by_cases hxN : x.val < G.N
      · left; exact ⟨x.val, hxN, rfl, hsite_orig x.val hxN⟩
      · by_cases hev : (x.val - G.N) % 2 = 0
        · right; left; refine ⟨(x.val - G.N) / 2, by clear * - hx_lt hxN; omega, by clear * - hxN hev; omega, ?_⟩
          have hx_eq : x.val = G.N + 2 * ((x.val - G.N) / 2) := by clear * - hxN hev; omega
          have hget : G'.sites[x.val] = G'.sites[G.N + 2 * ((x.val - G.N) / 2)]'(by rw [← hx_eq]; exact x.isLt) := by congr 1
          rw [hget]; exact (hsite_AB ((x.val - G.N) / 2) (by clear * - hx_lt hxN; omega)).1
        · right; right; refine ⟨(x.val - G.N) / 2, by clear * - hx_lt hxN; omega, by clear * - hxN hev; omega, ?_⟩
          have hx_eq : x.val = G.N + 2 * ((x.val - G.N) / 2) + 1 := by clear * - hxN hev; omega
          have hget : G'.sites[x.val] = G'.sites[G.N + 2 * ((x.val - G.N) / 2) + 1]'(by rw [← hx_eq]; exact x.isLt) := by congr 1
          rw [hget]; exact (hsite_AB ((x.val - G.N) / 2) (by clear * - hx_lt hxN; omega)).2
    have hij' : G'.sites[i.val] = G'.sites[j.val] := hij
    rcases hcls i with ⟨q1, hq1, hi1, hp1⟩ | ⟨k1, hk1, hi1, hp1⟩ | ⟨k1, hk1, hi1, hp1⟩ <;>
    rcases hcls j with ⟨q2, hq2, hj2, hp2⟩ | ⟨k2, hk2, hj2, hp2⟩ | ⟨k2, hk2, hj2, hp2⟩
    · rw [hp1, hp2] at hij'
      have hx := congrArg Prod.fst hij'; have hy := congrArg Prod.snd hij'; dsimp only at hx hy
      have hq := hsite_inj (by rw [hsG]; exact hq1) (by rw [hsG]; exact hq2) (Prod.ext (by clear * - hx; omega) (by clear * - hy; omega))
      exact Fin.ext (by clear * - hi1 hj2 hq; omega)
    · rw [hp1, hp2] at hij'; have hx := congrArg Prod.fst hij'; dsimp only at hx; clear * - hx; omega
    · rw [hp1, hp2] at hij'; have hx := congrArg Prod.fst hij'; dsimp only at hx; clear * - hx; omega
    · rw [hp1, hp2] at hij'; have hx := congrArg Prod.fst hij'; dsimp only at hx; clear * - hx; omega
    · rw [hp1, hp2] at hij'
      have hx := congrArg Prod.fst hij'; have hy := congrArg Prod.snd hij'; dsimp only at hx hy
      have hi0 := hsite_inj (a := (pairs[k1]'hk1).2.1) (b := (pairs[k2]'hk2).2.1)
                            (by have hv1 := hpairs_valid (pairs[k1]'hk1) (List.getElem_mem hk1); rw [hsG]; clear * - hv1; omega)
                            (by have hv2 := hpairs_valid (pairs[k2]'hk2) (List.getElem_mem hk2); rw [hsG]; clear * - hv2; omega)
                            (Prod.ext (by clear * - hx; omega) (by clear * - hy; omega))
      by_cases hkk : k1 = k2
      · exact Fin.ext (by clear * - hi1 hj2 hkk; omega)
      · exact absurd hi0 (hdisj ⟨k1, hk1⟩ ⟨k2, hk2⟩ (fun h => hkk (congrArg Fin.val h))).1
    · rw [hp1, hp2] at hij'; have hx := congrArg Prod.fst hij'; dsimp only at hx; clear * - hx; omega
    · rw [hp1, hp2] at hij'; have hx := congrArg Prod.fst hij'; dsimp only at hx; clear * - hx; omega
    · rw [hp1, hp2] at hij'; have hx := congrArg Prod.fst hij'; dsimp only at hx; clear * - hx; omega
    · rw [hp1, hp2] at hij'
      have hx := congrArg Prod.fst hij'; have hy := congrArg Prod.snd hij'; dsimp only at hx hy
      have hi0 := hsite_inj (a := (pairs[k1]'hk1).2.1) (b := (pairs[k2]'hk2).2.1)
                            (by have hv1 := hpairs_valid (pairs[k1]'hk1) (List.getElem_mem hk1); rw [hsG]; clear * - hv1; omega)
                            (by have hv2 := hpairs_valid (pairs[k2]'hk2) (List.getElem_mem hk2); rw [hsG]; clear * - hv2; omega)
                            (Prod.ext (by clear * - hx; omega) (by clear * - hy; omega))
      by_cases hkk : k1 = k2
      · exact Fin.ext (by clear * - hi1 hj2 hkk; omega)
      · exact absurd hi0 (hdisj ⟨k1, hk1⟩ ⟨k2, hk2⟩ (fun h => hkk (congrArg Fin.val h))).1
  -- 4. Edge classification, `WellFormed`, `hrad'`, `StarInv (10 * R + 2)`
  have hmem_e : ∀ e ∈ G'.edges,
      (∃ e0 ∈ keep, e = (e0.1, e0.2.1, 4 * e0.2.2)) ∨
      (∃ (k : ℕ) (hk : k < M),
        let pr := pairs[k]'hk
        e = (pr.2.1, pr.2.2.2.1, 4 * pr.2.2.1 * pr.2.2.2.2) ∨
        e = (pr.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.1) ∨
        e = (pr.2.2.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.2.2) ∨
        e = (pr.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)) ∨
        e = (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))) := by
    intro e he; dsimp only [G', forkStepStruct] at he
    rcases List.mem_append.mp he with hk | hf
    · left; rcases List.mem_map.mp hk with ⟨e0, he0, rfl⟩; exact ⟨e0, he0, rfl⟩
    · right; rcases List.mem_flatMap.mp hf with ⟨k, hk, hek⟩
      have hkM := List.mem_range.mp hk
      have hget : pairs[k]?.getD (0, 0, 0, 0, 0) = pairs[k]'hkM := by rw [List.getElem?_eq_getElem hkM]; rfl
      rw [hget] at hek; simp only [List.mem_cons, List.not_mem_nil, or_false] at hek
      exact ⟨k, hkM, hek⟩
  have hedge_valid : ∀ e ∈ G'.edges, e.1 < e.2.1 ∧ e.2.1 < G'.N ∧ e.2.2 ≠ 0 := by
    intro e he
    rcases hmem_e e he with ⟨e0, he0, rfl⟩ | ⟨k, hk, rfl | rfl | rfl | rfl | rfl⟩
    · have h0 := hE_wf e0 (hkeep_sub e0 he0)
      refine ⟨h0.1, by change e0.2.1 < G.N + 2 * M; clear * - h0; omega, mul_ne_zero (by decide) h0.2.2⟩
    · have hv := hpairs_valid _ (List.getElem_mem hk)
      refine ⟨hv.2.2.2.2.1, by change (pairs[k]'hk).2.2.2.1 < G.N + 2 * M; clear * - hv; omega,
        mul_ne_zero (mul_ne_zero (by decide) hv.2.2.2.2.2.2.1) hv.2.2.2.2.2.2.2⟩
    · have hv := hpairs_valid _ (List.getElem_mem hk)
      refine ⟨by dsimp only; clear * - hv; omega, by change G.N + 2 * k < G.N + 2 * M; clear * - hk; omega,
        mul_ne_zero (Int.natCast_ne_zero.mpr (by clear * - hs0_ge; omega)) hv.2.2.2.2.2.2.1⟩
    · have hv := hpairs_valid _ (List.getElem_mem hk)
      refine ⟨by dsimp only; clear * - hv; omega, by change G.N + 2 * k < G.N + 2 * M; clear * - hk; omega,
        mul_ne_zero (Int.natCast_ne_zero.mpr (by clear * - hs0_ge; omega)) hv.2.2.2.2.2.2.2⟩
    · have hv := hpairs_valid _ (List.getElem_mem hk)
      refine ⟨by dsimp only; clear * - hv hN_nh; omega, by change G.N + 2 * k + 1 < G.N + 2 * M; clear * - hk; omega,
        Int.natCast_ne_zero.mpr (by clear * - hs0_ge; omega)⟩
    · refine ⟨by dsimp only; clear * -; omega, by change G.N + 2 * k + 1 < G.N + 2 * M; clear * - hk; omega,
        Int.natCast_ne_zero.mpr (by have h1 := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (by clear * - hs0_ge; omega : 0 < s0)) (by clear * - hs0_ge; omega : 0 < s0); clear * - h1; omega)⟩
  have hedge_nd : (G'.edges.map fun e => (e.1, e.2.1)).Nodup := by
    have hnd_keep : (keep.map fun e => (e.1, e.2.1)).Nodup := by
      have h1 := (hperm.map fun e : ℕ × ℕ × ℤ => (e.1, e.2.1)).nodup_iff.mpr hwf.2.2.2
      rw [List.map_append] at h1; exact (List.nodup_append.mp h1).1
    dsimp only [G', forkStepStruct]; rw [List.map_append, List.map_map, List.map_flatMap, List.nodup_append]
    have hkm_eq : (keep.map ((fun e : ℕ × ℕ × ℤ => (e.1, e.2.1)) ∘ fun e => (e.1, e.2.1, 4 * e.2.2))) = keep.map fun e => (e.1, e.2.1) := rfl
    rw [hkm_eq]
    have hnd_fork : ∀ l : List ℕ, l.Nodup → (∀ k ∈ l, k < M) →
        (l.flatMap fun k =>
          let pr := pairs[k]?.getD (0, 0, 0, 0, 0)
          [(pr.2.1, pr.2.2.2.1), (pr.2.1, G.N + 2 * k), (pr.2.2.2.1, G.N + 2 * k),
           (pr.1, G.N + 2 * k + 1), (G.N + 2 * k, G.N + 2 * k + 1)]).Nodup := by
      intro l hl hlt; induction l with
      | nil => simp
      | cons k tl ih =>
        rcases List.nodup_cons.mp hl with ⟨hk_not, htl⟩
        have hkM := hlt k (List.mem_cons_self ..)
        have hget : pairs[k]?.getD (0, 0, 0, 0, 0) = pairs[k]'hkM := by rw [List.getElem?_eq_getElem hkM]; rfl
        have hv := hpairs_valid (pairs[k]'hkM) (List.getElem_mem hkM)
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, hget]
        have hnot_tl : ∀ p : ℕ × ℕ,
            (p = ((pairs[k]'hkM).2.1, (pairs[k]'hkM).2.2.2.1) ∨ p.2 = G.N + 2 * k ∨ p.2 = G.N + 2 * k + 1) →
            p ∉ tl.flatMap (fun k' =>
              let pr := pairs[k']?.getD (0, 0, 0, 0, 0)
              [(pr.2.1, pr.2.2.2.1), (pr.2.1, G.N + 2 * k'), (pr.2.2.2.1, G.N + 2 * k'),
               (pr.1, G.N + 2 * k' + 1), (G.N + 2 * k', G.N + 2 * k' + 1)]) := by
          intro p hp hm
          rcases List.mem_flatMap.mp hm with ⟨k', hk', hp'⟩
          have hk'M := hlt k' (List.mem_cons_of_mem _ hk')
          have hne : k ≠ k' := fun h => hk_not (h ▸ hk')
          have hget' : pairs[k']?.getD (0, 0, 0, 0, 0) = pairs[k']'hk'M := by rw [List.getElem?_eq_getElem hk'M]; rfl
          have hv' := hpairs_valid (pairs[k']'hk'M) (List.getElem_mem hk'M)
          rw [hget'] at hp'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
          rcases hp with rfl | hp | hp <;> rcases hp' with h1 | h1 | h1 | h1 | h1
          · have hf1 : (pairs[k]'hkM).2.1 = (pairs[k']'hk'M).2.1 := (Prod.mk.inj h1).1
            exact (hdisj ⟨k, hkM⟩ ⟨k', hk'M⟩ (fun h => hne (congrArg Fin.val h))).1 hf1
          · have := congrArg Prod.snd h1; dsimp only at this; clear * - hv this; omega
          · have := congrArg Prod.snd h1; dsimp only at this; clear * - hv this; omega
          · have := congrArg Prod.snd h1; dsimp only at this; clear * - hv this; omega
          · have := congrArg Prod.snd h1; dsimp only at this; clear * - hv this; omega
          · rw [h1] at hp; dsimp only at hp; clear * - hv' hp; omega
          · rw [h1] at hp; dsimp only at hp; clear * - hne hp; omega
          · rw [h1] at hp; dsimp only at hp; clear * - hne hp; omega
          · rw [h1] at hp; dsimp only at hp; clear * - hne hp; omega
          · rw [h1] at hp; dsimp only at hp; clear * - hne hp; omega
          · rw [h1] at hp; dsimp only at hp; clear * - hv' hp; omega
          · rw [h1] at hp; dsimp only at hp; clear * - hne hp; omega
          · rw [h1] at hp; dsimp only at hp; clear * - hne hp; omega
          · rw [h1] at hp; dsimp only at hp; clear * - hne hp; omega
          · rw [h1] at hp; dsimp only at hp; clear * - hne hp; omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ih htl (fun x hx => hlt x (List.mem_cons_of_mem _ hx))⟩
        · intro hm; simp only [List.mem_cons] at hm
          rcases hm with h | h | h | h | hm
          · have := congrArg Prod.snd h; dsimp only at this; clear * - hv this; omega
          · have := congrArg Prod.snd h; dsimp only at this; clear * - hv this; omega
          · have := congrArg Prod.snd h; dsimp only at this; clear * - hv this; omega
          · have := congrArg Prod.snd h; dsimp only at this; clear * - hv this; omega
          · exact hnot_tl _ (Or.inl rfl) hm
        · intro hm; simp only [List.mem_cons] at hm
          rcases hm with h | h | h | hm
          · have := congrArg Prod.fst h; dsimp only at this; clear * - hv this; omega
          · have := congrArg Prod.snd h; dsimp only at this; clear * - this; omega
          · have := congrArg Prod.snd h; dsimp only at this; clear * - this; omega
          · exact hnot_tl _ (Or.inr (Or.inl rfl)) hm
        · intro hm; simp only [List.mem_cons] at hm
          rcases hm with h | h | hm
          · have := congrArg Prod.snd h; dsimp only at this; clear * - this; omega
          · have := congrArg Prod.snd h; dsimp only at this; clear * - this; omega
          · exact hnot_tl _ (Or.inr (Or.inl rfl)) hm
        · intro hm; rcases List.mem_cons.mp hm with h | hm
          · have := congrArg Prod.fst h; dsimp only at this; clear * - hv hN_nh this; omega
          · exact hnot_tl _ (Or.inr (Or.inr rfl)) hm
        · exact hnot_tl _ (Or.inr (Or.inr rfl))
    refine ⟨hnd_keep, hnd_fork (List.range M) List.nodup_range (fun k hk => List.mem_range.mp hk), ?_⟩
    intro a ha b hb hab; subst hab
    rcases List.mem_map.mp ha with ⟨e0, he0, rfl⟩
    have h0 := hE_wf e0 (hkeep_sub e0 he0)
    rcases List.mem_flatMap.mp hb with ⟨k, hk, hbk⟩
    have hkM := List.mem_range.mp hk
    have hget : pairs[k]?.getD (0, 0, 0, 0, 0) = pairs[k]'hkM := by rw [List.getElem?_eq_getElem hkM]; rfl
    have hv := hpairs_valid (pairs[k]'hkM) (List.getElem_mem hkM)
    rw [hget] at hbk; simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hbk
    rcases hbk with h | h | h | h | h
    · have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp only at h1 h2
      exact hinv.2.2.2.2.2.1 (pairs[k]'hkM).1 (pairs[k]'hkM).2.1 (pairs[k]'hkM).2.2.2.1 hv.2.2.1
        ⟨_, hv.1⟩ ⟨_, hv.2.1⟩ e0.2.2 (by rcases e0 with ⟨u, v, w⟩; dsimp only at h1 h2; rw [← h1, ← h2]; exact hkeep_sub _ he0)
    · have := congrArg Prod.snd h; dsimp only at this; clear * - h0 this; omega
    · have := congrArg Prod.snd h; dsimp only at this; clear * - h0 this; omega
    · have := congrArg Prod.snd h; dsimp only at this; clear * - h0 this; omega
    · have := congrArg Prod.snd h; dsimp only at this; clear * - h0 this; omega
  have hwf' : G'.WellFormed := ⟨⟨hs_len, hsites_nd, hedge_valid, hedge_nd⟩, by dsimp only [G', forkStepStruct]; clear * - hN_nh; omega⟩
  -- 5. Radius `≤ 10 * R + 2`
  have hrad' : ∀ e (he : e ∈ G'.edges),
      |(G'.sites[e.1]'(by have h0 : e.1 < e.2.1 ∧ e.2.1 < G'.N ∧ e.2.2 ≠ 0 := hwf'.1.2.2.1 e he; have hs : G'.sites.length = G'.N := hwf'.1.1; clear * - h0 hs; omega)).1 -
        (G'.sites[e.2.1]'(by have h0 : e.1 < e.2.1 ∧ e.2.1 < G'.N ∧ e.2.2 ≠ 0 := hwf'.1.2.2.1 e he; have hs : G'.sites.length = G'.N := hwf'.1.1; clear * - h0 hs; omega)).1| ≤ ((10 * R + 2 : ℕ) : ℤ) ∧
      |(G'.sites[e.1]'(by have h0 : e.1 < e.2.1 ∧ e.2.1 < G'.N ∧ e.2.2 ≠ 0 := hwf'.1.2.2.1 e he; have hs : G'.sites.length = G'.N := hwf'.1.1; clear * - h0 hs; omega)).2 -
        (G'.sites[e.2.1]'(by have h0 : e.1 < e.2.1 ∧ e.2.1 < G'.N ∧ e.2.2 ≠ 0 := hwf'.1.2.2.1 e he; have hs : G'.sites.length = G'.N := hwf'.1.1; clear * - h0 hs; omega)).2| ≤ ((10 * R + 2 : ℕ) : ℤ) := by
    intro e he
    rcases hmem_e e he with ⟨e0, he0, rfl⟩ | ⟨k, hk, rfl | rfl | rfl | rfl | rfl⟩
    · have h0 := hE_wf e0 (hkeep_sub e0 he0)
      have hr := hrad e0 (hkeep_sub e0 he0)
      rw [hsite_orig e0.1 (by clear * - h0; omega), hsite_orig e0.2.1 h0.2.1]; dsimp only
      rw [abs_le, abs_le] at hr; push_cast; constructor <;> rw [abs_le] <;> constructor <;> linarith
    · have hv := hpairs_valid (pairs[k]'hk) (List.getElem_mem hk)
      have hr0 := hrad _ hv.1; have hr1 := hrad _ hv.2.1
      rw [hsite_orig _ (by clear * - hv; omega), hsite_orig _ hv.2.2.2.2.2.1]; dsimp only
      rw [abs_le, abs_le] at hr0 hr1; push_cast; constructor <;> rw [abs_le] <;> constructor <;> linarith
    · have hv := hpairs_valid (pairs[k]'hk) (List.getElem_mem hk)
      rw [hsite_orig _ (by clear * - hv; omega), (hsite_AB k hk).1]; dsimp only
      push_cast; constructor <;> rw [abs_le] <;> constructor <;> linarith
    · have hv := hpairs_valid (pairs[k]'hk) (List.getElem_mem hk)
      have hr0 := hrad _ hv.1; have hr1 := hrad _ hv.2.1
      rw [hsite_orig _ hv.2.2.2.2.2.1, (hsite_AB k hk).1]; dsimp only
      rw [abs_le, abs_le] at hr0 hr1; push_cast; constructor <;> rw [abs_le] <;> constructor <;> linarith
    · have hv := hpairs_valid (pairs[k]'hk) (List.getElem_mem hk)
      have hr0 := hrad _ hv.1
      rw [hsite_orig _ (by clear * - hv hN_nh; omega), (hsite_AB k hk).2]; dsimp only
      rw [abs_le, abs_le] at hr0; push_cast; constructor <;> rw [abs_le] <;> constructor <;> linarith
    · rw [(hsite_AB k hk).1, (hsite_AB k hk).2]; dsimp only
      push_cast; constructor <;> rw [abs_le] <;> constructor <;> linarith
  exact ⟨hwf', hrad'⟩

/-- **Complete Specification of Stage 7B (`forkStepStruct` / `forkStepFlat`)**! -/
lemma forkStepStruct_spec (R : ℕ) (G : StarGridInt) (hinv : G.StarInv R)
    (hgap : G.alpha + 4 ≤ G.beta) :
    let G' := forkStepStruct G
    forkStepFlat (starGridIntToNatList G) = starGridIntToNatList G' ∧
    G'.StarInv (10 * R + 2) ∧
    G'.N ≤ G.N + G.edges.length ∧
    G'.edges.length ≤ 3 * G.edges.length ∧
    (∀ q < G'.nHub, G'.deg q = (G.deg q + 1) / 2) ∧
    dimerW G'.constShift G'.edges ≤ 10 ^ 20 * ((G.edges.length + 1) * dimerW G.constShift G.edges) ^ 20 ∧
    G'.alpha + 4 ≤ G'.beta ∧
    G'.alpha.natAbs ≤ 4 * G.alpha.natAbs + 1 ∧
    G'.beta.natAbs ≤ 4 * G.beta.natAbs + 1 ∧
    ∀ (hwf_g' : G'.toGridHeisInt.WellFormed),
      (groundEnergy (G.toGridHeisInt.toSignedHeisHam hinv.1.1).toMatrix ≤ (G.alpha : ℝ) →
        groundEnergy (G'.toGridHeisInt.toSignedHeisHam hwf_g').toMatrix ≤ (G'.alpha : ℝ)) ∧
      ((G.beta : ℝ) ≤ groundEnergy (G.toGridHeisInt.toSignedHeisHam hinv.1.1).toMatrix →
        (G'.beta : ℝ) ≤ groundEnergy (G'.toGridHeisInt.toSignedHeisHam hwf_g').toMatrix) := by
  intro G'
  have hwf := hinv.1.1
  have hN_nh : G.nHub ≤ G.N := hinv.1.2
  have hE_wf : ∀ e ∈ G.edges, e.1 < e.2.1 ∧ e.2.1 < G.N ∧ e.2.2 ≠ 0 := hwf.2.2.1
  set keep := (forkPairScan G.nHub G.edges).1
  set pairs := (forkPairScan G.nHub G.edges).2
  set M := pairs.length
  set W := dimerW G.constShift G.edges
  set s0 := dimerS0 M W
  obtain ⟨hperm, hlen_eq, hpairs_valid, hdisj, hno_keep⟩ := forkPairScan_starInv hinv
  obtain ⟨_, _, _, _, hhub_halve⟩ := forkPairScan_spec G.nHub G.edges
  have hkeep_sub : ∀ e ∈ keep, e ∈ G.edges := fun e he => hperm.subset (List.mem_append_left _ he)
  have hflat : forkStepFlat (starGridIntToNatList G) = starGridIntToNatList G' := by
    unfold forkStepFlat; rw [natListToStarGridInt?_enc G hinv.1]
  have he_len : G'.edges.length = keep.length + 5 * M := by
    have hfm : ∀ l : List ℕ,
        (l.flatMap fun k =>
          let pr := pairs[k]?.getD (0, 0, 0, 0, 0)
          [(pr.2.1, pr.2.2.2.1, 4 * pr.2.2.1 * pr.2.2.2.2),
           (pr.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.1),
           (pr.2.2.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.2.2),
           (pr.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)),
           (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))]).length = 5 * l.length := fun l => by
      induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    dsimp only [G', forkStepStruct]; rw [List.length_append, List.length_map, hfm, List.length_range]
  have hmem_e : ∀ e ∈ G'.edges,
      (∃ e0 ∈ keep, e = (e0.1, e0.2.1, 4 * e0.2.2)) ∨
      (∃ (k : ℕ) (hk : k < M),
        let pr := pairs[k]'hk
        e = (pr.2.1, pr.2.2.2.1, 4 * pr.2.2.1 * pr.2.2.2.2) ∨
        e = (pr.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.1) ∨
        e = (pr.2.2.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.2.2) ∨
        e = (pr.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)) ∨
        e = (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))) := by
    intro e he; dsimp only [G', forkStepStruct] at he
    rcases List.mem_append.mp he with hk | hf
    · left; rcases List.mem_map.mp hk with ⟨e0, he0, rfl⟩; exact ⟨e0, he0, rfl⟩
    · right; rcases List.mem_flatMap.mp hf with ⟨k, hk, hek⟩
      have hkM := List.mem_range.mp hk
      have hget : pairs[k]?.getD (0, 0, 0, 0, 0) = pairs[k]'hkM := by rw [List.getElem?_eq_getElem hkM]; rfl
      rw [hget] at hek; simp only [List.mem_cons, List.not_mem_nil, or_false] at hek
      exact ⟨k, hkM, hek⟩
  obtain ⟨hwf', hrad'⟩ := forkStepStruct_wf_rad G hinv
  -- 6. Remaining `StarInv` invariants + hub degree halving!
  have hno_hub : ∀ e ∈ G'.edges, G'.nHub ≤ e.2.1 := fun e he => by
    rcases hmem_e e he with ⟨e0, he0, rfl⟩ | ⟨k, hk, rfl | rfl | rfl | rfl | rfl⟩
    · exact hinv.2.2.1 e0 (hkeep_sub e0 he0)
    · have hv := hpairs_valid _ (List.getElem_mem hk); change G.nHub ≤ (pairs[k]'hk).2.2.2.1; clear * - hv; omega
    · change G.nHub ≤ G.N + 2 * k; clear * - hN_nh; omega
    · change G.nHub ≤ G.N + 2 * k; clear * - hN_nh; omega
    · change G.nHub ≤ G.N + 2 * k + 1; clear * - hN_nh; omega
    · change G.nHub ≤ G.N + 2 * k + 1; clear * - hN_nh; omega
  have hgen_fl : ∀ (p : (ℕ × ℕ × ℤ) → Bool),
      (G'.edges.filter p).length =
      (keep.filter fun e => p (e.1, e.2.1, 4 * e.2.2)).length +
      ((List.range M).map fun k =>
        let pr := pairs[k]?.getD (0, 0, 0, 0, 0)
        ([(pr.2.1, pr.2.2.2.1, 4 * pr.2.2.1 * pr.2.2.2.2),
          (pr.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.1),
          (pr.2.2.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.2.2),
          (pr.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)),
          (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))].filter p).length).sum := fun p => by
    have hfm : ∀ (l : List ℕ) (f : ℕ → List (ℕ × ℕ × ℤ)),
        ((l.flatMap f).filter p).length = (l.map fun k => ((f k).filter p).length).sum := fun l f => by
      induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, List.filter_append, ih]
    dsimp only [G', forkStepStruct]; rw [List.filter_append, List.length_append, List.filter_map, List.length_map, hfm]
    rfl
  have hsum_single : ∀ (l : List ℕ) (k0 c : ℕ) (g : ℕ → ℕ),
      l.Nodup → (∀ k ∈ l, k ≠ k0 → g k = 0) → (∀ k ∈ l, g k ≤ c) → (l.map g).sum ≤ c := fun l k0 c g hnd h0 hc => by
    induction l with
    | nil => simp
    | cons a tl ih =>
      rcases List.nodup_cons.mp hnd with ⟨ha, htl⟩
      simp only [List.map_cons, List.sum_cons]
      by_cases hak : a = k0
      · subst hak
        have htl0 : (tl.map g).sum = 0 := List.sum_eq_zero (fun x hx => by
          rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩; exact h0 b (List.mem_cons_of_mem _ hb) (fun h => ha (h ▸ hb)))
        rw [htl0, add_zero]; exact hc a (List.mem_cons_self ..)
      · rw [h0 a (List.mem_cons_self ..) hak, zero_add]
        exact ih htl (fun k hk => h0 k (List.mem_cons_of_mem _ hk)) (fun k hk => hc k (List.mem_cons_of_mem _ hk))
  have hsum_zero : ∀ (l : List ℕ) (g : ℕ → ℕ), (∀ k ∈ l, g k = 0) → (l.map g).sum = 0 := fun l g h0 =>
    List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩; exact h0 k hk)
  -- Non-hub hub-degree ≤ 1 AND non-hub degree ≤ (if hasHubNbr then 2 else 3)!
  have hnonhub_props : ∀ v, G'.nHub ≤ v →
      (G'.edges.filter fun e => decide (e.1 < G'.nHub ∧ e.2.1 = v)).length ≤ 1 ∧
      G'.deg v ≤ if (G'.edges.any fun e => decide (e.1 < G'.nHub ∧ e.2.1 = v)) then 2 else 3 := by
    intro v hv_nh
    have hv_nh' : G.nHub ≤ v := hv_nh
    by_cases hvN : v < G.N
    · -- Original non-hub `G.nHub ≤ v < G.N`
      have hfork_hub0 : ((List.range M).map fun k =>
          let pr := pairs[k]?.getD (0, 0, 0, 0, 0)
          ([(pr.2.1, pr.2.2.2.1, 4 * pr.2.2.1 * pr.2.2.2.2),
            (pr.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.1),
            (pr.2.2.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.2.2),
            (pr.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)),
            (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))].filter fun e => decide (e.1 < G.nHub ∧ e.2.1 = v)).length).sum = 0 := by
        apply hsum_zero; intro k hk
        have hkM := List.mem_range.mp hk
        have hget : pairs[k]?.getD (0, 0, 0, 0, 0) = pairs[k]'hkM := by rw [List.getElem?_eq_getElem hkM]; rfl
        have hv := hpairs_valid _ (List.getElem_mem hkM)
        rw [hget]
        have h1 : ¬((pairs[k]'hkM).2.1 < G.nHub) := by clear * - hv; omega
        have h2 : G.N + 2 * k ≠ v := by clear * - hvN; omega
        have h3 : G.N + 2 * k + 1 ≠ v := by clear * - hvN; omega
        simp [h1, h2, h3]
      have hhub_cnt : (G'.edges.filter fun e => decide (e.1 < G.nHub ∧ e.2.1 = v)).length =
          (keep.filter fun e => decide (e.1 < G.nHub ∧ e.2.1 = v)).length := by
        rw [hgen_fl]; dsimp only; rw [hfork_hub0, add_zero]
      have hhub_le1 : (G'.edges.filter fun e => decide (e.1 < G.nHub ∧ e.2.1 = v)).length ≤ 1 := by
        rw [hhub_cnt]
        have hperm_f := (hperm.filter fun e => decide (e.1 < G.nHub ∧ e.2.1 = v)).length_eq
        rw [List.filter_append, List.length_append] at hperm_f
        have hG1 := hinv.2.2.2.1 v hv_nh'
        dsimp only [keep] at hperm_f ⊢; clear * - hperm_f hG1; omega
      by_cases hpaired : ∃ (k0 : ℕ) (hk0 : k0 < M), (pairs[k0]'hk0).2.1 = v ∨ (pairs[k0]'hk0).2.2.2.1 = v
      · rcases hpaired with ⟨k0, hk0, hkv⟩
        have hno_hub_G' : ¬∃ e ∈ G'.edges, e.1 < G.nHub ∧ e.2.1 = v := by
          intro ⟨e, he, hq, hev⟩
          rcases hmem_e e he with ⟨e0, he0, rfl⟩ | ⟨k, hk, rfl | rfl | rfl | rfl | rfl⟩
          · have hnk := hno_keep (pairs[k0]'hk0) (List.getElem_mem hk0) e0 he0 hq
            rcases hkv with h | h
            · exact hnk.1 (hev.trans h.symm)
            · exact hnk.2 (hev.trans h.symm)
          · have hv := hpairs_valid _ (List.getElem_mem hk); dsimp only at hq; clear * - hv hq; omega
          · dsimp only at hev; clear * - hvN hev; omega
          · dsimp only at hev; clear * - hvN hev; omega
          · dsimp only at hev; clear * - hvN hev; omega
          · dsimp only at hev; clear * - hvN hev; omega
        refine ⟨hhub_le1, ?_⟩
        change G'.deg v ≤ if (G'.edges.any fun e => decide (e.1 < G.nHub ∧ e.2.1 = v)) = true then 2 else 3
        have hany_f : (G'.edges.any fun e => decide (e.1 < G.nHub ∧ e.2.1 = v)) = false := by
          rw [Bool.eq_false_iff]; intro h; rw [List.any_eq_true] at h
          rcases h with ⟨e, he, hd⟩; exact hno_hub_G' ⟨e, he, of_decide_eq_true hd⟩
        rw [hany_f]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hold_hub : (G.edges.any fun e => decide (e.1 < G.nHub ∧ e.2.1 = v)) = true := by
          rw [List.any_eq_true]; have hv := hpairs_valid _ (List.getElem_mem hk0)
          rcases hkv with h | h
          · exact ⟨_, hv.1, decide_eq_true ⟨hv.2.2.1, h⟩⟩
          · exact ⟨_, hv.2.1, decide_eq_true ⟨hv.2.2.1, h⟩⟩
        have hold_deg : G.deg v ≤ 2 := by have h := hinv.2.2.2.2.1 v hv_nh'; rw [hold_hub] at h; exact h
        have hkeep_deg : (keep.filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length + 1 ≤ G.deg v := by
          have hpf := (hperm.filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length_eq
          rw [List.filter_append, List.length_append] at hpf
          have hmem_pair : ∃ e ∈ pairs.flatMap (fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)]),
              decide (e.1 = v ∨ e.2.1 = v) = true := by
            rcases hkv with h | h
            · exact ⟨_, List.mem_flatMap.mpr ⟨pairs[k0]'hk0, List.getElem_mem hk0, List.mem_cons_self ..⟩, decide_eq_true (Or.inr h)⟩
            · exact ⟨_, List.mem_flatMap.mpr ⟨pairs[k0]'hk0, List.getElem_mem hk0, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩, decide_eq_true (Or.inr h)⟩
          rcases hmem_pair with ⟨e_p, hm_p, hd_p⟩
          have hpos : 0 < ((pairs.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)]).filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hm_p, hd_p⟩)
          dsimp only [StarGridInt.deg, keep, pairs] at *; clear * - hpf hpos; omega
        have hfork_deg : ((List.range M).map fun k =>
            let pr := pairs[k]?.getD (0, 0, 0, 0, 0)
            ([(pr.2.1, pr.2.2.2.1, 4 * pr.2.2.1 * pr.2.2.2.2),
              (pr.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.1),
              (pr.2.2.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.2.2),
              (pr.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)),
              (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))].filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length).sum ≤ 2 := by
          refine hsum_single (List.range M) k0 2 _ List.nodup_range ?_ ?_
          · intro k hk hne
            have hkM := List.mem_range.mp hk
            have hget : pairs[k]?.getD (0, 0, 0, 0, 0) = pairs[k]'hkM := by rw [List.getElem?_eq_getElem hkM]; rfl
            have hv := hpairs_valid _ (List.getElem_mem hkM)
            have hd := hdisj ⟨k0, hk0⟩ ⟨k, hkM⟩ (fun h => hne (congrArg Fin.val h).symm)
            rw [hget]
            have h1 : (pairs[k]'hkM).2.1 ≠ v := by
              rcases hkv with h | h
              · rw [← h]; exact hd.1.symm
              · rw [← h]; exact hd.2.2.1.symm
            have h2 : (pairs[k]'hkM).2.2.2.1 ≠ v := by
              rcases hkv with h | h
              · rw [← h]; exact hd.2.1.symm
              · rw [← h]; exact hd.2.2.2.symm
            have h3 : (pairs[k]'hkM).1 ≠ v := by clear * - hv hv_nh'; omega
            have h4 : G.N + 2 * k ≠ v := by clear * - hvN; omega
            have h5 : G.N + 2 * k + 1 ≠ v := by clear * - hvN; omega
            simp [h1, h2, h3, h4, h5]
          · intro k hk
            have hkM := List.mem_range.mp hk
            have hget : pairs[k]?.getD (0, 0, 0, 0, 0) = pairs[k]'hkM := by rw [List.getElem?_eq_getElem hkM]; rfl
            have hv := hpairs_valid _ (List.getElem_mem hkM)
            rw [hget]
            have h3 : (pairs[k]'hkM).1 ≠ v := by clear * - hv hv_nh'; omega
            have h4 : G.N + 2 * k ≠ v := by clear * - hvN; omega
            have h5 : G.N + 2 * k + 1 ≠ v := by clear * - hvN; omega
            by_cases ha : (pairs[k]'hkM).2.1 = v
            · have hb : (pairs[k]'hkM).2.2.2.1 ≠ v := by clear * - hv ha; omega
              simp [ha, hb, h3, h4, h5]
            · by_cases hb : (pairs[k]'hkM).2.2.2.1 = v
              · simp [ha, hb, h3, h4, h5]
              · simp [ha, hb, h3, h4, h5]
        dsimp only [StarGridInt.deg]; rw [hgen_fl]; dsimp only
        dsimp only at hfork_deg
        clear * - hold_deg hkeep_deg hfork_deg; omega
      · -- Unpaired original non-hub `v`: zero fork edges touch `v`!
        refine ⟨hhub_le1, ?_⟩
        have hfork_deg0 : ((List.range M).map fun k =>
            let pr := pairs[k]?.getD (0, 0, 0, 0, 0)
            ([(pr.2.1, pr.2.2.2.1, 4 * pr.2.2.1 * pr.2.2.2.2),
              (pr.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.1),
              (pr.2.2.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.2.2),
              (pr.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)),
              (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))].filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length).sum = 0 := by
          apply hsum_zero; intro k hk
          have hkM := List.mem_range.mp hk
          have hget : pairs[k]?.getD (0, 0, 0, 0, 0) = pairs[k]'hkM := by rw [List.getElem?_eq_getElem hkM]; rfl
          have hv := hpairs_valid _ (List.getElem_mem hkM)
          have h1 : (pairs[k]'hkM).2.1 ≠ v := fun h => hpaired ⟨k, hkM, Or.inl h⟩
          have h2 : (pairs[k]'hkM).2.2.2.1 ≠ v := fun h => hpaired ⟨k, hkM, Or.inr h⟩
          have h3 : (pairs[k]'hkM).1 ≠ v := by clear * - hv hv_nh'; omega
          have h4 : G.N + 2 * k ≠ v := by clear * - hvN; omega
          have h5 : G.N + 2 * k + 1 ≠ v := by clear * - hvN; omega
          rw [hget]; simp [h1, h2, h3, h4, h5]
        have hdeg_le : G'.deg v ≤ G.deg v := by
          dsimp only [StarGridInt.deg]; rw [hgen_fl]; dsimp only; rw [hfork_deg0, add_zero]
          have hpf := (hperm.filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length_eq
          rw [List.filter_append, List.length_append] at hpf
          dsimp only [keep] at hpf ⊢; clear * - hpf; omega
        have hold := hinv.2.2.2.2.1 v hv_nh'
        change G'.deg v ≤ if (G'.edges.any fun e => decide (e.1 < G.nHub ∧ e.2.1 = v)) = true then 2 else 3
        cases hany' : G'.edges.any fun e => decide (e.1 < G.nHub ∧ e.2.1 = v)
        · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs at hold <;> omega
        · simp only [↓reduceIte]
          have hhub_old : (G.edges.any fun e => decide (e.1 < G.nHub ∧ e.2.1 = v)) = true := by
            rw [List.any_eq_true] at hany' ⊢
            rcases hany' with ⟨e, he, hd⟩
            obtain ⟨hq, hev⟩ := of_decide_eq_true hd
            rcases hmem_e e he with ⟨e0, he0, rfl⟩ | ⟨k, hk, rfl | rfl | rfl | rfl | rfl⟩
            · exact ⟨e0, hkeep_sub e0 he0, decide_eq_true ⟨hq, hev⟩⟩
            · have hv := hpairs_valid _ (List.getElem_mem hk); dsimp only at hq; clear * - hv hq; omega
            · dsimp only at hev; clear * - hvN hev; omega
            · dsimp only at hev; clear * - hvN hev; omega
            · dsimp only at hev; clear * - hvN hev; omega
            · dsimp only at hev; clear * - hvN hev; omega
          rw [hhub_old] at hold; simp only [↓reduceIte] at hold; clear * - hdeg_le hold; omega
    · -- Fresh dimer site `G.N ≤ v`: either `A_k` (0 hub edges, deg 3) or `B_k` (1 hub edge, deg 2)!
      have hkeep_0 : ∀ p : (ℕ × ℕ × ℤ) → Bool, (∀ e ∈ keep, p (e.1, e.2.1, 4 * e.2.2) = false) →
          (keep.filter fun e => p (e.1, e.2.1, 4 * e.2.2)).length = 0 := fun p hp =>
        List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun e he => by simp [hp e he])
      have hkeep_hub0 : (keep.filter fun e => decide (e.1 < G.nHub ∧ e.2.1 = v)).length = 0 :=
        hkeep_0 (fun e => decide (e.1 < G.nHub ∧ e.2.1 = v)) fun e he => by
          have h0 := hE_wf e (hkeep_sub e he); simp; clear * - h0 hvN; omega
      have hkeep_deg0 : (keep.filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length = 0 :=
        hkeep_0 (fun e => decide (e.1 = v ∨ e.2.1 = v)) fun e he => by
          have h0 := hE_wf e (hkeep_sub e he); simp; clear * - h0 hvN; omega
      have hhub_le1 : (G'.edges.filter fun e => decide (e.1 < G.nHub ∧ e.2.1 = v)).length ≤ 1 := by
        rw [hgen_fl]; dsimp only; rw [hkeep_hub0, zero_add]
        refine hsum_single (List.range M) ((v - G.N) / 2) 1 _ List.nodup_range ?_ ?_
        · intro k hk hne
          have hkM := List.mem_range.mp hk; have hv := hpairs_valid _ (List.getElem_mem hkM)
          have hget : pairs[k]?.getD (0, 0, 0, 0, 0) = pairs[k]'hkM := by rw [List.getElem?_eq_getElem hkM]; rfl
          rw [hget]
          have h1 : (pairs[k]'hkM).2.2.2.1 ≠ v := by clear * - hv hvN; omega
          have h2 : G.N + 2 * k ≠ v := by clear * - hvN hne; omega
          have h3 : G.N + 2 * k + 1 ≠ v := by clear * - hvN hne; omega
          simp [h1, h2, h3]
        · intro k hk
          have hkM := List.mem_range.mp hk; have hv := hpairs_valid _ (List.getElem_mem hkM)
          have hget : pairs[k]?.getD (0, 0, 0, 0, 0) = pairs[k]'hkM := by rw [List.getElem?_eq_getElem hkM]; rfl
          rw [hget]
          have h1 : (pairs[k]'hkM).2.2.2.1 ≠ v := by clear * - hv hvN; omega
          have h2 : ¬((pairs[k]'hkM).2.1 < G.nHub) := by clear * - hv; omega
          have h3 : ¬((pairs[k]'hkM).2.2.2.1 < G.nHub) := by clear * - hv; omega
          have h4 : ¬(G.N + 2 * k < G.nHub) := by clear * - hN_nh; omega
          simp only [List.filter_cons, List.filter_nil, h1, h2, h3, h4, and_false, false_and, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : G.N + 2 * k + 1 = v
          · simp [hv.2.2.1, h5]
          · simp [h5]
      refine ⟨hhub_le1, ?_⟩
      change G'.deg v ≤ if (G'.edges.any fun e => decide (e.1 < G.nHub ∧ e.2.1 = v)) = true then 2 else 3
      by_cases hev : (v - G.N) % 2 = 0
      · -- `v = G.N + 2 * k0` (`A` site): 0 hub edges, deg ≤ 3
        have hno_h : ¬∃ e ∈ G'.edges, e.1 < G.nHub ∧ e.2.1 = v := by
          intro ⟨e, he, hq, hve⟩
          rcases hmem_e e he with ⟨e0, he0, rfl⟩ | ⟨k, hk, rfl | rfl | rfl | rfl | rfl⟩
          · have h0 := hE_wf e0 (hkeep_sub e0 he0); dsimp only at hve; clear * - h0 hvN hve; omega
          · have hv := hpairs_valid _ (List.getElem_mem hk); dsimp only at hve; clear * - hv hvN hve; omega
          · have hv := hpairs_valid _ (List.getElem_mem hk); dsimp only at hq; clear * - hv hq; omega
          · have hv := hpairs_valid _ (List.getElem_mem hk); dsimp only at hq; clear * - hv hq; omega
          · dsimp only at hve; clear * - hvN hev hve; omega
          · dsimp only at hve; clear * - hvN hev hve; omega
        have hany_f : (G'.edges.any fun e => decide (e.1 < G.nHub ∧ e.2.1 = v)) = false := by
          rw [Bool.eq_false_iff]; intro h; rw [List.any_eq_true] at h
          rcases h with ⟨e, he, hd⟩; exact hno_h ⟨e, he, of_decide_eq_true hd⟩
        rw [hany_f]; simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [StarGridInt.deg]; rw [hgen_fl]; dsimp only; rw [hkeep_deg0, zero_add]
        refine hsum_single (List.range M) ((v - G.N) / 2) 3 _ List.nodup_range ?_ ?_
        · intro k hk hne
          have hkM := List.mem_range.mp hk; have hv := hpairs_valid _ (List.getElem_mem hkM)
          have hget : pairs[k]?.getD (0, 0, 0, 0, 0) = pairs[k]'hkM := by rw [List.getElem?_eq_getElem hkM]; rfl
          rw [hget]
          have h1 : (pairs[k]'hkM).1 ≠ v := by clear * - hv hvN hN_nh; omega
          have h2 : (pairs[k]'hkM).2.1 ≠ v := by clear * - hv hvN; omega
          have h3 : (pairs[k]'hkM).2.2.2.1 ≠ v := by clear * - hv hvN; omega
          have h4 : G.N + 2 * k ≠ v := by clear * - hvN hne; omega
          have h5 : G.N + 2 * k + 1 ≠ v := by clear * - hvN hev; omega
          simp [h1, h2, h3, h4, h5]
        · intro k hk
          have hkM := List.mem_range.mp hk; have hv := hpairs_valid _ (List.getElem_mem hkM)
          have hget : pairs[k]?.getD (0, 0, 0, 0, 0) = pairs[k]'hkM := by rw [List.getElem?_eq_getElem hkM]; rfl
          rw [hget]
          have h1 : (pairs[k]'hkM).1 ≠ v := by clear * - hv hvN hN_nh; omega
          have h2 : (pairs[k]'hkM).2.1 ≠ v := by clear * - hv hvN; omega
          have h3 : (pairs[k]'hkM).2.2.2.1 ≠ v := by clear * - hv hvN; omega
          have h5 : G.N + 2 * k + 1 ≠ v := by clear * - hvN hev; omega
          by_cases h4 : G.N + 2 * k = v <;> simp [h1, h2, h3, h4, h5]
      · -- `v = G.N + 2 * k0 + 1` (`B` site): deg ≤ 2!
        have hdeg2 : G'.deg v ≤ 2 := by
          dsimp only [StarGridInt.deg]; rw [hgen_fl]; dsimp only; rw [hkeep_deg0, zero_add]
          refine hsum_single (List.range M) ((v - G.N) / 2) 2 _ List.nodup_range ?_ ?_
          · intro k hk hne
            have hkM := List.mem_range.mp hk; have hv := hpairs_valid _ (List.getElem_mem hkM)
            have hget : pairs[k]?.getD (0, 0, 0, 0, 0) = pairs[k]'hkM := by rw [List.getElem?_eq_getElem hkM]; rfl
            rw [hget]
            have h1 : (pairs[k]'hkM).1 ≠ v := by clear * - hv hvN hN_nh; omega
            have h2 : (pairs[k]'hkM).2.1 ≠ v := by clear * - hv hvN; omega
            have h3 : (pairs[k]'hkM).2.2.2.1 ≠ v := by clear * - hv hvN; omega
            have h4 : G.N + 2 * k ≠ v := by clear * - hvN hev; omega
            have h5 : G.N + 2 * k + 1 ≠ v := by clear * - hvN hne; omega
            simp [h1, h2, h3, h4, h5]
          · intro k hk
            have hkM := List.mem_range.mp hk; have hv := hpairs_valid _ (List.getElem_mem hkM)
            have hget : pairs[k]?.getD (0, 0, 0, 0, 0) = pairs[k]'hkM := by rw [List.getElem?_eq_getElem hkM]; rfl
            rw [hget]
            have h1 : (pairs[k]'hkM).1 ≠ v := by clear * - hv hvN hN_nh; omega
            have h2 : (pairs[k]'hkM).2.1 ≠ v := by clear * - hv hvN; omega
            have h3 : (pairs[k]'hkM).2.2.2.1 ≠ v := by clear * - hv hvN; omega
            have h4 : G.N + 2 * k ≠ v := by clear * - hvN hev; omega
            by_cases h5 : G.N + 2 * k + 1 = v <;> simp [h1, h2, h3, h4, h5]
        split_ifs <;> omega
  have hno_tri : ∀ q w1 w2, q < G'.nHub → (∃ w, (q, w1, w) ∈ G'.edges) → (∃ w, (q, w2, w) ∈ G'.edges) →
      ∀ w, (w1, w2, w) ∉ G'.edges := by
    intro q w1 w2 hq ⟨wA, h1⟩ ⟨wB, h2⟩ wC h3
    have hq' : q < G.nHub := hq
    have hcls_q : ∀ x w, (q, x, w) ∈ G'.edges → (∃ w0, (q, x, w0) ∈ keep) ∨ (∃ (k : ℕ) (hk : k < M), x = G.N + 2 * k + 1) := fun x w hm => by
      rcases hmem_e _ hm with ⟨e0, he0, heq⟩ | ⟨k, hk, heq | heq | heq | heq | heq⟩ <;> simp only [Prod.mk.injEq] at heq
      · left; exact ⟨e0.2.2, by rcases e0 with ⟨a, b, c⟩; simp only at heq; rw [heq.1, heq.2.1]; exact he0⟩
      · have hv := hpairs_valid _ (List.getElem_mem hk); clear * - hv hq' heq; omega
      · have hv := hpairs_valid _ (List.getElem_mem hk); clear * - hv hq' heq; omega
      · have hv := hpairs_valid _ (List.getElem_mem hk); clear * - hv hq' heq; omega
      · right; exact ⟨k, hk, heq.2.1⟩
      · clear * - hq' heq hN_nh; omega
    rcases hcls_q w1 wA h1 with ⟨w01, hk1⟩ | ⟨k1, hk1, rfl⟩ <;>
    rcases hcls_q w2 wB h2 with ⟨w02, hk2⟩ | ⟨k2, hk2, rfl⟩
    · rcases hmem_e _ h3 with ⟨e0, he0, heq⟩ | ⟨k, hk, heq | heq | heq | heq | heq⟩ <;> simp only [Prod.mk.injEq] at heq
      · exact hinv.2.2.2.2.2.1 q w1 w2 hq' ⟨w01, hkeep_sub _ hk1⟩ ⟨w02, hkeep_sub _ hk2⟩ e0.2.2
          (by rcases e0 with ⟨a, b, c⟩; simp only at heq; rw [heq.1, heq.2.1]; exact hkeep_sub _ he0)
      · exact (hno_keep (pairs[k]'hk) (List.getElem_mem hk) (q, w1, w01) hk1 hq').1 (show (q, w1, w01).2.1 = (pairs[k]'hk).2.1 from heq.1)
      · have h0 := hE_wf _ (hkeep_sub _ hk2); dsimp only at h0; clear * - h0 heq; omega
      · have h0 := hE_wf _ (hkeep_sub _ hk2); dsimp only at h0; clear * - h0 heq; omega
      · have h0 := hE_wf _ (hkeep_sub _ hk2); dsimp only at h0; clear * - h0 heq; omega
      · have h0 := hE_wf _ (hkeep_sub _ hk2); dsimp only at h0; clear * - h0 heq; omega
    · rcases hmem_e _ h3 with ⟨e0, he0, heq⟩ | ⟨k, hk, heq | heq | heq | heq | heq⟩ <;> simp only [Prod.mk.injEq] at heq
      · have h0 := hE_wf e0 (hkeep_sub e0 he0); clear * - h0 heq; omega
      · have hv := hpairs_valid _ (List.getElem_mem hk); clear * - hv heq; omega
      · clear * - heq; omega
      · clear * - heq; omega
      · have hnh := hinv.2.2.1 _ (hkeep_sub _ hk1); have hv := hpairs_valid _ (List.getElem_mem hk); dsimp only at hnh; clear * - hnh hv heq; omega
      · have h0 := hE_wf _ (hkeep_sub _ hk1); dsimp only at h0; clear * - h0 heq; omega
    · rcases hmem_e _ h3 with ⟨e0, he0, heq⟩ | ⟨k, hk, heq | heq | heq | heq | heq⟩ <;> simp only [Prod.mk.injEq] at heq
      · have h0 := hE_wf e0 (hkeep_sub e0 he0); clear * - h0 heq; omega
      · have hv := hpairs_valid _ (List.getElem_mem hk); clear * - hv heq; omega
      · have hv := hpairs_valid _ (List.getElem_mem hk); clear * - hv heq; omega
      · have hv := hpairs_valid _ (List.getElem_mem hk); clear * - hv heq; omega
      · have hv := hpairs_valid _ (List.getElem_mem hk); clear * - hv heq hN_nh; omega
      · clear * - heq; omega
    · rcases hmem_e _ h3 with ⟨e0, he0, heq⟩ | ⟨k, hk, heq | heq | heq | heq | heq⟩ <;> simp only [Prod.mk.injEq] at heq
      · have h0 := hE_wf e0 (hkeep_sub e0 he0); clear * - h0 heq; omega
      · have hv := hpairs_valid _ (List.getElem_mem hk); clear * - hv heq; omega
      · clear * - heq; omega
      · clear * - heq; omega
      · have hv := hpairs_valid _ (List.getElem_mem hk); clear * - hv heq hN_nh; omega
      · clear * - heq; omega
  have hstar_inv : G'.StarInv (10 * R + 2) :=
    ⟨hwf', hrad', hno_hub, fun v hv => (hnonhub_props v hv).1, fun v hv => (hnonhub_props v hv).2,
     hno_tri, by dsimp only [G', forkStepStruct]; clear * - hgap; omega⟩
  -- 7. Hub degree halving: `G'.deg q = (G.deg q + 1) / 2`!
  have hhub_deg : ∀ q < G'.nHub, G'.deg q = (G.deg q + 1) / 2 := fun q hq => by
    have hq' : q < G.nHub := hq
    have hG_deg : G.deg q = (G.edges.filter fun e => decide (e.1 = q)).length := by
      dsimp only [StarGridInt.deg]; congr 1
      apply List.filter_congr; intro e he
      have hnh := hinv.2.2.1 e he; simp [show e.2.1 ≠ q by clear * - hnh hq'; omega]
    have hkeep_deg : (keep.filter fun e => decide (e.1 = q ∨ e.2.1 = q)).length = (keep.filter fun e => decide (e.1 = q)).length := by
      congr 1; apply List.filter_congr; intro e he
      have hnh := hinv.2.2.1 e (hkeep_sub e he); simp [show e.2.1 ≠ q by clear * - hnh hq'; omega]
    have hfork_deg : ((List.range M).map fun k =>
        let pr := pairs[k]?.getD (0, 0, 0, 0, 0)
        ([(pr.2.1, pr.2.2.2.1, 4 * pr.2.2.1 * pr.2.2.2.2),
          (pr.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.1),
          (pr.2.2.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.2.2),
          (pr.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)),
          (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))].filter fun e => decide (e.1 = q ∨ e.2.1 = q)).length).sum =
        (pairs.filter fun pr => decide (pr.1 = q)).length := by
      have hgen : ∀ l : List ℕ, (∀ k ∈ l, k < M) →
          (l.map fun k =>
            let pr := pairs[k]?.getD (0, 0, 0, 0, 0)
            ([(pr.2.1, pr.2.2.2.1, 4 * pr.2.2.1 * pr.2.2.2.2),
              (pr.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.1),
              (pr.2.2.2.1, G.N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.2.2),
              (pr.1, G.N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)),
              (G.N + 2 * k, G.N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))].filter fun e => decide (e.1 = q ∨ e.2.1 = q)).length).sum =
          (l.filter fun k => decide ((pairs[k]?.getD (0, 0, 0, 0, 0)).1 = q)).length := by
        intro l hl; induction l with
        | nil => simp
        | cons k tl ih =>
          have hkM := hl k (List.mem_cons_self ..)
          have hget : pairs[k]?.getD (0, 0, 0, 0, 0) = pairs[k]'hkM := by rw [List.getElem?_eq_getElem hkM]; rfl
          have hv := hpairs_valid _ (List.getElem_mem hkM)
          have h1 : (pairs[k]'hkM).2.1 ≠ q := by clear * - hv hq'; omega
          have h2 : (pairs[k]'hkM).2.2.2.1 ≠ q := by clear * - hv hq'; omega
          have h3 : G.N + 2 * k ≠ q := by clear * - hN_nh hq'; omega
          have h4 : G.N + 2 * k + 1 ≠ q := by clear * - hN_nh hq'; omega
          rw [List.map_cons, List.sum_cons, List.filter_cons, hget, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
          by_cases hpr : (pairs[k]'hkM).1 = q <;> simp [h1, h2, h3, h4, hpr]; omega
      rw [hgen (List.range M) (fun k hk => List.mem_range.mp hk)]
      have hmap_eq : pairs = (List.range M).map fun k => pairs[k]?.getD (0, 0, 0, 0, 0) := by
        apply List.ext_getElem (by simp [M]); intro k hk _; simp [List.getElem?_eq_getElem (by simpa using hk)]
      conv_rhs => rw [hmap_eq]
      rw [List.filter_map, List.length_map]; rfl
    rw [hG_deg]; dsimp only [StarGridInt.deg]; rw [hgen_fl]; dsimp only; rw [hkeep_deg, hfork_deg, add_comm]
    exact hhub_halve q hq'
  exact ⟨hflat, hstar_inv,
    by dsimp only [G', forkStepStruct, M, pairs] at *; clear * - hlen_eq; omega,
    by rw [he_len]; dsimp only [keep, pairs, M] at *; clear * - hlen_eq; omega,
    hhub_deg, forkStepStruct_dimerW G hinv,
    by dsimp only [G', forkStepStruct]; clear * - hgap; omega,
    by dsimp only [G', forkStepStruct]; have := Int.natAbs_add_le (4 * G.alpha) 1; rw [Int.natAbs_mul, show (4 : ℤ).natAbs = 4 from rfl] at this; exact this,
    by dsimp only [G', forkStepStruct]; have := Int.natAbs_sub_le (4 * G.beta) 1; rw [Int.natAbs_mul, show (4 : ℤ).natAbs = 4 from rfl] at this; exact this,
    fun hwf_g' => forkStepStruct_spectral G hinv hgap hwf_g'⟩

/-- Explicit polynomial `dimerW` recurrence for `k` parallel dimer rounds (`U ↦ 10^21 * U^21`). -/
def dimerWIter : ℕ → ℕ → ℕ
  | 0, U => U
  | k + 1, U => dimerWIter k (10 ^ 21 * U ^ 21)

lemma dimerWIter_mono (k : ℕ) : ∀ {a b : ℕ}, a ≤ b → dimerWIter k a ≤ dimerWIter k b := by
  induction k with
  | zero => intro _ _ h; exact h
  | succ k ih =>
    intro a b hab; dsimp only [dimerWIter]
    exact ih (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab 21))

lemma dimerWIter_poly (k : ℕ) :
    ∃ C : ℕ, ∀ U : ℕ, 1 ≤ U → dimerWIter k U ≤ C * U ^ (21 ^ k) := by
  induction k with
  | zero => exact ⟨1, fun U _ => by simp [dimerWIter]⟩
  | succ k ih =>
    rcases ih with ⟨Ck, hCk⟩
    refine ⟨Ck * (10 ^ 21) ^ (21 ^ k), fun U hU1 => ?_⟩
    dsimp only [dimerWIter]
    have h1 : 1 ≤ 10 ^ 21 * U ^ 21 := Nat.mul_pos (by decide) (pow_pos (by omega) 21)
    have h2 := hCk _ h1
    have h3 : (10 ^ 21 * U ^ 21) ^ (21 ^ k) = (10 ^ 21) ^ (21 ^ k) * U ^ (21 ^ (k + 1)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, show 21 * 21 ^ k = 21 ^ (k + 1) by rw [pow_succ']]
    rw [h3, ← mul_assoc] at h2; exact h2

lemma halveCeil_iter_le (k : ℕ) : ∀ d : ℕ, d ≤ 2 ^ k → (fun x => (x + 1) / 2)^[k] d ≤ 1 := by
  induction k with
  | zero => intro d hd; simpa using hd
  | succ k ih =>
    intro d hd
    rw [Function.iterate_succ_apply]
    apply ih
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    omega

/-- **Complete Specification of Full Stage 7 (`stage7Struct R` / `stage7Flat R`)**:
    reduces any `R`-local `GridHeisInt` to a degree-`≤ 3`, `deg3Radius R`-local `StarGridInt`
    (hence `GridHeisInt`) with polynomial vertex/edge/weight bounds and exact YES/NO soundness! -/
theorem stage7Struct_spec (R : ℕ) (G : GridHeisInt) (hwf : G.WellFormed)
    (hrad : ∀ e (he : e ∈ G.edges),
      |(G.sites[e.1]'(by have h0 := hwf.2.2.1 e he; have hs : G.sites.length = G.N := hwf.1; omega)).1 -
        (G.sites[e.2.1]'(by have h0 := hwf.2.2.1 e he; have hs : G.sites.length = G.N := hwf.1; omega)).1| ≤ (R : ℤ) ∧
      |(G.sites[e.1]'(by have h0 := hwf.2.2.1 e he; have hs : G.sites.length = G.N := hwf.1; omega)).2 -
        (G.sites[e.2.1]'(by have h0 := hwf.2.2.1 e he; have hs : G.sites.length = G.N := hwf.1; omega)).2| ≤ (R : ℤ))
    (hgap : G.alpha + 4 ≤ G.beta) :
    let G' := stage7Struct R G
    let K := deg3Rounds R
    stage7Flat R (gridHeisIntToNatList G) = starGridIntToNatList G' ∧
    G'.StarInv (deg3Radius R) ∧
    (∀ u < G'.N, G'.deg u ≤ 3) ∧
    G'.N ≤ G.N + 3 ^ (K + 1) * G.edges.length ∧
    G'.edges.length ≤ 3 ^ (K + 1) * G.edges.length ∧
    dimerW G'.constShift G'.edges ≤ dimerWIter (K + 1) ((G.edges.length + 1) * dimerW G.constShift G.edges) ∧
    G'.alpha + 4 ≤ G'.beta ∧
    G'.alpha.natAbs ≤ 4 ^ (K + 1) * (G.alpha.natAbs + 1) ∧
    G'.beta.natAbs ≤ 4 ^ (K + 1) * (G.beta.natAbs + 1) ∧
    ∀ (hwf_g' : G'.toGridHeisInt.WellFormed),
      (groundEnergy (G.toSignedHeisHam hwf).toMatrix ≤ (G.alpha : ℝ) →
        groundEnergy (G'.toGridHeisInt.toSignedHeisHam hwf_g').toMatrix ≤ (G'.alpha : ℝ)) ∧
      ((G.beta : ℝ) ≤ groundEnergy (G.toSignedHeisHam hwf).toMatrix →
        (G'.beta : ℝ) ≤ groundEnergy (G'.toGridHeisInt.toSignedHeisHam hwf_g').toMatrix) := by
  intro G' K
  obtain ⟨hflat0, hinv0, hN0, hE0, hdeg0, hW0, ha0, hb0, hsp0⟩ := starSplitStruct_spec R G hwf hrad hgap
  have hgap0 : (starSplitStruct R G).alpha + 4 ≤ (starSplitStruct R G).beta := by
    dsimp only [starSplitStruct]; clear * - hgap; omega
  have hiter : ∀ (k : ℕ) (S : StarGridInt) (R0 : ℕ) (hinv : S.StarInv R0) (hgp : S.alpha + 4 ≤ S.beta),
      let Sk := forkStepStruct^[k] S
      forkStepFlat^[k] (starGridIntToNatList S) = starGridIntToNatList Sk ∧
      Sk.StarInv (forkRadius k R0) ∧
      Sk.nHub = S.nHub ∧
      Sk.N ≤ S.N + (3 ^ k - 1) * S.edges.length ∧
      Sk.edges.length ≤ 3 ^ k * S.edges.length ∧
      (∀ q < Sk.nHub, Sk.deg q = (fun x => (x + 1) / 2)^[k] (S.deg q)) ∧
      (Sk.edges.length + 1) * dimerW Sk.constShift Sk.edges ≤
        dimerWIter k ((S.edges.length + 1) * dimerW S.constShift S.edges) ∧
      Sk.alpha + 4 ≤ Sk.beta ∧
      Sk.alpha.natAbs ≤ 4 ^ k * (S.alpha.natAbs + 1) ∧
      Sk.beta.natAbs ≤ 4 ^ k * (S.beta.natAbs + 1) ∧
      ∀ (hwfk : Sk.toGridHeisInt.WellFormed),
        (groundEnergy (S.toGridHeisInt.toSignedHeisHam hinv.1.1).toMatrix ≤ (S.alpha : ℝ) →
          groundEnergy (Sk.toGridHeisInt.toSignedHeisHam hwfk).toMatrix ≤ (Sk.alpha : ℝ)) ∧
        ((S.beta : ℝ) ≤ groundEnergy (S.toGridHeisInt.toSignedHeisHam hinv.1.1).toMatrix →
          (Sk.beta : ℝ) ≤ groundEnergy (Sk.toGridHeisInt.toSignedHeisHam hwfk).toMatrix) := by
    intro k; induction k with
    | zero =>
      intro S R0 hinv hgp
      refine ⟨rfl, hinv, rfl, by simp, by simp, fun q _ => rfl, by simp [dimerWIter], hgp, by simp, by simp,
        fun _ => ⟨id, id⟩⟩
    | succ k ih =>
      intro S R0 hinv hgp
      obtain ⟨hfl1, hinv1, hN1, hE1, hdeg1, hW1, hgp1, ha1, hb1, hsp1⟩ := forkStepStruct_spec R0 S hinv hgp
      obtain ⟨hflk, hinvk, hnhk, hNk, hEk, hdegk, hWk, hgpk, hak, hbk, hspk⟩ := ih (forkStepStruct S) (10 * R0 + 2) hinv1 hgp1
      have hS1_nh : (forkStepStruct S).nHub = S.nHub := rfl
      refine ⟨by rw [Function.iterate_succ_apply, hfl1, hflk]; rfl,
        hinvk, hnhk.trans hS1_nh, ?_, ?_, ?_, ?_, hgpk, ?_, ?_, ?_⟩
      · have h1 : (forkStepStruct^[k + 1] S).N ≤ (S.N + S.edges.length) + (3 ^ k - 1) * (3 * S.edges.length) :=
          le_trans hNk (Nat.add_le_add hN1 (Nat.mul_le_mul_left _ hE1))
        have h3p : 1 ≤ 3 ^ k := one_le_pow₀ (by decide)
        have h3s : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
        have hcoeff : 1 + (3 ^ k - 1) * 3 ≤ 3 ^ (k + 1) - 1 := by clear * - h3p h3s; omega
        have h2 : S.edges.length + (3 ^ k - 1) * (3 * S.edges.length) = (1 + (3 ^ k - 1) * 3) * S.edges.length := by ring
        have h3 := Nat.mul_le_mul_right S.edges.length hcoeff
        clear * - h1 h2 h3; omega
      · calc (forkStepStruct^[k + 1] S).edges.length
            ≤ 3 ^ k * (3 * S.edges.length) := le_trans hEk (Nat.mul_le_mul_left _ hE1)
          _ = 3 ^ (k + 1) * S.edges.length := by rw [pow_succ]; ring
      · intro q hq
        have hq1 : q < (forkStepStruct^[k] (forkStepStruct S)).nHub := hq
        have hq0 : q < S.nHub := by rw [← hS1_nh, ← hnhk]; exact hq1
        change (forkStepStruct^[k] (forkStepStruct S)).deg q = (fun x => (x + 1) / 2)^[k + 1] (S.deg q)
        rw [Function.iterate_succ_apply, hdegk q hq1, hdeg1 q hq0]
      · set U := (S.edges.length + 1) * dimerW S.constShift S.edges
        have hW_pos : 1 ≤ dimerW S.constShift S.edges := by unfold dimerW; omega
        have hE1_U : (forkStepStruct S).edges.length + 1 ≤ 3 * U := by
          have h1 : S.edges.length + 1 ≤ U := Nat.le_mul_of_pos_right _ hW_pos
          clear * - hE1 h1; omega
        have hstep : ((forkStepStruct S).edges.length + 1) * dimerW (forkStepStruct S).constShift (forkStepStruct S).edges ≤
            10 ^ 21 * U ^ 21 := by
          have h1 := Nat.mul_le_mul hE1_U hW1
          have h2 : 3 * U * (10 ^ 20 * U ^ 20) = 3 * 10 ^ 20 * U ^ 21 := by ring
          have h3 : 3 * 10 ^ 20 * U ^ 21 ≤ 10 ^ 21 * U ^ 21 := Nat.mul_le_mul_right _ (by decide)
          clear * - h1 h2 h3; omega
        exact le_trans hWk (dimerWIter_mono k hstep)
      · have h1 : (forkStepStruct S).alpha.natAbs + 1 ≤ 4 * (S.alpha.natAbs + 1) := by clear * - ha1; omega
        calc (forkStepStruct^[k + 1] S).alpha.natAbs
            ≤ 4 ^ k * (4 * (S.alpha.natAbs + 1)) := le_trans hak (Nat.mul_le_mul_left _ h1)
          _ = 4 ^ (k + 1) * (S.alpha.natAbs + 1) := by rw [pow_succ]; ring
      · have h1 : (forkStepStruct S).beta.natAbs + 1 ≤ 4 * (S.beta.natAbs + 1) := by clear * - hb1; omega
        calc (forkStepStruct^[k + 1] S).beta.natAbs
            ≤ 4 ^ k * (4 * (S.beta.natAbs + 1)) := le_trans hbk (Nat.mul_le_mul_left _ h1)
          _ = 4 ^ (k + 1) * (S.beta.natAbs + 1) := by rw [pow_succ]; ring
      · intro hwfk
        exact ⟨fun h => (hspk hwfk).1 ((hsp1 hinv1.1.1).1 h), fun h => (hspk hwfk).2 ((hsp1 hinv1.1.1).2 h)⟩
  obtain ⟨hflK, hinvK, hnhK, hNK, hEK, hdegK, hWK, hgpK, haK, hbK, hspK⟩ :=
    hiter K (starSplitStruct R G) ((2 * R + 5) * R) hinv0 hgap0
  have hS0_nh : (starSplitStruct R G).nHub = G.N := rfl
  refine ⟨by change forkStepFlat^[K] (starSplitFlat R (gridHeisIntToNatList G)) = starGridIntToNatList (forkStepStruct^[K] (starSplitStruct R G)); rw [hflat0, hflK],
    hinvK, ?_, ?_, ?_, ?_, hgpK, ?_, ?_, ?_⟩
  · intro u hu
    by_cases hq : u < G'.nHub
    · have hq0 : u < (starSplitStruct R G).nHub := by rwa [← hnhK]
      change (forkStepStruct^[K] (starSplitStruct R G)).deg u ≤ 3
      rw [hdegK u hq]
      have hd_le : (starSplitStruct R G).deg u ≤ 2 ^ K :=
        le_trans (hdeg0 u hq0) (Nat.le_pow_clog (by decide : 1 < 2) ((2 * R + 1) ^ 2))
      have h1 := halveCeil_iter_le K ((starSplitStruct R G).deg u) hd_le
      omega
    · have h2 := hinvK.2.2.2.2.1 u (Nat.le_of_not_lt hq)
      split_ifs at h2 <;> exact le_trans h2 (by decide)
  · have h1 : G'.N ≤ (G.N + 2 * G.edges.length) + (3 ^ K - 1) * (3 * G.edges.length) := by
      rw [← hN0, ← hE0]; exact hNK
    have h3p : 1 ≤ 3 ^ K := one_le_pow₀ (by decide)
    have h3s : 3 ^ (K + 1) = 3 * 3 ^ K := by rw [pow_succ']
    have hcoeff : 2 + (3 ^ K - 1) * 3 ≤ 3 ^ (K + 1) := by clear * - h3p h3s; omega
    have h2 : 2 * G.edges.length + (3 ^ K - 1) * (3 * G.edges.length) = (2 + (3 ^ K - 1) * 3) * G.edges.length := by ring
    have h3 := Nat.mul_le_mul_right G.edges.length hcoeff
    clear * - h1 h2 h3; omega
  · calc G'.edges.length ≤ 3 ^ K * (3 * G.edges.length) := by rw [← hE0]; exact hEK
      _ = 3 ^ (K + 1) * G.edges.length := by rw [pow_succ]; ring
  · set U := (G.edges.length + 1) * dimerW G.constShift G.edges
    have hW_pos : 1 ≤ dimerW G.constShift G.edges := by unfold dimerW; omega
    have hE0_U : (starSplitStruct R G).edges.length + 1 ≤ 3 * U := by
      have h1 : G.edges.length + 1 ≤ U := Nat.le_mul_of_pos_right _ hW_pos
      clear * - hE0 h1; omega
    have hstep0 : ((starSplitStruct R G).edges.length + 1) * dimerW (starSplitStruct R G).constShift (starSplitStruct R G).edges ≤
        10 ^ 21 * U ^ 21 := by
      have h1 := Nat.mul_le_mul hE0_U hW0
      have h2 : 3 * U * (10 ^ 20 * U ^ 20) = 3 * 10 ^ 20 * U ^ 21 := by ring
      have h3 : 3 * 10 ^ 20 * U ^ 21 ≤ 10 ^ 21 * U ^ 21 := Nat.mul_le_mul_right _ (by decide)
      clear * - h1 h2 h3; omega
    have h1 := le_trans hWK (dimerWIter_mono K hstep0)
    exact le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) h1
  · have h1 : (starSplitStruct R G).alpha.natAbs + 1 ≤ 4 * (G.alpha.natAbs + 1) := by clear * - ha0; omega
    calc G'.alpha.natAbs ≤ 4 ^ K * (4 * (G.alpha.natAbs + 1)) := le_trans haK (Nat.mul_le_mul_left _ h1)
      _ = 4 ^ (K + 1) * (G.alpha.natAbs + 1) := by rw [pow_succ]; ring
  · have h1 : (starSplitStruct R G).beta.natAbs + 1 ≤ 4 * (G.beta.natAbs + 1) := by clear * - hb0; omega
    calc G'.beta.natAbs ≤ 4 ^ K * (4 * (G.beta.natAbs + 1)) := le_trans hbK (Nat.mul_le_mul_left _ h1)
      _ = 4 ^ (K + 1) * (G.beta.natAbs + 1) := by rw [pow_succ]; ring
  · intro hwf_g'
    exact ⟨fun h => (hspK hwf_g').1 ((hsp0 hinv0.1.1).1 h), fun h => (hspK hwf_g').2 ((hsp0 hinv0.1.1).2 h)⟩

/-! ### 6B.2b: `BImp` Compiler & `PolyTimeComputable` for Stage 7B (`forkStepFlat`, `stage7Flat`) -/

lemma natListToStarGridInt?_eq_some {xs : List ℕ} {G : StarGridInt}
    (h : natListToStarGridInt? xs = some G) :
    6 ≤ xs.length ∧
    xs.length = 6 + 2 * G.N + 3 * G.edges.length ∧
    G.nHub ≤ G.N ∧
    xs[0]?.getD 0 = G.N ∧
    xs[1]?.getD 0 = G.edges.length ∧
    decZ (xs[2]?.getD 0) = G.constShift ∧
    decZ (xs[3]?.getD 0) = G.alpha ∧
    decZ (xs[4]?.getD 0) = G.beta ∧
    xs[5]?.getD 0 = G.nHub ∧
    G.sites = ((List.range G.N).map fun q =>
      (decZ (xs[6 + 2 * q]?.getD 0), decZ (xs[6 + 2 * q + 1]?.getD 0))) ∧
    G.edges = ((List.range G.edges.length).map fun j =>
      let base := 6 + 2 * G.N + 3 * j
      (xs[base]?.getD 0, xs[base + 1]?.getD 0, decZ (xs[base + 2]?.getD 0))) ∧
    (∀ e ∈ G.edges, e.1 < e.2.1 ∧ e.2.1 < G.N) := by
  unfold natListToStarGridInt? at h
  dsimp only at h
  split_ifs at h with h6 hlen hall
  · injection h with hG; subst hG
    simp only [List.length_map, List.length_range] at *
    refine ⟨h6, hlen.1, hlen.2, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    intro e he; exact of_decide_eq_true (List.all_eq_true.mp hall e he)

/-- `BImp` validator for `natListToStarGridInt?`: sets `r1 = 1` iff valid, else `r1 = 0`.
    On valid input also sets `r2 = N`, `r3 = E`, `r4 = nHub`. Preserves `mem`, `r0`, `r14`. -/
def starGridValidateBImp : BImp :=
  bSeq [
    .assign 1 (.const 0),
    .ifNz (.lt (.const 5) (.reg 0))
      (bSeq [
        .assign 2 (.load (.const 0)),
        .assign 3 (.load (.const 1)),
        .assign 4 (.load (.const 5)),
        .assign 5 (.add (.const 6) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 3)))),
        .ifNz (.eq (.reg 0) (.reg 5))
          (.ifNz (.lt (.reg 4) (.add (.reg 2) (.const 1)))
            (bSeq [
              .assign 1 (.const 1),
              .forLoop 6 7 (.reg 3) (bSeq [
                .assign 8 (.add (.const 6) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 6)))),
                .assign 9 (.load (.reg 8)),
                .assign 10 (.load (.add (.reg 8) (.const 1))),
                .ifNz (.lt (.reg 9) (.reg 10))
                  (.ifNz (.lt (.reg 10) (.reg 2)) .skip (.assign 1 (.const 0)))
                  (.assign 1 (.const 0))
              ])
            ])
            .skip)
          .skip
      ])
      .skip
  ]

lemma starGridValidateBImp_ok : starGridValidateBImp.ok = true := by
  simp [starGridValidateBImp, bSeq, BImp.ok, BImp.writesReg, RExpr.depth]

lemma starGridValidateBImp_run {xs : List ℕ} {s : ImpState} {V M : ℕ}
    (hr0 : s.regs 0 = xs.length) (hr14 : s.regs 14 = 0)
    (hin : ∀ i (hi : i < xs.length), memRead s.mem i = xs[i]'hi)
    (hV_xs : ∀ i (hi : i < xs.length), xs[i]'hi ≤ V)
    (hV_len : 6 + 6 * xs.length + 10 ≤ V)
    (hV_hdr : 6 ≤ xs.length → 6 + 2 * (xs[0]?.getD 0) + 3 * (xs[1]?.getD 0) + 10 ≤ V) :
    ∃ s', starGridValidateBImp.Run s s' (35 * xs.length + 60) V M ∧
      s'.out = s.out ∧ s'.mem = s.mem ∧ s'.regs 0 = xs.length ∧ s'.regs 14 = 0 ∧
      match natListToStarGridInt? xs with
      | none => s'.regs 1 = 0
      | some G => s'.regs 1 = 1 ∧ s'.regs 2 = G.N ∧ s'.regs 3 = G.edges.length ∧ s'.regs 4 = G.nHub := by
  obtain ⟨s1, hs1_eq, hs1_o, hs1_m, hs1_s, hs1_u⟩ := exists_setReg s 1 0
  have hp1 := imp_assign_step (dst := 1) (e := .const 0) (V := V) (M := M) hs1_eq rfl (by simp [RExpr.maxVal])
  have hs1_r0 : s1.regs 0 = xs.length := (hs1_u 0 (ne_of_beq_false rfl)).trans hr0
  have hs1_r14 : s1.regs 14 = 0 := (hs1_u 14 (ne_of_beq_false rfl)).trans hr14
  have hlt5_V : RExpr.maxVal s1.regs s1.mem (.lt (.const 5) (.reg 0)) ≤ V := by
    simp only [RExpr.maxVal, hs1_r0]; repeat' apply max_le
    all_goals (clear * - hV_len; omega)
  by_cases h6 : 6 ≤ xs.length
  · have h5lt : (if 5 < xs.length then 1 else 0) = 1 := by simp [show 5 < xs.length by omega]
    have hV_h := hV_hdr h6
    set N := xs[0]?.getD 0; set E := xs[1]?.getD 0; set nHub := xs[5]?.getD 0
    have hN_eq : xs[0]'(by omega) = N := by dsimp only [N]; rw [List.getElem?_eq_getElem (by omega)]; rfl
    have hE_eq : xs[1]'(by omega) = E := by dsimp only [E]; rw [List.getElem?_eq_getElem (by omega)]; rfl
    have hnh_eq : xs[5]'(by omega) = nHub := by dsimp only [nHub]; rw [List.getElem?_eq_getElem (by omega)]; rfl
    have hnh_le : nHub ≤ V := by rw [← hnh_eq]; exact hV_xs 5 (by omega)
    obtain ⟨s2, hs2_eq, hs2_o, hs2_m, hs2_s, hs2_u⟩ := exists_setReg s1 2 N
    have hp2 := imp_assign_step (dst := 2) (e := .load (.const 0)) (V := V) (M := M) hs2_eq
      (by simp only [RExpr.eval, hs1_m, hin 0 (by omega), hN_eq])
      (by simp only [RExpr.maxVal, RExpr.eval, hs1_m, hin 0 (by omega), hN_eq]; apply max_le <;> (clear * - hV_h; omega))
    obtain ⟨s3, hs3_eq, hs3_o, hs3_m, hs3_s, hs3_u⟩ := exists_setReg s2 3 E
    have hp3 := imp_assign_step (dst := 3) (e := .load (.const 1)) (V := V) (M := M) hs3_eq
      (by simp only [RExpr.eval, hs2_m, hs1_m, hin 1 (by omega), hE_eq])
      (by simp only [RExpr.maxVal, RExpr.eval, hs2_m, hs1_m, hin 1 (by omega), hE_eq]; apply max_le <;> (clear * - hV_h; omega))
    obtain ⟨s4, hs4_eq, hs4_o, hs4_m, hs4_s, hs4_u⟩ := exists_setReg s3 4 nHub
    have hp4 := imp_assign_step (dst := 4) (e := .load (.const 5)) (V := V) (M := M) hs4_eq
      (by simp only [RExpr.eval, hs3_m, hs2_m, hs1_m, hin 5 (by omega), hnh_eq])
      (by simp only [RExpr.maxVal, RExpr.eval, hs3_m, hs2_m, hs1_m, hin 5 (by omega), hnh_eq]; apply max_le <;> (clear * - hnh_le hV_len; omega))
    have hs4_r0 : s4.regs 0 = xs.length := (hs4_u 0 (ne_of_beq_false rfl)).trans ((hs3_u 0 (ne_of_beq_false rfl)).trans ((hs2_u 0 (ne_of_beq_false rfl)).trans hs1_r0))
    have hs4_r1 : s4.regs 1 = 0 := (hs4_u 1 (ne_of_beq_false rfl)).trans ((hs3_u 1 (ne_of_beq_false rfl)).trans ((hs2_u 1 (ne_of_beq_false rfl)).trans hs1_s))
    have hs4_r2 : s4.regs 2 = N := (hs4_u 2 (ne_of_beq_false rfl)).trans ((hs3_u 2 (ne_of_beq_false rfl)).trans hs2_s)
    have hs4_r3 : s4.regs 3 = E := (hs4_u 3 (ne_of_beq_false rfl)).trans hs3_s
    have hs4_r4 : s4.regs 4 = nHub := hs4_s
    have hs4_r14 : s4.regs 14 = 0 := (hs4_u 14 (ne_of_beq_false rfl)).trans ((hs3_u 14 (ne_of_beq_false rfl)).trans ((hs2_u 14 (ne_of_beq_false rfl)).trans hs1_r14))
    have hs4_m' : s4.mem = s.mem := hs4_m.trans (hs3_m.trans (hs2_m.trans hs1_m))
    have hs4_o' : s4.out = s.out := hs4_o.trans (hs3_o.trans (hs2_o.trans hs1_o))
    obtain ⟨s5, hs5_eq, hs5_o, hs5_m, hs5_s, hs5_u⟩ := exists_setReg s4 5 (6 + (2 * N + 3 * E))
    have hp5 := imp_assign_step (dst := 5) (e := .add (.const 6) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 3)))) (V := V) (M := M) hs5_eq
      (by simp only [RExpr.eval, hs4_r2, hs4_r3])
      (by simp only [RExpr.maxVal, RExpr.eval, hs4_r2, hs4_r3]; repeat' apply max_le
          all_goals (clear * - hV_h; omega))
    have hs5_r0 : s5.regs 0 = xs.length := (hs5_u 0 (ne_of_beq_false rfl)).trans hs4_r0
    have hs5_r1 : s5.regs 1 = 0 := (hs5_u 1 (ne_of_beq_false rfl)).trans hs4_r1
    have hs5_r2 : s5.regs 2 = N := (hs5_u 2 (ne_of_beq_false rfl)).trans hs4_r2
    have hs5_r3 : s5.regs 3 = E := (hs5_u 3 (ne_of_beq_false rfl)).trans hs4_r3
    have hs5_r4 : s5.regs 4 = nHub := (hs5_u 4 (ne_of_beq_false rfl)).trans hs4_r4
    have hs5_r14 : s5.regs 14 = 0 := (hs5_u 14 (ne_of_beq_false rfl)).trans hs4_r14
    have hs5_m' : s5.mem = s.mem := hs5_m.trans hs4_m'
    have hs5_o' : s5.out = s.out := hs5_o.trans hs4_o'
    have hV_eqc : RExpr.maxVal s5.regs s5.mem (.eq (.reg 0) (.reg 5)) ≤ V := by
      simp only [RExpr.maxVal, hs5_r0, hs5_s]; repeat' apply max_le
      all_goals (clear * - hV_len hV_h; omega)
    by_cases hlen : xs.length = 6 + 2 * N + 3 * E
    · have heq1 : (if xs.length = 6 + (2 * N + 3 * E) then 1 else 0) = 1 := by simp [show xs.length = 6 + (2 * N + 3 * E) by omega]
      have hV_nhc : RExpr.maxVal s5.regs s5.mem (.lt (.reg 4) (.add (.reg 2) (.const 1))) ≤ V := by
        simp only [RExpr.maxVal, RExpr.eval, hs5_r4, hs5_r2]; repeat' apply max_le
        all_goals (clear * - hnh_le hV_h; omega)
      by_cases hnh : nHub ≤ N
      · have hnh1 : (if nHub < N + 1 then 1 else 0) = 1 := by simp [show nHub < N + 1 by omega]
        obtain ⟨s6, hs6_eq, hs6_o, hs6_m, hs6_s, hs6_u⟩ := exists_setReg s5 1 1
        have hp6 := imp_assign_step (dst := 1) (e := .const 1) (V := V) (M := M) hs6_eq rfl (by simp [RExpr.maxVal]; clear * - hV_len; omega)
        set edgesList : List (ℕ × ℕ × ℤ) := (List.range E).map fun j =>
          let base := 6 + 2 * N + 3 * j
          (xs[base]?.getD 0, xs[base + 1]?.getD 0, decZ (xs[base + 2]?.getD 0))
        let body : BImp := bSeq [
          .assign 8 (.add (.const 6) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 6)))),
          .assign 9 (.load (.reg 8)),
          .assign 10 (.load (.add (.reg 8) (.const 1))),
          .ifNz (.lt (.reg 9) (.reg 10))
            (.ifNz (.lt (.reg 10) (.reg 2)) .skip (.assign 1 (.const 0)))
            (.assign 1 (.const 0))
        ]
        let okPref (k : ℕ) : Bool := (edgesList.take k).all fun e => decide (e.1 < e.2.1 ∧ e.2.1 < N)
        let Inv (k : ℕ) (st : ImpState) : Prop :=
          st.out = s.out ∧ st.mem = s.mem ∧
          st.regs 0 = xs.length ∧ st.regs 2 = N ∧ st.regs 3 = E ∧ st.regs 4 = nHub ∧ st.regs 6 = k ∧ st.regs 14 = 0 ∧
          st.regs 1 = if okPref k then 1 else 0
        have hinv0 : Inv 0 ((s6.setReg 7 E).setReg 6 0) := by
          simp only [Inv, ImpState.setReg, Function.update_self,
            Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 6),
            Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 7),
            Function.update_of_ne (ne_of_beq_false rfl : (1 : Fin 16) ≠ 6),
            Function.update_of_ne (ne_of_beq_false rfl : (1 : Fin 16) ≠ 7),
            Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 6),
            Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 7),
            Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 6),
            Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 7),
            Function.update_of_ne (ne_of_beq_false rfl : (4 : Fin 16) ≠ 6),
            Function.update_of_ne (ne_of_beq_false rfl : (4 : Fin 16) ≠ 7),
            Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 6),
            Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 7)]
          refine ⟨hs6_o.trans hs5_o', hs6_m.trans hs5_m',
            (hs6_u 0 (ne_of_beq_false rfl)).trans hs5_r0, (hs6_u 2 (ne_of_beq_false rfl)).trans hs5_r2,
            (hs6_u 3 (ne_of_beq_false rfl)).trans hs5_r3, (hs6_u 4 (ne_of_beq_false rfl)).trans hs5_r4,
            trivial, (hs6_u 14 (ne_of_beq_false rfl)).trans hs5_r14, by simp [okPref, hs6_s]⟩
        have hstep : ∀ k (hk : k < E) st, Inv k st →
            ∃ st', body.Run st st' 30 V M ∧ Inv (k + 1) (st'.setReg 6 (k + 1)) := by
          intro k hk st ⟨ho, hm, hr0', hr2', hr3', hr4', hr6', hr14', hr1'⟩
          have hbase_eq : 6 + (2 * N + 3 * k) = 6 + 2 * N + 3 * k := by omega
          have hlt0 : 6 + 2 * N + 3 * k < xs.length := by clear * - hlen hk; omega
          have hlt1 : 6 + 2 * N + 3 * k + 1 < xs.length := by clear * - hlen hk; omega
          set u := xs[6 + 2 * N + 3 * k]'hlt0
          set v := xs[6 + 2 * N + 3 * k + 1]'hlt1
          have hu_le : u ≤ V := hV_xs _ hlt0
          have hv_le : v ≤ V := hV_xs _ hlt1
          obtain ⟨q1, hq1_eq, hq1_o, hq1_m, hq1_s, hq1_u⟩ := exists_setReg st 8 (6 + 2 * N + 3 * k)
          have h1 := imp_assign_step (dst := 8) (e := .add (.const 6) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 6)))) (V := V) (M := M) hq1_eq
            (by simp only [RExpr.eval, hr2', hr6', hbase_eq])
            (by simp only [RExpr.maxVal, RExpr.eval, hr2', hr6']; repeat' apply max_le
                all_goals (clear * - hV_h hk; omega))
          obtain ⟨q2, hq2_eq, hq2_o, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 9 u
          have h2 := imp_assign_step (dst := 9) (e := .load (.reg 8)) (V := V) (M := M) hq2_eq
            (by simp only [RExpr.eval, hq1_m, hm, hq1_s, hin _ hlt0, u])
            (by simp only [RExpr.maxVal, RExpr.eval, hq1_m, hm, hq1_s, hin _ hlt0]; apply max_le <;> (clear * - hV_h hk hu_le; omega))
          have hq2_r8 : q2.regs 8 = 6 + 2 * N + 3 * k := (hq2_u 8 (ne_of_beq_false rfl)).trans hq1_s
          obtain ⟨q3, hq3_eq, hq3_o, hq3_m, hq3_s, hq3_u⟩ := exists_setReg q2 10 v
          have h3 := imp_assign_step (dst := 10) (e := .load (.add (.reg 8) (.const 1))) (V := V) (M := M) hq3_eq
            (by simp only [RExpr.eval, hq2_m, hq1_m, hm, hq2_r8, hin _ hlt1, v])
            (by simp only [RExpr.maxVal, RExpr.eval, hq2_m, hq1_m, hm, hq2_r8, hin _ hlt1]; repeat' apply max_le
                all_goals (clear * - hV_h hk hv_le; omega))
          have hq3_r0 : q3.regs 0 = xs.length := (hq3_u 0 (ne_of_beq_false rfl)).trans ((hq2_u 0 (ne_of_beq_false rfl)).trans ((hq1_u 0 (ne_of_beq_false rfl)).trans hr0'))
          have hq3_r1 : q3.regs 1 = if okPref k then 1 else 0 := (hq3_u 1 (ne_of_beq_false rfl)).trans ((hq2_u 1 (ne_of_beq_false rfl)).trans ((hq1_u 1 (ne_of_beq_false rfl)).trans hr1'))
          have hq3_r2 : q3.regs 2 = N := (hq3_u 2 (ne_of_beq_false rfl)).trans ((hq2_u 2 (ne_of_beq_false rfl)).trans ((hq1_u 2 (ne_of_beq_false rfl)).trans hr2'))
          have hq3_r3 : q3.regs 3 = E := (hq3_u 3 (ne_of_beq_false rfl)).trans ((hq2_u 3 (ne_of_beq_false rfl)).trans ((hq1_u 3 (ne_of_beq_false rfl)).trans hr3'))
          have hq3_r4 : q3.regs 4 = nHub := (hq3_u 4 (ne_of_beq_false rfl)).trans ((hq2_u 4 (ne_of_beq_false rfl)).trans ((hq1_u 4 (ne_of_beq_false rfl)).trans hr4'))
          have hq3_r9 : q3.regs 9 = u := (hq3_u 9 (ne_of_beq_false rfl)).trans hq2_s
          have hq3_r10 : q3.regs 10 = v := hq3_s
          have hq3_r14 : q3.regs 14 = 0 := (hq3_u 14 (ne_of_beq_false rfl)).trans ((hq2_u 14 (ne_of_beq_false rfl)).trans ((hq1_u 14 (ne_of_beq_false rfl)).trans hr14'))
          have hq3_m' : q3.mem = s.mem := hq3_m.trans (hq2_m.trans (hq1_m.trans hm))
          have hq3_o' : q3.out = s.out := hq3_o.trans (hq2_o.trans (hq1_o.trans ho))
          have hok_succ : okPref (k + 1) = (okPref k && decide (u < v ∧ v < N)) := by
            have hlen_el : edgesList.length = E := by simp [edgesList]
            have htake : edgesList.take (k + 1) = edgesList.take k ++ [edgesList[k]'(by omega)] :=
              List.take_succ_eq_append_getElem (by omega)
            have hel_k : edgesList[k]'(by omega) = (u, v, decZ (xs[6 + 2 * N + 3 * k + 2]?.getD 0)) := by
              simp only [edgesList, List.getElem_map, List.getElem_range]
              rw [List.getElem?_eq_getElem hlt0, List.getElem?_eq_getElem hlt1]; rfl
            dsimp only [okPref]; rw [htake, List.all_append, List.all_cons, List.all_nil, Bool.and_true, hel_k]
          have hV_c1 : RExpr.maxVal q3.regs q3.mem (.lt (.reg 9) (.reg 10)) ≤ V := by
            simp only [RExpr.maxVal, hq3_r9, hq3_r10]; repeat' apply max_le
            all_goals (clear * - hu_le hv_le hV_len; omega)
          have hV_c2 : RExpr.maxVal q3.regs q3.mem (.lt (.reg 10) (.reg 2)) ≤ V := by
            simp only [RExpr.maxVal, hq3_r10, hq3_r2]; repeat' apply max_le
            all_goals (clear * - hv_le hV_h hV_len; omega)
          have hinv_set6 : ∀ (q : ImpState), q.out = s.out → q.mem = s.mem →
              q.regs 0 = xs.length → q.regs 2 = N → q.regs 3 = E → q.regs 4 = nHub → q.regs 14 = 0 →
              q.regs 1 = (if okPref (k + 1) then 1 else 0) → Inv (k + 1) (q.setReg 6 (k + 1)) := fun q ho' hm' h0' h2' h3' h4' h14' h1' => by
            simp only [Inv, ImpState.setReg, Function.update_self,
              Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 6),
              Function.update_of_ne (ne_of_beq_false rfl : (1 : Fin 16) ≠ 6),
              Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 6),
              Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 6),
              Function.update_of_ne (ne_of_beq_false rfl : (4 : Fin 16) ≠ 6),
              Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 6)]
            exact ⟨ho', hm', h0', h2', h3', h4', trivial, h14', h1'⟩
          by_cases huv : u < v
          · by_cases hvN : v < N
            · have hif2 := BImp.Run.ifNz_true (c := .lt (.reg 10) (.reg 2)) (e := .assign 1 (.const 0))
                (by simp [RExpr.eval, hq3_r10, hq3_r2, hvN]) hV_c2 (BImp.Run.skip q3 V M)
              have hif1 := BImp.Run.ifNz_true (c := .lt (.reg 9) (.reg 10)) (e := .assign 1 (.const 0))
                (by simp [RExpr.eval, hq3_r9, hq3_r10, huv]) hV_c1 hif2
              exact ⟨q3, (h1.seq (h2.seq (h3.seq (hif1.seq (BImp.Run.skip _ V M))))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
                hinv_set6 q3 hq3_o' hq3_m' hq3_r0 hq3_r2 hq3_r3 hq3_r4 hq3_r14
                  (by rw [hok_succ, decide_eq_true ⟨huv, hvN⟩, Bool.and_true]; exact hq3_r1)⟩
            · obtain ⟨q4, hq4_eq, hq4_o, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 1 0
              have h4 := imp_assign_step (dst := 1) (e := .const 0) (V := V) (M := M) hq4_eq rfl (by simp [RExpr.maxVal])
              have hif2 := BImp.Run.ifNz_false (c := .lt (.reg 10) (.reg 2)) (t := .skip)
                (by simp [RExpr.eval, hq3_r10, hq3_r2, hvN]) hV_c2 h4
              have hif1 := BImp.Run.ifNz_true (c := .lt (.reg 9) (.reg 10)) (e := .assign 1 (.const 0))
                (by simp [RExpr.eval, hq3_r9, hq3_r10, huv]) hV_c1 hif2
              exact ⟨q4, (h1.seq (h2.seq (h3.seq (hif1.seq (BImp.Run.skip _ V M))))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
                hinv_set6 q4 (hq4_o.trans hq3_o') (hq4_m.trans hq3_m')
                  ((hq4_u 0 (ne_of_beq_false rfl)).trans hq3_r0) ((hq4_u 2 (ne_of_beq_false rfl)).trans hq3_r2)
                  ((hq4_u 3 (ne_of_beq_false rfl)).trans hq3_r3) ((hq4_u 4 (ne_of_beq_false rfl)).trans hq3_r4)
                  ((hq4_u 14 (ne_of_beq_false rfl)).trans hq3_r14)
                  (by rw [hok_succ, decide_eq_false (fun h => hvN h.2), Bool.and_false]; exact hq4_s)⟩
          · obtain ⟨q4, hq4_eq, hq4_o, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 1 0
            have h4 := imp_assign_step (dst := 1) (e := .const 0) (V := V) (M := M) hq4_eq rfl (by simp [RExpr.maxVal])
            have hif1 := BImp.Run.ifNz_false (c := .lt (.reg 9) (.reg 10))
              (t := .ifNz (.lt (.reg 10) (.reg 2)) .skip (.assign 1 (.const 0)))
              (by simp [RExpr.eval, hq3_r9, hq3_r10, huv]) hV_c1 h4
            exact ⟨q4, (h1.seq (h2.seq (h3.seq (hif1.seq (BImp.Run.skip _ V M))))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
              hinv_set6 q4 (hq4_o.trans hq3_o') (hq4_m.trans hq3_m')
                ((hq4_u 0 (ne_of_beq_false rfl)).trans hq3_r0) ((hq4_u 2 (ne_of_beq_false rfl)).trans hq3_r2)
                ((hq4_u 3 (ne_of_beq_false rfl)).trans hq3_r3) ((hq4_u 4 (ne_of_beq_false rfl)).trans hq3_r4)
                ((hq4_u 14 (ne_of_beq_false rfl)).trans hq3_r14)
                (by rw [hok_succ, decide_eq_false (fun h => huv h.1), Bool.and_false]; exact hq4_s)⟩
        obtain ⟨s7, ⟨hs7_o, hs7_m, hs7_r0, hs7_r2, hs7_r3, hs7_r4, _, hs7_r14, hs7_r1⟩, hs7_run⟩ :=
          BImp.Run.forLoop (i := 6) (limReg := 7) (lim := .reg 3) (body := body) (N := E) (K := 30) (V := V) (M := M) Inv
            (by simp [RExpr.eval, hs6_u 3 (ne_of_beq_false rfl), hs5_r3])
            (by simp [RExpr.maxVal, hs6_u 3 (ne_of_beq_false rfl), hs5_r3]; clear * - hV_h; omega)
            (by clear * - hV_h; omega) hinv0 (fun k hk st hI => by
              obtain ⟨st', hrun, hI'⟩ := hstep k hk st hI
              exact ⟨st', hrun.mono (by omega) le_rfl le_rfl, hI'⟩)
        have hok_all : okPref E = edgesList.all fun e => decide (e.1 < e.2.1 ∧ e.2.1 < N) := by
          dsimp only [okPref]; rw [List.take_of_length_le (by simp [edgesList])]
        have hif3 := BImp.Run.ifNz_true (c := .lt (.reg 4) (.add (.reg 2) (.const 1))) (e := .skip)
          (by simp [RExpr.eval, hs5_r4, hs5_r2]; omega) hV_nhc (hp6.seq (hs7_run.seq (BImp.Run.skip _ V M)))
        have hif2 := BImp.Run.ifNz_true (c := .eq (.reg 0) (.reg 5)) (e := .skip)
          (by simp [RExpr.eval, hs5_r0, hs5_s]; omega) hV_eqc hif3
        have hif1 := BImp.Run.ifNz_true (c := .lt (.const 5) (.reg 0)) (e := .skip)
          (by simp [RExpr.eval, hs1_r0]; omega) hlt5_V (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hif2.seq (BImp.Run.skip _ V M))))))
        have hfull : starGridValidateBImp.Run s s7 (35 * xs.length + 60) V M :=
          (hp1.seq (hif1.seq (BImp.Run.skip _ V M))).mono (by simp only [RExpr.steps]; clear * - hlen; omega) le_rfl le_rfl
        refine ⟨s7, hfull, hs7_o, hs7_m, hs7_r0, hs7_r14, ?_⟩
        unfold natListToStarGridInt?
        dsimp only
        rw [dif_pos h6, dif_pos ⟨hlen, hnh⟩]
        change match (if (edgesList.all fun e => decide (e.1 < e.2.1 ∧ e.2.1 < N)) = true then
          some ({ N := N, sites := (List.range N).map fun q => (decZ (xs[6 + 2 * q]?.getD 0), decZ (xs[6 + 2 * q + 1]?.getD 0)),
                  edges := edgesList, constShift := decZ (xs[2]?.getD 0), alpha := decZ (xs[3]?.getD 0), beta := decZ (xs[4]?.getD 0), nHub := nHub } : StarGridInt)
          else none) with
          | none => s7.regs 1 = 0
          | some G => s7.regs 1 = 1 ∧ s7.regs 2 = G.N ∧ s7.regs 3 = G.edges.length ∧ s7.regs 4 = G.nHub
        cases hall : edgesList.all fun e => decide (e.1 < e.2.1 ∧ e.2.1 < N)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hok_all, hall] at hs7_r1; simpa using hs7_r1
        · simp only [↓reduceIte, edgesList, List.length_map, List.length_range]
          rw [hok_all, hall] at hs7_r1
          exact ⟨by simpa using hs7_r1, hs7_r2, hs7_r3, hs7_r4⟩
      · have hdec : natListToStarGridInt? xs = none := by
          unfold natListToStarGridInt?; dsimp only; rw [dif_pos h6, dif_neg (fun h => hnh h.2)]
        have hif3 := BImp.Run.ifNz_false (c := .lt (.reg 4) (.add (.reg 2) (.const 1)))
          (t := bSeq [.assign 1 (.const 1), .forLoop 6 7 (.reg 3) (bSeq [
            .assign 8 (.add (.const 6) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 6)))),
            .assign 9 (.load (.reg 8)), .assign 10 (.load (.add (.reg 8) (.const 1))),
            .ifNz (.lt (.reg 9) (.reg 10)) (.ifNz (.lt (.reg 10) (.reg 2)) .skip (.assign 1 (.const 0))) (.assign 1 (.const 0))])])
          (by simp [RExpr.eval, hs5_r4, hs5_r2]; omega) hV_nhc (BImp.Run.skip s5 V M)
        have hif2 := BImp.Run.ifNz_true (c := .eq (.reg 0) (.reg 5)) (e := .skip)
          (by simp [RExpr.eval, hs5_r0, hs5_s]; omega) hV_eqc hif3
        have hif1 := BImp.Run.ifNz_true (c := .lt (.const 5) (.reg 0)) (e := .skip)
          (by simp [RExpr.eval, hs1_r0]; omega) hlt5_V (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hif2.seq (BImp.Run.skip _ V M))))))
        refine ⟨s5, (hp1.seq (hif1.seq (BImp.Run.skip _ V M))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
          hs5_o', hs5_m', hs5_r0, hs5_r14, by rw [hdec]; exact hs5_r1⟩
    · have hdec : natListToStarGridInt? xs = none := by
        unfold natListToStarGridInt?; dsimp only; rw [dif_pos h6, dif_neg (fun h => hlen h.1)]
      have hif2 := BImp.Run.ifNz_false (c := .eq (.reg 0) (.reg 5))
        (t := .ifNz (.lt (.reg 4) (.add (.reg 2) (.const 1)))
          (bSeq [.assign 1 (.const 1), .forLoop 6 7 (.reg 3) (bSeq [
            .assign 8 (.add (.const 6) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 6)))),
            .assign 9 (.load (.reg 8)), .assign 10 (.load (.add (.reg 8) (.const 1))),
            .ifNz (.lt (.reg 9) (.reg 10)) (.ifNz (.lt (.reg 10) (.reg 2)) .skip (.assign 1 (.const 0))) (.assign 1 (.const 0))])])
          .skip)
        (by simp [RExpr.eval, hs5_r0, hs5_s]; omega) hV_eqc (BImp.Run.skip s5 V M)
      have hif1 := BImp.Run.ifNz_true (c := .lt (.const 5) (.reg 0)) (e := .skip)
        (by simp [RExpr.eval, hs1_r0]; omega) hlt5_V (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hif2.seq (BImp.Run.skip _ V M))))))
      refine ⟨s5, (hp1.seq (hif1.seq (BImp.Run.skip _ V M))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
        hs5_o', hs5_m', hs5_r0, hs5_r14, by rw [hdec]; exact hs5_r1⟩
  · have hdec : natListToStarGridInt? xs = none := by unfold natListToStarGridInt?; dsimp only; rw [dif_neg h6]
    have hif1 := BImp.Run.ifNz_false (c := .lt (.const 5) (.reg 0))
      (t := bSeq [.assign 2 (.load (.const 0)), .assign 3 (.load (.const 1)), .assign 4 (.load (.const 5)),
        .assign 5 (.add (.const 6) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 3)))),
        .ifNz (.eq (.reg 0) (.reg 5))
          (.ifNz (.lt (.reg 4) (.add (.reg 2) (.const 1)))
            (bSeq [.assign 1 (.const 1), .forLoop 6 7 (.reg 3) (bSeq [
              .assign 8 (.add (.const 6) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 6)))),
              .assign 9 (.load (.reg 8)), .assign 10 (.load (.add (.reg 8) (.const 1))),
              .ifNz (.lt (.reg 9) (.reg 10)) (.ifNz (.lt (.reg 10) (.reg 2)) .skip (.assign 1 (.const 0))) (.assign 1 (.const 0))])])
            .skip) .skip])
      (by simp [RExpr.eval, hs1_r0]; omega) hlt5_V (BImp.Run.skip s1 V M)
    refine ⟨s1, (hp1.seq (hif1.seq (BImp.Run.skip _ V M))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
      hs1_o, hs1_m, hs1_r0, hs1_r14, by rw [hdec]; exact hs1_s⟩

/-- Setup scratch header `mem[r0..r0+8]` and output base `r13 = r0 + 10 + 3*nHub + 8*E` for `forkStepBImp`. -/
def forkSetupScratchBImp : BImp :=
  bSeq [
    .store (.reg 0) (.reg 4),
    .store (.add (.reg 0) (.const 1)) (.const 0),
    .store (.add (.reg 0) (.const 2)) (.const 0),
    .assign 5 (.add (.reg 0) (.const 10)),
    .store (.add (.reg 0) (.const 6)) (.reg 5),
    .assign 6 (.add (.reg 5) (.mul (.const 3) (.reg 4))),
    .store (.add (.reg 0) (.const 7)) (.reg 6),
    .assign 7 (.add (.reg 6) (.mul (.const 3) (.reg 3))),
    .store (.add (.reg 0) (.const 8)) (.reg 7),
    .assign 13 (.add (.reg 7) (.mul (.const 5) (.reg 3))),
    .forLoop 8 9 (.reg 4) (.store (.add (.reg 5) (.mul (.const 3) (.reg 8))) (.const 0))
  ]

lemma forkSetupScratchBImp_ok : forkSetupScratchBImp.ok = true := by
  simp [forkSetupScratchBImp, bSeq, BImp.ok, BImp.writesReg, RExpr.depth]

lemma forkSetupScratchBImp_run {s : ImpState} {L0 N E nHub V M : ℕ}
    (hr0 : s.regs 0 = L0) (hr2 : s.regs 2 = N) (hr3 : s.regs 3 = E) (hr4 : s.regs 4 = nHub) (hr14 : s.regs 14 = 0)
    (hV : L0 + 10 + 3 * nHub + 8 * E + 20 ≤ V)
    (hM : L0 + 10 + 3 * nHub + 8 * E + 20 ≤ M) :
    let baseP := L0 + 10
    let baseK := baseP + 3 * nHub
    let basePr := baseK + 3 * E
    let outBase := basePr + 5 * E
    ∃ s', forkSetupScratchBImp.Run s s' (20 * nHub + 80) V M ∧
      s'.out = s.out ∧
      s'.regs 0 = L0 ∧ s'.regs 2 = N ∧ s'.regs 3 = E ∧ s'.regs 4 = nHub ∧ s'.regs 13 = outBase ∧ s'.regs 14 = 0 ∧
      (∀ i < L0, memRead s'.mem i = memRead s.mem i) ∧
      memRead s'.mem L0 = nHub ∧ memRead s'.mem (L0 + 1) = 0 ∧ memRead s'.mem (L0 + 2) = 0 ∧
      memRead s'.mem (L0 + 6) = baseP ∧ memRead s'.mem (L0 + 7) = baseK ∧ memRead s'.mem (L0 + 8) = basePr ∧
      (∀ q < nHub, memRead s'.mem (baseP + 3 * q) = 0) := by
  intro baseP baseK basePr outBase
  obtain ⟨q1, hq1_eq, hq1_o, hq1_r, hq1_ms, hq1_mu⟩ := exists_setMem' s L0 nHub
  have h1 := imp_store_step (a := .reg 0) (v := .reg 4) (V := V) (M := M) hq1_eq
    (by simp [RExpr.eval, hr0]) (by simp [RExpr.eval, hr4])
    (by simp [RExpr.maxVal, hr0]; clear * - hV; omega) (by simp [RExpr.maxVal, hr4]; clear * - hV; omega) (by clear * - hM; omega)
  obtain ⟨q2, hq2_eq, hq2_o, hq2_r, hq2_ms, hq2_mu⟩ := exists_setMem' q1 (L0 + 1) 0
  have h2 := imp_store_step (a := .add (.reg 0) (.const 1)) (v := .const 0) (V := V) (M := M) hq2_eq
    (by simp [RExpr.eval, hq1_r, hr0]) rfl
    (by simp [RExpr.maxVal, RExpr.eval, hq1_r, hr0]; clear * - hV; omega) (by simp [RExpr.maxVal]) (by clear * - hM; omega)
  obtain ⟨q3, hq3_eq, hq3_o, hq3_r, hq3_ms, hq3_mu⟩ := exists_setMem' q2 (L0 + 2) 0
  have h3 := imp_store_step (a := .add (.reg 0) (.const 2)) (v := .const 0) (V := V) (M := M) hq3_eq
    (by simp [RExpr.eval, hq2_r, hq1_r, hr0]) rfl
    (by simp [RExpr.maxVal, RExpr.eval, hq2_r, hq1_r, hr0]; clear * - hV; omega) (by simp [RExpr.maxVal]) (by clear * - hM; omega)
  obtain ⟨q4, hq4_eq, hq4_o, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 5 baseP
  have h4 := imp_assign_step (dst := 5) (e := .add (.reg 0) (.const 10)) (V := V) (M := M) hq4_eq
    (by simp [RExpr.eval, hq3_r, hq2_r, hq1_r, hr0, baseP])
    (by simp [RExpr.maxVal, RExpr.eval, hq3_r, hq2_r, hq1_r, hr0]; clear * - hV; omega)
  obtain ⟨q5, hq5_eq, hq5_o, hq5_r, hq5_ms, hq5_mu⟩ := exists_setMem' q4 (L0 + 6) baseP
  have h5 := imp_store_step (a := .add (.reg 0) (.const 6)) (v := .reg 5) (V := V) (M := M) hq5_eq
    (by simp [RExpr.eval, hq4_u 0 (ne_of_beq_false rfl), hq3_r, hq2_r, hq1_r, hr0]) (by simp [RExpr.eval, hq4_s])
    (by simp [RExpr.maxVal, RExpr.eval, hq4_u 0 (ne_of_beq_false rfl), hq3_r, hq2_r, hq1_r, hr0]; clear * - hV; omega)
    (by simp [RExpr.maxVal, hq4_s]; clear * - hV; omega) (by clear * - hM; omega)
  have hq5_r0 : q5.regs 0 = L0 := by rw [hq5_r, hq4_u 0 (ne_of_beq_false rfl), hq3_r, hq2_r, hq1_r, hr0]
  have hq5_r2 : q5.regs 2 = N := by rw [hq5_r, hq4_u 2 (ne_of_beq_false rfl), hq3_r, hq2_r, hq1_r, hr2]
  have hq5_r3 : q5.regs 3 = E := by rw [hq5_r, hq4_u 3 (ne_of_beq_false rfl), hq3_r, hq2_r, hq1_r, hr3]
  have hq5_r4 : q5.regs 4 = nHub := by rw [hq5_r, hq4_u 4 (ne_of_beq_false rfl), hq3_r, hq2_r, hq1_r, hr4]
  have hq5_r5 : q5.regs 5 = baseP := by rw [hq5_r, hq4_s]
  have hq5_r14 : q5.regs 14 = 0 := by rw [hq5_r, hq4_u 14 (ne_of_beq_false rfl), hq3_r, hq2_r, hq1_r, hr14]
  obtain ⟨q6, hq6_eq, hq6_o, hq6_m, hq6_s, hq6_u⟩ := exists_setReg q5 6 baseK
  have h6 := imp_assign_step (dst := 6) (e := .add (.reg 5) (.mul (.const 3) (.reg 4))) (V := V) (M := M) hq6_eq
    (by simp [RExpr.eval, hq5_r5, hq5_r4, baseK])
    (by simp only [RExpr.maxVal, RExpr.eval, hq5_r5, hq5_r4]; repeat' apply max_le
        all_goals (clear * - hV; omega))
  obtain ⟨q7, hq7_eq, hq7_o, hq7_r, hq7_ms, hq7_mu⟩ := exists_setMem' q6 (L0 + 7) baseK
  have h7 := imp_store_step (a := .add (.reg 0) (.const 7)) (v := .reg 6) (V := V) (M := M) hq7_eq
    (by simp [RExpr.eval, hq6_u 0 (ne_of_beq_false rfl), hq5_r0]) (by simp [RExpr.eval, hq6_s])
    (by simp [RExpr.maxVal, RExpr.eval, hq6_u 0 (ne_of_beq_false rfl), hq5_r0]; clear * - hV; omega)
    (by simp [RExpr.maxVal, hq6_s]; clear * - hV; omega) (by clear * - hM; omega)
  have hq7_r0 : q7.regs 0 = L0 := by rw [hq7_r, hq6_u 0 (ne_of_beq_false rfl), hq5_r0]
  have hq7_r3 : q7.regs 3 = E := by rw [hq7_r, hq6_u 3 (ne_of_beq_false rfl), hq5_r3]
  have hq7_r6 : q7.regs 6 = baseK := by rw [hq7_r, hq6_s]
  obtain ⟨q8, hq8_eq, hq8_o, hq8_m, hq8_s, hq8_u⟩ := exists_setReg q7 7 basePr
  have h8 := imp_assign_step (dst := 7) (e := .add (.reg 6) (.mul (.const 3) (.reg 3))) (V := V) (M := M) hq8_eq
    (by simp [RExpr.eval, hq7_r6, hq7_r3, basePr])
    (by simp only [RExpr.maxVal, RExpr.eval, hq7_r6, hq7_r3]; repeat' apply max_le
        all_goals (clear * - hV; omega))
  obtain ⟨q9, hq9_eq, hq9_o, hq9_r, hq9_ms, hq9_mu⟩ := exists_setMem' q8 (L0 + 8) basePr
  have h9 := imp_store_step (a := .add (.reg 0) (.const 8)) (v := .reg 7) (V := V) (M := M) hq9_eq
    (by simp [RExpr.eval, hq8_u 0 (ne_of_beq_false rfl), hq7_r0]) (by simp [RExpr.eval, hq8_s])
    (by simp [RExpr.maxVal, RExpr.eval, hq8_u 0 (ne_of_beq_false rfl), hq7_r0]; clear * - hV; omega)
    (by simp [RExpr.maxVal, hq8_s]; clear * - hV; omega) (by clear * - hM; omega)
  have hq9_r3 : q9.regs 3 = E := by rw [hq9_r, hq8_u 3 (ne_of_beq_false rfl), hq7_r3]
  have hq9_r7 : q9.regs 7 = basePr := by rw [hq9_r, hq8_s]
  obtain ⟨q10, hq10_eq, hq10_o, hq10_m, hq10_s, hq10_u⟩ := exists_setReg q9 13 outBase
  have h10 := imp_assign_step (dst := 13) (e := .add (.reg 7) (.mul (.const 5) (.reg 3))) (V := V) (M := M) hq10_eq
    (by simp [RExpr.eval, hq9_r7, hq9_r3, outBase])
    (by simp only [RExpr.maxVal, RExpr.eval, hq9_r7, hq9_r3]; repeat' apply max_le
        all_goals (clear * - hV; omega))
  let Inv (k : ℕ) (st : ImpState) : Prop :=
    st.out = s.out ∧ st.regs 0 = L0 ∧ st.regs 2 = N ∧ st.regs 3 = E ∧ st.regs 4 = nHub ∧
    st.regs 5 = baseP ∧ st.regs 8 = k ∧ st.regs 13 = outBase ∧ st.regs 14 = 0 ∧
    (∀ i < L0, memRead st.mem i = memRead s.mem i) ∧
    memRead st.mem L0 = nHub ∧ memRead st.mem (L0 + 1) = 0 ∧ memRead st.mem (L0 + 2) = 0 ∧
    memRead st.mem (L0 + 6) = baseP ∧ memRead st.mem (L0 + 7) = baseK ∧ memRead st.mem (L0 + 8) = basePr ∧
    (∀ q < k, memRead st.mem (baseP + 3 * q) = 0)
  have hq10_r4 : q10.regs 4 = nHub := (hq10_u 4 (ne_of_beq_false rfl)).trans (by rw [hq9_r, hq8_u 4 (ne_of_beq_false rfl), hq7_r, hq6_u 4 (ne_of_beq_false rfl), hq5_r4])
  have hinv0 : Inv 0 ((q10.setReg 9 nHub).setReg 8 0) :=
    ⟨hq10_o.trans (hq9_o.trans (hq8_o.trans (hq7_o.trans (hq6_o.trans (hq5_o.trans (hq4_o.trans (hq3_o.trans (hq2_o.trans hq1_o)))))))),
      by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 8), Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 9)]
         exact (hq10_u 0 (ne_of_beq_false rfl)).trans (by rw [hq9_r, hq8_u 0 (ne_of_beq_false rfl), hq7_r0]),
      by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 8), Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 9)]
         exact (hq10_u 2 (ne_of_beq_false rfl)).trans (by rw [hq9_r, hq8_u 2 (ne_of_beq_false rfl), hq7_r, hq6_u 2 (ne_of_beq_false rfl), hq5_r2]),
      by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 8), Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 9)]
         exact (hq10_u 3 (ne_of_beq_false rfl)).trans hq9_r3,
      by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (4 : Fin 16) ≠ 8), Function.update_of_ne (ne_of_beq_false rfl : (4 : Fin 16) ≠ 9)]; exact hq10_r4,
      by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (5 : Fin 16) ≠ 8), Function.update_of_ne (ne_of_beq_false rfl : (5 : Fin 16) ≠ 9)]
         exact (hq10_u 5 (ne_of_beq_false rfl)).trans (by rw [hq9_r, hq8_u 5 (ne_of_beq_false rfl), hq7_r, hq6_u 5 (ne_of_beq_false rfl), hq5_r5]),
      by simp [ImpState.setReg],
      by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 8), Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 9)]; exact hq10_s,
      by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 8), Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 9)]
         exact (hq10_u 14 (ne_of_beq_false rfl)).trans (by rw [hq9_r, hq8_u 14 (ne_of_beq_false rfl), hq7_r, hq6_u 14 (ne_of_beq_false rfl), hq5_r14]),
      fun i hi => by
        simp only [ImpState.setReg]
        have hne1 : i ≠ L0 := by clear * - hi; omega
        have hne2 : i ≠ L0 + 1 := by clear * - hi; omega
        have hne3 : i ≠ L0 + 2 := by clear * - hi; omega
        have hne6 : i ≠ L0 + 6 := by clear * - hi; omega
        have hne7 : i ≠ L0 + 7 := by clear * - hi; omega
        have hne8 : i ≠ L0 + 8 := by clear * - hi; omega
        rw [hq10_m, hq9_mu i hne8, hq8_m, hq7_mu i hne7, hq6_m, hq5_mu i hne6, hq4_m, hq3_mu i hne3, hq2_mu i hne2, hq1_mu i hne1],
      by simp only [ImpState.setReg]; rw [hq10_m, hq9_mu _ (by clear * -; omega), hq8_m, hq7_mu _ (by clear * -; omega), hq6_m, hq5_mu _ (by clear * -; omega), hq4_m, hq3_mu _ (by clear * -; omega), hq2_mu _ (by clear * -; omega), hq1_ms],
      by simp only [ImpState.setReg]; rw [hq10_m, hq9_mu _ (by clear * -; omega), hq8_m, hq7_mu _ (by clear * -; omega), hq6_m, hq5_mu _ (by clear * -; omega), hq4_m, hq3_mu _ (by clear * -; omega), hq2_ms],
      by simp only [ImpState.setReg]; rw [hq10_m, hq9_mu _ (by clear * -; omega), hq8_m, hq7_mu _ (by clear * -; omega), hq6_m, hq5_mu _ (by clear * -; omega), hq4_m, hq3_ms],
      by simp only [ImpState.setReg]; rw [hq10_m, hq9_mu _ (by clear * -; omega), hq8_m, hq7_mu _ (by clear * -; omega), hq6_m, hq5_ms],
      by simp only [ImpState.setReg]; rw [hq10_m, hq9_mu _ (by clear * -; omega), hq8_m, hq7_ms],
      by simp only [ImpState.setReg]; rw [hq10_m, hq9_ms],
      fun q hq => by clear * - hq; omega⟩
  obtain ⟨sf, ⟨hsf_o, hsf_r0, hsf_r2, hsf_r3, hsf_r4, _, _, hsf_r13, hsf_r14, hsf_in, hsf_m0, hsf_m1, hsf_m2, hsf_m6, hsf_m7, hsf_m8, hsf_p⟩, hsf_run⟩ :=
    BImp.Run.forLoop (i := 8) (limReg := 9) (lim := .reg 4)
      (body := .store (.add (.reg 5) (.mul (.const 3) (.reg 8))) (.const 0)) (N := nHub) (K := 10) (V := V) (M := M) Inv
      (by simp [RExpr.eval, hq10_r4]) (by simp [RExpr.maxVal, hq10_r4]; clear * - hV; omega) (by clear * - hV; omega) hinv0
      (fun k hk st ⟨ho, hr0', hr2', hr3', hr4', hr5', hr8', hr13', hr14', hin', hm0', hm1', hm2', hm6', hm7', hm8', hp'⟩ => by
        obtain ⟨st', hst'_eq, hst'_o, hst'_r, hst'_ms, hst'_mu⟩ := exists_setMem' st (baseP + 3 * k) 0
        have hp := imp_store_step (a := .add (.reg 5) (.mul (.const 3) (.reg 8))) (v := .const 0) (V := V) (M := M) hst'_eq
          (by simp [RExpr.eval, hr5', hr8']) rfl
          (by simp only [RExpr.maxVal, RExpr.eval, hr5', hr8']; repeat' apply max_le
              all_goals (clear * - hV hk; omega))
          (by simp [RExpr.maxVal]) (by clear * - hM hk; omega)
        refine ⟨st', hp.mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
          hst'_o.trans ho,
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 8)]; rw [hst'_r, hr0'],
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 8)]; rw [hst'_r, hr2'],
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 8)]; rw [hst'_r, hr3'],
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (4 : Fin 16) ≠ 8)]; rw [hst'_r, hr4'],
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (5 : Fin 16) ≠ 8)]; rw [hst'_r, hr5'],
          by simp [ImpState.setReg],
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 8)]; rw [hst'_r, hr13'],
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 8)]; rw [hst'_r, hr14'],
          fun i hi => by simp only [ImpState.setReg]; exact (hst'_mu _ (by clear * - hi; omega)).trans (hin' i hi),
          by simp only [ImpState.setReg]; exact (hst'_mu _ (by clear * -; omega)).trans hm0',
          by simp only [ImpState.setReg]; exact (hst'_mu _ (by clear * -; omega)).trans hm1',
          by simp only [ImpState.setReg]; exact (hst'_mu _ (by clear * -; omega)).trans hm2',
          by simp only [ImpState.setReg]; exact (hst'_mu _ (by clear * -; omega)).trans hm6',
          by simp only [ImpState.setReg]; exact (hst'_mu _ (by clear * -; omega)).trans hm7',
          by simp only [ImpState.setReg]; exact (hst'_mu _ (by clear * -; omega)).trans hm8',
          fun q hq => by
            simp only [ImpState.setReg]
            by_cases hqk : q = k
            · subst hqk; exact hst'_ms
            · exact (hst'_mu _ (by clear * - hqk; omega)).trans (hp' q (by clear * - hq hqk; omega))⟩)
  have hpart2 : (bSeq [
      .assign 6 (.add (.reg 5) (.mul (.const 3) (.reg 4))),
      .store (.add (.reg 0) (.const 7)) (.reg 6),
      .assign 7 (.add (.reg 6) (.mul (.const 3) (.reg 3))),
      .store (.add (.reg 0) (.const 8)) (.reg 7),
      .assign 13 (.add (.reg 7) (.mul (.const 5) (.reg 3))),
      .forLoop 8 9 (.reg 4) (.store (.add (.reg 5) (.mul (.const 3) (.reg 8))) (.const 0))
    ]).Run q5 sf (20 * nHub + 50) V M :=
    (h6.seq (h7.seq (h8.seq (h9.seq (h10.seq (hsf_run.seq (BImp.Run.skip _ V M))))))).mono
      (by simp only [RExpr.steps]; clear * -; omega) le_rfl le_rfl
  have hfull : forkSetupScratchBImp.Run s sf (20 * nHub + 80) V M :=
    (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq hpart2))))).mono
      (by simp only [RExpr.steps]; clear * -; omega) le_rfl le_rfl
  exact ⟨sf, hfull, hsf_o, hsf_r0, hsf_r2, hsf_r3, hsf_r4, hsf_r13, hsf_r14,
    hsf_in, hsf_m0, hsf_m1, hsf_m2, hsf_m6, hsf_m7, hsf_m8, hsf_p⟩

/-- `BImp` edge-pairing scan matching `edges.foldl (forkPairStep nHub) (fun _ => none, [], [])`. -/
def forkScanEdgesBImp : BImp :=
  bSeq [
    .assign 4 (.load (.reg 0)),
    .assign 5 (.load (.add (.reg 0) (.const 6))),
    .assign 6 (.load (.add (.reg 0) (.const 7))),
    .assign 7 (.load (.add (.reg 0) (.const 8))),
    .forLoop 8 9 (.reg 3) (bSeq [
      .assign 10 (.add (.const 6) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 8)))),
      .assign 11 (.load (.reg 10)),
      .assign 12 (.load (.add (.reg 10) (.const 1))),
      .assign 15 (.load (.add (.reg 10) (.const 2))),
      .ifNz (.lt (.reg 11) (.reg 4))
        (bSeq [
          .assign 10 (.add (.reg 5) (.mul (.const 3) (.reg 11))),
          .assign 1 (.load (.reg 10)),
          .ifNz (.reg 1)
            (bSeq [
              .store (.reg 10) (.const 0),
              .assign 1 (.add (.reg 7) (.mul (.const 5) (.load (.add (.reg 0) (.const 2))))),
              .store (.reg 1) (.reg 11),
              .assign 11 (.load (.add (.reg 10) (.const 1))),
              .assign 10 (.load (.add (.reg 10) (.const 2))),
              .ifNz (.lt (.reg 11) (.reg 12))
                (bSeq [
                  .store (.add (.reg 1) (.const 1)) (.reg 11),
                  .store (.add (.reg 1) (.const 2)) (.reg 10),
                  .store (.add (.reg 1) (.const 3)) (.reg 12),
                  .store (.add (.reg 1) (.const 4)) (.reg 15)
                ])
                (bSeq [
                  .store (.add (.reg 1) (.const 1)) (.reg 12),
                  .store (.add (.reg 1) (.const 2)) (.reg 15),
                  .store (.add (.reg 1) (.const 3)) (.reg 11),
                  .store (.add (.reg 1) (.const 4)) (.reg 10)
                ]),
              .store (.add (.reg 0) (.const 2)) (.add (.load (.add (.reg 0) (.const 2))) (.const 1))
            ])
            (bSeq [
              .store (.reg 10) (.const 1),
              .store (.add (.reg 10) (.const 1)) (.reg 12),
              .store (.add (.reg 10) (.const 2)) (.reg 15)
            ])
        ])
        (bSeq [
          .assign 1 (.add (.reg 6) (.mul (.const 3) (.load (.add (.reg 0) (.const 1))))),
          .store (.reg 1) (.reg 11),
          .store (.add (.reg 1) (.const 1)) (.reg 12),
          .store (.add (.reg 1) (.const 2)) (.reg 15),
          .store (.add (.reg 0) (.const 1)) (.add (.load (.add (.reg 0) (.const 1))) (.const 1))
        ])
    ])
  ]

lemma forkScanEdgesBImp_ok : forkScanEdgesBImp.ok = true := by
  simp [forkScanEdgesBImp, bSeq, BImp.ok, BImp.writesReg, RExpr.depth]

/-- `BImp` flush of leftover pending hub edges into `keep` buffer (matching `forkPairScan`). -/
def forkFlushPendBImp : BImp :=
  bSeq [
    .assign 4 (.load (.reg 0)),
    .assign 5 (.load (.add (.reg 0) (.const 6))),
    .assign 6 (.load (.add (.reg 0) (.const 7))),
    .forLoop 7 8 (.reg 4) (bSeq [
      .assign 9 (.add (.reg 5) (.mul (.const 3) (.reg 7))),
      .assign 1 (.load (.reg 9)),
      .ifNz (.reg 1)
        (bSeq [
          .assign 10 (.add (.reg 6) (.mul (.const 3) (.load (.add (.reg 0) (.const 1))))),
          .store (.reg 10) (.reg 7),
          .store (.add (.reg 10) (.const 1)) (.load (.add (.reg 9) (.const 1))),
          .store (.add (.reg 10) (.const 2)) (.load (.add (.reg 9) (.const 2))),
          .store (.add (.reg 0) (.const 1)) (.add (.load (.add (.reg 0) (.const 1))) (.const 1))
        ])
        .skip
    ])
  ]

lemma forkFlushPendBImp_ok : forkFlushPendBImp.ok = true := by
  simp [forkFlushPendBImp, bSeq, BImp.ok, BImp.writesReg, RExpr.depth]

/-- Memory invariant shared across `forkScanEdgesBImp`, `forkFlushPendBImp`, `forkHeaderBImp`,
    `forkSitesBImp`, and `forkEdgesBImp`. -/
def forkScanMemInv (xs : List ℕ) (G : StarGridInt) (V_in : ℕ) (st : ImpState)
    (pend : ℕ → Option (ℕ × ℤ)) (keep : List (ℕ × ℕ × ℤ)) (pairs : List (ℕ × ℕ × ℤ × ℕ × ℤ)) : Prop :=
  let L0 := xs.length
  let baseP := L0 + 10
  let baseK := baseP + 3 * G.nHub
  let basePr := baseK + 3 * G.edges.length
  (∀ i (hi : i < L0), memRead st.mem i = xs[i]'hi) ∧
  memRead st.mem L0 = G.nHub ∧ memRead st.mem (L0 + 1) = keep.length ∧ memRead st.mem (L0 + 2) = pairs.length ∧
  memRead st.mem (L0 + 6) = baseP ∧ memRead st.mem (L0 + 7) = baseK ∧ memRead st.mem (L0 + 8) = basePr ∧
  (∀ q < G.nHub, match pend q with
    | none => memRead st.mem (baseP + 3 * q) = 0
    | some (v0, w0) =>
        memRead st.mem (baseP + 3 * q) = 1 ∧ memRead st.mem (baseP + 3 * q + 1) = v0 ∧
        decZ (memRead st.mem (baseP + 3 * q + 2)) = w0 ∧
        memRead st.mem (baseP + 3 * q + 1) ≤ V_in ∧ memRead st.mem (baseP + 3 * q + 2) ≤ V_in) ∧
  (∀ i (hi : i < keep.length),
    let e := keep[i]'hi
    memRead st.mem (baseK + 3 * i) = e.1 ∧ memRead st.mem (baseK + 3 * i + 1) = e.2.1 ∧
    decZ (memRead st.mem (baseK + 3 * i + 2)) = e.2.2 ∧
    memRead st.mem (baseK + 3 * i) ≤ V_in ∧ memRead st.mem (baseK + 3 * i + 1) ≤ V_in ∧ memRead st.mem (baseK + 3 * i + 2) ≤ V_in) ∧
  (∀ k (hk : k < pairs.length),
    let pr := pairs[k]'hk
    memRead st.mem (basePr + 5 * k) = pr.1 ∧ memRead st.mem (basePr + 5 * k + 1) = pr.2.1 ∧
    decZ (memRead st.mem (basePr + 5 * k + 2)) = pr.2.2.1 ∧ memRead st.mem (basePr + 5 * k + 3) = pr.2.2.2.1 ∧
    decZ (memRead st.mem (basePr + 5 * k + 4)) = pr.2.2.2.2 ∧
    memRead st.mem (basePr + 5 * k) ≤ V_in ∧ memRead st.mem (basePr + 5 * k + 1) ≤ V_in ∧ memRead st.mem (basePr + 5 * k + 2) ≤ V_in ∧
    memRead st.mem (basePr + 5 * k + 3) ≤ V_in ∧ memRead st.mem (basePr + 5 * k + 4) ≤ V_in)

/-- Prefix length bound for `foldl (forkPairStep nHub)`: `keepRev.length + pairsRev.length ≤ k`. -/
lemma forkPairStep_foldl_len (nHub : ℕ) :
    ∀ (es : List (ℕ × ℕ × ℤ)) (acc : (ℕ → Option (ℕ × ℤ)) × List (ℕ × ℕ × ℤ) × List (ℕ × ℕ × ℤ × ℕ × ℤ)),
      let res := es.foldl (forkPairStep nHub) acc
      res.2.1.length ≤ acc.2.1.length + es.length ∧
      res.2.2.length ≤ acc.2.2.length + es.length := by
  intro es; induction es with
  | nil => intro acc; simp
  | cons e tl ih =>
    intro ⟨pend, kr, pr⟩
    simp only [List.foldl_cons, List.length_cons]
    have hstep : (forkPairStep nHub (pend, kr, pr) e).2.1.length ≤ kr.length + 1 ∧
        (forkPairStep nHub (pend, kr, pr) e).2.2.length ≤ pr.length + 1 := by
      unfold forkPairStep; split_ifs
      · cases hp : pend e.1 <;> simp [hp]
      · simp
    have h1 := ih (forkPairStep nHub (pend, kr, pr) e)
    omega

set_option maxHeartbeats 1200000 in
lemma forkScanEdgesBImp_run {xs : List ℕ} {G : StarGridInt} {s : ImpState} {V_in V M : ℕ}
    (hdec : natListToStarGridInt? xs = some G)
    (hxs_le : ∀ i (hi : i < xs.length), xs[i]'hi ≤ V_in)
    (hr0 : s.regs 0 = xs.length) (hr2 : s.regs 2 = G.N) (hr3 : s.regs 3 = G.edges.length)
    (hr13 : s.regs 13 = xs.length + 10 + 3 * G.nHub + 8 * G.edges.length) (hr14 : s.regs 14 = 0)
    (hmem0 : forkScanMemInv xs G V_in s (fun _ => none) [] [])
    (hV : V_in + xs.length + 10 + 3 * G.nHub + 8 * G.edges.length + 20 ≤ V)
    (hM : xs.length + 10 + 3 * G.nHub + 8 * G.edges.length + 20 ≤ M) :
    let res := G.edges.foldl (forkPairStep G.nHub) (fun _ => none, [], [])
    ∃ s', forkScanEdgesBImp.Run s s' (130 * G.edges.length + 60) V M ∧
      s'.out = s.out ∧
      s'.regs 0 = xs.length ∧ s'.regs 2 = G.N ∧ s'.regs 3 = G.edges.length ∧
      s'.regs 13 = xs.length + 10 + 3 * G.nHub + 8 * G.edges.length ∧ s'.regs 14 = 0 ∧
      forkScanMemInv xs G V_in s' res.1 res.2.1.reverse res.2.2.reverse := by
  intro res
  obtain ⟨h6, hlen, hnh, _, _, _, _, _, _, _, hedges_eq, _⟩ := natListToStarGridInt?_eq_some hdec
  set L0 := xs.length; set N := G.N; set E := G.edges.length; set nHub := G.nHub
  set baseP := L0 + 10; set baseK := baseP + 3 * nHub; set basePr := baseK + 3 * E; set outBase := basePr + 5 * E
  have houtBase_eq : outBase = L0 + 10 + 3 * nHub + 8 * E := by clear * -; dsimp only [outBase, basePr, baseK, baseP]; omega
  have hmem0_nh : memRead s.mem L0 = nHub := hmem0.2.1
  have hmem0_bp : memRead s.mem (L0 + 6) = baseP := hmem0.2.2.2.2.1
  have hmem0_bk : memRead s.mem (L0 + 7) = baseK := hmem0.2.2.2.2.2.1
  have hmem0_bpr : memRead s.mem (L0 + 8) = basePr := hmem0.2.2.2.2.2.2.1
  obtain ⟨s1, hs1_eq, hs1_o, hs1_m, hs1_s, hs1_u⟩ := exists_setReg s 4 nHub
  have h1 := imp_assign_step (dst := 4) (e := .load (.reg 0)) (V := V) (M := M) hs1_eq
    (by simp [RExpr.eval, hr0, hmem0_nh])
    (by simp only [RExpr.maxVal, RExpr.eval, hr0, hmem0_nh]; apply max_le <;> (clear * - hV; omega))
  have hs1_r0 : s1.regs 0 = L0 := (hs1_u 0 (ne_of_beq_false rfl)).trans hr0
  obtain ⟨s2, hs2_eq, hs2_o, hs2_m, hs2_s, hs2_u⟩ := exists_setReg s1 5 baseP
  have h2 := imp_assign_step (dst := 5) (e := .load (.add (.reg 0) (.const 6))) (V := V) (M := M) hs2_eq
    (by simp [RExpr.eval, hs1_r0, hs1_m, hmem0_bp])
    (by simp only [RExpr.maxVal, RExpr.eval, hs1_r0, hs1_m, hmem0_bp]; repeat' apply max_le
        all_goals (clear * - hV; omega))
  have hs2_r0 : s2.regs 0 = L0 := (hs2_u 0 (ne_of_beq_false rfl)).trans hs1_r0
  obtain ⟨s3, hs3_eq, hs3_o, hs3_m, hs3_s, hs3_u⟩ := exists_setReg s2 6 baseK
  have h3 := imp_assign_step (dst := 6) (e := .load (.add (.reg 0) (.const 7))) (V := V) (M := M) hs3_eq
    (by simp [RExpr.eval, hs2_r0, hs2_m, hs1_m, hmem0_bk])
    (by simp only [RExpr.maxVal, RExpr.eval, hs2_r0, hs2_m, hs1_m, hmem0_bk]; repeat' apply max_le
        all_goals (clear * - hV; omega))
  have hs3_r0 : s3.regs 0 = L0 := (hs3_u 0 (ne_of_beq_false rfl)).trans hs2_r0
  obtain ⟨s4, hs4_eq, hs4_o, hs4_m, hs4_s, hs4_u⟩ := exists_setReg s3 7 basePr
  have h4 := imp_assign_step (dst := 7) (e := .load (.add (.reg 0) (.const 8))) (V := V) (M := M) hs4_eq
    (by simp [RExpr.eval, hs3_r0, hs3_m, hs2_m, hs1_m, hmem0_bpr])
    (by simp only [RExpr.maxVal, RExpr.eval, hs3_r0, hs3_m, hs2_m, hs1_m, hmem0_bpr]; repeat' apply max_le
        all_goals (clear * - hV; omega))
  let body : BImp := bSeq [
    .assign 10 (.add (.const 6) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 8)))),
    .assign 11 (.load (.reg 10)),
    .assign 12 (.load (.add (.reg 10) (.const 1))),
    .assign 15 (.load (.add (.reg 10) (.const 2))),
    .ifNz (.lt (.reg 11) (.reg 4))
      (bSeq [
        .assign 10 (.add (.reg 5) (.mul (.const 3) (.reg 11))),
        .assign 1 (.load (.reg 10)),
        .ifNz (.reg 1)
          (bSeq [
            .store (.reg 10) (.const 0),
            .assign 1 (.add (.reg 7) (.mul (.const 5) (.load (.add (.reg 0) (.const 2))))),
            .store (.reg 1) (.reg 11),
            .assign 11 (.load (.add (.reg 10) (.const 1))),
            .assign 10 (.load (.add (.reg 10) (.const 2))),
            .ifNz (.lt (.reg 11) (.reg 12))
              (bSeq [
                .store (.add (.reg 1) (.const 1)) (.reg 11),
                .store (.add (.reg 1) (.const 2)) (.reg 10),
                .store (.add (.reg 1) (.const 3)) (.reg 12),
                .store (.add (.reg 1) (.const 4)) (.reg 15)
              ])
              (bSeq [
                .store (.add (.reg 1) (.const 1)) (.reg 12),
                .store (.add (.reg 1) (.const 2)) (.reg 15),
                .store (.add (.reg 1) (.const 3)) (.reg 11),
                .store (.add (.reg 1) (.const 4)) (.reg 10)
              ]),
            .store (.add (.reg 0) (.const 2)) (.add (.load (.add (.reg 0) (.const 2))) (.const 1))
          ])
          (bSeq [
            .store (.reg 10) (.const 1),
            .store (.add (.reg 10) (.const 1)) (.reg 12),
            .store (.add (.reg 10) (.const 2)) (.reg 15)
          ])
      ])
      (bSeq [
        .assign 1 (.add (.reg 6) (.mul (.const 3) (.load (.add (.reg 0) (.const 1))))),
        .store (.reg 1) (.reg 11),
        .store (.add (.reg 1) (.const 1)) (.reg 12),
        .store (.add (.reg 1) (.const 2)) (.reg 15),
        .store (.add (.reg 0) (.const 1)) (.add (.load (.add (.reg 0) (.const 1))) (.const 1))
      ])
  ]
  let accAt (k : ℕ) := (G.edges.take k).foldl (forkPairStep nHub) (fun _ => none, [], [])
  let Inv (k : ℕ) (st : ImpState) : Prop :=
    st.out = s.out ∧ st.regs 0 = L0 ∧ st.regs 2 = N ∧ st.regs 3 = E ∧ st.regs 4 = nHub ∧
    st.regs 5 = baseP ∧ st.regs 6 = baseK ∧ st.regs 7 = basePr ∧ st.regs 8 = k ∧ st.regs 13 = outBase ∧ st.regs 14 = 0 ∧
    forkScanMemInv xs G V_in st (accAt k).1 (accAt k).2.1.reverse (accAt k).2.2.reverse
  have hs4_r3 : s4.regs 3 = E := (hs4_u 3 (ne_of_beq_false rfl)).trans ((hs3_u 3 (ne_of_beq_false rfl)).trans ((hs2_u 3 (ne_of_beq_false rfl)).trans ((hs1_u 3 (ne_of_beq_false rfl)).trans hr3)))
  have hinv0 : Inv 0 ((s4.setReg 9 E).setReg 8 0) := by
    have hm4 : s4.mem = s.mem := hs4_m.trans (hs3_m.trans (hs2_m.trans hs1_m))
    simp only [Inv, ImpState.setReg, Function.update_self,
      Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 8), Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 9),
      Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 8), Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 9),
      Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 8), Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 9),
      Function.update_of_ne (ne_of_beq_false rfl : (4 : Fin 16) ≠ 8), Function.update_of_ne (ne_of_beq_false rfl : (4 : Fin 16) ≠ 9),
      Function.update_of_ne (ne_of_beq_false rfl : (5 : Fin 16) ≠ 8), Function.update_of_ne (ne_of_beq_false rfl : (5 : Fin 16) ≠ 9),
      Function.update_of_ne (ne_of_beq_false rfl : (6 : Fin 16) ≠ 8), Function.update_of_ne (ne_of_beq_false rfl : (6 : Fin 16) ≠ 9),
      Function.update_of_ne (ne_of_beq_false rfl : (7 : Fin 16) ≠ 8), Function.update_of_ne (ne_of_beq_false rfl : (7 : Fin 16) ≠ 9),
      Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 8), Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 9),
      Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 8), Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 9)]
    refine ⟨hs4_o.trans (hs3_o.trans (hs2_o.trans hs1_o)),
      (hs4_u 0 (ne_of_beq_false rfl)).trans hs3_r0,
      (hs4_u 2 (ne_of_beq_false rfl)).trans ((hs3_u 2 (ne_of_beq_false rfl)).trans ((hs2_u 2 (ne_of_beq_false rfl)).trans ((hs1_u 2 (ne_of_beq_false rfl)).trans hr2))),
      hs4_r3,
      (hs4_u 4 (ne_of_beq_false rfl)).trans ((hs3_u 4 (ne_of_beq_false rfl)).trans ((hs2_u 4 (ne_of_beq_false rfl)).trans hs1_s)),
      (hs4_u 5 (ne_of_beq_false rfl)).trans ((hs3_u 5 (ne_of_beq_false rfl)).trans hs2_s),
      (hs4_u 6 (ne_of_beq_false rfl)).trans hs3_s,
      hs4_s, trivial,
      (hs4_u 13 (ne_of_beq_false rfl)).trans ((hs3_u 13 (ne_of_beq_false rfl)).trans ((hs2_u 13 (ne_of_beq_false rfl)).trans ((hs1_u 13 (ne_of_beq_false rfl)).trans (by rw [hr13, houtBase_eq])))),
      (hs4_u 14 (ne_of_beq_false rfl)).trans ((hs3_u 14 (ne_of_beq_false rfl)).trans ((hs2_u 14 (ne_of_beq_false rfl)).trans ((hs1_u 14 (ne_of_beq_false rfl)).trans hr14))),
      by simpa only [accAt, List.take_zero, List.foldl_nil, List.reverse_nil, forkScanMemInv, hm4] using hmem0⟩
  have hstep : ∀ k (hk : k < E) st, Inv k st →
      ∃ st', body.Run st st' 120 V M ∧ Inv (k + 1) (st'.setReg 8 (k + 1)) := by
    intro k hk st ⟨ho, hr0', hr2', hr3', hr4', hr5', hr6', hr7', hr8', hr13', hr14', hmi⟩
    dsimp only [forkScanMemInv] at hmi
    change (∀ i (hi : i < L0), memRead st.mem i = xs[i]'hi) ∧
      memRead st.mem L0 = nHub ∧ memRead st.mem (L0 + 1) = (accAt k).2.1.reverse.length ∧ memRead st.mem (L0 + 2) = (accAt k).2.2.reverse.length ∧
      memRead st.mem (L0 + 6) = baseP ∧ memRead st.mem (L0 + 7) = baseK ∧ memRead st.mem (L0 + 8) = basePr ∧
      (∀ q < nHub, match (accAt k).1 q with
        | none => memRead st.mem (baseP + 3 * q) = 0
        | some (v0, w0) =>
            memRead st.mem (baseP + 3 * q) = 1 ∧ memRead st.mem (baseP + 3 * q + 1) = v0 ∧
            decZ (memRead st.mem (baseP + 3 * q + 2)) = w0 ∧
            memRead st.mem (baseP + 3 * q + 1) ≤ V_in ∧ memRead st.mem (baseP + 3 * q + 2) ≤ V_in) ∧
      (∀ i (hi : i < (accAt k).2.1.reverse.length),
        let e := (accAt k).2.1.reverse[i]'hi
        memRead st.mem (baseK + 3 * i) = e.1 ∧ memRead st.mem (baseK + 3 * i + 1) = e.2.1 ∧
        decZ (memRead st.mem (baseK + 3 * i + 2)) = e.2.2 ∧
        memRead st.mem (baseK + 3 * i) ≤ V_in ∧ memRead st.mem (baseK + 3 * i + 1) ≤ V_in ∧ memRead st.mem (baseK + 3 * i + 2) ≤ V_in) ∧
      (∀ j (hj : j < (accAt k).2.2.reverse.length),
        let pr := (accAt k).2.2.reverse[j]'hj
        memRead st.mem (basePr + 5 * j) = pr.1 ∧ memRead st.mem (basePr + 5 * j + 1) = pr.2.1 ∧
        decZ (memRead st.mem (basePr + 5 * j + 2)) = pr.2.2.1 ∧ memRead st.mem (basePr + 5 * j + 3) = pr.2.2.2.1 ∧
        decZ (memRead st.mem (basePr + 5 * j + 4)) = pr.2.2.2.2 ∧
        memRead st.mem (basePr + 5 * j) ≤ V_in ∧ memRead st.mem (basePr + 5 * j + 1) ≤ V_in ∧ memRead st.mem (basePr + 5 * j + 2) ≤ V_in ∧
        memRead st.mem (basePr + 5 * j + 3) ≤ V_in ∧ memRead st.mem (basePr + 5 * j + 4) ≤ V_in) at hmi
    rcases hmi with ⟨hxs_m, hm_nh, hm_kl, hm_pl, hm_bp, hm_bk, hm_bpr, hm_pend, hm_keep, hm_pairs⟩
    set pend := (accAt k).1; set kr := (accAt k).2.1; set prl := (accAt k).2.2
    have hacc_succ : accAt (k + 1) = forkPairStep nHub (pend, kr, prl) (G.edges[k]'hk) := by
      dsimp only [accAt]; rw [List.take_succ_eq_append_getElem hk, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlen_bnd := forkPairStep_foldl_len nHub (G.edges.take k) (fun _ => none, [], [])
    have hkr_le : kr.length ≤ k := by
      have h1 := hlen_bnd.1; rw [List.length_nil, Nat.zero_add, List.length_take] at h1; exact le_trans h1 (Nat.min_le_left _ _)
    have hpr_le : prl.length ≤ k := by
      have h1 := hlen_bnd.2; rw [List.length_nil, Nat.zero_add, List.length_take] at h1; exact le_trans h1 (Nat.min_le_left _ _)
    have hlt0 : 6 + 2 * N + 3 * k < L0 := by clear * - hlen hk; omega
    have hlt1 : 6 + 2 * N + 3 * k + 1 < L0 := by clear * - hlen hk; omega
    have hlt2 : 6 + 2 * N + 3 * k + 2 < L0 := by clear * - hlen hk; omega
    set u := xs[6 + 2 * N + 3 * k]'hlt0
    set v := xs[6 + 2 * N + 3 * k + 1]'hlt1
    set ew := xs[6 + 2 * N + 3 * k + 2]'hlt2
    have hu_le : u ≤ V_in := hxs_le _ hlt0
    have hv_le : v ≤ V_in := hxs_le _ hlt1
    have hew_le : ew ≤ V_in := hxs_le _ hlt2
    have he_k : G.edges[k]'hk = (u, v, decZ ew) := by
      have h1 := congrArg (fun l => l[k]?) hedges_eq
      rw [List.getElem?_eq_getElem hk, List.getElem?_map, List.getElem?_range hk] at h1
      simp only [Option.map_some] at h1
      have h3 := Option.some.inj h1
      rw [List.getElem?_eq_getElem hlt0, List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at h3
      exact h3
    have hbase_eq : 6 + (2 * N + 3 * k) = 6 + 2 * N + 3 * k := by omega
    obtain ⟨q1, hq1_eq, hq1_o, hq1_m, hq1_s, hq1_u⟩ := exists_setReg st 10 (6 + 2 * N + 3 * k)
    have h1' := imp_assign_step (dst := 10) (e := .add (.const 6) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 8)))) (V := V) (M := M) hq1_eq
      (by simp only [RExpr.eval, hr2', hr8', hbase_eq])
      (by simp only [RExpr.maxVal, RExpr.eval, hr2', hr8']; repeat' apply max_le
          all_goals (clear * - hV hlen hk; omega))
    obtain ⟨q2, hq2_eq, hq2_o, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 11 u
    have h2' := imp_assign_step (dst := 11) (e := .load (.reg 10)) (V := V) (M := M) hq2_eq
      (by simp only [RExpr.eval, hq1_m, hq1_s, hxs_m _ hlt0, u])
      (by simp only [RExpr.maxVal, RExpr.eval, hq1_m, hq1_s, hxs_m _ hlt0]; apply max_le <;> (clear * - hV hlt0 hu_le; omega))
    have hq2_r10 : q2.regs 10 = 6 + 2 * N + 3 * k := (hq2_u 10 (ne_of_beq_false rfl)).trans hq1_s
    obtain ⟨q3, hq3_eq, hq3_o, hq3_m, hq3_s, hq3_u⟩ := exists_setReg q2 12 v
    have h3' := imp_assign_step (dst := 12) (e := .load (.add (.reg 10) (.const 1))) (V := V) (M := M) hq3_eq
      (by simp only [RExpr.eval, hq2_m, hq1_m, hq2_r10, hxs_m _ hlt1, v])
      (by simp only [RExpr.maxVal, RExpr.eval, hq2_m, hq1_m, hq2_r10, hxs_m _ hlt1]; repeat' apply max_le
          all_goals (clear * - hV hlt1 hv_le; omega))
    have hq3_r10 : q3.regs 10 = 6 + 2 * N + 3 * k := (hq3_u 10 (ne_of_beq_false rfl)).trans hq2_r10
    obtain ⟨q4, hq4_eq, hq4_o, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 15 ew
    have h4' := imp_assign_step (dst := 15) (e := .load (.add (.reg 10) (.const 2))) (V := V) (M := M) hq4_eq
      (by simp only [RExpr.eval, hq3_m, hq2_m, hq1_m, hq3_r10, hxs_m _ hlt2, ew])
      (by simp only [RExpr.maxVal, RExpr.eval, hq3_m, hq2_m, hq1_m, hq3_r10, hxs_m _ hlt2]; repeat' apply max_le
          all_goals (clear * - hV hlt2 hew_le; omega))
    have hq4_o' : q4.out = s.out := hq4_o.trans (hq3_o.trans (hq2_o.trans (hq1_o.trans ho)))
    have hq4_m' : q4.mem = st.mem := hq4_m.trans (hq3_m.trans (hq2_m.trans hq1_m))
    have hq4_r0 : q4.regs 0 = L0 := (hq4_u 0 (ne_of_beq_false rfl)).trans ((hq3_u 0 (ne_of_beq_false rfl)).trans ((hq2_u 0 (ne_of_beq_false rfl)).trans ((hq1_u 0 (ne_of_beq_false rfl)).trans hr0')))
    have hq4_r2 : q4.regs 2 = N := (hq4_u 2 (ne_of_beq_false rfl)).trans ((hq3_u 2 (ne_of_beq_false rfl)).trans ((hq2_u 2 (ne_of_beq_false rfl)).trans ((hq1_u 2 (ne_of_beq_false rfl)).trans hr2')))
    have hq4_r3 : q4.regs 3 = E := (hq4_u 3 (ne_of_beq_false rfl)).trans ((hq3_u 3 (ne_of_beq_false rfl)).trans ((hq2_u 3 (ne_of_beq_false rfl)).trans ((hq1_u 3 (ne_of_beq_false rfl)).trans hr3')))
    have hq4_r4 : q4.regs 4 = nHub := (hq4_u 4 (ne_of_beq_false rfl)).trans ((hq3_u 4 (ne_of_beq_false rfl)).trans ((hq2_u 4 (ne_of_beq_false rfl)).trans ((hq1_u 4 (ne_of_beq_false rfl)).trans hr4')))
    have hq4_r5 : q4.regs 5 = baseP := (hq4_u 5 (ne_of_beq_false rfl)).trans ((hq3_u 5 (ne_of_beq_false rfl)).trans ((hq2_u 5 (ne_of_beq_false rfl)).trans ((hq1_u 5 (ne_of_beq_false rfl)).trans hr5')))
    have hq4_r6 : q4.regs 6 = baseK := (hq4_u 6 (ne_of_beq_false rfl)).trans ((hq3_u 6 (ne_of_beq_false rfl)).trans ((hq2_u 6 (ne_of_beq_false rfl)).trans ((hq1_u 6 (ne_of_beq_false rfl)).trans hr6')))
    have hq4_r7 : q4.regs 7 = basePr := (hq4_u 7 (ne_of_beq_false rfl)).trans ((hq3_u 7 (ne_of_beq_false rfl)).trans ((hq2_u 7 (ne_of_beq_false rfl)).trans ((hq1_u 7 (ne_of_beq_false rfl)).trans hr7')))
    have hq4_r11 : q4.regs 11 = u := (hq4_u 11 (ne_of_beq_false rfl)).trans ((hq3_u 11 (ne_of_beq_false rfl)).trans hq2_s)
    have hq4_r12 : q4.regs 12 = v := (hq4_u 12 (ne_of_beq_false rfl)).trans hq3_s
    have hq4_r13 : q4.regs 13 = outBase := (hq4_u 13 (ne_of_beq_false rfl)).trans ((hq3_u 13 (ne_of_beq_false rfl)).trans ((hq2_u 13 (ne_of_beq_false rfl)).trans ((hq1_u 13 (ne_of_beq_false rfl)).trans hr13')))
    have hq4_r14 : q4.regs 14 = 0 := (hq4_u 14 (ne_of_beq_false rfl)).trans ((hq3_u 14 (ne_of_beq_false rfl)).trans ((hq2_u 14 (ne_of_beq_false rfl)).trans ((hq1_u 14 (ne_of_beq_false rfl)).trans hr14')))
    have hq4_r15 : q4.regs 15 = ew := hq4_s
    have hV_c_hub : RExpr.maxVal q4.regs q4.mem (.lt (.reg 11) (.reg 4)) ≤ V := by
      simp only [RExpr.maxVal, hq4_r11, hq4_r4]; repeat' apply max_le
      all_goals (clear * - hV hu_le; omega)
    have hinv_set8 : ∀ (q : ImpState), q.out = s.out → q.regs 0 = L0 → q.regs 2 = N → q.regs 3 = E →
        q.regs 4 = nHub → q.regs 5 = baseP → q.regs 6 = baseK → q.regs 7 = basePr → q.regs 13 = outBase → q.regs 14 = 0 →
        forkScanMemInv xs G V_in q (accAt (k + 1)).1 (accAt (k + 1)).2.1.reverse (accAt (k + 1)).2.2.reverse →
        Inv (k + 1) (q.setReg 8 (k + 1)) := fun q ho' h0' h2' h3' h4' h5' h6' h7' h13' h14' hmi' => by
      simp only [Inv, ImpState.setReg, Function.update_self,
        Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 8),
        Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 8),
        Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 8),
        Function.update_of_ne (ne_of_beq_false rfl : (4 : Fin 16) ≠ 8),
        Function.update_of_ne (ne_of_beq_false rfl : (5 : Fin 16) ≠ 8),
        Function.update_of_ne (ne_of_beq_false rfl : (6 : Fin 16) ≠ 8),
        Function.update_of_ne (ne_of_beq_false rfl : (7 : Fin 16) ≠ 8),
        Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 8),
        Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 8)]
      exact ⟨ho', h0', h2', h3', h4', h5', h6', h7', trivial, h13', h14', hmi'⟩
    by_cases hu_hub : u < nHub
    · obtain ⟨p1, hp1_eq, hp1_o, hp1_m, hp1_s, hp1_u⟩ := exists_setReg q4 10 (baseP + 3 * u)
      have h5' := imp_assign_step (dst := 10) (e := .add (.reg 5) (.mul (.const 3) (.reg 11))) (V := V) (M := M) hp1_eq
        (by simp [RExpr.eval, hq4_r5, hq4_r11])
        (by simp only [RExpr.maxVal, RExpr.eval, hq4_r5, hq4_r11]; repeat' apply max_le
            all_goals (clear * - hV hu_hub; omega))
      have hp_u := hm_pend u hu_hub
      cases hpu : pend u with
      | none =>
        rw [hpu] at hp_u
        obtain ⟨p2, hp2_eq, hp2_o, hp2_m, hp2_s, hp2_u⟩ := exists_setReg p1 1 0
        have h6' := imp_assign_step (dst := 1) (e := .load (.reg 10)) (V := V) (M := M) hp2_eq
          (by simp [RExpr.eval, hp1_m, hq4_m', hp1_s, hp_u])
          (by simp only [RExpr.maxVal, RExpr.eval, hp1_m, hq4_m', hp1_s, hp_u]; apply max_le <;> (clear * - hV hu_hub; omega))
        have hp2_r10 : p2.regs 10 = baseP + 3 * u := (hp2_u 10 (ne_of_beq_false rfl)).trans hp1_s
        have hp2_r12 : p2.regs 12 = v := (hp2_u 12 (ne_of_beq_false rfl)).trans ((hp1_u 12 (ne_of_beq_false rfl)).trans hq4_r12)
        have hp2_r15 : p2.regs 15 = ew := (hp2_u 15 (ne_of_beq_false rfl)).trans ((hp1_u 15 (ne_of_beq_false rfl)).trans hq4_r15)
        obtain ⟨p3, hp3_eq, hp3_o, hp3_r, hp3_ms, hp3_mu⟩ := exists_setMem' p2 (baseP + 3 * u) 1
        have h7' := imp_store_step (a := .reg 10) (v := .const 1) (V := V) (M := M) hp3_eq
          (by simp [RExpr.eval, hp2_r10]) rfl
          (by simp [RExpr.maxVal, hp2_r10]; clear * - hV hu_hub; omega) (by simp [RExpr.maxVal]; clear * - hV; omega)
          (by clear * - hM hu_hub; omega)
        obtain ⟨p4, hp4_eq, hp4_o, hp4_r, hp4_ms, hp4_mu⟩ := exists_setMem' p3 (baseP + 3 * u + 1) v
        have h8' := imp_store_step (a := .add (.reg 10) (.const 1)) (v := .reg 12) (V := V) (M := M) hp4_eq
          (by simp [RExpr.eval, hp3_r, hp2_r10]) (by simp [RExpr.eval, hp3_r, hp2_r12])
          (by simp [RExpr.maxVal, RExpr.eval, hp3_r, hp2_r10]; clear * - hV hu_hub; omega)
          (by simp [RExpr.maxVal, hp3_r, hp2_r12]; clear * - hV hv_le; omega)
          (by clear * - hM hu_hub; omega)
        obtain ⟨p5, hp5_eq, hp5_o, hp5_r, hp5_ms, hp5_mu⟩ := exists_setMem' p4 (baseP + 3 * u + 2) ew
        have h9' := imp_store_step (a := .add (.reg 10) (.const 2)) (v := .reg 15) (V := V) (M := M) hp5_eq
          (by simp [RExpr.eval, hp4_r, hp3_r, hp2_r10]) (by simp [RExpr.eval, hp4_r, hp3_r, hp2_r15])
          (by simp [RExpr.maxVal, RExpr.eval, hp4_r, hp3_r, hp2_r10]; clear * - hV hu_hub; omega)
          (by simp [RExpr.maxVal, hp4_r, hp3_r, hp2_r15]; clear * - hV hew_le; omega)
          (by clear * - hM hu_hub; omega)
        have hif_flag := BImp.Run.ifNz_false (c := .reg 1)
          (t := bSeq [
            .store (.reg 10) (.const 0),
            .assign 1 (.add (.reg 7) (.mul (.const 5) (.load (.add (.reg 0) (.const 2))))),
            .store (.reg 1) (.reg 11),
            .assign 11 (.load (.add (.reg 10) (.const 1))),
            .assign 10 (.load (.add (.reg 10) (.const 2))),
            .ifNz (.lt (.reg 11) (.reg 12))
              (bSeq [.store (.add (.reg 1) (.const 1)) (.reg 11), .store (.add (.reg 1) (.const 2)) (.reg 10),
                     .store (.add (.reg 1) (.const 3)) (.reg 12), .store (.add (.reg 1) (.const 4)) (.reg 15)])
              (bSeq [.store (.add (.reg 1) (.const 1)) (.reg 12), .store (.add (.reg 1) (.const 2)) (.reg 15),
                     .store (.add (.reg 1) (.const 3)) (.reg 11), .store (.add (.reg 1) (.const 4)) (.reg 10)]),
            .store (.add (.reg 0) (.const 2)) (.add (.load (.add (.reg 0) (.const 2))) (.const 1))
          ])
          (by simp [RExpr.eval, hp2_s]) (by simp [RExpr.maxVal, hp2_s])
          (h7'.seq (h8'.seq (h9'.seq (BImp.Run.skip _ V M))))
        have hif_hub := BImp.Run.ifNz_true (c := .lt (.reg 11) (.reg 4))
          (e := bSeq [
            .assign 1 (.add (.reg 6) (.mul (.const 3) (.load (.add (.reg 0) (.const 1))))),
            .store (.reg 1) (.reg 11), .store (.add (.reg 1) (.const 1)) (.reg 12),
            .store (.add (.reg 1) (.const 2)) (.reg 15),
            .store (.add (.reg 0) (.const 1)) (.add (.load (.add (.reg 0) (.const 1))) (.const 1))
          ])
          (by simp [RExpr.eval, hq4_r11, hq4_r4, hu_hub]) hV_c_hub
          (h5'.seq (h6'.seq (hif_flag.seq (BImp.Run.skip _ V M))))
        have hp5_reg : ∀ r : Fin 16, r ≠ 1 → r ≠ 10 → p5.regs r = q4.regs r := fun r hr1 hr10 => by
          rw [hp5_r, hp4_r, hp3_r, hp2_u r hr1, hp1_u r hr10]
        have hp5_mem_out : ∀ a, a ≠ baseP + 3 * u → a ≠ baseP + 3 * u + 1 → a ≠ baseP + 3 * u + 2 →
            memRead p5.mem a = memRead st.mem a := fun a ha0 ha1 ha2 => by
          rw [hp5_mu a ha2, hp4_mu a ha1, hp3_mu a ha0, hp2_m, hp1_m, hq4_m']
        have hacc_eq : accAt (k + 1) = (Function.update pend u (some (v, decZ ew)), kr, prl) := by
          rw [hacc_succ, he_k]; unfold forkPairStep; simp [hu_hub, hpu]
        refine ⟨p5, (h1'.seq (h2'.seq (h3'.seq (h4'.seq (hif_hub.seq (BImp.Run.skip _ V M)))))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
          hinv_set8 p5 (hp5_o.trans (hp4_o.trans (hp3_o.trans (hp2_o.trans (hp1_o.trans hq4_o')))))
            (by rw [hp5_reg 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hq4_r0])
            (by rw [hp5_reg 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hq4_r2])
            (by rw [hp5_reg 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hq4_r3])
            (by rw [hp5_reg 4 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hq4_r4])
            (by rw [hp5_reg 5 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hq4_r5])
            (by rw [hp5_reg 6 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hq4_r6])
            (by rw [hp5_reg 7 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hq4_r7])
            (by rw [hp5_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hq4_r13])
            (by rw [hp5_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hq4_r14]) ?_⟩
        rw [hacc_eq]; refine ⟨
          fun i hi => (hp5_mem_out i (by omega) (by omega) (by omega)).trans (hxs_m i hi),
          (hp5_mem_out L0 (by omega) (by omega) (by omega)).trans hm_nh,
          (hp5_mem_out (L0 + 1) (by omega) (by omega) (by omega)).trans hm_kl,
          (hp5_mem_out (L0 + 2) (by omega) (by omega) (by omega)).trans hm_pl,
          (hp5_mem_out (L0 + 6) (by omega) (by omega) (by omega)).trans hm_bp,
          (hp5_mem_out (L0 + 7) (by omega) (by omega) (by omega)).trans hm_bk,
          (hp5_mem_out (L0 + 8) (by omega) (by omega) (by omega)).trans hm_bpr,
          fun q hq => by
            by_cases hqu : q = u
            · subst hqu; simp only [Function.update_self]
              refine ⟨(hp5_mu _ (by omega)).trans ((hp4_mu _ (by omega)).trans hp3_ms),
                (hp5_mu _ (by omega)).trans hp4_ms, by rw [hp5_ms],
                by rw [(hp5_mu _ (by omega)).trans hp4_ms]; exact hv_le,
                by rw [hp5_ms]; exact hew_le⟩
            · simp only [Function.update_of_ne hqu]
              have hq_old := hm_pend q hq
              have hm0 := hp5_mem_out (baseP + 3 * q) (by omega) (by omega) (by omega)
              have hm1 := hp5_mem_out (baseP + 3 * q + 1) (by omega) (by omega) (by omega)
              have hm2 := hp5_mem_out (baseP + 3 * q + 2) (by omega) (by omega) (by omega)
              cases hpq : pend q with
              | none => rw [hpq] at hq_old; exact hm0.trans hq_old
              | some vw => rw [hpq] at hq_old; rcases vw with ⟨v0, w0⟩; rw [hm0, hm1, hm2]; exact hq_old,
          fun i hi => by
            have hm0 := hp5_mem_out (baseK + 3 * i) (by omega) (by omega) (by omega)
            have hm1 := hp5_mem_out (baseK + 3 * i + 1) (by omega) (by omega) (by omega)
            have hm2 := hp5_mem_out (baseK + 3 * i + 2) (by omega) (by omega) (by omega)
            rw [hm0, hm1, hm2]; exact hm_keep i hi,
          fun j hj => by
            have hm0 := hp5_mem_out (basePr + 5 * j) (by omega) (by omega) (by omega)
            have hm1 := hp5_mem_out (basePr + 5 * j + 1) (by omega) (by omega) (by omega)
            have hm2 := hp5_mem_out (basePr + 5 * j + 2) (by omega) (by omega) (by omega)
            have hm3 := hp5_mem_out (basePr + 5 * j + 3) (by omega) (by omega) (by omega)
            have hm4 := hp5_mem_out (basePr + 5 * j + 4) (by omega) (by omega) (by omega)
            rw [hm0, hm1, hm2, hm3, hm4]; exact hm_pairs j hj⟩
      | some vw =>
        rcases vw with ⟨v0, w0⟩
        rw [hpu] at hp_u
        rcases hp_u with ⟨hpu_f, hpu_v0, hpu_w0, hv0_le_raw, hew0_le⟩
        have hv0_le : v0 ≤ V_in := by rw [← hpu_v0]; exact hv0_le_raw
        set ew0 := memRead st.mem (baseP + 3 * u + 2)
        set m := prl.length
        set dst := basePr + 5 * m
        have hm_ltE : m < E := by clear * - hpr_le hk; omega
        have hm_len_rev : prl.reverse.length = m := List.length_reverse
        obtain ⟨p2, hp2_eq, hp2_o, hp2_m, hp2_s, hp2_u⟩ := exists_setReg p1 1 1
        have h6' := imp_assign_step (dst := 1) (e := .load (.reg 10)) (V := V) (M := M) hp2_eq
          (by simp [RExpr.eval, hp1_m, hq4_m', hp1_s, hpu_f])
          (by simp only [RExpr.maxVal, RExpr.eval, hp1_m, hq4_m', hp1_s, hpu_f]; apply max_le <;> (clear * - hV hu_hub; omega))
        have hp2_r0 : p2.regs 0 = L0 := (hp2_u 0 (ne_of_beq_false rfl)).trans ((hp1_u 0 (ne_of_beq_false rfl)).trans hq4_r0)
        have hp2_r7 : p2.regs 7 = basePr := (hp2_u 7 (ne_of_beq_false rfl)).trans ((hp1_u 7 (ne_of_beq_false rfl)).trans hq4_r7)
        have hp2_r10 : p2.regs 10 = baseP + 3 * u := (hp2_u 10 (ne_of_beq_false rfl)).trans hp1_s
        have hp2_r11 : p2.regs 11 = u := (hp2_u 11 (ne_of_beq_false rfl)).trans ((hp1_u 11 (ne_of_beq_false rfl)).trans hq4_r11)
        have hp2_r12 : p2.regs 12 = v := (hp2_u 12 (ne_of_beq_false rfl)).trans ((hp1_u 12 (ne_of_beq_false rfl)).trans hq4_r12)
        have hp2_r15 : p2.regs 15 = ew := (hp2_u 15 (ne_of_beq_false rfl)).trans ((hp1_u 15 (ne_of_beq_false rfl)).trans hq4_r15)
        have hp2_m' : p2.mem = st.mem := hp2_m.trans (hp1_m.trans hq4_m')
        obtain ⟨p3, hp3_eq, hp3_o, hp3_r, hp3_ms, hp3_mu⟩ := exists_setMem' p2 (baseP + 3 * u) 0
        have h7' := imp_store_step (a := .reg 10) (v := .const 0) (V := V) (M := M) hp3_eq
          (by simp [RExpr.eval, hp2_r10]) rfl
          (by simp [RExpr.maxVal, hp2_r10]; clear * - hV hu_hub; omega) (by simp [RExpr.maxVal])
          (by clear * - hM hu_hub; omega)
        have hp3_m_pl : memRead p3.mem (L0 + 2) = m := (hp3_mu _ (by omega)).trans (by rw [hp2_m', hm_pl, hm_len_rev])
        obtain ⟨p4, hp4_eq, hp4_o, hp4_m, hp4_s, hp4_u⟩ := exists_setReg p3 1 dst
        have h8' := imp_assign_step (dst := 1) (e := .add (.reg 7) (.mul (.const 5) (.load (.add (.reg 0) (.const 2))))) (V := V) (M := M) hp4_eq
          (by simp [RExpr.eval, hp3_r, hp2_r7, hp2_r0, hp3_m_pl, dst])
          (by simp only [RExpr.maxVal, RExpr.eval, hp3_r, hp2_r7, hp2_r0, hp3_m_pl]; repeat' apply max_le
              all_goals (clear * - hV hm_ltE; omega))
        obtain ⟨p5, hp5_eq, hp5_o, hp5_r, hp5_ms, hp5_mu⟩ := exists_setMem' p4 dst u
        have h9' := imp_store_step (a := .reg 1) (v := .reg 11) (V := V) (M := M) hp5_eq
          (by simp [RExpr.eval, hp4_s]) (by simp [RExpr.eval, hp4_u 11 (ne_of_beq_false rfl), hp3_r, hp2_r11])
          (by simp [RExpr.maxVal, hp4_s]; clear * - hV hm_ltE; omega)
          (by simp [RExpr.maxVal, hp4_u 11 (ne_of_beq_false rfl), hp3_r, hp2_r11]; clear * - hV hu_le; omega)
          (by clear * - hM hm_ltE; omega)
        have hp5_r10 : p5.regs 10 = baseP + 3 * u := by rw [hp5_r, hp4_u 10 (ne_of_beq_false rfl), hp3_r, hp2_r10]
        have hp5_m_v0 : memRead p5.mem (baseP + 3 * u + 1) = v0 :=
          (hp5_mu _ (by omega)).trans (by rw [hp4_m, hp3_mu _ (by omega), hp2_m', hpu_v0])
        have hp5_m_ew0 : memRead p5.mem (baseP + 3 * u + 2) = ew0 :=
          (hp5_mu _ (by omega)).trans (by rw [hp4_m, hp3_mu _ (by omega), hp2_m'])
        obtain ⟨p6, hp6_eq, hp6_o, hp6_m, hp6_s, hp6_u⟩ := exists_setReg p5 11 v0
        have h10' := imp_assign_step (dst := 11) (e := .load (.add (.reg 10) (.const 1))) (V := V) (M := M) hp6_eq
          (by simp [RExpr.eval, hp5_r10, hp5_m_v0])
          (by simp only [RExpr.maxVal, RExpr.eval, hp5_r10, hp5_m_v0]; repeat' apply max_le
              all_goals (clear * - hV hu_hub hv0_le; omega))
        have hp6_r10 : p6.regs 10 = baseP + 3 * u := (hp6_u 10 (ne_of_beq_false rfl)).trans hp5_r10
        obtain ⟨p7, hp7_eq, hp7_o, hp7_m, hp7_s, hp7_u⟩ := exists_setReg p6 10 ew0
        have h11' := imp_assign_step (dst := 10) (e := .load (.add (.reg 10) (.const 2))) (V := V) (M := M) hp7_eq
          (by simp [RExpr.eval, hp6_m, hp6_r10, hp5_m_ew0])
          (by simp only [RExpr.maxVal, RExpr.eval, hp6_m, hp6_r10, hp5_m_ew0]; repeat' apply max_le
              all_goals (clear * - hV hu_hub hew0_le; omega))
        have hp7_r0 : p7.regs 0 = L0 := (hp7_u 0 (ne_of_beq_false rfl)).trans ((hp6_u 0 (ne_of_beq_false rfl)).trans (by rw [hp5_r, hp4_u 0 (ne_of_beq_false rfl), hp3_r, hp2_r0]))
        have hp7_r1 : p7.regs 1 = dst := (hp7_u 1 (ne_of_beq_false rfl)).trans ((hp6_u 1 (ne_of_beq_false rfl)).trans (by rw [hp5_r, hp4_s]))
        have hp7_r10 : p7.regs 10 = ew0 := hp7_s
        have hp7_r11 : p7.regs 11 = v0 := (hp7_u 11 (ne_of_beq_false rfl)).trans hp6_s
        have hp7_r12 : p7.regs 12 = v := (hp7_u 12 (ne_of_beq_false rfl)).trans ((hp6_u 12 (ne_of_beq_false rfl)).trans (by rw [hp5_r, hp4_u 12 (ne_of_beq_false rfl), hp3_r, hp2_r12]))
        have hp7_r15 : p7.regs 15 = ew := (hp7_u 15 (ne_of_beq_false rfl)).trans ((hp6_u 15 (ne_of_beq_false rfl)).trans (by rw [hp5_r, hp4_u 15 (ne_of_beq_false rfl), hp3_r, hp2_r15]))
        set a1 := if v0 < v then v0 else v
        set a2 := if v0 < v then ew0 else ew
        set a3 := if v0 < v then v else v0
        set a4 := if v0 < v then ew else ew0
        have ha_le : a1 ≤ V_in ∧ a2 ≤ V_in ∧ a3 ≤ V_in ∧ a4 ≤ V_in := by
          dsimp only [a1, a2, a3, a4]; split_ifs <;> exact ⟨by assumption, by assumption, by assumption, by assumption⟩
        have hV_ord : RExpr.maxVal p7.regs p7.mem (.lt (.reg 11) (.reg 12)) ≤ V := by
          simp only [RExpr.maxVal, hp7_r11, hp7_r12]; repeat' apply max_le
          all_goals (clear * - hV hv0_le hv_le; omega)
        have hstore4 : ∃ p11, (BImp.ifNz (.lt (.reg 11) (.reg 12))
            (bSeq [.store (.add (.reg 1) (.const 1)) (.reg 11), .store (.add (.reg 1) (.const 2)) (.reg 10),
                   .store (.add (.reg 1) (.const 3)) (.reg 12), .store (.add (.reg 1) (.const 4)) (.reg 15)])
            (bSeq [.store (.add (.reg 1) (.const 1)) (.reg 12), .store (.add (.reg 1) (.const 2)) (.reg 15),
                   .store (.add (.reg 1) (.const 3)) (.reg 11), .store (.add (.reg 1) (.const 4)) (.reg 10)])).Run p7 p11 25 V M ∧
            p11.out = p7.out ∧ p11.regs = p7.regs ∧
            memRead p11.mem (dst + 1) = a1 ∧ memRead p11.mem (dst + 2) = a2 ∧
            memRead p11.mem (dst + 3) = a3 ∧ memRead p11.mem (dst + 4) = a4 ∧
            (∀ a, a ≠ dst + 1 → a ≠ dst + 2 → a ≠ dst + 3 → a ≠ dst + 4 → memRead p11.mem a = memRead p7.mem a) := by
          obtain ⟨w1, hw1_eq, hw1_o, hw1_r, hw1_ms, hw1_mu⟩ := exists_setMem' p7 (dst + 1) a1
          obtain ⟨w2, hw2_eq, hw2_o, hw2_r, hw2_ms, hw2_mu⟩ := exists_setMem' w1 (dst + 2) a2
          obtain ⟨w3, hw3_eq, hw3_o, hw3_r, hw3_ms, hw3_mu⟩ := exists_setMem' w2 (dst + 3) a3
          obtain ⟨w4, hw4_eq, hw4_o, hw4_r, hw4_ms, hw4_mu⟩ := exists_setMem' w3 (dst + 4) a4
          have hmem_post : w4.out = p7.out ∧ w4.regs = p7.regs ∧
              memRead w4.mem (dst + 1) = a1 ∧ memRead w4.mem (dst + 2) = a2 ∧
              memRead w4.mem (dst + 3) = a3 ∧ memRead w4.mem (dst + 4) = a4 ∧
              (∀ a, a ≠ dst + 1 → a ≠ dst + 2 → a ≠ dst + 3 → a ≠ dst + 4 → memRead w4.mem a = memRead p7.mem a) :=
            ⟨hw4_o.trans (hw3_o.trans (hw2_o.trans hw1_o)), by rw [hw4_r, hw3_r, hw2_r, hw1_r],
             (hw4_mu _ (by omega)).trans ((hw3_mu _ (by omega)).trans ((hw2_mu _ (by omega)).trans hw1_ms)),
             (hw4_mu _ (by omega)).trans ((hw3_mu _ (by omega)).trans hw2_ms),
             (hw4_mu _ (by omega)).trans hw3_ms, hw4_ms,
             fun a ha1 ha2 ha3 ha4 => (hw4_mu a ha4).trans ((hw3_mu a ha3).trans ((hw2_mu a ha2).trans (hw1_mu a ha1)))⟩
          by_cases hlt_v : v0 < v
          · have ha_eq : a1 = v0 ∧ a2 = ew0 ∧ a3 = v ∧ a4 = ew := by simp [a1, a2, a3, a4, hlt_v]
            have hs1 := imp_store_step (a := .add (.reg 1) (.const 1)) (v := .reg 11) (V := V) (M := M) hw1_eq
              (by simp [RExpr.eval, hp7_r1]) (by simp [RExpr.eval, hp7_r11, ha_eq.1])
              (by simp [RExpr.maxVal, RExpr.eval, hp7_r1]; clear * - hV hm_ltE; omega)
              (by simp [RExpr.maxVal, hp7_r11]; clear * - hV hv0_le; omega) (by clear * - hM hm_ltE; omega)
            have hs2 := imp_store_step (a := .add (.reg 1) (.const 2)) (v := .reg 10) (V := V) (M := M) hw2_eq
              (by simp [RExpr.eval, hw1_r, hp7_r1]) (by simp [RExpr.eval, hw1_r, hp7_r10, ha_eq.2.1])
              (by simp [RExpr.maxVal, RExpr.eval, hw1_r, hp7_r1]; clear * - hV hm_ltE; omega)
              (by simp [RExpr.maxVal, hw1_r, hp7_r10]; clear * - hV hew0_le; omega) (by clear * - hM hm_ltE; omega)
            have hs3 := imp_store_step (a := .add (.reg 1) (.const 3)) (v := .reg 12) (V := V) (M := M) hw3_eq
              (by simp [RExpr.eval, hw2_r, hw1_r, hp7_r1]) (by simp [RExpr.eval, hw2_r, hw1_r, hp7_r12, ha_eq.2.2.1])
              (by simp [RExpr.maxVal, RExpr.eval, hw2_r, hw1_r, hp7_r1]; clear * - hV hm_ltE; omega)
              (by simp [RExpr.maxVal, hw2_r, hw1_r, hp7_r12]; clear * - hV hv_le; omega) (by clear * - hM hm_ltE; omega)
            have hs4 := imp_store_step (a := .add (.reg 1) (.const 4)) (v := .reg 15) (V := V) (M := M) hw4_eq
              (by simp [RExpr.eval, hw3_r, hw2_r, hw1_r, hp7_r1]) (by simp [RExpr.eval, hw3_r, hw2_r, hw1_r, hp7_r15, ha_eq.2.2.2])
              (by simp [RExpr.maxVal, RExpr.eval, hw3_r, hw2_r, hw1_r, hp7_r1]; clear * - hV hm_ltE; omega)
              (by simp [RExpr.maxVal, hw3_r, hw2_r, hw1_r, hp7_r15]; clear * - hV hew_le; omega) (by clear * - hM hm_ltE; omega)
            have hif := BImp.Run.ifNz_true (c := .lt (.reg 11) (.reg 12))
              (e := bSeq [.store (.add (.reg 1) (.const 1)) (.reg 12), .store (.add (.reg 1) (.const 2)) (.reg 15),
                          .store (.add (.reg 1) (.const 3)) (.reg 11), .store (.add (.reg 1) (.const 4)) (.reg 10)])
              (by simp [RExpr.eval, hp7_r11, hp7_r12, hlt_v]) hV_ord (hs1.seq (hs2.seq (hs3.seq (hs4.seq (BImp.Run.skip _ V M)))))
            exact ⟨w4, hif.mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl, hmem_post⟩
          · have ha_eq : a1 = v ∧ a2 = ew ∧ a3 = v0 ∧ a4 = ew0 := by simp [a1, a2, a3, a4, hlt_v]
            have hs1 := imp_store_step (a := .add (.reg 1) (.const 1)) (v := .reg 12) (V := V) (M := M) hw1_eq
              (by simp [RExpr.eval, hp7_r1]) (by simp [RExpr.eval, hp7_r12, ha_eq.1])
              (by simp [RExpr.maxVal, RExpr.eval, hp7_r1]; clear * - hV hm_ltE; omega)
              (by simp [RExpr.maxVal, hp7_r12]; clear * - hV hv_le; omega) (by clear * - hM hm_ltE; omega)
            have hs2 := imp_store_step (a := .add (.reg 1) (.const 2)) (v := .reg 15) (V := V) (M := M) hw2_eq
              (by simp [RExpr.eval, hw1_r, hp7_r1]) (by simp [RExpr.eval, hw1_r, hp7_r15, ha_eq.2.1])
              (by simp [RExpr.maxVal, RExpr.eval, hw1_r, hp7_r1]; clear * - hV hm_ltE; omega)
              (by simp [RExpr.maxVal, hw1_r, hp7_r15]; clear * - hV hew_le; omega) (by clear * - hM hm_ltE; omega)
            have hs3 := imp_store_step (a := .add (.reg 1) (.const 3)) (v := .reg 11) (V := V) (M := M) hw3_eq
              (by simp [RExpr.eval, hw2_r, hw1_r, hp7_r1]) (by simp [RExpr.eval, hw2_r, hw1_r, hp7_r11, ha_eq.2.2.1])
              (by simp [RExpr.maxVal, RExpr.eval, hw2_r, hw1_r, hp7_r1]; clear * - hV hm_ltE; omega)
              (by simp [RExpr.maxVal, hw2_r, hw1_r, hp7_r11]; clear * - hV hv0_le; omega) (by clear * - hM hm_ltE; omega)
            have hs4 := imp_store_step (a := .add (.reg 1) (.const 4)) (v := .reg 10) (V := V) (M := M) hw4_eq
              (by simp [RExpr.eval, hw3_r, hw2_r, hw1_r, hp7_r1]) (by simp [RExpr.eval, hw3_r, hw2_r, hw1_r, hp7_r10, ha_eq.2.2.2])
              (by simp [RExpr.maxVal, RExpr.eval, hw3_r, hw2_r, hw1_r, hp7_r1]; clear * - hV hm_ltE; omega)
              (by simp [RExpr.maxVal, hw3_r, hw2_r, hw1_r, hp7_r10]; clear * - hV hew0_le; omega) (by clear * - hM hm_ltE; omega)
            have hif := BImp.Run.ifNz_false (c := .lt (.reg 11) (.reg 12))
              (t := bSeq [.store (.add (.reg 1) (.const 1)) (.reg 11), .store (.add (.reg 1) (.const 2)) (.reg 10),
                          .store (.add (.reg 1) (.const 3)) (.reg 12), .store (.add (.reg 1) (.const 4)) (.reg 15)])
              (by simp [RExpr.eval, hp7_r11, hp7_r12, hlt_v]) hV_ord (hs1.seq (hs2.seq (hs3.seq (hs4.seq (BImp.Run.skip _ V M)))))
            exact ⟨w4, hif.mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl, hmem_post⟩
        rcases hstore4 with ⟨p11, hp11_run, hp11_o, hp11_r, hp11_m1, hp11_m2, hp11_m3, hp11_m4, hp11_mu⟩
        have hp11_m_pl : memRead p11.mem (L0 + 2) = m :=
          (hp11_mu _ (by omega) (by omega) (by omega) (by omega)).trans
            (by rw [hp7_m, hp6_m, hp5_mu _ (by omega), hp4_m, hp3_m_pl])
        obtain ⟨p12, hp12_eq, hp12_o, hp12_r, hp12_ms, hp12_mu⟩ := exists_setMem' p11 (L0 + 2) (m + 1)
        have h12' := imp_store_step (a := .add (.reg 0) (.const 2)) (v := .add (.load (.add (.reg 0) (.const 2))) (.const 1)) (V := V) (M := M) hp12_eq
          (by simp [RExpr.eval, hp11_r, hp7_r0]) (by simp [RExpr.eval, hp11_r, hp7_r0, hp11_m_pl])
          (by simp [RExpr.maxVal, RExpr.eval, hp11_r, hp7_r0]; clear * - hV; omega)
          (by simp only [RExpr.maxVal, RExpr.eval, hp11_r, hp7_r0, hp11_m_pl]; repeat' apply max_le
              all_goals (clear * - hV hm_ltE; omega))
          (by clear * - hM; omega)
        have hif_flag := BImp.Run.ifNz_true (c := .reg 1)
          (e := bSeq [.store (.reg 10) (.const 1), .store (.add (.reg 10) (.const 1)) (.reg 12), .store (.add (.reg 10) (.const 2)) (.reg 15)])
          (by simp [RExpr.eval, hp2_s]) (by simp [RExpr.maxVal, hp2_s]; clear * - hV; omega)
          (h7'.seq (h8'.seq (h9'.seq (h10'.seq (h11'.seq (hp11_run.seq (h12'.seq (BImp.Run.skip _ V M))))))))
        have hif_hub := BImp.Run.ifNz_true (c := .lt (.reg 11) (.reg 4))
          (e := bSeq [
            .assign 1 (.add (.reg 6) (.mul (.const 3) (.load (.add (.reg 0) (.const 1))))),
            .store (.reg 1) (.reg 11), .store (.add (.reg 1) (.const 1)) (.reg 12),
            .store (.add (.reg 1) (.const 2)) (.reg 15),
            .store (.add (.reg 0) (.const 1)) (.add (.load (.add (.reg 0) (.const 1))) (.const 1))
          ])
          (by simp [RExpr.eval, hq4_r11, hq4_r4, hu_hub]) hV_c_hub
          (h5'.seq (h6'.seq (hif_flag.seq (BImp.Run.skip _ V M))))
        have hp12_reg : ∀ r : Fin 16, r ≠ 1 → r ≠ 10 → r ≠ 11 → p12.regs r = q4.regs r := fun r hr1 hr10 hr11 => by
          rw [hp12_r, hp11_r, hp7_u r hr10, hp6_u r hr11, hp5_r, hp4_u r hr1, hp3_r, hp2_u r hr1, hp1_u r hr10]
        have hp12_mem_out : ∀ a, a ≠ L0 + 2 → a ≠ baseP + 3 * u →
            a ≠ dst → a ≠ dst + 1 → a ≠ dst + 2 → a ≠ dst + 3 → a ≠ dst + 4 →
            memRead p12.mem a = memRead st.mem a := fun a hL hP hd0 hd1 hd2 hd3 hd4 => by
          rw [hp12_mu a hL, hp11_mu a hd1 hd2 hd3 hd4, hp7_m, hp6_m, hp5_mu a hd0, hp4_m, hp3_mu a hP, hp2_m']
        set newPr := if v0 < v then (u, v0, w0, v, decZ ew) else (u, v, decZ ew, v0, w0)
        have hacc_eq : accAt (k + 1) = (Function.update pend u none, kr, newPr :: prl) := by
          rw [hacc_succ, he_k]; unfold forkPairStep; simp [hu_hub, hpu, newPr]
        have hnewPr_fields : newPr.1 = u ∧ newPr.2.1 = a1 ∧ newPr.2.2.1 = decZ a2 ∧
            newPr.2.2.2.1 = a3 ∧ newPr.2.2.2.2 = decZ a4 := by
          dsimp only [newPr, a1, a2, a3, a4]; split_ifs <;> exact ⟨rfl, rfl, by simp [hpu_w0], rfl, by simp [hpu_w0]⟩
        refine ⟨p12, (h1'.seq (h2'.seq (h3'.seq (h4'.seq (hif_hub.seq (BImp.Run.skip _ V M)))))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
          hinv_set8 p12 (hp12_o.trans (hp11_o.trans (hp7_o.trans (hp6_o.trans (hp5_o.trans (hp4_o.trans (hp3_o.trans (hp2_o.trans (hp1_o.trans hq4_o')))))))))
            (by rw [hp12_reg 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hq4_r0])
            (by rw [hp12_reg 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hq4_r2])
            (by rw [hp12_reg 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hq4_r3])
            (by rw [hp12_reg 4 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hq4_r4])
            (by rw [hp12_reg 5 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hq4_r5])
            (by rw [hp12_reg 6 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hq4_r6])
            (by rw [hp12_reg 7 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hq4_r7])
            (by rw [hp12_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hq4_r13])
            (by rw [hp12_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hq4_r14]) ?_⟩
        have hp12_lt : ∀ a, a < baseP → a ≠ L0 + 2 → memRead p12.mem a = memRead st.mem a := fun a ha hL =>
          hp12_mem_out a hL (by clear * - ha; omega) (by clear * - ha; omega) (by clear * - ha; omega)
            (by clear * - ha; omega) (by clear * - ha; omega) (by clear * - ha; omega)
        have hp12_p : ∀ q r, q < nHub → q ≠ u → r < 3 → memRead p12.mem (baseP + 3 * q + r) = memRead st.mem (baseP + 3 * q + r) :=
          fun q r hq hqu hr => hp12_mem_out _ (by clear * -; omega) (by clear * - hqu hr; omega)
            (by clear * - hq hr; omega) (by clear * - hq hr; omega) (by clear * - hq hr; omega)
            (by clear * - hq hr; omega) (by clear * - hq hr; omega)
        have hp12_k : ∀ i r, i < E → r < 3 → memRead p12.mem (baseK + 3 * i + r) = memRead st.mem (baseK + 3 * i + r) :=
          fun i r hi hr => hp12_mem_out _ (by clear * -; omega) (by clear * - hu_hub; omega)
            (by clear * - hi hr; omega) (by clear * - hi hr; omega) (by clear * - hi hr; omega)
            (by clear * - hi hr; omega) (by clear * - hi hr; omega)
        have hp12_pr : ∀ j r, j < m → r < 5 → memRead p12.mem (basePr + 5 * j + r) = memRead st.mem (basePr + 5 * j + r) :=
          fun j r hj hr => hp12_mem_out _ (by clear * -; omega) (by clear * - hu_hub; omega)
            (by clear * - hj hr; omega) (by clear * - hj hr; omega) (by clear * - hj hr; omega)
            (by clear * - hj hr; omega) (by clear * - hj hr; omega)
        rw [hacc_eq]
        refine ⟨
          fun i hi => (hp12_lt i (by clear * - hi; omega) (by clear * - hi; omega)).trans (hxs_m i hi),
          (hp12_lt L0 (by clear * -; omega) (by clear * -; omega)).trans hm_nh,
          (hp12_lt (L0 + 1) (by clear * -; omega) (by clear * -; omega)).trans hm_kl,
          by rw [hp12_ms, List.reverse_cons, List.length_append, List.length_cons, List.length_nil, hm_len_rev],
          (hp12_lt (L0 + 6) (by clear * -; omega) (by clear * -; omega)).trans hm_bp,
          (hp12_lt (L0 + 7) (by clear * -; omega) (by clear * -; omega)).trans hm_bk,
          (hp12_lt (L0 + 8) (by clear * -; omega) (by clear * -; omega)).trans hm_bpr,
          fun q hq => by
            by_cases hqu : q = u
            · subst hqu; simp only [Function.update_self]
              rw [hp12_mu _ (by clear * -; omega), hp11_mu _ (by clear * - hu_hub; omega) (by clear * - hu_hub; omega) (by clear * - hu_hub; omega) (by clear * - hu_hub; omega), hp7_m, hp6_m, hp5_mu _ (by clear * - hu_hub; omega), hp4_m, hp3_ms]
            · simp only [Function.update_of_ne hqu]
              have hq_old := hm_pend q hq
              have hm0 : memRead p12.mem (baseP + 3 * q) = memRead st.mem (baseP + 3 * q) := hp12_p q 0 hq hqu (by omega)
              have hm1 := hp12_p q 1 hq hqu (by omega)
              have hm2 := hp12_p q 2 hq hqu (by omega)
              cases hpq : pend q with
              | none => rw [hpq] at hq_old; exact hm0.trans hq_old
              | some vw' => rw [hpq] at hq_old; rcases vw' with ⟨v', w'⟩; rw [hm0, hm1, hm2]; exact hq_old,
          fun i hi => by
            dsimp only at hi
            have hiE : i < E := by have h1 : kr.reverse.length = kr.length := List.length_reverse; clear * - hi h1 hkr_le hk; omega
            have hm0 : memRead p12.mem (baseK + 3 * i) = memRead st.mem (baseK + 3 * i) := hp12_k i 0 hiE (by omega)
            have hm1 := hp12_k i 1 hiE (by omega)
            have hm2 := hp12_k i 2 hiE (by omega)
            rw [hm0, hm1, hm2]; exact hm_keep i hi,
          fun j hj => by
            have hj' : j < (prl.reverse ++ [newPr]).length := by simpa only [List.reverse_cons] using hj
            by_cases hjm : j < m
            · have hjm' : j < prl.reverse.length := by rw [hm_len_rev]; exact hjm
              have hget : (newPr :: prl).reverse[j]'hj = prl.reverse[j]'hjm' := by
                have h1 : (prl.reverse ++ [newPr])[j]'hj' = prl.reverse[j]'hjm' := List.getElem_append_left hjm'
                simpa only [List.reverse_cons] using h1
              rw [hget]
              have hm0 : memRead p12.mem (basePr + 5 * j) = memRead st.mem (basePr + 5 * j) := hp12_pr j 0 hjm (by omega)
              have hm1 := hp12_pr j 1 hjm (by omega)
              have hm2 := hp12_pr j 2 hjm (by omega)
              have hm3 := hp12_pr j 3 hjm (by omega)
              have hm4 := hp12_pr j 4 hjm (by omega)
              rw [hm0, hm1, hm2, hm3, hm4]; exact hm_pairs j hjm'
            · have hjeq : j = m := by rw [List.length_append, List.length_cons, List.length_nil, hm_len_rev] at hj'; clear * - hj' hjm; omega
              subst hjeq
              have hget : (newPr :: prl).reverse[m]'hj = newPr := by
                have h1 : (prl.reverse ++ [newPr])[m]'hj' = newPr := by
                  rw [List.getElem_append_right (by rw [hm_len_rev])]; simp [hm_len_rev]
                simpa only [List.reverse_cons] using h1
              rw [hget]
              have hm0 : memRead p12.mem (basePr + 5 * m) = u := by
                rw [hp12_mu _ (by clear * -; omega), hp11_mu _ (by clear * -; omega) (by clear * -; omega) (by clear * -; omega) (by clear * -; omega), hp7_m, hp6_m, hp5_ms]
              have hm1 : memRead p12.mem (basePr + 5 * m + 1) = a1 := (hp12_mu _ (by clear * -; omega)).trans hp11_m1
              have hm2 : memRead p12.mem (basePr + 5 * m + 2) = a2 := (hp12_mu _ (by clear * -; omega)).trans hp11_m2
              have hm3 : memRead p12.mem (basePr + 5 * m + 3) = a3 := (hp12_mu _ (by clear * -; omega)).trans hp11_m3
              have hm4 : memRead p12.mem (basePr + 5 * m + 4) = a4 := (hp12_mu _ (by clear * -; omega)).trans hp11_m4
              rw [hm0, hm1, hm2, hm3, hm4]
              exact ⟨hnewPr_fields.1.symm, hnewPr_fields.2.1.symm, hnewPr_fields.2.2.1.symm,
                hnewPr_fields.2.2.2.1.symm, hnewPr_fields.2.2.2.2.symm,
                hu_le, ha_le.1, ha_le.2.1, ha_le.2.2.1, ha_le.2.2.2⟩⟩
    · set kl := kr.length
      set dst := baseK + 3 * kl
      have hkl_ltE : kl < E := by clear * - hkr_le hk; omega
      have hkl_rev : kr.reverse.length = kl := List.length_reverse
      obtain ⟨p1, hp1_eq, hp1_o, hp1_m, hp1_s, hp1_u⟩ := exists_setReg q4 1 dst
      have h5' := imp_assign_step (dst := 1) (e := .add (.reg 6) (.mul (.const 3) (.load (.add (.reg 0) (.const 1))))) (V := V) (M := M) hp1_eq
        (by simp [RExpr.eval, hq4_r6, hq4_r0, hq4_m', hm_kl, hkl_rev, dst])
        (by simp only [RExpr.maxVal, RExpr.eval, hq4_r6, hq4_r0, hq4_m', hm_kl, hkl_rev]; repeat' apply max_le
            all_goals (clear * - hV hkl_ltE; omega))
      have hp1_r0 : p1.regs 0 = L0 := (hp1_u 0 (ne_of_beq_false rfl)).trans hq4_r0
      have hp1_r11 : p1.regs 11 = u := (hp1_u 11 (ne_of_beq_false rfl)).trans hq4_r11
      have hp1_r12 : p1.regs 12 = v := (hp1_u 12 (ne_of_beq_false rfl)).trans hq4_r12
      have hp1_r15 : p1.regs 15 = ew := (hp1_u 15 (ne_of_beq_false rfl)).trans hq4_r15
      obtain ⟨p2, hp2_eq, hp2_o, hp2_r, hp2_ms, hp2_mu⟩ := exists_setMem' p1 dst u
      have h6' := imp_store_step (a := .reg 1) (v := .reg 11) (V := V) (M := M) hp2_eq
        (by simp [RExpr.eval, hp1_s]) (by simp [RExpr.eval, hp1_r11])
        (by simp [RExpr.maxVal, hp1_s]; clear * - hV hkl_ltE; omega)
        (by simp [RExpr.maxVal, hp1_r11]; clear * - hV hu_le; omega) (by clear * - hM hkl_ltE; omega)
      obtain ⟨p3, hp3_eq, hp3_o, hp3_r, hp3_ms, hp3_mu⟩ := exists_setMem' p2 (dst + 1) v
      have h7' := imp_store_step (a := .add (.reg 1) (.const 1)) (v := .reg 12) (V := V) (M := M) hp3_eq
        (by simp [RExpr.eval, hp2_r, hp1_s]) (by simp [RExpr.eval, hp2_r, hp1_r12])
        (by simp [RExpr.maxVal, RExpr.eval, hp2_r, hp1_s]; clear * - hV hkl_ltE; omega)
        (by simp [RExpr.maxVal, hp2_r, hp1_r12]; clear * - hV hv_le; omega) (by clear * - hM hkl_ltE; omega)
      obtain ⟨p4, hp4_eq, hp4_o, hp4_r, hp4_ms, hp4_mu⟩ := exists_setMem' p3 (dst + 2) ew
      have h8' := imp_store_step (a := .add (.reg 1) (.const 2)) (v := .reg 15) (V := V) (M := M) hp4_eq
        (by simp [RExpr.eval, hp3_r, hp2_r, hp1_s]) (by simp [RExpr.eval, hp3_r, hp2_r, hp1_r15])
        (by simp [RExpr.maxVal, RExpr.eval, hp3_r, hp2_r, hp1_s]; clear * - hV hkl_ltE; omega)
        (by simp [RExpr.maxVal, hp3_r, hp2_r, hp1_r15]; clear * - hV hew_le; omega) (by clear * - hM hkl_ltE; omega)
      have hp4_m_kl : memRead p4.mem (L0 + 1) = kl :=
        (hp4_mu _ (by omega)).trans ((hp3_mu _ (by omega)).trans ((hp2_mu _ (by omega)).trans (by rw [hp1_m, hq4_m', hm_kl, hkl_rev])))
      obtain ⟨p5, hp5_eq, hp5_o, hp5_r, hp5_ms, hp5_mu⟩ := exists_setMem' p4 (L0 + 1) (kl + 1)
      have h9' := imp_store_step (a := .add (.reg 0) (.const 1)) (v := .add (.load (.add (.reg 0) (.const 1))) (.const 1)) (V := V) (M := M) hp5_eq
        (by simp [RExpr.eval, hp4_r, hp3_r, hp2_r, hp1_r0]) (by simp [RExpr.eval, hp4_r, hp3_r, hp2_r, hp1_r0, hp4_m_kl])
        (by simp [RExpr.maxVal, RExpr.eval, hp4_r, hp3_r, hp2_r, hp1_r0]; clear * - hV; omega)
        (by simp only [RExpr.maxVal, RExpr.eval, hp4_r, hp3_r, hp2_r, hp1_r0, hp4_m_kl]; repeat' apply max_le
            all_goals (clear * - hV hkl_ltE; omega))
        (by clear * - hM; omega)
      have hif_hub := BImp.Run.ifNz_false (c := .lt (.reg 11) (.reg 4))
        (t := bSeq [
          .assign 10 (.add (.reg 5) (.mul (.const 3) (.reg 11))),
          .assign 1 (.load (.reg 10)),
          .ifNz (.reg 1)
            (bSeq [
              .store (.reg 10) (.const 0),
              .assign 1 (.add (.reg 7) (.mul (.const 5) (.load (.add (.reg 0) (.const 2))))),
              .store (.reg 1) (.reg 11),
              .assign 11 (.load (.add (.reg 10) (.const 1))),
              .assign 10 (.load (.add (.reg 10) (.const 2))),
              .ifNz (.lt (.reg 11) (.reg 12))
                (bSeq [.store (.add (.reg 1) (.const 1)) (.reg 11), .store (.add (.reg 1) (.const 2)) (.reg 10),
                       .store (.add (.reg 1) (.const 3)) (.reg 12), .store (.add (.reg 1) (.const 4)) (.reg 15)])
                (bSeq [.store (.add (.reg 1) (.const 1)) (.reg 12), .store (.add (.reg 1) (.const 2)) (.reg 15),
                       .store (.add (.reg 1) (.const 3)) (.reg 11), .store (.add (.reg 1) (.const 4)) (.reg 10)]),
              .store (.add (.reg 0) (.const 2)) (.add (.load (.add (.reg 0) (.const 2))) (.const 1))
            ])
            (bSeq [.store (.reg 10) (.const 1), .store (.add (.reg 10) (.const 1)) (.reg 12), .store (.add (.reg 10) (.const 2)) (.reg 15)])
        ])
        (by simp [RExpr.eval, hq4_r11, hq4_r4, hu_hub]) hV_c_hub
        (h5'.seq (h6'.seq (h7'.seq (h8'.seq (h9'.seq (BImp.Run.skip _ V M))))))
      have hp5_reg : ∀ r : Fin 16, r ≠ 1 → p5.regs r = q4.regs r := fun r hr1 => by
        rw [hp5_r, hp4_r, hp3_r, hp2_r, hp1_u r hr1]
      have hp5_mem_out : ∀ a, a ≠ L0 + 1 → a ≠ dst → a ≠ dst + 1 → a ≠ dst + 2 →
          memRead p5.mem a = memRead st.mem a := fun a hL hd0 hd1 hd2 => by
        rw [hp5_mu a hL, hp4_mu a hd2, hp3_mu a hd1, hp2_mu a hd0, hp1_m, hq4_m']
      have hacc_eq : accAt (k + 1) = (pend, (u, v, decZ ew) :: kr, prl) := by
        rw [hacc_succ, he_k]; unfold forkPairStep; simp [hu_hub]
      refine ⟨p5, (h1'.seq (h2'.seq (h3'.seq (h4'.seq (hif_hub.seq (BImp.Run.skip _ V M)))))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
        hinv_set8 p5 (hp5_o.trans (hp4_o.trans (hp3_o.trans (hp2_o.trans (hp1_o.trans hq4_o')))))
          (by rw [hp5_reg 0 (ne_of_beq_false rfl), hq4_r0])
          (by rw [hp5_reg 2 (ne_of_beq_false rfl), hq4_r2])
          (by rw [hp5_reg 3 (ne_of_beq_false rfl), hq4_r3])
          (by rw [hp5_reg 4 (ne_of_beq_false rfl), hq4_r4])
          (by rw [hp5_reg 5 (ne_of_beq_false rfl), hq4_r5])
          (by rw [hp5_reg 6 (ne_of_beq_false rfl), hq4_r6])
          (by rw [hp5_reg 7 (ne_of_beq_false rfl), hq4_r7])
          (by rw [hp5_reg 13 (ne_of_beq_false rfl), hq4_r13])
          (by rw [hp5_reg 14 (ne_of_beq_false rfl), hq4_r14]) ?_⟩
      have hp5_lt : ∀ a, a < baseP → a ≠ L0 + 1 → memRead p5.mem a = memRead st.mem a := fun a ha hL =>
        hp5_mem_out a hL (by clear * - ha; omega) (by clear * - ha; omega) (by clear * - ha; omega)
      have hp5_p : ∀ q r, q < nHub → r < 3 → memRead p5.mem (baseP + 3 * q + r) = memRead st.mem (baseP + 3 * q + r) :=
        fun q r hq hr => hp5_mem_out _ (by clear * -; omega) (by clear * - hq hr; omega) (by clear * - hq hr; omega) (by clear * - hq hr; omega)
      have hp5_k : ∀ i r, i < kl → r < 3 → memRead p5.mem (baseK + 3 * i + r) = memRead st.mem (baseK + 3 * i + r) :=
        fun i r hi hr => hp5_mem_out _ (by clear * -; omega) (by clear * - hi hr; omega) (by clear * - hi hr; omega) (by clear * - hi hr; omega)
      have hp5_pr : ∀ j r, r < 5 → memRead p5.mem (basePr + 5 * j + r) = memRead st.mem (basePr + 5 * j + r) :=
        fun j r hr => hp5_mem_out _ (by clear * -; omega) (by clear * - hkl_ltE; omega) (by clear * - hkl_ltE; omega) (by clear * - hkl_ltE; omega)
      rw [hacc_eq]
      refine ⟨
        fun i hi => (hp5_lt i (by clear * - hi; omega) (by clear * - hi; omega)).trans (hxs_m i hi),
        (hp5_lt L0 (by clear * -; omega) (by clear * -; omega)).trans hm_nh,
        by rw [hp5_ms, List.reverse_cons, List.length_append, List.length_cons, List.length_nil, hkl_rev],
        (hp5_lt (L0 + 2) (by clear * -; omega) (by clear * -; omega)).trans hm_pl,
        (hp5_lt (L0 + 6) (by clear * -; omega) (by clear * -; omega)).trans hm_bp,
        (hp5_lt (L0 + 7) (by clear * -; omega) (by clear * -; omega)).trans hm_bk,
        (hp5_lt (L0 + 8) (by clear * -; omega) (by clear * -; omega)).trans hm_bpr,
        fun q hq => by
          dsimp only
          have hq_old := hm_pend q hq
          have hm0 : memRead p5.mem (baseP + 3 * q) = memRead st.mem (baseP + 3 * q) := hp5_p q 0 hq (by omega)
          have hm1 := hp5_p q 1 hq (by omega)
          have hm2 := hp5_p q 2 hq (by omega)
          cases hpq : pend q with
          | none => rw [hpq] at hq_old; exact hm0.trans hq_old
          | some vw' => rw [hpq] at hq_old; rcases vw' with ⟨v', w'⟩; rw [hm0, hm1, hm2]; exact hq_old,
        fun i hi => by
          have hi' : i < (kr.reverse ++ [(u, v, decZ ew)]).length := by simpa only [List.reverse_cons] using hi
          by_cases hik : i < kl
          · have hik' : i < kr.reverse.length := by rw [hkl_rev]; exact hik
            have hget : ((u, v, decZ ew) :: kr).reverse[i]'hi = kr.reverse[i]'hik' := by
              have h1 : (kr.reverse ++ [(u, v, decZ ew)])[i]'hi' = kr.reverse[i]'hik' := List.getElem_append_left hik'
              simpa only [List.reverse_cons] using h1
            rw [hget]
            have hm0 : memRead p5.mem (baseK + 3 * i) = memRead st.mem (baseK + 3 * i) := hp5_k i 0 hik (by omega)
            have hm1 := hp5_k i 1 hik (by omega)
            have hm2 := hp5_k i 2 hik (by omega)
            rw [hm0, hm1, hm2]; exact hm_keep i hik'
          · have hieq : i = kl := by rw [List.length_append, List.length_cons, List.length_nil, hkl_rev] at hi'; clear * - hi' hik; omega
            subst hieq
            have hget : ((u, v, decZ ew) :: kr).reverse[kl]'hi = (u, v, decZ ew) := by
              have h1 : (kr.reverse ++ [(u, v, decZ ew)])[kl]'hi' = (u, v, decZ ew) := by
                rw [List.getElem_append_right (by rw [hkl_rev])]; simp [hkl_rev]
              simpa only [List.reverse_cons] using h1
            rw [hget]
            have hm0 : memRead p5.mem (baseK + 3 * kl) = u := (hp5_mu _ (by clear * -; omega)).trans ((hp4_mu _ (by clear * -; omega)).trans ((hp3_mu _ (by clear * -; omega)).trans hp2_ms))
            have hm1 : memRead p5.mem (baseK + 3 * kl + 1) = v := (hp5_mu _ (by clear * -; omega)).trans ((hp4_mu _ (by clear * -; omega)).trans hp3_ms)
            have hm2 : memRead p5.mem (baseK + 3 * kl + 2) = ew := (hp5_mu _ (by clear * -; omega)).trans hp4_ms
            rw [hm0, hm1, hm2]; exact ⟨rfl, rfl, rfl, hu_le, hv_le, hew_le⟩,
        fun j hj => by
          have hm0 : memRead p5.mem (basePr + 5 * j) = memRead st.mem (basePr + 5 * j) := hp5_pr j 0 (by omega)
          have hm1 := hp5_pr j 1 (by omega)
          have hm2 := hp5_pr j 2 (by omega)
          have hm3 := hp5_pr j 3 (by omega)
          have hm4 := hp5_pr j 4 (by omega)
          rw [hm0, hm1, hm2, hm3, hm4]; exact hm_pairs j hj⟩
  obtain ⟨sf, hsf_inv, hsf_run⟩ :=
    BImp.Run.forLoop (i := 8) (limReg := 9) (lim := .reg 3) (body := body) (N := E) (K := 120) (V := V) (M := M) Inv
      (by simp [RExpr.eval, hs4_r3]) (by simp [RExpr.maxVal, hs4_r3]; omega) (by omega) hinv0 hstep
  have haccE : accAt E = res := by dsimp only [accAt, res]; rw [List.take_of_length_le le_rfl]
  have hfull : forkScanEdgesBImp.Run s sf (130 * E + 60) V M :=
    (h1.seq (h2.seq (h3.seq (h4.seq (hsf_run.seq (BImp.Run.skip _ V M)))))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl
  refine ⟨sf, hfull, hsf_inv.1, hsf_inv.2.1, hsf_inv.2.2.1, hsf_inv.2.2.2.1,
    by rw [hsf_inv.2.2.2.2.2.2.2.2.2.1, houtBase_eq], hsf_inv.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  rw [← haccE]; exact hsf_inv.2.2.2.2.2.2.2.2.2.2.2

set_option maxHeartbeats 800000 in
lemma forkFlushPendBImp_run {xs : List ℕ} {G : StarGridInt} {s : ImpState} {V_in V M : ℕ}
    (hr0 : s.regs 0 = xs.length) (hr2 : s.regs 2 = G.N) (hr3 : s.regs 3 = G.edges.length)
    (hr13 : s.regs 13 = xs.length + 10 + 3 * G.nHub + 8 * G.edges.length) (hr14 : s.regs 14 = 0)
    (hmem0 : let res := G.edges.foldl (forkPairStep G.nHub) (fun _ => none, [], [])
             forkScanMemInv xs G V_in s res.1 res.2.1.reverse res.2.2.reverse)
    (hV_nh : G.nHub ≤ V_in)
    (hV : V_in + xs.length + 10 + 3 * G.nHub + 8 * G.edges.length + 20 ≤ V)
    (hM : xs.length + 10 + 3 * G.nHub + 8 * G.edges.length + 20 ≤ M) :
    let (keep, pairs) := forkPairScan G.nHub G.edges
    ∃ s', forkFlushPendBImp.Run s s' (70 * G.nHub + 40) V M ∧
      s'.out = s.out ∧
      s'.regs 0 = xs.length ∧ s'.regs 2 = G.N ∧ s'.regs 3 = G.edges.length ∧
      s'.regs 13 = xs.length + 10 + 3 * G.nHub + 8 * G.edges.length ∧ s'.regs 14 = 0 ∧
      forkScanMemInv xs G V_in s' (G.edges.foldl (forkPairStep G.nHub) (fun _ => none, [], [])).1 keep pairs := by
  let res := G.edges.foldl (forkPairStep G.nHub) (fun _ => none, [], [])
  let pend := res.1; let keep0 := res.2.1.reverse; let pairs := res.2.2.reverse
  set L0 := xs.length; set N := G.N; set E := G.edges.length; set nHub := G.nHub
  set baseP := L0 + 10; set baseK := baseP + 3 * nHub; set basePr := baseK + 3 * E; set outBase := basePr + 5 * E
  have houtBase_eq : outBase = L0 + 10 + 3 * nHub + 8 * E := by clear * -; dsimp only [outBase, basePr, baseK, baseP]; omega
  have hkeep_tot_le : (forkPairScan nHub G.edges).1.length ≤ E := by
    have h1 := (forkPairScan_spec nHub G.edges).1.length_eq
    rw [List.length_append] at h1; clear * - h1; omega
  have hscan_eq : forkPairScan nHub G.edges = (keep0 ++ (List.range nHub).filterMap (fun q => (pend q).map fun vw => (q, vw.1, vw.2)), pairs) := by
    unfold forkPairScan
    change ((G.edges.foldl (forkPairStep nHub) (fun _ => none, [], [])).2.1.reverse ++ _, (G.edges.foldl (forkPairStep nHub) (fun _ => none, [], [])).2.2.reverse) = _
    rfl
  have hmem0_nh : memRead s.mem L0 = nHub := hmem0.2.1
  have hmem0_bp : memRead s.mem (L0 + 6) = baseP := hmem0.2.2.2.2.1
  have hmem0_bk : memRead s.mem (L0 + 7) = baseK := hmem0.2.2.2.2.2.1
  obtain ⟨s1, hs1_eq, hs1_o, hs1_m, hs1_s, hs1_u⟩ := exists_setReg s 4 nHub
  have h1 := imp_assign_step (dst := 4) (e := .load (.reg 0)) (V := V) (M := M) hs1_eq
    (by simp [RExpr.eval, hr0, hmem0_nh])
    (by simp only [RExpr.maxVal, RExpr.eval, hr0, hmem0_nh]; apply max_le <;> (clear * - hV; omega))
  have hs1_r0 : s1.regs 0 = L0 := (hs1_u 0 (ne_of_beq_false rfl)).trans hr0
  obtain ⟨s2, hs2_eq, hs2_o, hs2_m, hs2_s, hs2_u⟩ := exists_setReg s1 5 baseP
  have h2 := imp_assign_step (dst := 5) (e := .load (.add (.reg 0) (.const 6))) (V := V) (M := M) hs2_eq
    (by simp [RExpr.eval, hs1_r0, hs1_m, hmem0_bp])
    (by simp only [RExpr.maxVal, RExpr.eval, hs1_r0, hs1_m, hmem0_bp]; repeat' apply max_le
        all_goals (clear * - hV; omega))
  have hs2_r0 : s2.regs 0 = L0 := (hs2_u 0 (ne_of_beq_false rfl)).trans hs1_r0
  obtain ⟨s3, hs3_eq, hs3_o, hs3_m, hs3_s, hs3_u⟩ := exists_setReg s2 6 baseK
  have h3 := imp_assign_step (dst := 6) (e := .load (.add (.reg 0) (.const 7))) (V := V) (M := M) hs3_eq
    (by simp [RExpr.eval, hs2_r0, hs2_m, hs1_m, hmem0_bk])
    (by simp only [RExpr.maxVal, RExpr.eval, hs2_r0, hs2_m, hs1_m, hmem0_bk]; repeat' apply max_le
        all_goals (clear * - hV; omega))
  let body : BImp := bSeq [
    .assign 9 (.add (.reg 5) (.mul (.const 3) (.reg 7))),
    .assign 1 (.load (.reg 9)),
    .ifNz (.reg 1)
      (bSeq [
        .assign 10 (.add (.reg 6) (.mul (.const 3) (.load (.add (.reg 0) (.const 1))))),
        .store (.reg 10) (.reg 7),
        .store (.add (.reg 10) (.const 1)) (.load (.add (.reg 9) (.const 1))),
        .store (.add (.reg 10) (.const 2)) (.load (.add (.reg 9) (.const 2))),
        .store (.add (.reg 0) (.const 1)) (.add (.load (.add (.reg 0) (.const 1))) (.const 1))
      ])
      .skip
  ]
  let flushAt (k : ℕ) : List (ℕ × ℕ × ℤ) :=
    keep0 ++ (List.range k).filterMap fun q => (pend q).map fun vw => (q, vw.1, vw.2)
  let Inv (k : ℕ) (st : ImpState) : Prop :=
    st.out = s.out ∧ st.regs 0 = L0 ∧ st.regs 2 = N ∧ st.regs 3 = E ∧ st.regs 4 = nHub ∧
    st.regs 5 = baseP ∧ st.regs 6 = baseK ∧ st.regs 7 = k ∧ st.regs 13 = outBase ∧ st.regs 14 = 0 ∧
    forkScanMemInv xs G V_in st pend (flushAt k) pairs
  have hs3_r4 : s3.regs 4 = nHub := (hs3_u 4 (ne_of_beq_false rfl)).trans ((hs2_u 4 (ne_of_beq_false rfl)).trans hs1_s)
  have hinv0 : Inv 0 ((s3.setReg 8 nHub).setReg 7 0) := by
    have hm3 : s3.mem = s.mem := hs3_m.trans (hs2_m.trans hs1_m)
    simp only [Inv, ImpState.setReg, Function.update_self,
      Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 7), Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 8),
      Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 7), Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 8),
      Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 7), Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 8),
      Function.update_of_ne (ne_of_beq_false rfl : (4 : Fin 16) ≠ 7), Function.update_of_ne (ne_of_beq_false rfl : (4 : Fin 16) ≠ 8),
      Function.update_of_ne (ne_of_beq_false rfl : (5 : Fin 16) ≠ 7), Function.update_of_ne (ne_of_beq_false rfl : (5 : Fin 16) ≠ 8),
      Function.update_of_ne (ne_of_beq_false rfl : (6 : Fin 16) ≠ 7), Function.update_of_ne (ne_of_beq_false rfl : (6 : Fin 16) ≠ 8),
      Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 7), Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 8),
      Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 7), Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 8)]
    refine ⟨hs3_o.trans (hs2_o.trans hs1_o),
      (hs3_u 0 (ne_of_beq_false rfl)).trans hs2_r0,
      (hs3_u 2 (ne_of_beq_false rfl)).trans ((hs2_u 2 (ne_of_beq_false rfl)).trans ((hs1_u 2 (ne_of_beq_false rfl)).trans hr2)),
      (hs3_u 3 (ne_of_beq_false rfl)).trans ((hs2_u 3 (ne_of_beq_false rfl)).trans ((hs1_u 3 (ne_of_beq_false rfl)).trans hr3)),
      hs3_r4,
      (hs3_u 5 (ne_of_beq_false rfl)).trans hs2_s,
      hs3_s, trivial,
      (hs3_u 13 (ne_of_beq_false rfl)).trans ((hs2_u 13 (ne_of_beq_false rfl)).trans ((hs1_u 13 (ne_of_beq_false rfl)).trans (by rw [hr13, houtBase_eq]))),
      (hs3_u 14 (ne_of_beq_false rfl)).trans ((hs2_u 14 (ne_of_beq_false rfl)).trans ((hs1_u 14 (ne_of_beq_false rfl)).trans hr14)),
      by simpa only [flushAt, List.range_zero, List.filterMap_nil, List.append_nil, forkScanMemInv, hm3] using hmem0⟩
  have hstep : ∀ q (hq : q < nHub) st, Inv q st →
      ∃ st', body.Run st st' 60 V M ∧ Inv (q + 1) (st'.setReg 7 (q + 1)) := by
    intro q hq st ⟨ho, hr0', hr2', hr3', hr4', hr5', hr6', hr7', hr13', hr14', hmi⟩
    dsimp only [forkScanMemInv] at hmi
    change (∀ i (hi : i < L0), memRead st.mem i = xs[i]'hi) ∧
      memRead st.mem L0 = nHub ∧ memRead st.mem (L0 + 1) = (flushAt q).length ∧ memRead st.mem (L0 + 2) = pairs.length ∧
      memRead st.mem (L0 + 6) = baseP ∧ memRead st.mem (L0 + 7) = baseK ∧ memRead st.mem (L0 + 8) = basePr ∧
      (∀ r < nHub, match pend r with
        | none => memRead st.mem (baseP + 3 * r) = 0
        | some (v0, w0) =>
            memRead st.mem (baseP + 3 * r) = 1 ∧ memRead st.mem (baseP + 3 * r + 1) = v0 ∧
            decZ (memRead st.mem (baseP + 3 * r + 2)) = w0 ∧
            memRead st.mem (baseP + 3 * r + 1) ≤ V_in ∧ memRead st.mem (baseP + 3 * r + 2) ≤ V_in) ∧
      (∀ i (hi : i < (flushAt q).length),
        let e := (flushAt q)[i]'hi
        memRead st.mem (baseK + 3 * i) = e.1 ∧ memRead st.mem (baseK + 3 * i + 1) = e.2.1 ∧
        decZ (memRead st.mem (baseK + 3 * i + 2)) = e.2.2 ∧
        memRead st.mem (baseK + 3 * i) ≤ V_in ∧ memRead st.mem (baseK + 3 * i + 1) ≤ V_in ∧ memRead st.mem (baseK + 3 * i + 2) ≤ V_in) ∧
      (∀ j (hj : j < pairs.length),
        let pr := pairs[j]'hj
        memRead st.mem (basePr + 5 * j) = pr.1 ∧ memRead st.mem (basePr + 5 * j + 1) = pr.2.1 ∧
        decZ (memRead st.mem (basePr + 5 * j + 2)) = pr.2.2.1 ∧ memRead st.mem (basePr + 5 * j + 3) = pr.2.2.2.1 ∧
        decZ (memRead st.mem (basePr + 5 * j + 4)) = pr.2.2.2.2 ∧
        memRead st.mem (basePr + 5 * j) ≤ V_in ∧ memRead st.mem (basePr + 5 * j + 1) ≤ V_in ∧ memRead st.mem (basePr + 5 * j + 2) ≤ V_in ∧
        memRead st.mem (basePr + 5 * j + 3) ≤ V_in ∧ memRead st.mem (basePr + 5 * j + 4) ≤ V_in) at hmi
    rcases hmi with ⟨hxs_m, hm_nh, hm_kl, hm_pl, hm_bp, hm_bk, hm_bpr, hm_pend, hm_keep, hm_pairs⟩
    have hinv_set7 : ∀ (st' : ImpState), st'.out = s.out → st'.regs 0 = L0 → st'.regs 2 = N → st'.regs 3 = E →
        st'.regs 4 = nHub → st'.regs 5 = baseP → st'.regs 6 = baseK → st'.regs 13 = outBase → st'.regs 14 = 0 →
        forkScanMemInv xs G V_in st' pend (flushAt (q + 1)) pairs → Inv (q + 1) (st'.setReg 7 (q + 1)) :=
      fun st' ho' h0' h2' h3' h4' h5' h6' h13' h14' hmi' => by
        simp only [Inv, ImpState.setReg, Function.update_self,
          Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 7),
          Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 7),
          Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 7),
          Function.update_of_ne (ne_of_beq_false rfl : (4 : Fin 16) ≠ 7),
          Function.update_of_ne (ne_of_beq_false rfl : (5 : Fin 16) ≠ 7),
          Function.update_of_ne (ne_of_beq_false rfl : (6 : Fin 16) ≠ 7),
          Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 7),
          Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 7)]
        exact ⟨ho', h0', h2', h3', h4', h5', h6', trivial, h13', h14', hmi'⟩
    obtain ⟨q1, hq1_eq, hq1_o, hq1_m, hq1_s, hq1_u⟩ := exists_setReg st 9 (baseP + 3 * q)
    have h1' := imp_assign_step (dst := 9) (e := .add (.reg 5) (.mul (.const 3) (.reg 7))) (V := V) (M := M) hq1_eq
      (by simp [RExpr.eval, hr5', hr7'])
      (by simp only [RExpr.maxVal, RExpr.eval, hr5', hr7']; repeat' apply max_le
          all_goals (clear * - hV hq; omega))
    have hp_q := hm_pend q hq
    cases hpq : pend q with
    | none =>
      rw [hpq] at hp_q
      obtain ⟨q2, hq2_eq, hq2_o, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 1 0
      have h2' := imp_assign_step (dst := 1) (e := .load (.reg 9)) (V := V) (M := M) hq2_eq
        (by simp [RExpr.eval, hq1_m, hq1_s, hp_q])
        (by simp only [RExpr.maxVal, RExpr.eval, hq1_m, hq1_s, hp_q]; apply max_le <;> (clear * - hV hq; omega))
      have hif := BImp.Run.ifNz_false (c := .reg 1)
        (t := bSeq [
          .assign 10 (.add (.reg 6) (.mul (.const 3) (.load (.add (.reg 0) (.const 1))))),
          .store (.reg 10) (.reg 7),
          .store (.add (.reg 10) (.const 1)) (.load (.add (.reg 9) (.const 1))),
          .store (.add (.reg 10) (.const 2)) (.load (.add (.reg 9) (.const 2))),
          .store (.add (.reg 0) (.const 1)) (.add (.load (.add (.reg 0) (.const 1))) (.const 1))
        ])
        (by simp [RExpr.eval, hq2_s]) (by simp [RExpr.maxVal, hq2_s]) (BImp.Run.skip q2 V M)
      have hfl_eq : flushAt (q + 1) = flushAt q := by
        dsimp only [flushAt]; rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hpq]; simp
      have hq2_reg : ∀ r : Fin 16, r ≠ 1 → r ≠ 9 → q2.regs r = st.regs r := fun r hr1 hr9 => (hq2_u r hr1).trans (hq1_u r hr9)
      have hq2_m' : q2.mem = st.mem := hq2_m.trans hq1_m
      exact ⟨q2, (h1'.seq (h2'.seq (hif.seq (BImp.Run.skip _ V M)))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
        hinv_set7 q2 (hq2_o.trans (hq1_o.trans ho))
          (by rw [hq2_reg 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hr0'])
          (by rw [hq2_reg 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hr2'])
          (by rw [hq2_reg 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hr3'])
          (by rw [hq2_reg 4 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hr4'])
          (by rw [hq2_reg 5 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hr5'])
          (by rw [hq2_reg 6 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hr6'])
          (by rw [hq2_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hr13'])
          (by rw [hq2_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hr14'])
          (by rw [hfl_eq]; simpa only [forkScanMemInv, hq2_m'] using ⟨hxs_m, hm_nh, hm_kl, hm_pl, hm_bp, hm_bk, hm_bpr, hm_pend, hm_keep, hm_pairs⟩)⟩
    | some vw =>
      rcases vw with ⟨v0, w0⟩
      rw [hpq] at hp_q
      rcases hp_q with ⟨hpq_f, hpq_v0, hpq_w0, hv0_le, hew0_le⟩
      set ew0 := memRead st.mem (baseP + 3 * q + 2)
      set kl := (flushAt q).length
      set dst := baseK + 3 * kl
      have hfl_succ : flushAt (q + 1) = flushAt q ++ [(q, v0, w0)] := by
        dsimp only [flushAt]; rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hpq]
        simp [List.append_assoc]
      have hkl_ltE : kl < E := by
        have hlen_mono : ∀ a b, a ≤ b → (flushAt a).length ≤ (flushAt b).length := fun a b hab => by
          have hrng : List.range b = List.range a ++ (List.range (b - a)).map (· + a) := by
            apply List.ext_getElem (by simp; omega); intro i hi _
            by_cases hia : i < a
            · rw [List.getElem_append_left (by simp; exact hia)]; simp
            · rw [List.getElem_append_right (by simp; omega)]; simp; omega
          dsimp only [flushAt]; rw [hrng, List.filterMap_append, List.length_append, List.length_append, List.length_append]; omega
        have h1 := hlen_mono (q + 1) nHub (by omega)
        have h2 : (flushAt nHub).length ≤ E := by rw [hscan_eq] at hkeep_tot_le; exact hkeep_tot_le
        rw [hfl_succ, List.length_append, List.length_cons, List.length_nil] at h1
        clear * - h1 h2; omega
      obtain ⟨q2, hq2_eq, hq2_o, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 1 1
      have h2' := imp_assign_step (dst := 1) (e := .load (.reg 9)) (V := V) (M := M) hq2_eq
        (by simp [RExpr.eval, hq1_m, hq1_s, hpq_f])
        (by simp only [RExpr.maxVal, RExpr.eval, hq1_m, hq1_s, hpq_f]; apply max_le <;> (clear * - hV hq; omega))
      have hq2_r0 : q2.regs 0 = L0 := (hq2_u 0 (ne_of_beq_false rfl)).trans ((hq1_u 0 (ne_of_beq_false rfl)).trans hr0')
      have hq2_r6 : q2.regs 6 = baseK := (hq2_u 6 (ne_of_beq_false rfl)).trans ((hq1_u 6 (ne_of_beq_false rfl)).trans hr6')
      have hq2_r7 : q2.regs 7 = q := (hq2_u 7 (ne_of_beq_false rfl)).trans ((hq1_u 7 (ne_of_beq_false rfl)).trans hr7')
      have hq2_r9 : q2.regs 9 = baseP + 3 * q := (hq2_u 9 (ne_of_beq_false rfl)).trans hq1_s
      have hq2_m' : q2.mem = st.mem := hq2_m.trans hq1_m
      obtain ⟨q3, hq3_eq, hq3_o, hq3_m, hq3_s, hq3_u⟩ := exists_setReg q2 10 dst
      have h3' := imp_assign_step (dst := 10) (e := .add (.reg 6) (.mul (.const 3) (.load (.add (.reg 0) (.const 1))))) (V := V) (M := M) hq3_eq
        (by simp [RExpr.eval, hq2_r6, hq2_r0, hq2_m', hm_kl, kl, dst])
        (by simp only [RExpr.maxVal, RExpr.eval, hq2_r6, hq2_r0, hq2_m', hm_kl]; repeat' apply max_le
            all_goals (clear * - hV hkl_ltE; omega))
      have hq3_r0 : q3.regs 0 = L0 := (hq3_u 0 (ne_of_beq_false rfl)).trans hq2_r0
      have hq3_r7 : q3.regs 7 = q := (hq3_u 7 (ne_of_beq_false rfl)).trans hq2_r7
      have hq3_r9 : q3.regs 9 = baseP + 3 * q := (hq3_u 9 (ne_of_beq_false rfl)).trans hq2_r9
      have hq3_m' : q3.mem = st.mem := hq3_m.trans hq2_m'
      obtain ⟨q4, hq4_eq, hq4_o, hq4_r, hq4_ms, hq4_mu⟩ := exists_setMem' q3 dst q
      have h4' := imp_store_step (a := .reg 10) (v := .reg 7) (V := V) (M := M) hq4_eq
        (by simp [RExpr.eval, hq3_s]) (by simp [RExpr.eval, hq3_r7])
        (by simp [RExpr.maxVal, hq3_s]; clear * - hV hkl_ltE; omega)
        (by simp [RExpr.maxVal, hq3_r7]; clear * - hV hq; omega) (by clear * - hM hkl_ltE; omega)
      have hq4_m_v0 : memRead q4.mem (baseP + 3 * q + 1) = v0 := (hq4_mu _ (by omega)).trans (by rw [hq3_m', hpq_v0])
      obtain ⟨q5, hq5_eq, hq5_o, hq5_r, hq5_ms, hq5_mu⟩ := exists_setMem' q4 (dst + 1) v0
      have h5' := imp_store_step (a := .add (.reg 10) (.const 1)) (v := .load (.add (.reg 9) (.const 1))) (V := V) (M := M) hq5_eq
        (by simp [RExpr.eval, hq4_r, hq3_s]) (by simp [RExpr.eval, hq4_r, hq3_r9, hq4_m_v0])
        (by simp [RExpr.maxVal, RExpr.eval, hq4_r, hq3_s]; clear * - hV hkl_ltE; omega)
        (by simp only [RExpr.maxVal, RExpr.eval, hq4_r, hq3_r9, hq4_m_v0]; repeat' apply max_le
            all_goals (clear * - hV hq hv0_le hpq_v0; omega)) (by clear * - hM hkl_ltE; omega)
      have hq5_m_ew0 : memRead q5.mem (baseP + 3 * q + 2) = ew0 := (hq5_mu _ (by omega)).trans ((hq4_mu _ (by omega)).trans (by rw [hq3_m']))
      obtain ⟨q6, hq6_eq, hq6_o, hq6_r, hq6_ms, hq6_mu⟩ := exists_setMem' q5 (dst + 2) ew0
      have h6' := imp_store_step (a := .add (.reg 10) (.const 2)) (v := .load (.add (.reg 9) (.const 2))) (V := V) (M := M) hq6_eq
        (by simp [RExpr.eval, hq5_r, hq4_r, hq3_s]) (by simp [RExpr.eval, hq5_r, hq4_r, hq3_r9, hq5_m_ew0])
        (by simp [RExpr.maxVal, RExpr.eval, hq5_r, hq4_r, hq3_s]; clear * - hV hkl_ltE; omega)
        (by simp only [RExpr.maxVal, RExpr.eval, hq5_r, hq4_r, hq3_r9, hq5_m_ew0]; repeat' apply max_le
            all_goals (clear * - hV hq hew0_le; omega)) (by clear * - hM hkl_ltE; omega)
      have hq6_m_kl : memRead q6.mem (L0 + 1) = kl :=
        (hq6_mu _ (by omega)).trans ((hq5_mu _ (by omega)).trans ((hq4_mu _ (by omega)).trans (by rw [hq3_m', hm_kl])))
      obtain ⟨q7, hq7_eq, hq7_o, hq7_r, hq7_ms, hq7_mu⟩ := exists_setMem' q6 (L0 + 1) (kl + 1)
      have h7' := imp_store_step (a := .add (.reg 0) (.const 1)) (v := .add (.load (.add (.reg 0) (.const 1))) (.const 1)) (V := V) (M := M) hq7_eq
        (by simp [RExpr.eval, hq6_r, hq5_r, hq4_r, hq3_r0]) (by simp [RExpr.eval, hq6_r, hq5_r, hq4_r, hq3_r0, hq6_m_kl])
        (by simp [RExpr.maxVal, RExpr.eval, hq6_r, hq5_r, hq4_r, hq3_r0]; clear * - hV; omega)
        (by simp only [RExpr.maxVal, RExpr.eval, hq6_r, hq5_r, hq4_r, hq3_r0, hq6_m_kl]; repeat' apply max_le
            all_goals (clear * - hV hkl_ltE; omega)) (by clear * - hM; omega)
      have hif := BImp.Run.ifNz_true (c := .reg 1) (e := .skip)
        (by simp [RExpr.eval, hq2_s]) (by simp [RExpr.maxVal, hq2_s]; clear * - hV; omega)
        (h3'.seq (h4'.seq (h5'.seq (h6'.seq (h7'.seq (BImp.Run.skip _ V M))))))
      have hq7_reg : ∀ r : Fin 16, r ≠ 1 → r ≠ 9 → r ≠ 10 → q7.regs r = st.regs r := fun r hr1 hr9 hr10 => by
        rw [hq7_r, hq6_r, hq5_r, hq4_r, hq3_u r hr10, hq2_u r hr1, hq1_u r hr9]
      have hq7_mem_out : ∀ a, a ≠ L0 + 1 → a ≠ dst → a ≠ dst + 1 → a ≠ dst + 2 →
          memRead q7.mem a = memRead st.mem a := fun a hL hd0 hd1 hd2 => by
        rw [hq7_mu a hL, hq6_mu a hd2, hq5_mu a hd1, hq4_mu a hd0, hq3_m']
      refine ⟨q7, (h1'.seq (h2'.seq (hif.seq (BImp.Run.skip _ V M)))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
        hinv_set7 q7 (hq7_o.trans (hq6_o.trans (hq5_o.trans (hq4_o.trans (hq3_o.trans (hq2_o.trans (hq1_o.trans ho)))))))
          (by rw [hq7_reg 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hr0'])
          (by rw [hq7_reg 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hr2'])
          (by rw [hq7_reg 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hr3'])
          (by rw [hq7_reg 4 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hr4'])
          (by rw [hq7_reg 5 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hr5'])
          (by rw [hq7_reg 6 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hr6'])
          (by rw [hq7_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hr13'])
          (by rw [hq7_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl), hr14']) ?_⟩
      have hq7_lt : ∀ a, a < baseP → a ≠ L0 + 1 → memRead q7.mem a = memRead st.mem a := fun a ha hL =>
        hq7_mem_out a hL (by clear * - ha; omega) (by clear * - ha; omega) (by clear * - ha; omega)
      have hq7_p : ∀ r c, r < nHub → c < 3 → memRead q7.mem (baseP + 3 * r + c) = memRead st.mem (baseP + 3 * r + c) :=
        fun r c hr hc => hq7_mem_out _ (by clear * -; omega) (by clear * - hr hc; omega) (by clear * - hr hc; omega) (by clear * - hr hc; omega)
      have hq7_k : ∀ i c, i < kl → c < 3 → memRead q7.mem (baseK + 3 * i + c) = memRead st.mem (baseK + 3 * i + c) :=
        fun i c hi hc => hq7_mem_out _ (by clear * -; omega) (by clear * - hi hc; omega) (by clear * - hi hc; omega) (by clear * - hi hc; omega)
      have hq7_pr : ∀ j c, c < 5 → memRead q7.mem (basePr + 5 * j + c) = memRead st.mem (basePr + 5 * j + c) :=
        fun j c hc => hq7_mem_out _ (by clear * -; omega) (by clear * - hkl_ltE; omega) (by clear * - hkl_ltE; omega) (by clear * - hkl_ltE; omega)
      rw [hfl_succ]; refine ⟨
        fun i hi => (hq7_lt i (by clear * - hi; omega) (by clear * - hi; omega)).trans (hxs_m i hi),
        (hq7_lt L0 (by clear * -; omega) (by clear * -; omega)).trans hm_nh,
        by rw [hq7_ms, List.length_append, List.length_cons, List.length_nil],
        (hq7_lt (L0 + 2) (by clear * -; omega) (by clear * -; omega)).trans hm_pl,
        (hq7_lt (L0 + 6) (by clear * -; omega) (by clear * -; omega)).trans hm_bp,
        (hq7_lt (L0 + 7) (by clear * -; omega) (by clear * -; omega)).trans hm_bk,
        (hq7_lt (L0 + 8) (by clear * -; omega) (by clear * -; omega)).trans hm_bpr,
        fun r hr => by
          have hr_old := hm_pend r hr
          have hm0 : memRead q7.mem (baseP + 3 * r) = memRead st.mem (baseP + 3 * r) := hq7_p r 0 hr (by omega)
          have hm1 := hq7_p r 1 hr (by omega)
          have hm2 := hq7_p r 2 hr (by omega)
          cases hpr : pend r with
          | none => rw [hpr] at hr_old; exact hm0.trans hr_old
          | some vw' => rw [hpr] at hr_old; rcases vw' with ⟨v', w'⟩; rw [hm0, hm1, hm2]; exact hr_old,
        fun i hi => by
          by_cases hik : i < kl
          · have hget : (flushAt q ++ [(q, v0, w0)])[i]'hi = (flushAt q)[i]'hik := List.getElem_append_left hik
            rw [hget]
            have hm0 : memRead q7.mem (baseK + 3 * i) = memRead st.mem (baseK + 3 * i) := hq7_k i 0 hik (by omega)
            have hm1 := hq7_k i 1 hik (by omega)
            have hm2 := hq7_k i 2 hik (by omega)
            rw [hm0, hm1, hm2]; exact hm_keep i hik
          · have hieq : i = kl := by rw [List.length_append, List.length_cons, List.length_nil] at hi; clear * - hi hik; omega
            subst hieq
            have hget : (flushAt q ++ [(q, v0, w0)])[kl]'hi = (q, v0, w0) := by
              rw [List.getElem_append_right le_rfl]; simp
            rw [hget]
            have hm0 : memRead q7.mem (baseK + 3 * kl) = q := (hq7_mu _ (by clear * -; omega)).trans ((hq6_mu _ (by clear * -; omega)).trans ((hq5_mu _ (by clear * -; omega)).trans hq4_ms))
            have hm1 : memRead q7.mem (baseK + 3 * kl + 1) = v0 := (hq7_mu _ (by clear * -; omega)).trans ((hq6_mu _ (by clear * -; omega)).trans hq5_ms)
            have hm2 : memRead q7.mem (baseK + 3 * kl + 2) = ew0 := (hq7_mu _ (by clear * -; omega)).trans hq6_ms
            rw [hm0, hm1, hm2]; exact ⟨rfl, rfl, hpq_w0, by clear * - hq hV_nh; omega, by rw [← hpq_v0]; exact hv0_le, hew0_le⟩,
        fun j hj => by
          have hm0 : memRead q7.mem (basePr + 5 * j) = memRead st.mem (basePr + 5 * j) := hq7_pr j 0 (by omega)
          have hm1 := hq7_pr j 1 (by omega)
          have hm2 := hq7_pr j 2 (by omega)
          have hm3 := hq7_pr j 3 (by omega)
          have hm4 := hq7_pr j 4 (by omega)
          rw [hm0, hm1, hm2, hm3, hm4]; exact hm_pairs j hj⟩
  obtain ⟨sf, hsf_inv, hsf_run⟩ :=
    BImp.Run.forLoop (i := 7) (limReg := 8) (lim := .reg 4) (body := body) (N := nHub) (K := 60) (V := V) (M := M) Inv
      (by simp [RExpr.eval, hs3_r4]) (by simp [RExpr.maxVal, hs3_r4]; omega) (by omega) hinv0 hstep
  have hfull : forkFlushPendBImp.Run s sf (70 * nHub + 40) V M :=
    (h1.seq (h2.seq (h3.seq (hsf_run.seq (BImp.Run.skip _ V M))))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl
  rw [hscan_eq]
  exact ⟨sf, hfull, hsf_inv.1, hsf_inv.2.1, hsf_inv.2.2.1, hsf_inv.2.2.2.1,
    by rw [hsf_inv.2.2.2.2.2.2.2.2.1, houtBase_eq], hsf_inv.2.2.2.2.2.2.2.2.2.1, hsf_inv.2.2.2.2.2.2.2.2.2.2⟩

/-- `BImp` Phase 4 of `forkStepBImp`: computes `W`, `s0 = dimerS0 M W`, `selfSum`, stores
    `s0, 4*s0, 2*s0*s0` at `mem[L0+3..L0+5]`, emits the 6-word output header at `mem[r13..r13+5]`,
    and sets `r14 = 6`. -/
def forkHeaderBImp : BImp :=
  bSeq [
    .assign 4 (.load (.add (.reg 0) (.const 2))),
    .assign 5 (.add (.const 1) (.div (.load (.const 2)) (.const 2))),
    .forLoop 6 7 (.reg 3) (bSeq [
      .assign 8 (.div (.load (.add (.const 8) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 6))))) (.const 2)),
      .assign 5 (.add (.reg 5) (.reg 8))
    ]),
    dimerS0BImp 4 5 6 7,
    .store (.add (.reg 0) (.const 3)) (.reg 6),
    .assign 7 (.mul (.const 4) (.reg 6)),
    .store (.add (.reg 0) (.const 4)) (.reg 7),
    .assign 7 (.mul (.mul (.const 2) (.reg 6)) (.reg 6)),
    .store (.add (.reg 0) (.const 5)) (.reg 7),
    .assign 7 (.load (.add (.reg 0) (.const 8))),
    .assign 8 (.const 0),
    .forLoop 9 10 (.reg 4) (bSeq [
      .assign 11 (.div (.load (.add (.add (.reg 7) (.mul (.const 5) (.reg 9))) (.const 2))) (.const 2)),
      .assign 12 (.div (.load (.add (.add (.reg 7) (.mul (.const 5) (.reg 9))) (.const 4))) (.const 2)),
      .assign 11 (.add (.add (.mul (.reg 11) (.reg 11)) (.mul (.reg 12) (.reg 12))) (.const 1)),
      .assign 8 (.add (.reg 8) (.mul (.const 6) (.reg 11)))
    ]),
    .assign 9 (.load (.const 2)),
    encZScaleConstBImp 4 9 10,
    .assign 9 (.mul (.const 2) (.add (.mul (.mul (.const 3) (.reg 4)) (.load (.add (.reg 0) (.const 5)))) (.reg 8))),
    encZAddBImp 10 9 11,
    .assign 9 (.load (.const 3)),
    encZScaleConstBImp 4 9 10,
    .assign 9 (.const 2),
    encZAddBImp 10 9 12,
    .assign 9 (.load (.const 4)),
    encZScaleConstBImp 4 9 10,
    .assign 9 (.const 3),
    encZAddBImp 10 9 15,
    .store (.reg 13) (.add (.reg 2) (.mul (.const 2) (.reg 4))),
    .store (.add (.reg 13) (.const 1)) (.add (.load (.add (.reg 0) (.const 1))) (.mul (.const 5) (.reg 4))),
    .store (.add (.reg 13) (.const 2)) (.reg 11),
    .store (.add (.reg 13) (.const 3)) (.reg 12),
    .store (.add (.reg 13) (.const 4)) (.reg 15),
    .store (.add (.reg 13) (.const 5)) (.load (.reg 0)),
    .assign 14 (.const 6)
  ]

lemma forkHeaderBImp_ok : forkHeaderBImp.ok = true := by
  simp [forkHeaderBImp, dimerS0BImp, encZScaleConstBImp, encZAddBImp, bSeq, BImp.ok, BImp.writesReg, RExpr.depth]

set_option maxHeartbeats 800000 in
lemma forkHeaderBImp_run {xs : List ℕ} {G : StarGridInt} {s : ImpState}
    {pend : ℕ → Option (ℕ × ℤ)} {V_in V M_mem : ℕ}
    (hdec : natListToStarGridInt? xs = some G)
    (hr0 : s.regs 0 = xs.length) (hr2 : s.regs 2 = G.N) (hr3 : s.regs 3 = G.edges.length)
    (hr13 : s.regs 13 = xs.length + 10 + 3 * G.nHub + 8 * G.edges.length)
    (hmem0 : let (keep, pairs) := forkPairScan G.nHub G.edges
             forkScanMemInv xs G V_in s pend keep pairs)
    (hV : let pairs := (forkPairScan G.nHub G.edges).2
          let W := dimerW G.constShift G.edges
          let s0 := dimerS0 pairs.length W
          40 * s0 ^ 2 * (G.edges.length + 1) + 40 * W ^ 2 + 20 * G.alpha.natAbs + 20 * G.beta.natAbs +
            20 * V_in + 20 * (xs.length + 10 + 3 * G.nHub + 8 * G.edges.length) + 200 ≤ V)
    (hM : xs.length + 10 + 3 * G.nHub + 8 * G.edges.length + 20 ≤ M_mem) :
    let (keep, pairs) := forkPairScan G.nHub G.edges
    let s0 := dimerS0 pairs.length (dimerW G.constShift G.edges)
    let hdr : List ℕ := [G.N + 2 * pairs.length, keep.length + 5 * pairs.length,
      encZ (forkStepStruct G).constShift, encZ (forkStepStruct G).alpha, encZ (forkStepStruct G).beta, G.nHub]
    ∃ s', forkHeaderBImp.Run s s' (100 * G.edges.length + 450) V M_mem ∧
      s'.out = s.out ∧
      s'.regs 0 = xs.length ∧ s'.regs 2 = G.N ∧ s'.regs 3 = G.edges.length ∧
      s'.regs 13 = xs.length + 10 + 3 * G.nHub + 8 * G.edges.length ∧ s'.regs 14 = 6 ∧
      forkScanMemInv xs G V_in s' pend keep pairs ∧
      memRead s'.mem (xs.length + 3) = s0 ∧
      memRead s'.mem (xs.length + 4) = 4 * s0 ∧
      memRead s'.mem (xs.length + 5) = 2 * s0 * s0 ∧
      (∀ j (hj : j < hdr.length), memRead s'.mem (s'.regs 13 + j) = hdr[j]'hj) := by
  set keep := (forkPairScan G.nHub G.edges).1
  set pairs := (forkPairScan G.nHub G.edges).2
  set L0 := xs.length; set N := G.N; set E := G.edges.length; set nHub := G.nHub; set M := pairs.length
  set baseP := L0 + 10; set baseK := baseP + 3 * nHub; set basePr := baseK + 3 * E; set outBase := basePr + 5 * E
  set W := dimerW G.constShift G.edges; set s0 := dimerS0 M W
  have houtBase_eq : outBase = L0 + 10 + 3 * nHub + 8 * E := by clear * -; dsimp only [outBase, basePr, baseK, baseP]; omega
  obtain ⟨h6, hlen, hnh, _, _, hcs_eq, ha_eq, hb_eq, _, _, hedges_eq, _⟩ := natListToStarGridInt?_eq_some hdec
  have hM_le_E : M ≤ E := by
    have h1 := (forkPairScan_spec nHub G.edges).1.length_eq
    have hfm : ∀ l : List (ℕ × ℕ × ℤ × ℕ × ℤ), (l.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)]).length = 2 * l.length := fun l => by
      induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    rw [List.length_append, hfm] at h1
    dsimp only [M, pairs, E, nHub] at h1 ⊢; clear * - h1; omega
  have hkeep_le_E : keep.length ≤ E := by
    have h1 := (forkPairScan_spec nHub G.edges).1.length_eq
    rw [List.length_append] at h1
    dsimp only [keep, E, nHub] at h1 ⊢; clear * - h1; omega
  have hW_ge1 : 1 ≤ W := by dsimp only [W, dimerW]; omega
  have hW_le_W2 : W ≤ W * W := Nat.le_mul_of_pos_right W hW_ge1
  have hW2_eq : W ^ 2 = W * W := sq W
  have hs0_ge400 : 400 ≤ s0 := (dimerS0_ge_bound M W).2.1
  have hs0_le_s02 : s0 ≤ s0 * s0 := Nat.le_mul_of_pos_right s0 (by clear * - hs0_ge400; omega)
  have hs02_eq : s0 ^ 2 = s0 * s0 := sq s0
  have hV_simp : 40 * (s0 ^ 2 * (E + 1)) + 40 * W ^ 2 + 20 * G.alpha.natAbs + 20 * G.beta.natAbs +
      20 * V_in + 20 * outBase + 200 ≤ V := by
    have h40 : 40 * (s0 ^ 2 * (E + 1)) = 40 * s0 ^ 2 * (E + 1) := by ring
    change 40 * s0 ^ 2 * (E + 1) + 40 * W ^ 2 + 20 * G.alpha.natAbs + 20 * G.beta.natAbs +
      20 * V_in + 20 * (L0 + 10 + 3 * nHub + 8 * E) + 200 ≤ V at hV
    rw [← houtBase_eq] at hV; clear * - h40 hV; omega
  have hmem0' := hmem0
  dsimp only [forkScanMemInv] at hmem0'
  change (∀ i (hi : i < L0), memRead s.mem i = xs[i]'hi) ∧
    memRead s.mem L0 = nHub ∧ memRead s.mem (L0 + 1) = keep.length ∧ memRead s.mem (L0 + 2) = M ∧
    memRead s.mem (L0 + 6) = baseP ∧ memRead s.mem (L0 + 7) = baseK ∧ memRead s.mem (L0 + 8) = basePr ∧
    (∀ q < nHub, match pend q with
      | none => memRead s.mem (baseP + 3 * q) = 0
      | some (v0, w0) => memRead s.mem (baseP + 3 * q) = 1 ∧ memRead s.mem (baseP + 3 * q + 1) = v0 ∧
          decZ (memRead s.mem (baseP + 3 * q + 2)) = w0 ∧ memRead s.mem (baseP + 3 * q + 1) ≤ V_in ∧ memRead s.mem (baseP + 3 * q + 2) ≤ V_in) ∧
    (∀ i (hi : i < keep.length), let e := keep[i]'hi
      memRead s.mem (baseK + 3 * i) = e.1 ∧ memRead s.mem (baseK + 3 * i + 1) = e.2.1 ∧
      decZ (memRead s.mem (baseK + 3 * i + 2)) = e.2.2 ∧
      memRead s.mem (baseK + 3 * i) ≤ V_in ∧ memRead s.mem (baseK + 3 * i + 1) ≤ V_in ∧ memRead s.mem (baseK + 3 * i + 2) ≤ V_in) ∧
    (∀ j (hj : j < M), let pr := pairs[j]'hj
      memRead s.mem (basePr + 5 * j) = pr.1 ∧ memRead s.mem (basePr + 5 * j + 1) = pr.2.1 ∧
      decZ (memRead s.mem (basePr + 5 * j + 2)) = pr.2.2.1 ∧ memRead s.mem (basePr + 5 * j + 3) = pr.2.2.2.1 ∧
      decZ (memRead s.mem (basePr + 5 * j + 4)) = pr.2.2.2.2 ∧
      memRead s.mem (basePr + 5 * j) ≤ V_in ∧ memRead s.mem (basePr + 5 * j + 1) ≤ V_in ∧ memRead s.mem (basePr + 5 * j + 2) ≤ V_in ∧
      memRead s.mem (basePr + 5 * j + 3) ≤ V_in ∧ memRead s.mem (basePr + 5 * j + 4) ≤ V_in) at hmem0'
  rcases hmem0' with ⟨hxs_m, hm_nh, hm_kl, hm_pl, hm_bp, hm_bk, hm_bpr, hm_pend, hm_keep, hm_pairs⟩
  have hmem_getD : ∀ j, j < L0 → memRead s.mem j = xs[j]?.getD 0 := fun j hj => by
    rw [hxs_m j hj, List.getElem?_eq_getElem hj]; rfl
  -- Helper: `xs[2]/2 = G.constShift.natAbs`, `xs[8+2N+3j]/2 = |e_j.w|`
  have hcs_div : xs[2]?.getD 0 / 2 = G.constShift.natAbs := by rw [← decZ_natAbs_eq_div2, hcs_eq]
  have hxs2_le : xs[2]?.getD 0 ≤ 2 * W + 1 := by
    have h1 : G.constShift.natAbs ≤ W := by dsimp only [W, dimerW]; omega
    clear * - hcs_div h1; omega
  have hxs3_le : xs[3]?.getD 0 ≤ 2 * G.alpha.natAbs + 1 := by
    have h1 : xs[3]?.getD 0 / 2 = G.alpha.natAbs := by rw [← decZ_natAbs_eq_div2, ha_eq]
    clear * - h1; omega
  have hxs4_le : xs[4]?.getD 0 ≤ 2 * G.beta.natAbs + 1 := by
    have h1 : xs[4]?.getD 0 / 2 = G.beta.natAbs := by rw [← decZ_natAbs_eq_div2, hb_eq]
    clear * - h1; omega
  -- Step 1: r4 := M, r5 := 1 + mem[2]/2
  obtain ⟨s1, hs1_eq, hs1_o, hs1_m, hs1_s, hs1_u⟩ := exists_setReg s 4 M
  have hp1 := imp_assign_step (dst := 4) (e := .load (.add (.reg 0) (.const 2))) (V := V) (M := M_mem) hs1_eq
    (by simp [RExpr.eval, hr0, hm_pl])
    (by simp only [RExpr.maxVal, RExpr.eval, hr0, hm_pl]; repeat' apply max_le
        all_goals (clear * - hV_simp hM_le_E; omega))
  obtain ⟨s2, hs2_eq, hs2_o, hs2_m, hs2_s, hs2_u⟩ := exists_setReg s1 5 (1 + xs[2]?.getD 0 / 2)
  have hp2 := imp_assign_step (dst := 5) (e := .add (.const 1) (.div (.load (.const 2)) (.const 2))) (V := V) (M := M_mem) hs2_eq
    (by simp [RExpr.eval, hs1_m, hmem_getD 2 (by clear * - h6; omega)])
    (by simp only [RExpr.maxVal, RExpr.eval, hs1_m, hmem_getD 2 (by clear * - h6; omega)]; repeat' apply max_le
        all_goals (change _ ≤ V; clear * - hxs2_le hW_le_W2 hW2_eq hV_simp; omega))
  -- Step 2: Loop computing W in r5
  let prefW (k : ℕ) : ℕ := 1 + xs[2]?.getD 0 / 2 + ((List.range k).map fun j => xs[8 + 2 * N + 3 * j]?.getD 0 / 2).sum
  have hW_full : prefW E = W := by
    have hsum : ((List.range E).map fun j => xs[8 + 2 * N + 3 * j]?.getD 0 / 2).sum =
        (G.edges.map fun e => e.2.2.natAbs).sum := by
      congr 1; apply List.ext_getElem (by simp [E]); intro j hj _
      have hjE : j < E := by simpa using hj
      have hej : (G.edges[j]'hjE).2.2 = decZ (xs[8 + 2 * N + 3 * j]?.getD 0) := by
        have h1 := congrArg (fun l => l[j]?) hedges_eq
        have hjE' : j < G.edges.length := hjE
        rw [List.getElem?_eq_getElem hjE', List.getElem?_map, List.getElem?_range hjE'] at h1
        simp only [Option.map_some, Option.some.injEq] at h1
        rw [h1]; dsimp only [N]; rw [show 6 + 2 * G.N + 3 * j + 2 = 8 + 2 * G.N + 3 * j by omega]
      simp only [List.getElem_map, List.getElem_range, hej, decZ_natAbs_eq_div2]
    dsimp only [prefW, W, dimerW]; rw [hcs_div, hsum]
  have hprefW_le : ∀ k ≤ E, prefW k ≤ W := fun k hk => by
    rw [← hW_full]; dsimp only [prefW]
    have hsplit : List.range E = List.range k ++ (List.range (E - k)).map (· + k) := by
      apply List.ext_getElem (by simp; omega); intro i hi _
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp; exact hik)]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
    rw [hsplit, List.map_append, List.sum_append]; omega
  let InvW (k : ℕ) (st : ImpState) : Prop :=
    st.out = s.out ∧ st.mem = s.mem ∧ st.regs 0 = L0 ∧ st.regs 2 = N ∧ st.regs 3 = E ∧
    st.regs 4 = M ∧ st.regs 5 = prefW k ∧ st.regs 6 = k ∧ st.regs 13 = outBase
  have hs2_r0 : s2.regs 0 = L0 := (hs2_u 0 (ne_of_beq_false rfl)).trans ((hs1_u 0 (ne_of_beq_false rfl)).trans hr0)
  have hs2_r2 : s2.regs 2 = N := (hs2_u 2 (ne_of_beq_false rfl)).trans ((hs1_u 2 (ne_of_beq_false rfl)).trans hr2)
  have hs2_r3 : s2.regs 3 = E := (hs2_u 3 (ne_of_beq_false rfl)).trans ((hs1_u 3 (ne_of_beq_false rfl)).trans hr3)
  have hs2_r4 : s2.regs 4 = M := (hs2_u 4 (ne_of_beq_false rfl)).trans hs1_s
  have hs2_r13 : s2.regs 13 = outBase := (hs2_u 13 (ne_of_beq_false rfl)).trans ((hs1_u 13 (ne_of_beq_false rfl)).trans (by rw [hr13, houtBase_eq]))
  have hs2_m' : s2.mem = s.mem := hs2_m.trans hs1_m
  have hs2_o' : s2.out = s.out := hs2_o.trans hs1_o
  obtain ⟨s3, ⟨hs3_o, hs3_m, hs3_r0, hs3_r2, hs3_r3, hs3_r4, hs3_r5, _, hs3_r13⟩, hs3_run⟩ :=
    BImp.Run.forLoop (i := 6) (limReg := 7) (lim := .reg 3)
      (body := bSeq [
        .assign 8 (.div (.load (.add (.const 8) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 6))))) (.const 2)),
        .assign 5 (.add (.reg 5) (.reg 8))])
      (s := s2) (N := E) (K := 25) (V := V) (M := M_mem) InvW
      (by simp [RExpr.eval, hs2_r3]) (by simp [RExpr.maxVal, hs2_r3]; clear * - hV_simp; omega) (by clear * - hV_simp; omega)
      (by refine ⟨hs2_o', hs2_m',
            by simp [ImpState.setReg, hs2_r0], by simp [ImpState.setReg, hs2_r2], by simp [ImpState.setReg, hs2_r3],
            by simp [ImpState.setReg, hs2_r4], by simp [ImpState.setReg, hs2_s, prefW],
            by simp [ImpState.setReg], by simp [ImpState.setReg, hs2_r13]⟩)
      (fun j hj st ⟨ho, hm, hr0', hr2', hr3', hr4', hr5', hr6', hr13'⟩ => by
        set idx := 8 + 2 * N + 3 * j
        set wn := xs[idx]?.getD 0 / 2
        have hidx_lt : idx < L0 := by clear * - hlen hj; dsimp only [idx]; omega
        have hw_next : prefW (j + 1) = prefW j + wn := by
          dsimp only [prefW, wn, idx]; rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
        have hW_j1 : prefW (j + 1) ≤ W := hprefW_le (j + 1) (by clear * - hj; omega)
        have hxs_idx : xs[idx]?.getD 0 ≤ 2 * W + 1 := by clear * - hw_next hW_j1; dsimp only [wn] at *; omega
        have hidx_eq : 8 + (2 * N + 3 * j) = idx := by dsimp only [idx]; omega
        obtain ⟨q1, hq1_eq, hq1_o, hq1_m, hq1_s, hq1_u⟩ := exists_setReg st 8 wn
        have ha1 := imp_assign_step (dst := 8) (e := .div (.load (.add (.const 8) (.add (.mul (.const 2) (.reg 2)) (.mul (.const 3) (.reg 6))))) (.const 2)) (V := V) (M := M_mem) hq1_eq
          (by simp [RExpr.eval, hm, hr2', hr6', hidx_eq, hmem_getD idx hidx_lt, wn])
          (by simp only [RExpr.maxVal, RExpr.eval, hm, hr2', hr6', hidx_eq, hmem_getD idx hidx_lt]; repeat' apply max_le
              all_goals (change _ ≤ V; clear * - hidx_lt hxs_idx hW_le_W2 hW2_eq hV_simp; dsimp only [idx] at hidx_lt; omega))
        have hq1_r5 : q1.regs 5 = prefW j := (hq1_u 5 (ne_of_beq_false rfl)).trans hr5'
        obtain ⟨q2, hq2_eq, hq2_o, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 5 (prefW j + wn)
        have ha2 := imp_assign_step (dst := 5) (e := .add (.reg 5) (.reg 8)) (V := V) (M := M_mem) hq2_eq
          (by simp [RExpr.eval, hq1_r5, hq1_s])
          (by simp only [RExpr.maxVal, RExpr.eval, hq1_r5, hq1_s]; repeat' apply max_le
              all_goals (clear * - hw_next hW_j1 hW_le_W2 hW2_eq hV_simp; omega))
        have hq2_unt : ∀ r : Fin 16, r ≠ 5 → r ≠ 8 → q2.regs r = st.regs r := fun r h5 h8 => (hq2_u r h5).trans (hq1_u r h8)
        refine ⟨q2, (ha1.seq (ha2.seq (BImp.Run.skip _ V M_mem))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
          hq2_o.trans (hq1_o.trans ho), hq2_m.trans (hq1_m.trans hm),
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 6)]; exact (hq2_unt 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr0',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 6)]; exact (hq2_unt 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr2',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 6)]; exact (hq2_unt 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr3',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (4 : Fin 16) ≠ 6)]; exact (hq2_unt 4 (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr4',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (5 : Fin 16) ≠ 6), hq2_s, hw_next],
          by simp [ImpState.setReg],
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 6)]; exact (hq2_unt 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr13'⟩)
  have hs3_r5W : s3.regs 5 = W := hs3_r5.trans hW_full
  -- Step 3: dimerS0BImp 4 5 6 7
  have hs0_V : s0 + M + W + 100 ≤ V := by
    have hmul : s0 ^ 2 ≤ s0 ^ 2 * (E + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos E)
    clear * - hs0_le_s02 hs02_eq hmul hW_le_W2 hW2_eq hM_le_E hV_simp; omega
  have hs4_run := dimerS0BImp_run (rE := 4) (rW := 5) (rOut := 6) (rTmp := 7) (s := s3) (V := V) (M := M_mem)
    (ne_of_beq_false rfl) (ne_of_beq_false rfl) hs3_r4 hs3_r5W hW_ge1 hs0_V
  set s4 := (s3.setReg 7 (100 * (M + 1) * W * W + 1)).setReg 6 s0
  have hs4_o : s4.out = s.out := hs3_o
  have hs4_m : s4.mem = s.mem := hs3_m
  have hs4_r0 : s4.regs 0 = L0 := by simp [s4, ImpState.setReg, hs3_r0]
  have hs4_r2 : s4.regs 2 = N := by simp [s4, ImpState.setReg, hs3_r2]
  have hs4_r3 : s4.regs 3 = E := by simp [s4, ImpState.setReg, hs3_r3]
  have hs4_r4 : s4.regs 4 = M := by simp [s4, ImpState.setReg, hs3_r4]
  have hs4_r6 : s4.regs 6 = s0 := by simp [s4, ImpState.setReg]
  have hs4_r13 : s4.regs 13 = outBase := by simp [s4, ImpState.setReg, hs3_r13]
  -- Step 4: store s0, 4*s0, 2*s0*s0 at L0+3..L0+5
  have hs02_V : 2 * s0 * s0 + 4 * s0 + 10 ≤ V := by
    have hmul : s0 ^ 2 ≤ s0 ^ 2 * (E + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos E)
    have h2 : 2 * s0 * s0 = 2 * s0 ^ 2 := by ring
    clear * - hs0_le_s02 hs02_eq hmul h2 hV_simp; omega
  obtain ⟨q1, hq1_eq, hq1_o, hq1_r, hq1_ms, hq1_mu⟩ := exists_setMem' s4 (L0 + 3) s0
  have hp_s0 := imp_store_step (a := .add (.reg 0) (.const 3)) (v := .reg 6) (V := V) (M := M_mem) hq1_eq
    (by simp [RExpr.eval, hs4_r0]) (by simp [RExpr.eval, hs4_r6])
    (by simp [RExpr.maxVal, RExpr.eval, hs4_r0]; clear * - hV_simp; omega)
    (by simp [RExpr.maxVal, hs4_r6]; clear * - hs02_V; omega) (by clear * - hM; omega)
  obtain ⟨q2, hq2_eq, hq2_o, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 7 (4 * s0)
  have hp_4s0_r := imp_assign_step (dst := 7) (e := .mul (.const 4) (.reg 6)) (V := V) (M := M_mem) hq2_eq
    (by simp [RExpr.eval, hq1_r, hs4_r6])
    (by simp [RExpr.maxVal, RExpr.eval, hq1_r, hs4_r6]; clear * - hs02_V; omega)
  obtain ⟨q3, hq3_eq, hq3_o, hq3_r, hq3_ms, hq3_mu⟩ := exists_setMem' q2 (L0 + 4) (4 * s0)
  have hp_4s0 := imp_store_step (a := .add (.reg 0) (.const 4)) (v := .reg 7) (V := V) (M := M_mem) hq3_eq
    (by simp [RExpr.eval, hq2_u 0 (ne_of_beq_false rfl), hq1_r, hs4_r0]) (by simp [RExpr.eval, hq2_s])
    (by simp [RExpr.maxVal, RExpr.eval, hq2_u 0 (ne_of_beq_false rfl), hq1_r, hs4_r0]; clear * - hV_simp; omega)
    (by simp [RExpr.maxVal, hq2_s]; clear * - hs02_V; omega) (by clear * - hM; omega)
  obtain ⟨q4, hq4_eq, hq4_o, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 7 (2 * s0 * s0)
  have hp_2s02_r := imp_assign_step (dst := 7) (e := .mul (.mul (.const 2) (.reg 6)) (.reg 6)) (V := V) (M := M_mem) hq4_eq
    (by simp [RExpr.eval, hq3_r, hq2_u 6 (ne_of_beq_false rfl), hq1_r, hs4_r6])
    (by simp only [RExpr.maxVal, RExpr.eval, hq3_r, hq2_u 6 (ne_of_beq_false rfl), hq1_r, hs4_r6]; repeat' apply max_le
        all_goals (clear * - hs02_V; omega))
  obtain ⟨q5, hq5_eq, hq5_o, hq5_r, hq5_ms, hq5_mu⟩ := exists_setMem' q4 (L0 + 5) (2 * s0 * s0)
  have hp_2s02 := imp_store_step (a := .add (.reg 0) (.const 5)) (v := .reg 7) (V := V) (M := M_mem) hq5_eq
    (by simp [RExpr.eval, hq4_u 0 (ne_of_beq_false rfl), hq3_r, hq2_u 0 (ne_of_beq_false rfl), hq1_r, hs4_r0]) (by simp [RExpr.eval, hq4_s])
    (by simp [RExpr.maxVal, RExpr.eval, hq4_u 0 (ne_of_beq_false rfl), hq3_r, hq2_u 0 (ne_of_beq_false rfl), hq1_r, hs4_r0]; clear * - hV_simp; omega)
    (by simp [RExpr.maxVal, hq4_s]; clear * - hs02_V; omega) (by clear * - hM; omega)
  have hq5_mem_out : ∀ a, a ≠ L0 + 3 → a ≠ L0 + 4 → a ≠ L0 + 5 → memRead q5.mem a = memRead s.mem a := fun a h3 h4 h5 => by
    rw [hq5_mu a h5, hq4_m, hq3_mu a h4, hq2_m, hq1_mu a h3, hs4_m]
  have hq5_m3 : memRead q5.mem (L0 + 3) = s0 := (hq5_mu _ (by clear * -; omega)).trans (by rw [hq4_m, hq3_mu _ (by clear * -; omega), hq2_m, hq1_ms])
  have hq5_m4 : memRead q5.mem (L0 + 4) = 4 * s0 := (hq5_mu _ (by clear * -; omega)).trans (by rw [hq4_m, hq3_ms])
  have hq5_m5 : memRead q5.mem (L0 + 5) = 2 * s0 * s0 := hq5_ms
  have hq5_reg : ∀ r : Fin 16, r ≠ 7 → q5.regs r = s4.regs r := fun r h7 => by rw [hq5_r, hq4_u r h7, hq3_r, hq2_u r h7, hq1_r]
  have hq5_o' : q5.out = s.out := hq5_o.trans (hq4_o.trans (hq3_o.trans (hq2_o.trans (hq1_o.trans hs4_o))))
  -- Step 5: Loop computing selfSumNat in r8
  obtain ⟨q6, hq6_eq, hq6_o, hq6_m, hq6_s, hq6_u⟩ := exists_setReg q5 7 basePr
  have hp_bpr := imp_assign_step (dst := 7) (e := .load (.add (.reg 0) (.const 8))) (V := V) (M := M_mem) hq6_eq
    (by simp [RExpr.eval, hq5_reg 0 (ne_of_beq_false rfl), hs4_r0, hq5_mem_out (L0 + 8) (by omega) (by omega) (by omega), hm_bpr])
    (by simp only [RExpr.maxVal, RExpr.eval, hq5_reg 0 (ne_of_beq_false rfl), hs4_r0, hq5_mem_out (L0 + 8) (by omega) (by omega) (by omega), hm_bpr]; repeat' apply max_le
        all_goals (clear * - hV_simp; omega))
  obtain ⟨q7, hq7_eq, hq7_o, hq7_m, hq7_s, hq7_u⟩ := exists_setReg q6 8 0
  have hp_z8 := imp_assign_step (dst := 8) (e := .const 0) (V := V) (M := M_mem) hq7_eq rfl (by simp [RExpr.maxVal])
  have hq7_m' : q7.mem = q5.mem := hq7_m.trans hq6_m
  have hq7_o' : q7.out = s.out := hq7_o.trans (hq6_o.trans hq5_o')
  let selfTerm (k : ℕ) : ℕ :=
    let pr := pairs[k]?.getD (0, 0, 0, 0, 0)
    6 * (pr.2.2.1.natAbs * pr.2.2.1.natAbs + pr.2.2.2.2.natAbs * pr.2.2.2.2.natAbs + 1)
  let prefSelf (k : ℕ) : ℕ := ((List.range k).map selfTerm).sum
  -- Bound `prefSelf k ≤ 6 * W * W + 6 * M`!
  have hpairs_wsum_le : (pairs.map fun pr => pr.2.2.1.natAbs + pr.2.2.2.2.natAbs).sum ≤ W := by
    have hperm := (forkPairScan_spec nHub G.edges).1
    have h1 := (hperm.map fun e : ℕ × ℕ × ℤ => e.2.2.natAbs).sum_eq
    rw [List.map_append, List.sum_append, List.map_flatMap] at h1
    have hfm : ∀ l : List (ℕ × ℕ × ℤ × ℕ × ℤ),
        (l.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)].map fun e => e.2.2.natAbs).sum =
        (l.map fun pr => pr.2.2.1.natAbs + pr.2.2.2.2.natAbs).sum := fun l => by
      induction l with | nil => simp | cons _ tl ih => rw [List.flatMap_cons, List.sum_append, ih]; simp
    rw [hfm] at h1
    have h2 : (pairs.map fun pr => pr.2.2.1.natAbs + pr.2.2.2.2.natAbs).sum ≤ (G.edges.map fun e => e.2.2.natAbs).sum := by
      dsimp only [pairs, nHub] at h1 ⊢; clear * - h1; omega
    dsimp only [W, dimerW]; clear * - h2; omega
  have hself_tot_le : prefSelf M ≤ 6 * W * W + 6 * M := by
    have hsq := list_sum_sq_le_sq_sum (pairs.flatMap fun pr => [pr.2.2.1.natAbs, pr.2.2.2.2.natAbs])
    have hfm1 : ∀ l : List (ℕ × ℕ × ℤ × ℕ × ℤ), (l.flatMap fun pr => [pr.2.2.1.natAbs, pr.2.2.2.2.natAbs]).sum =
        (l.map fun pr => pr.2.2.1.natAbs + pr.2.2.2.2.natAbs).sum := fun l => by
      induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    have hfm2 : ∀ l : List (ℕ × ℕ × ℤ × ℕ × ℤ),
        ((l.flatMap fun pr => [pr.2.2.1.natAbs, pr.2.2.2.2.natAbs]).map fun x => x * x).sum =
        (l.map fun pr => pr.2.2.1.natAbs * pr.2.2.1.natAbs + pr.2.2.2.2.natAbs * pr.2.2.2.2.natAbs).sum := fun l => by
      induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    rw [hfm1, hfm2] at hsq
    have hle : (pairs.map fun pr => pr.2.2.1.natAbs * pr.2.2.1.natAbs + pr.2.2.2.2.natAbs * pr.2.2.2.2.natAbs).sum ≤ W * W :=
      le_trans hsq (Nat.mul_le_mul hpairs_wsum_le hpairs_wsum_le)
    have hpm : prefSelf M = 6 * (pairs.map fun pr => pr.2.2.1.natAbs * pr.2.2.1.natAbs + pr.2.2.2.2.natAbs * pr.2.2.2.2.natAbs).sum + 6 * M := by
      have h1 : ∀ l : List (ℕ × ℕ × ℤ × ℕ × ℤ),
          (l.map fun pr => 6 * (pr.2.2.1.natAbs * pr.2.2.1.natAbs + pr.2.2.2.2.natAbs * pr.2.2.2.2.natAbs + 1)).sum =
          6 * (l.map fun pr => pr.2.2.1.natAbs * pr.2.2.1.natAbs + pr.2.2.2.2.natAbs * pr.2.2.2.2.natAbs).sum + 6 * l.length := fun l => by
        induction l with | nil => simp | cons _ tl ih => simp [ih]; omega
      have h2 : (List.range M).map selfTerm = pairs.map fun pr => 6 * (pr.2.2.1.natAbs * pr.2.2.1.natAbs + pr.2.2.2.2.natAbs * pr.2.2.2.2.natAbs + 1) := by
        apply List.ext_getElem (by simp [M]); intro j hj _
        have hjM : j < M := by simpa using hj
        simp only [List.getElem_map, List.getElem_range, selfTerm, List.getElem?_eq_getElem hjM, Option.getD_some]
      dsimp only [prefSelf]; rw [h2, h1]
    have h6 : 6 * W * W = 6 * (W * W) := by ring
    clear * - hpm hle h6; omega
  have hprefSelf_le : ∀ k ≤ M, prefSelf k ≤ 6 * W * W + 6 * M := fun k hk => by
    refine le_trans ?_ hself_tot_le; dsimp only [prefSelf]
    have hsplit : List.range M = List.range k ++ (List.range (M - k)).map (· + k) := by
      apply List.ext_getElem (by simp; omega); intro i hi _
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp; exact hik)]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
    rw [hsplit, List.map_append, List.sum_append]; omega
  let InvS (k : ℕ) (st : ImpState) : Prop :=
    st.out = s.out ∧ st.mem = q5.mem ∧ st.regs 0 = L0 ∧ st.regs 2 = N ∧ st.regs 3 = E ∧
    st.regs 4 = M ∧ st.regs 7 = basePr ∧ st.regs 8 = prefSelf k ∧ st.regs 9 = k ∧ st.regs 13 = outBase
  obtain ⟨q8, ⟨hq8_o, hq8_m, hq8_r0, hq8_r2, hq8_r3, hq8_r4, _, hq8_r8, _, hq8_r13⟩, hq8_run⟩ :=
    BImp.Run.forLoop (i := 9) (limReg := 10) (lim := .reg 4)
      (body := bSeq [
        .assign 11 (.div (.load (.add (.add (.reg 7) (.mul (.const 5) (.reg 9))) (.const 2))) (.const 2)),
        .assign 12 (.div (.load (.add (.add (.reg 7) (.mul (.const 5) (.reg 9))) (.const 4))) (.const 2)),
        .assign 11 (.add (.add (.mul (.reg 11) (.reg 11)) (.mul (.reg 12) (.reg 12))) (.const 1)),
        .assign 8 (.add (.reg 8) (.mul (.const 6) (.reg 11)))])
      (s := q7) (N := M) (K := 50) (V := V) (M := M_mem) InvS
      (by simp [RExpr.eval, hq7_u 4 (ne_of_beq_false rfl), hq6_u 4 (ne_of_beq_false rfl), hq5_reg 4 (ne_of_beq_false rfl), hs4_r4])
      (by simp [RExpr.maxVal, hq7_u 4 (ne_of_beq_false rfl), hq6_u 4 (ne_of_beq_false rfl), hq5_reg 4 (ne_of_beq_false rfl), hs4_r4]; clear * - hV_simp hM_le_E; omega)
      (by clear * - hV_simp hM_le_E; omega)
      (by refine ⟨hq7_o', hq7_m',
            by simp [ImpState.setReg, hq7_u 0 (ne_of_beq_false rfl), hq6_u 0 (ne_of_beq_false rfl), hq5_reg 0 (ne_of_beq_false rfl), hs4_r0],
            by simp [ImpState.setReg, hq7_u 2 (ne_of_beq_false rfl), hq6_u 2 (ne_of_beq_false rfl), hq5_reg 2 (ne_of_beq_false rfl), hs4_r2],
            by simp [ImpState.setReg, hq7_u 3 (ne_of_beq_false rfl), hq6_u 3 (ne_of_beq_false rfl), hq5_reg 3 (ne_of_beq_false rfl), hs4_r3],
            by simp [ImpState.setReg, hq7_u 4 (ne_of_beq_false rfl), hq6_u 4 (ne_of_beq_false rfl), hq5_reg 4 (ne_of_beq_false rfl), hs4_r4],
            by simp [ImpState.setReg, hq7_u 7 (ne_of_beq_false rfl), hq6_s],
            by simp [ImpState.setReg, hq7_s, prefSelf],
            by simp [ImpState.setReg],
            by simp [ImpState.setReg, hq7_u 13 (ne_of_beq_false rfl), hq6_u 13 (ne_of_beq_false rfl), hq5_reg 13 (ne_of_beq_false rfl), hs4_r13]⟩)
      (fun j hj st ⟨ho, hm, hr0', hr2', hr3', hr4', hr7', hr8', hr9', hr13'⟩ => by
        have hpr := hm_pairs j hj
        set pr := pairs[j]'hj
        set a0 := pr.2.2.1.natAbs; set a1 := pr.2.2.2.2.natAbs
        have hm2 : memRead st.mem (basePr + 5 * j + 2) = memRead s.mem (basePr + 5 * j + 2) := by
          rw [hm]; exact hq5_mem_out _ (by clear * -; omega) (by clear * -; omega) (by clear * -; omega)
        have hm4 : memRead st.mem (basePr + 5 * j + 4) = memRead s.mem (basePr + 5 * j + 4) := by
          rw [hm]; exact hq5_mem_out _ (by clear * -; omega) (by clear * -; omega) (by clear * -; omega)
        have ha0_eq : memRead st.mem (basePr + 5 * j + 2) / 2 = a0 := by rw [hm2, ← decZ_natAbs_eq_div2, hpr.2.2.1]
        have ha1_eq : memRead st.mem (basePr + 5 * j + 4) / 2 = a1 := by rw [hm4, ← decZ_natAbs_eq_div2, hpr.2.2.2.2.1]
        have hnext : prefSelf (j + 1) = prefSelf j + 6 * (a0 * a0 + a1 * a1 + 1) := by
          dsimp only [prefSelf, selfTerm, a0, a1, pr]
          rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            List.getElem?_eq_getElem hj, Option.getD_some]; omega
        have hS_j1 : prefSelf (j + 1) ≤ 6 * W * W + 6 * M := hprefSelf_le (j + 1) (by clear * - hj; omega)
        have h6W : 6 * W * W = 6 * W ^ 2 := by ring
        have hsq_V : prefSelf j + 6 * (a0 * a0 + a1 * a1 + 1) ≤ V := by clear * - hnext hS_j1 h6W hM_le_E hV_simp; omega
        have ha0_V : a0 ≤ V := by have := hpr.2.2.2.2.2.2.2.1; rw [← ha0_eq, hm2]; clear * - this hV_simp; omega
        have ha1_V : a1 ≤ V := by have := hpr.2.2.2.2.2.2.2.2.2; rw [← ha1_eq, hm4]; clear * - this hV_simp; omega
        have ha0_m : memRead st.mem (basePr + 5 * j + 2) ≤ V_in := by rw [hm2]; exact hpr.2.2.2.2.2.2.2.1
        have ha1_m : memRead st.mem (basePr + 5 * j + 4) ≤ V_in := by rw [hm4]; exact hpr.2.2.2.2.2.2.2.2.2
        obtain ⟨r1, hr1_eq, hr1_o, hr1_m, hr1_s, hr1_u⟩ := exists_setReg st 11 a0
        have hb1 := imp_assign_step (dst := 11) (e := .div (.load (.add (.add (.reg 7) (.mul (.const 5) (.reg 9))) (.const 2))) (.const 2)) (V := V) (M := M_mem) hr1_eq
          (by simp [RExpr.eval, hr7', hr9', ha0_eq])
          (by simp only [RExpr.maxVal, RExpr.eval, hr7', hr9', ha0_eq]; repeat' apply max_le
              all_goals (clear * - ha0_m hV_simp hj hM_le_E ha0_V; omega))
        have hr1_r7 : r1.regs 7 = basePr := (hr1_u 7 (ne_of_beq_false rfl)).trans hr7'
        have hr1_r9 : r1.regs 9 = j := (hr1_u 9 (ne_of_beq_false rfl)).trans hr9'
        obtain ⟨r2, hr2_eq, hr2_o, hr2_m, hr2_s, hr2_u⟩ := exists_setReg r1 12 a1
        have hb2 := imp_assign_step (dst := 12) (e := .div (.load (.add (.add (.reg 7) (.mul (.const 5) (.reg 9))) (.const 4))) (.const 2)) (V := V) (M := M_mem) hr2_eq
          (by simp [RExpr.eval, hr1_m, hr1_r7, hr1_r9, ha1_eq])
          (by simp only [RExpr.maxVal, RExpr.eval, hr1_m, hr1_r7, hr1_r9, ha1_eq]; repeat' apply max_le
              all_goals (clear * - ha1_m hV_simp hj hM_le_E ha1_V; omega))
        have hr2_r11 : r2.regs 11 = a0 := (hr2_u 11 (ne_of_beq_false rfl)).trans hr1_s
        obtain ⟨r3, hr3_eq, hr3_o, hr3_m, hr3_s, hr3_u⟩ := exists_setReg r2 11 (a0 * a0 + a1 * a1 + 1)
        have hb3 := imp_assign_step (dst := 11) (e := .add (.add (.mul (.reg 11) (.reg 11)) (.mul (.reg 12) (.reg 12))) (.const 1)) (V := V) (M := M_mem) hr3_eq
          (by simp [RExpr.eval, hr2_r11, hr2_s])
          (by simp only [RExpr.maxVal, RExpr.eval, hr2_r11, hr2_s]; repeat' apply max_le
              all_goals (clear * - ha0_V ha1_V hsq_V; omega))
        have hr3_r8 : r3.regs 8 = prefSelf j := (hr3_u 8 (ne_of_beq_false rfl)).trans ((hr2_u 8 (ne_of_beq_false rfl)).trans ((hr1_u 8 (ne_of_beq_false rfl)).trans hr8'))
        obtain ⟨r4, hr4_eq, hr4_o, hr4_m, hr4_s, hr4_u⟩ := exists_setReg r3 8 (prefSelf j + 6 * (a0 * a0 + a1 * a1 + 1))
        have hb4 := imp_assign_step (dst := 8) (e := .add (.reg 8) (.mul (.const 6) (.reg 11))) (V := V) (M := M_mem) hr4_eq
          (by simp [RExpr.eval, hr3_r8, hr3_s])
          (by simp only [RExpr.maxVal, RExpr.eval, hr3_r8, hr3_s]; repeat' apply max_le
              all_goals (clear * - hsq_V; omega))
        have hr4_unt : ∀ r : Fin 16, r ≠ 8 → r ≠ 11 → r ≠ 12 → r4.regs r = st.regs r := fun r h8 h11 h12 =>
          (hr4_u r h8).trans ((hr3_u r h11).trans ((hr2_u r h12).trans (hr1_u r h11)))
        refine ⟨r4, (hb1.seq (hb2.seq (hb3.seq (hb4.seq (BImp.Run.skip _ V M_mem))))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
          hr4_o.trans (hr3_o.trans (hr2_o.trans (hr1_o.trans ho))), hr4_m.trans (hr3_m.trans (hr2_m.trans (hr1_m.trans hm))),
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 9)]; exact (hr4_unt 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr0',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 9)]; exact (hr4_unt 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr2',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 9)]; exact (hr4_unt 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr3',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (4 : Fin 16) ≠ 9)]; exact (hr4_unt 4 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr4',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (7 : Fin 16) ≠ 9)]; exact (hr4_unt 7 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr7',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (8 : Fin 16) ≠ 9), hr4_s, hnext],
          by simp [ImpState.setReg],
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 9)]; exact (hr4_unt 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr13'⟩)
  -- Check `prefSelf M` equals `selfSum` cast to `ℤ`!
  have hself_int : ((prefSelf M : ℕ) : ℤ) = (pairs.map fun pr => 6 * (pr.2.2.1 * pr.2.2.1 + pr.2.2.2.2 * pr.2.2.2.2 + 1)).sum := by
    dsimp only [prefSelf]; push_cast; congr 1; apply List.ext_getElem (by simp [M]); intro j hj _
    have hjM : j < M := by simpa using hj
    simp only [List.getElem_map, List.getElem_range, selfTerm, List.getElem?_eq_getElem hjM, Option.getD_some]
    push_cast; rw [← sq, ← sq, sq_abs, sq_abs, sq, sq]
  have hq8_mem_out : ∀ a, a ≠ L0 + 3 → a ≠ L0 + 4 → a ≠ L0 + 5 → memRead q8.mem a = memRead s.mem a := fun a h3 h4 h5 => by
    rw [hq8_m]; exact hq5_mem_out a h3 h4 h5
  -- Step 6: Compute encZ cs' in r11, encZ alpha' in r12, encZ beta' in r15
  obtain ⟨u1, hu1_eq, hu1_o, hu1_m, hu1_s, hu1_u⟩ := exists_setReg q8 9 (xs[2]?.getD 0)
  have he_u1 := imp_assign_step (dst := 9) (e := .load (.const 2)) (V := V) (M := M_mem) hu1_eq
    (by simp [RExpr.eval, hq8_mem_out 2 (by omega) (by omega) (by omega), hmem_getD 2 (by clear * - h6; omega)])
    (by simp only [RExpr.maxVal, RExpr.eval, hq8_mem_out 2 (by omega) (by omega) (by omega), hmem_getD 2 (by clear * - h6; omega)]; apply max_le <;> (change _ ≤ V; clear * - hxs2_le hW_le_W2 hW2_eq hV_simp; omega))
  have he_u2 := encZScaleConstBImp_run (k := 4) (src := 9) (dst := 10) (s := u1) (V := V) (M := M_mem) hu1_s
    (by simp only [max_le_iff]; clear * - hxs2_le hW_le_W2 hW2_eq hV_simp; omega)
  set u2 := u1.setReg 10 (encZScaleNat 4 (xs[2]?.getD 0))
  have hterm_nat : 3 * M * (2 * s0 * s0) = 6 * M * s0 * s0 := by ring
  set shiftNat := 2 * (3 * M * (2 * s0 * s0) + prefSelf M)
  have hshift_V : shiftNat + 4 * xs[2]?.getD 0 + 10 ≤ V := by
    have h6M : 6 * M * s0 * s0 ≤ 6 * (s0 ^ 2 * (E + 1)) := by
      have h1 : 6 * M * s0 * s0 = 6 * (s0 ^ 2 * M) := by ring
      rw [h1]; exact Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left (s0 ^ 2) (by clear * - hM_le_E; omega))
    have h6W : 6 * W * W = 6 * W ^ 2 := by ring
    dsimp only [shiftNat]; rw [hterm_nat]
    clear * - h6M hself_tot_le h6W hxs2_le hW_le_W2 hW2_eq hM_le_E hV_simp; omega
  obtain ⟨u3, hu3_eq, hu3_o, hu3_m, hu3_s, hu3_u⟩ := exists_setReg u2 9 shiftNat
  have hu2_r0 : u2.regs 0 = L0 := by simp [u2, ImpState.setReg, hu1_u 0 (ne_of_beq_false rfl), hq8_r0]
  have hu2_r4 : u2.regs 4 = M := by simp [u2, ImpState.setReg, hu1_u 4 (ne_of_beq_false rfl), hq8_r4]
  have hu2_r8 : u2.regs 8 = prefSelf M := by simp [u2, ImpState.setReg, hu1_u 8 (ne_of_beq_false rfl), hq8_r8]
  have hu2_m5 : memRead u2.mem (L0 + 5) = 2 * s0 * s0 := by simp only [u2, ImpState.setReg]; rw [hu1_m, hq8_m, hq5_m5]
  have he_u3 := imp_assign_step (dst := 9) (e := .mul (.const 2) (.add (.mul (.mul (.const 3) (.reg 4)) (.load (.add (.reg 0) (.const 5)))) (.reg 8))) (V := V) (M := M_mem) hu3_eq
    (by simp [RExpr.eval, hu2_r0, hu2_r4, hu2_r8, hu2_m5, shiftNat])
    (by simp only [RExpr.maxVal, RExpr.eval, hu2_r0, hu2_r4, hu2_r8, hu2_m5]; repeat' apply max_le
        all_goals (change _ ≤ V; clear * - hshift_V hs02_V hV_simp hM_le_E; dsimp only [shiftNat] at hshift_V; omega))
  have hu3_r10 : u3.regs 10 = encZScaleNat 4 (xs[2]?.getD 0) := (hu3_u 10 (ne_of_beq_false rfl)).trans (by simp [u2, ImpState.setReg])
  have he_u4 := encZAddBImp_run (aReg := 10) (bReg := 9) (dst := 11) (s := u3) (V := V) (M := M_mem) hu3_r10 hu3_s
    (by have := encZScaleNat_le 4 (xs[2]?.getD 0); clear * - this hshift_V; omega)
  set u4 := u3.setReg 11 (encZAddNat (encZScaleNat 4 (xs[2]?.getD 0)) shiftNat)
  have hu4_cs : encZAddNat (encZScaleNat 4 (xs[2]?.getD 0)) shiftNat = encZ (forkStepStruct G).constShift := by
    rw [encZAddNat_eq_encZ, encZScaleNat_eq_encZ, decZ_encZ, hcs_eq]
    have hdec_sh : decZ shiftNat = ((6 * M * s0 * s0 : ℕ) : ℤ) + ((prefSelf M : ℕ) : ℤ) := by
      have h1 : shiftNat = encZ (((6 * M * s0 * s0 + prefSelf M : ℕ) : ℤ)) := by
        dsimp only [shiftNat]; rw [hterm_nat]; unfold encZ; rw [if_neg (by omega), Int.natAbs_natCast]
      rw [h1, decZ_encZ]; push_cast; ring
    rw [hdec_sh, hself_int]; unfold forkStepStruct; dsimp only [M, pairs, W, s0, nHub]; congr 1; ring
  have hu4_m : u4.mem = q5.mem := by change u3.mem = q5.mem; rw [hu3_m]; change u1.mem = q5.mem; rw [hu1_m, hq8_m]
  -- Alpha'
  obtain ⟨v1, hv1_eq, hv1_o, hv1_m, hv1_s, hv1_u⟩ := exists_setReg u4 9 (xs[3]?.getD 0)
  have he_v1 := imp_assign_step (dst := 9) (e := .load (.const 3)) (V := V) (M := M_mem) hv1_eq
    (by simp [RExpr.eval, hu4_m, hq5_mem_out 3 (by omega) (by omega) (by omega), hmem_getD 3 (by clear * - h6; omega)])
    (by simp only [RExpr.maxVal, RExpr.eval, hu4_m, hq5_mem_out 3 (by omega) (by omega) (by omega), hmem_getD 3 (by clear * - h6; omega)]; apply max_le <;> (change _ ≤ V; clear * - hxs3_le hV_simp; omega))
  have he_v2 := encZScaleConstBImp_run (k := 4) (src := 9) (dst := 10) (s := v1) (V := V) (M := M_mem) hv1_s
    (by simp only [max_le_iff]; clear * - hxs3_le hV_simp; omega)
  set v2 := v1.setReg 10 (encZScaleNat 4 (xs[3]?.getD 0))
  obtain ⟨v3, hv3_eq, hv3_o, hv3_m, hv3_s, hv3_u⟩ := exists_setReg v2 9 2
  have he_v3 := imp_assign_step (dst := 9) (e := .const 2) (V := V) (M := M_mem) hv3_eq rfl (by simp [RExpr.maxVal]; clear * - hV_simp; omega)
  have hv3_r10 : v3.regs 10 = encZScaleNat 4 (xs[3]?.getD 0) := (hv3_u 10 (ne_of_beq_false rfl)).trans (by simp [v2, ImpState.setReg])
  have he_v4 := encZAddBImp_run (aReg := 10) (bReg := 9) (dst := 12) (s := v3) (V := V) (M := M_mem) hv3_r10 hv3_s
    (by have := encZScaleNat_le 4 (xs[3]?.getD 0); clear * - this hxs3_le hV_simp; omega)
  set v4 := v3.setReg 12 (encZAddNat (encZScaleNat 4 (xs[3]?.getD 0)) 2)
  have hv4_al : encZAddNat (encZScaleNat 4 (xs[3]?.getD 0)) 2 = encZ (forkStepStruct G).alpha := by
    rw [encZAddNat_eq_encZ, encZScaleNat_eq_encZ, decZ_encZ, ha_eq]
    have h2 : decZ 2 = (1 : ℤ) := by decide
    rw [h2]; rfl
  have hv4_m : v4.mem = q5.mem := by change v3.mem = q5.mem; rw [hv3_m]; change v1.mem = q5.mem; rw [hv1_m, hu4_m]
  -- Beta'
  obtain ⟨w1, hw1_eq, hw1_o, hw1_m, hw1_s, hw1_u⟩ := exists_setReg v4 9 (xs[4]?.getD 0)
  have he_w1 := imp_assign_step (dst := 9) (e := .load (.const 4)) (V := V) (M := M_mem) hw1_eq
    (by simp [RExpr.eval, hv4_m, hq5_mem_out 4 (by omega) (by omega) (by omega), hmem_getD 4 (by clear * - h6; omega)])
    (by simp only [RExpr.maxVal, RExpr.eval, hv4_m, hq5_mem_out 4 (by omega) (by omega) (by omega), hmem_getD 4 (by clear * - h6; omega)]; apply max_le <;> (change _ ≤ V; clear * - hxs4_le hV_simp; omega))
  have he_w2 := encZScaleConstBImp_run (k := 4) (src := 9) (dst := 10) (s := w1) (V := V) (M := M_mem) hw1_s
    (by simp only [max_le_iff]; clear * - hxs4_le hV_simp; omega)
  set w2 := w1.setReg 10 (encZScaleNat 4 (xs[4]?.getD 0))
  obtain ⟨w3, hw3_eq, hw3_o, hw3_m, hw3_s, hw3_u⟩ := exists_setReg w2 9 3
  have he_w3 := imp_assign_step (dst := 9) (e := .const 3) (V := V) (M := M_mem) hw3_eq rfl (by simp [RExpr.maxVal]; clear * - hV_simp; omega)
  have hw3_r10 : w3.regs 10 = encZScaleNat 4 (xs[4]?.getD 0) := (hw3_u 10 (ne_of_beq_false rfl)).trans (by simp [w2, ImpState.setReg])
  have he_w4 := encZAddBImp_run (aReg := 10) (bReg := 9) (dst := 15) (s := w3) (V := V) (M := M_mem) hw3_r10 hw3_s
    (by have := encZScaleNat_le 4 (xs[4]?.getD 0); clear * - this hxs4_le hV_simp; omega)
  set w4 := w3.setReg 15 (encZAddNat (encZScaleNat 4 (xs[4]?.getD 0)) 3)
  have hw4_bt : encZAddNat (encZScaleNat 4 (xs[4]?.getD 0)) 3 = encZ (forkStepStruct G).beta := by
    rw [encZAddNat_eq_encZ, encZScaleNat_eq_encZ, decZ_encZ, hb_eq]
    have h3 : decZ 3 = (-1 : ℤ) := by decide
    rw [h3]; rfl
  -- Collect preserved registers/memory at `w4`
  have hw4_m : w4.mem = q5.mem := by change w3.mem = q5.mem; rw [hw3_m]; change w1.mem = q5.mem; rw [hw1_m, hv4_m]
  have hw4_o : w4.out = s.out := by
    change w3.out = s.out; rw [hw3_o]; change w1.out = s.out; rw [hw1_o]
    change v3.out = s.out; rw [hv3_o]; change v1.out = s.out; rw [hv1_o]
    change u3.out = s.out; rw [hu3_o]; change u1.out = s.out; rw [hu1_o, hq8_o]
  have hw4_r0 : w4.regs 0 = L0 := by simp [w4, w2, v4, v2, u4, u2, ImpState.setReg, hw3_u 0 (ne_of_beq_false rfl), hw1_u 0 (ne_of_beq_false rfl), hv3_u 0 (ne_of_beq_false rfl), hv1_u 0 (ne_of_beq_false rfl), hu3_u 0 (ne_of_beq_false rfl), hu1_u 0 (ne_of_beq_false rfl), hq8_r0]
  have hw4_r2 : w4.regs 2 = N := by simp [w4, w2, v4, v2, u4, u2, ImpState.setReg, hw3_u 2 (ne_of_beq_false rfl), hw1_u 2 (ne_of_beq_false rfl), hv3_u 2 (ne_of_beq_false rfl), hv1_u 2 (ne_of_beq_false rfl), hu3_u 2 (ne_of_beq_false rfl), hu1_u 2 (ne_of_beq_false rfl), hq8_r2]
  have hw4_r3 : w4.regs 3 = E := by simp [w4, w2, v4, v2, u4, u2, ImpState.setReg, hw3_u 3 (ne_of_beq_false rfl), hw1_u 3 (ne_of_beq_false rfl), hv3_u 3 (ne_of_beq_false rfl), hv1_u 3 (ne_of_beq_false rfl), hu3_u 3 (ne_of_beq_false rfl), hu1_u 3 (ne_of_beq_false rfl), hq8_r3]
  have hw4_r4 : w4.regs 4 = M := by simp [w4, w2, v4, v2, u4, u2, ImpState.setReg, hw3_u 4 (ne_of_beq_false rfl), hw1_u 4 (ne_of_beq_false rfl), hv3_u 4 (ne_of_beq_false rfl), hv1_u 4 (ne_of_beq_false rfl), hu3_u 4 (ne_of_beq_false rfl), hu1_u 4 (ne_of_beq_false rfl), hq8_r4]
  have hw4_r11 : w4.regs 11 = encZ (forkStepStruct G).constShift := by simp [w4, w2, v4, v2, u4, ImpState.setReg, hw3_u 11 (ne_of_beq_false rfl), hw1_u 11 (ne_of_beq_false rfl), hv3_u 11 (ne_of_beq_false rfl), hv1_u 11 (ne_of_beq_false rfl), hu4_cs]
  have hw4_r12 : w4.regs 12 = encZ (forkStepStruct G).alpha := by simp [w4, w2, v4, ImpState.setReg, hw3_u 12 (ne_of_beq_false rfl), hw1_u 12 (ne_of_beq_false rfl), hv4_al]
  have hw4_r13 : w4.regs 13 = outBase := by simp [w4, w2, v4, v2, u4, u2, ImpState.setReg, hw3_u 13 (ne_of_beq_false rfl), hw1_u 13 (ne_of_beq_false rfl), hv3_u 13 (ne_of_beq_false rfl), hv1_u 13 (ne_of_beq_false rfl), hu3_u 13 (ne_of_beq_false rfl), hu1_u 13 (ne_of_beq_false rfl), hq8_r13]
  have hw4_r15 : w4.regs 15 = encZ (forkStepStruct G).beta := by simp [w4, ImpState.setReg, hw4_bt]
  have hcs_V : encZ (forkStepStruct G).constShift ≤ V := by
    rw [← hu4_cs]; have h1 := encZAddNat_le (encZScaleNat 4 (xs[2]?.getD 0)) shiftNat
    have h2 := encZScaleNat_le 4 (xs[2]?.getD 0); clear * - h1 h2 hshift_V; omega
  have hal_V : encZ (forkStepStruct G).alpha ≤ V := by
    rw [← hv4_al]; have h1 := encZAddNat_le (encZScaleNat 4 (xs[3]?.getD 0)) 2
    have h2 := encZScaleNat_le 4 (xs[3]?.getD 0); clear * - h1 h2 hxs3_le hV_simp; omega
  have hbt_V : encZ (forkStepStruct G).beta ≤ V := by
    rw [← hw4_bt]; have h1 := encZAddNat_le (encZScaleNat 4 (xs[4]?.getD 0)) 3
    have h2 := encZScaleNat_le 4 (xs[4]?.getD 0); clear * - h1 h2 hxs4_le hV_simp; omega
  -- Step 7: Emit 6-word header at mem[outBase..outBase+5] and set r14 = 6
  obtain ⟨z0, hz0_eq, hz0_o, hz0_r, hz0_ms, hz0_mu⟩ := exists_setMem' w4 outBase (N + 2 * M)
  have he_z0 := imp_store_step (a := .reg 13) (v := .add (.reg 2) (.mul (.const 2) (.reg 4))) (V := V) (M := M_mem) hz0_eq
    (by simp [RExpr.eval, hw4_r13]) (by simp [RExpr.eval, hw4_r2, hw4_r4])
    (by simp [RExpr.maxVal, hw4_r13]; clear * - hV_simp; omega)
    (by simp only [RExpr.maxVal, RExpr.eval, hw4_r2, hw4_r4]; repeat' apply max_le
        all_goals (clear * - hV_simp hlen hM_le_E; omega)) (by clear * - hM houtBase_eq; omega)
  have hz0_kl : memRead z0.mem (L0 + 1) = keep.length := (hz0_mu _ (by clear * -; omega)).trans (by rw [hw4_m, hq5_mem_out _ (by omega) (by omega) (by omega), hm_kl])
  obtain ⟨z1, hz1_eq, hz1_o, hz1_r, hz1_ms, hz1_mu⟩ := exists_setMem' z0 (outBase + 1) (keep.length + 5 * M)
  have he_z1 := imp_store_step (a := .add (.reg 13) (.const 1)) (v := .add (.load (.add (.reg 0) (.const 1))) (.mul (.const 5) (.reg 4))) (V := V) (M := M_mem) hz1_eq
    (by simp [RExpr.eval, hz0_r, hw4_r13]) (by simp [RExpr.eval, hz0_r, hw4_r0, hw4_r4, hz0_kl])
    (by simp [RExpr.maxVal, RExpr.eval, hz0_r, hw4_r13]; clear * - hV_simp; omega)
    (by simp only [RExpr.maxVal, RExpr.eval, hz0_r, hw4_r0, hw4_r4, hz0_kl]; repeat' apply max_le
        all_goals (clear * - hV_simp hkeep_le_E hM_le_E; omega)) (by clear * - hM houtBase_eq; omega)
  obtain ⟨z2, hz2_eq, hz2_o, hz2_r, hz2_ms, hz2_mu⟩ := exists_setMem' z1 (outBase + 2) (encZ (forkStepStruct G).constShift)
  have he_z2 := imp_store_step (a := .add (.reg 13) (.const 2)) (v := .reg 11) (V := V) (M := M_mem) hz2_eq
    (by simp [RExpr.eval, hz1_r, hz0_r, hw4_r13]) (by simp [RExpr.eval, hz1_r, hz0_r, hw4_r11])
    (by simp [RExpr.maxVal, RExpr.eval, hz1_r, hz0_r, hw4_r13]; clear * - hV_simp; omega)
    (by simp [RExpr.maxVal, hz1_r, hz0_r, hw4_r11]; exact hcs_V) (by clear * - hM houtBase_eq; omega)
  obtain ⟨z3, hz3_eq, hz3_o, hz3_r, hz3_ms, hz3_mu⟩ := exists_setMem' z2 (outBase + 3) (encZ (forkStepStruct G).alpha)
  have he_z3 := imp_store_step (a := .add (.reg 13) (.const 3)) (v := .reg 12) (V := V) (M := M_mem) hz3_eq
    (by simp [RExpr.eval, hz2_r, hz1_r, hz0_r, hw4_r13]) (by simp [RExpr.eval, hz2_r, hz1_r, hz0_r, hw4_r12])
    (by simp [RExpr.maxVal, RExpr.eval, hz2_r, hz1_r, hz0_r, hw4_r13]; clear * - hV_simp; omega)
    (by simp [RExpr.maxVal, hz2_r, hz1_r, hz0_r, hw4_r12]; exact hal_V) (by clear * - hM houtBase_eq; omega)
  obtain ⟨z4, hz4_eq, hz4_o, hz4_r, hz4_ms, hz4_mu⟩ := exists_setMem' z3 (outBase + 4) (encZ (forkStepStruct G).beta)
  have he_z4 := imp_store_step (a := .add (.reg 13) (.const 4)) (v := .reg 15) (V := V) (M := M_mem) hz4_eq
    (by simp [RExpr.eval, hz3_r, hz2_r, hz1_r, hz0_r, hw4_r13]) (by simp [RExpr.eval, hz3_r, hz2_r, hz1_r, hz0_r, hw4_r15])
    (by simp [RExpr.maxVal, RExpr.eval, hz3_r, hz2_r, hz1_r, hz0_r, hw4_r13]; clear * - hV_simp; omega)
    (by simp [RExpr.maxVal, hz3_r, hz2_r, hz1_r, hz0_r, hw4_r15]; exact hbt_V) (by clear * - hM houtBase_eq; omega)
  have hz4_nh : memRead z4.mem L0 = nHub := by
    rw [hz4_mu _ (by clear * -; omega), hz3_mu _ (by clear * -; omega), hz2_mu _ (by clear * -; omega),
      hz1_mu _ (by clear * -; omega), hz0_mu _ (by clear * -; omega), hw4_m, hq5_mem_out L0 (by omega) (by omega) (by omega), hm_nh]
  obtain ⟨z5, hz5_eq, hz5_o, hz5_r, hz5_ms, hz5_mu⟩ := exists_setMem' z4 (outBase + 5) nHub
  have he_z5 := imp_store_step (a := .add (.reg 13) (.const 5)) (v := .load (.reg 0)) (V := V) (M := M_mem) hz5_eq
    (by simp [RExpr.eval, hz4_r, hz3_r, hz2_r, hz1_r, hz0_r, hw4_r13])
    (by simp [RExpr.eval, hz4_r, hz3_r, hz2_r, hz1_r, hz0_r, hw4_r0, hz4_nh])
    (by simp [RExpr.maxVal, RExpr.eval, hz4_r, hz3_r, hz2_r, hz1_r, hz0_r, hw4_r13]; clear * - hV_simp; omega)
    (by simp only [RExpr.maxVal, RExpr.eval, hz4_r, hz3_r, hz2_r, hz1_r, hz0_r, hw4_r0, hz4_nh]; apply max_le <;> (clear * - hV_simp; omega))
    (by clear * - hM houtBase_eq; omega)
  obtain ⟨z6, hz6_eq, hz6_o, hz6_m, hz6_s, hz6_u⟩ := exists_setReg z5 14 6
  have he_z6 := imp_assign_step (dst := 14) (e := .const 6) (V := V) (M := M_mem) hz6_eq rfl (by simp [RExpr.maxVal]; clear * - hV_simp; omega)
  -- Stitch all runs cleanly in 2 chunks to keep kernel fast!
  have hpartB : (bSeq [
    .assign 9 (.load (.const 2)), encZScaleConstBImp 4 9 10,
    .assign 9 (.mul (.const 2) (.add (.mul (.mul (.const 3) (.reg 4)) (.load (.add (.reg 0) (.const 5)))) (.reg 8))),
    encZAddBImp 10 9 11,
    .assign 9 (.load (.const 3)), encZScaleConstBImp 4 9 10, .assign 9 (.const 2), encZAddBImp 10 9 12,
    .assign 9 (.load (.const 4)), encZScaleConstBImp 4 9 10, .assign 9 (.const 3), encZAddBImp 10 9 15,
    .store (.reg 13) (.add (.reg 2) (.mul (.const 2) (.reg 4))),
    .store (.add (.reg 13) (.const 1)) (.add (.load (.add (.reg 0) (.const 1))) (.mul (.const 5) (.reg 4))),
    .store (.add (.reg 13) (.const 2)) (.reg 11),
    .store (.add (.reg 13) (.const 3)) (.reg 12),
    .store (.add (.reg 13) (.const 4)) (.reg 15),
    .store (.add (.reg 13) (.const 5)) (.load (.reg 0)),
    .assign 14 (.const 6)
  ]).Run q8 z6 320 V M_mem :=
    (he_u1.seq (he_u2.seq (he_u3.seq (he_u4.seq (he_v1.seq (he_v2.seq (he_v3.seq (he_v4.seq
      (he_w1.seq (he_w2.seq (he_w3.seq (he_w4.seq (he_z0.seq (he_z1.seq (he_z2.seq (he_z3.seq (he_z4.seq (he_z5.seq (he_z6.seq (BImp.Run.skip _ V M_mem)))))))))))))))))))).mono
      (by simp only [RExpr.steps]; omega) le_rfl le_rfl
  have hfull : forkHeaderBImp.Run s z6 (100 * E + 450) V M_mem :=
    (hp1.seq (hp2.seq (hs3_run.seq (hs4_run.seq (hp_s0.seq (hp_4s0_r.seq (hp_4s0.seq (hp_2s02_r.seq (hp_2s02.seq
      (hp_bpr.seq (hp_z8.seq (hq8_run.seq hpartB)))))))))))).mono
      (by simp only [RExpr.steps]; clear * - hM_le_E; omega) le_rfl le_rfl
  have hz6_lt_out : ∀ a, a < outBase → memRead z6.mem a = memRead q5.mem a := fun a ha => by
    rw [hz6_m, hz5_mu a (by clear * - ha; omega), hz4_mu a (by clear * - ha; omega), hz3_mu a (by clear * - ha; omega),
      hz2_mu a (by clear * - ha; omega), hz1_mu a (by clear * - ha; omega), hz0_mu a (by clear * - ha; omega), hw4_m]
  have hz6_old : ∀ a, a < outBase → a ≠ L0 + 3 → a ≠ L0 + 4 → a ≠ L0 + 5 → memRead z6.mem a = memRead s.mem a := fun a ha h3 h4 h5 =>
    (hz6_lt_out a ha).trans (hq5_mem_out a h3 h4 h5)
  have hz6_r13 : z6.regs 13 = outBase := by rw [hz6_u 13 (ne_of_beq_false rfl), hz5_r, hz4_r, hz3_r, hz2_r, hz1_r, hz0_r, hw4_r13]
  refine ⟨z6, hfull,
    hz6_o.trans (hz5_o.trans (hz4_o.trans (hz3_o.trans (hz2_o.trans (hz1_o.trans (hz0_o.trans hw4_o)))))),
    by rw [hz6_u 0 (ne_of_beq_false rfl), hz5_r, hz4_r, hz3_r, hz2_r, hz1_r, hz0_r, hw4_r0],
    by rw [hz6_u 2 (ne_of_beq_false rfl), hz5_r, hz4_r, hz3_r, hz2_r, hz1_r, hz0_r, hw4_r2],
    by rw [hz6_u 3 (ne_of_beq_false rfl), hz5_r, hz4_r, hz3_r, hz2_r, hz1_r, hz0_r, hw4_r3],
    by rw [hz6_r13, houtBase_eq], hz6_s, ?_,
    (hz6_lt_out (L0 + 3) (by clear * -; omega)).trans hq5_m3,
    (hz6_lt_out (L0 + 4) (by clear * -; omega)).trans hq5_m4,
    (hz6_lt_out (L0 + 5) (by clear * -; omega)).trans hq5_m5, ?_⟩
  · -- Preserve `forkScanMemInv`
    refine ⟨
      fun i hi => (hz6_old i (by clear * - hi; omega) (by clear * - hi; omega) (by clear * - hi; omega) (by clear * - hi; omega)).trans (hxs_m i hi),
      (hz6_old L0 (by clear * -; omega) (by omega) (by omega) (by omega)).trans hm_nh,
      (hz6_old (L0 + 1) (by clear * -; omega) (by omega) (by omega) (by omega)).trans hm_kl,
      (hz6_old (L0 + 2) (by clear * -; omega) (by omega) (by omega) (by omega)).trans hm_pl,
      (hz6_old (L0 + 6) (by clear * -; omega) (by omega) (by omega) (by omega)).trans hm_bp,
      (hz6_old (L0 + 7) (by clear * -; omega) (by omega) (by omega) (by omega)).trans hm_bk,
      (hz6_old (L0 + 8) (by clear * -; omega) (by omega) (by omega) (by omega)).trans hm_bpr,
      fun q hq => by
        have hq_old := hm_pend q hq
        have hm0 := hz6_old (baseP + 3 * q) (by clear * - hq; omega) (by clear * -; omega) (by clear * -; omega) (by clear * -; omega)
        have hm1 := hz6_old (baseP + 3 * q + 1) (by clear * - hq; omega) (by clear * -; omega) (by clear * -; omega) (by clear * -; omega)
        have hm2 := hz6_old (baseP + 3 * q + 2) (by clear * - hq; omega) (by clear * -; omega) (by clear * -; omega) (by clear * -; omega)
        cases hpq : pend q with
        | none => rw [hpq] at hq_old; exact hm0.trans hq_old
        | some vw' => rw [hpq] at hq_old; rcases vw' with ⟨v', w'⟩; rw [hm0, hm1, hm2]; exact hq_old,
      fun i hi => by
        change i < keep.length at hi
        have hiE : i < E := by clear * - hi hkeep_le_E; omega
        have hm0 := hz6_old (baseK + 3 * i) (by clear * - hiE; omega) (by clear * -; omega) (by clear * -; omega) (by clear * -; omega)
        have hm1 := hz6_old (baseK + 3 * i + 1) (by clear * - hiE; omega) (by clear * -; omega) (by clear * -; omega) (by clear * -; omega)
        have hm2 := hz6_old (baseK + 3 * i + 2) (by clear * - hiE; omega) (by clear * -; omega) (by clear * -; omega) (by clear * -; omega)
        rw [hm0, hm1, hm2]; exact hm_keep i hi,
      fun j hj => by
        change j < M at hj
        have hjE : j < E := by clear * - hj hM_le_E; omega
        have hm0 := hz6_old (basePr + 5 * j) (by clear * - hjE; omega) (by clear * -; omega) (by clear * -; omega) (by clear * -; omega)
        have hm1 := hz6_old (basePr + 5 * j + 1) (by clear * - hjE; omega) (by clear * -; omega) (by clear * -; omega) (by clear * -; omega)
        have hm2 := hz6_old (basePr + 5 * j + 2) (by clear * - hjE; omega) (by clear * -; omega) (by clear * -; omega) (by clear * -; omega)
        have hm3 := hz6_old (basePr + 5 * j + 3) (by clear * - hjE; omega) (by clear * -; omega) (by clear * -; omega) (by clear * -; omega)
        have hm4 := hz6_old (basePr + 5 * j + 4) (by clear * - hjE; omega) (by clear * -; omega) (by clear * -; omega) (by clear * -; omega)
        rw [hm0, hm1, hm2, hm3, hm4]; exact hm_pairs j hj⟩
  · -- Verify 6-word header
    intro j hj
    rw [hz6_r13, hz6_m]
    match j with
    | 0 => exact (hz5_mu _ (by omega)).trans ((hz4_mu _ (by omega)).trans ((hz3_mu _ (by omega)).trans ((hz2_mu _ (by omega)).trans ((hz1_mu _ (by omega)).trans hz0_ms))))
    | 1 => exact (hz5_mu _ (by omega)).trans ((hz4_mu _ (by omega)).trans ((hz3_mu _ (by omega)).trans ((hz2_mu _ (by omega)).trans hz1_ms)))
    | 2 => exact (hz5_mu _ (by omega)).trans ((hz4_mu _ (by omega)).trans ((hz3_mu _ (by omega)).trans hz2_ms))
    | 3 => exact (hz5_mu _ (by omega)).trans ((hz4_mu _ (by omega)).trans hz3_ms)
    | 4 => exact (hz5_mu _ (by omega)).trans hz4_ms
    | 5 => exact hz5_ms
    | j + 6 => simp at hj

/-- `BImp` Phase 5 of `forkStepBImp`: emits `origSites` (scaled by 5) and `dimerSites` (`(5*p0.1+1, 5*p0.2), (5*p0.1+2, 5*p0.2)`). -/
def forkSitesBImp : BImp :=
  bSeq [
    .forLoop 6 7 (.reg 2) (bSeq [
      .assign 8 (.load (.add (.const 6) (.mul (.const 2) (.reg 6)))),
      encZScaleConstBImp 5 8 9,
      .store (.add (.reg 13) (.reg 14)) (.reg 9),
      .assign 8 (.load (.add (.const 7) (.mul (.const 2) (.reg 6)))),
      encZScaleConstBImp 5 8 9,
      .store (.add (.reg 13) (.add (.reg 14) (.const 1))) (.reg 9),
      .assign 14 (.add (.reg 14) (.const 2))
    ]),
    .assign 4 (.load (.add (.reg 0) (.const 2))),
    .assign 5 (.load (.add (.reg 0) (.const 8))),
    .forLoop 6 7 (.reg 4) (bSeq [
      .assign 8 (.load (.add (.add (.reg 5) (.mul (.const 5) (.reg 6))) (.const 1))),
      .assign 9 (.load (.add (.const 6) (.mul (.const 2) (.reg 8)))),
      encZScaleConstBImp 5 9 10,
      .assign 9 (.load (.add (.const 7) (.mul (.const 2) (.reg 8)))),
      encZScaleConstBImp 5 9 11,
      .assign 9 (.const 2),
      encZAddBImp 10 9 12,
      .store (.add (.reg 13) (.reg 14)) (.reg 12),
      .store (.add (.reg 13) (.add (.reg 14) (.const 1))) (.reg 11),
      .assign 9 (.const 4),
      encZAddBImp 10 9 12,
      .store (.add (.reg 13) (.add (.reg 14) (.const 2))) (.reg 12),
      .store (.add (.reg 13) (.add (.reg 14) (.const 3))) (.reg 11),
      .assign 14 (.add (.reg 14) (.const 4))
    ])
  ]

lemma forkSitesBImp_ok : forkSitesBImp.ok = true := by
  simp [forkSitesBImp, encZScaleConstBImp, encZAddBImp, bSeq, BImp.ok, BImp.writesReg, RExpr.depth]

set_option maxHeartbeats 800000 in
lemma forkSitesBImp_run {xs : List ℕ} {G : StarGridInt} {s : ImpState}
    {pend : ℕ → Option (ℕ × ℤ)} {acc : List ℕ} {V_in V M_mem : ℕ}
    (hdec : natListToStarGridInt? xs = some G)
    (hxs_le : ∀ i (hi : i < xs.length), xs[i]'hi ≤ V_in)
    (hr0 : s.regs 0 = xs.length) (hr2 : s.regs 2 = G.N) (hr3 : s.regs 3 = G.edges.length)
    (hr13 : s.regs 13 = xs.length + 10 + 3 * G.nHub + 8 * G.edges.length)
    (hr14 : s.regs 14 = acc.length)
    (hmem0 : let (keep, pairs) := forkPairScan G.nHub G.edges
             forkScanMemInv xs G V_in s pend keep pairs)
    (hacc : ∀ j (hj : j < acc.length), memRead s.mem (s.regs 13 + j) = acc[j]'hj)
    (hV : 20 * V_in + 20 * (xs.length + 10 + 3 * G.nHub + 8 * G.edges.length + acc.length + 2 * G.N + 4 * G.edges.length) + 100 ≤ V)
    (hM : xs.length + 10 + 3 * G.nHub + 8 * G.edges.length + acc.length + 2 * G.N + 4 * G.edges.length + 20 ≤ M_mem) :
    let (keep, pairs) := forkPairScan G.nHub G.edges
    let sitesSeg := (forkStepStruct G).sites.flatMap fun p => [encZ p.1, encZ p.2]
    ∃ s', forkSitesBImp.Run s s' (120 * G.N + 280 * pairs.length + 60) V M_mem ∧
      s'.out = s.out ∧
      s'.regs 0 = xs.length ∧ s'.regs 2 = G.N ∧ s'.regs 3 = G.edges.length ∧
      s'.regs 13 = xs.length + 10 + 3 * G.nHub + 8 * G.edges.length ∧
      s'.regs 14 = (acc ++ sitesSeg).length ∧
      (∀ a < xs.length + 10 + 3 * G.nHub + 8 * G.edges.length, memRead s'.mem a = memRead s.mem a) ∧
      (∀ j (hj : j < (acc ++ sitesSeg).length), memRead s'.mem (s'.regs 13 + j) = (acc ++ sitesSeg)[j]'hj) := by
  set keep := (forkPairScan G.nHub G.edges).1
  set pairs := (forkPairScan G.nHub G.edges).2
  set L0 := xs.length; set N := G.N; set E := G.edges.length; set nHub := G.nHub; set M := pairs.length
  set baseP := L0 + 10; set baseK := baseP + 3 * nHub; set basePr := baseK + 3 * E; set outBase := basePr + 5 * E
  have houtBase_eq : outBase = L0 + 10 + 3 * nHub + 8 * E := by clear * -; dsimp only [outBase, basePr, baseK, baseP]; omega
  obtain ⟨h6, hlen, hnh, _, _, _, _, _, _, hsites_eq, _, hedges_lt⟩ := natListToStarGridInt?_eq_some hdec
  have hM_le_E : M ≤ E := by
    have h1 := (forkPairScan_spec nHub G.edges).1.length_eq
    have hfm : ∀ l : List (ℕ × ℕ × ℤ × ℕ × ℤ), (l.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)]).length = 2 * l.length := fun l => by
      induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    rw [List.length_append, hfm] at h1
    dsimp only [M, pairs, E, nHub] at h1 ⊢; clear * - h1; omega
  have hmem0' := hmem0
  dsimp only [forkScanMemInv] at hmem0'
  have hxs_m : ∀ i (hi : i < L0), memRead s.mem i = xs[i]'hi := hmem0'.1
  have hm_pl : memRead s.mem (L0 + 2) = M := hmem0'.2.2.2.1
  have hm_bpr : memRead s.mem (L0 + 8) = basePr := hmem0'.2.2.2.2.2.2.1
  have hm_pairs : ∀ j (hj : j < M), let pr := pairs[j]'hj
      memRead s.mem (basePr + 5 * j) = pr.1 ∧ memRead s.mem (basePr + 5 * j + 1) = pr.2.1 ∧
      decZ (memRead s.mem (basePr + 5 * j + 2)) = pr.2.2.1 ∧ memRead s.mem (basePr + 5 * j + 3) = pr.2.2.2.1 ∧
      decZ (memRead s.mem (basePr + 5 * j + 4)) = pr.2.2.2.2 ∧
      memRead s.mem (basePr + 5 * j) ≤ V_in ∧ memRead s.mem (basePr + 5 * j + 1) ≤ V_in ∧ memRead s.mem (basePr + 5 * j + 2) ≤ V_in ∧
      memRead s.mem (basePr + 5 * j + 3) ≤ V_in ∧ memRead s.mem (basePr + 5 * j + 4) ≤ V_in := hmem0'.2.2.2.2.2.2.2.2.2
  have hsites_get : ∀ q (hq : q < N), G.sites[q]?.getD (0, 0) = (decZ (xs[6 + 2 * q]'(by clear * - hlen hq; omega)), decZ (xs[7 + 2 * q]'(by clear * - hlen hq; omega))) := fun q hq => by
    rw [hsites_eq, List.getElem?_map, List.getElem?_range hq, Option.map_some, Option.getD_some,
      show 6 + 2 * q + 1 = 7 + 2 * q by omega,
      List.getElem?_eq_getElem (by clear * - hlen hq; omega), List.getElem?_eq_getElem (by clear * - hlen hq; omega)]
    rfl
  -- Loop 1: origSites
  let origSeg (k : ℕ) : List ℕ :=
    ((G.sites.take k).map fun p => (5 * p.1, 5 * p.2)).flatMap fun p => [encZ p.1, encZ p.2]
  have horig_len : ∀ k ≤ N, (origSeg k).length = 2 * k := fun k hk => by
    have hflat2 : ∀ l : List Point, (l.flatMap fun p => [encZ p.1, encZ p.2]).length = 2 * l.length := fun l => by
      induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    have hslen : G.sites.length = N := by rw [hsites_eq]; simp [N]
    dsimp only [origSeg]; rw [hflat2, List.length_map, List.length_take, hslen, Nat.min_eq_left hk]
  let Inv1 (k : ℕ) (st : ImpState) : Prop :=
    st.out = s.out ∧ st.regs 0 = L0 ∧ st.regs 2 = N ∧ st.regs 3 = E ∧ st.regs 6 = k ∧
    st.regs 13 = outBase ∧ st.regs 14 = (acc ++ origSeg k).length ∧
    (∀ a < outBase, memRead st.mem a = memRead s.mem a) ∧
    (∀ j (hj : j < (acc ++ origSeg k).length), memRead st.mem (outBase + j) = (acc ++ origSeg k)[j]'hj)
  obtain ⟨s1, ⟨hs1_o, hs1_r0, hs1_r2, hs1_r3, _, hs1_r13, hs1_r14, hs1_lt, hs1_out⟩, hs1_run⟩ :=
    BImp.Run.forLoop (i := 6) (limReg := 7) (lim := .reg 2)
      (body := bSeq [
        .assign 8 (.load (.add (.const 6) (.mul (.const 2) (.reg 6)))),
        encZScaleConstBImp 5 8 9,
        .store (.add (.reg 13) (.reg 14)) (.reg 9),
        .assign 8 (.load (.add (.const 7) (.mul (.const 2) (.reg 6)))),
        encZScaleConstBImp 5 8 9,
        .store (.add (.reg 13) (.add (.reg 14) (.const 1))) (.reg 9),
        .assign 14 (.add (.reg 14) (.const 2))])
      (s := s) (N := N) (K := 100) (V := V) (M := M_mem) Inv1
      (by simp [RExpr.eval, hr2]) (by simp [RExpr.maxVal, hr2]; clear * - hV hlen; omega) (by clear * - hV hlen; omega)
      (by refine ⟨rfl, by simp [ImpState.setReg, hr0], by simp [ImpState.setReg, hr2], by simp [ImpState.setReg, hr3],
            by simp [ImpState.setReg],
            by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 6), Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 7), hr13, houtBase_eq]; rfl,
            by simp [ImpState.setReg, hr14, origSeg], fun _ _ => rfl,
            fun j hj => by
              simp only [ImpState.setReg, origSeg, List.take_zero, List.map_nil, List.flatMap_nil, List.append_nil] at hj ⊢
              rw [houtBase_eq, ← hr13]; exact hacc j hj⟩)
      (fun q hq st ⟨ho, hr0', hr2', hr3', hr6', hr13', hr14', hlt', hout'⟩ => by
        have hlt0 : 6 + 2 * q < L0 := by clear * - hlen hq; omega
        have hlt1 : 7 + 2 * q < L0 := by clear * - hlen hq; omega
        set ex := xs[6 + 2 * q]'hlt0; set ey := xs[7 + 2 * q]'hlt1
        have hex_le : ex ≤ V_in := hxs_le _ hlt0
        have hey_le : ey ≤ V_in := hxs_le _ hlt1
        have hpos_len : (acc ++ origSeg q).length = acc.length + 2 * q := by rw [List.length_append, horig_len q (by omega)]
        set pos := (acc ++ origSeg q).length
        have hseg_succ : origSeg (q + 1) = origSeg q ++ [encZScaleNat 5 ex, encZScaleNat 5 ey] := by
          have hslen : G.sites.length = N := by rw [hsites_eq]; simp [N]
          have hget : G.sites[q]'(by omega) = (decZ ex, decZ ey) := by
            have h1 := hsites_get q hq; rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h1; exact h1
          dsimp only [origSeg]; rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.flatMap_append,
            List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, hget,
            encZScaleNat_eq_encZ, encZScaleNat_eq_encZ]; rfl
        obtain ⟨q1, hq1_eq, hq1_o, hq1_m, hq1_s, hq1_u⟩ := exists_setReg st 8 ex
        have ha1 := imp_assign_step (dst := 8) (e := .load (.add (.const 6) (.mul (.const 2) (.reg 6)))) (V := V) (M := M_mem) hq1_eq
          (by simp [RExpr.eval, hr6', hlt' (6 + 2 * q) (by clear * - hlt0; omega), hxs_m _ hlt0, ex])
          (by simp only [RExpr.maxVal, RExpr.eval, hr6', hlt' (6 + 2 * q) (by clear * - hlt0; omega), hxs_m _ hlt0]; repeat' apply max_le
              all_goals (change _ ≤ V; clear * - hV hlt0 hex_le; omega))
        have ha2 := encZScaleConstBImp_run (k := 5) (src := 8) (dst := 9) (s := q1) (V := V) (M := M_mem) hq1_s
          (by simp only [max_le_iff]; clear * - hV hex_le; omega)
        set q2 := q1.setReg 9 (encZScaleNat 5 ex)
        have hq2_r13 : q2.regs 13 = outBase := by simp [q2, ImpState.setReg, hq1_u 13 (ne_of_beq_false rfl), hr13']
        have hq2_r14 : q2.regs 14 = pos := by simp [q2, ImpState.setReg, hq1_u 14 (ne_of_beq_false rfl), hr14']
        obtain ⟨q3, hq3_eq, hq3_o, hq3_r, hq3_ms, hq3_mu⟩ := exists_setMem' q2 (outBase + pos) (encZScaleNat 5 ex)
        have ha3 := imp_store_step (a := .add (.reg 13) (.reg 14)) (v := .reg 9) (V := V) (M := M_mem) hq3_eq
          (by simp [RExpr.eval, hq2_r13, hq2_r14]) (by simp [RExpr.eval, q2, ImpState.setReg])
          (by simp [RExpr.maxVal, RExpr.eval, hq2_r13, hq2_r14]; clear * - hV houtBase_eq hpos_len hq; omega)
          (by simp [RExpr.maxVal, q2, ImpState.setReg]; have := encZScaleNat_le 5 ex; clear * - this hV hex_le; omega)
          (by clear * - hM houtBase_eq hpos_len hq; omega)
        have hq3_r6 : q3.regs 6 = q := by rw [hq3_r]; simp [q2, ImpState.setReg, hq1_u 6 (ne_of_beq_false rfl), hr6']
        have hq3_lt_out : memRead q3.mem (7 + 2 * q) = ey := by
          rw [hq3_mu _ (by clear * - hlt1; omega)]; simp only [q2, ImpState.setReg]
          rw [hq1_m, hlt' (7 + 2 * q) (by clear * - hlt1; omega), hxs_m _ hlt1]
        obtain ⟨q4, hq4_eq, hq4_o, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 8 ey
        have ha4 := imp_assign_step (dst := 8) (e := .load (.add (.const 7) (.mul (.const 2) (.reg 6)))) (V := V) (M := M_mem) hq4_eq
          (by simp [RExpr.eval, hq3_r6, hq3_lt_out])
          (by simp only [RExpr.maxVal, RExpr.eval, hq3_r6, hq3_lt_out]; repeat' apply max_le
              all_goals (change _ ≤ V; clear * - hV hlt1 hey_le; omega))
        have ha5 := encZScaleConstBImp_run (k := 5) (src := 8) (dst := 9) (s := q4) (V := V) (M := M_mem) hq4_s
          (by simp only [max_le_iff]; clear * - hV hey_le; omega)
        set q5 := q4.setReg 9 (encZScaleNat 5 ey)
        have hq5_r13 : q5.regs 13 = outBase := by simp [q5, ImpState.setReg, hq4_u 13 (ne_of_beq_false rfl), hq3_r, hq2_r13]
        have hq5_r14 : q5.regs 14 = pos := by simp [q5, ImpState.setReg, hq4_u 14 (ne_of_beq_false rfl), hq3_r, hq2_r14]
        obtain ⟨q6, hq6_eq, hq6_o, hq6_r, hq6_ms, hq6_mu⟩ := exists_setMem' q5 (outBase + (pos + 1)) (encZScaleNat 5 ey)
        have ha6 := imp_store_step (a := .add (.reg 13) (.add (.reg 14) (.const 1))) (v := .reg 9) (V := V) (M := M_mem) hq6_eq
          (by simp [RExpr.eval, hq5_r13, hq5_r14]) (by simp [RExpr.eval, q5, ImpState.setReg])
          (by simp only [RExpr.maxVal, RExpr.eval, hq5_r13, hq5_r14]; repeat' apply max_le
              all_goals (clear * - hV houtBase_eq hpos_len hq; omega))
          (by simp [RExpr.maxVal, q5, ImpState.setReg]; have := encZScaleNat_le 5 ey; clear * - this hV hey_le; omega)
          (by clear * - hM houtBase_eq hpos_len hq; omega)
        obtain ⟨q7, hq7_eq, hq7_o, hq7_m, hq7_s, hq7_u⟩ := exists_setReg q6 14 (pos + 2)
        have ha7 := imp_assign_step (dst := 14) (e := .add (.reg 14) (.const 2)) (V := V) (M := M_mem) hq7_eq
          (by simp [RExpr.eval, hq6_r, hq5_r14])
          (by simp [RExpr.maxVal, RExpr.eval, hq6_r, hq5_r14]; clear * - hV houtBase_eq hpos_len hq; omega)
        have hq7_unt : ∀ r : Fin 16, r ≠ 8 → r ≠ 9 → r ≠ 14 → q7.regs r = st.regs r := fun r h8 h9 h14 => by
          rw [hq7_u r h14, hq6_r]; simp only [q5, ImpState.setReg, Function.update_of_ne h9]
          rw [hq4_u r h8, hq3_r]; simp only [q2, ImpState.setReg, Function.update_of_ne h9]; exact hq1_u r h8
        have hq7_mem_out : ∀ a, a ≠ outBase + pos → a ≠ outBase + (pos + 1) → memRead q7.mem a = memRead st.mem a := fun a h0 h1 => by
          rw [hq7_m, hq6_mu a h1]; simp only [q5, ImpState.setReg]; rw [hq4_m, hq3_mu a h0]; simp only [q2, ImpState.setReg]; exact congrArg (fun m => memRead m a) hq1_m
        refine ⟨q7, (ha1.seq (ha2.seq (ha3.seq (ha4.seq (ha5.seq (ha6.seq (ha7.seq (BImp.Run.skip _ V M_mem)))))))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
          hq7_o.trans (hq6_o.trans (hq4_o.trans (hq3_o.trans (hq1_o.trans ho)))),
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 6)]; exact (hq7_unt 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr0',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 6)]; exact (hq7_unt 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr2',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 6)]; exact (hq7_unt 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr3',
          by simp [ImpState.setReg],
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 6)]; exact (hq7_unt 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr13',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 6), hq7_s, hseg_succ, ← List.append_assoc, List.length_append, List.length_cons, List.length_nil, pos],
          fun a ha => (hq7_mem_out a (by clear * - ha; omega) (by clear * - ha; omega)).trans (hlt' a ha),
          fun j hj => by
            have hj' : j < ((acc ++ origSeg q) ++ [encZScaleNat 5 ex, encZScaleNat 5 ey]).length := by
              simpa only [hseg_succ, List.append_assoc] using hj
            have hget_eq : (acc ++ origSeg (q + 1))[j]'hj = ((acc ++ origSeg q) ++ [encZScaleNat 5 ex, encZScaleNat 5 ey])[j]'hj' := by
              simp only [hseg_succ, List.append_assoc]
            rw [hget_eq]
            simp only [ImpState.setReg]
            by_cases hjp : j < pos
            · rw [List.getElem_append_left hjp]
              exact (hq7_mem_out _ (by clear * - hjp; omega) (by clear * - hjp; omega)).trans (hout' j hjp)
            · by_cases hje0 : j = pos
              · subst hje0; rw [List.getElem_append_right le_rfl]; simp only [pos, Nat.sub_self, List.getElem_cons_zero]
                rw [hq7_m, hq6_mu _ (by clear * -; omega)]; simp only [q5, ImpState.setReg]; rw [hq4_m, hq3_ms]
              · have hje1 : j = pos + 1 := by rw [List.length_append, List.length_cons, List.length_cons, List.length_nil] at hj'; clear * - hj' hjp hje0; omega
                subst hje1; rw [List.getElem_append_right (by omega)]; simp only [pos, show (acc ++ origSeg q).length + 1 - (acc ++ origSeg q).length = 1 by omega, List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hq7_m, hq6_ms]⟩)
  -- Setup for Loop 2: r4 := M, r5 := basePr
  obtain ⟨s2, hs2_eq, hs2_o, hs2_m, hs2_s, hs2_u⟩ := exists_setReg s1 4 M
  have hp_r4 := imp_assign_step (dst := 4) (e := .load (.add (.reg 0) (.const 2))) (V := V) (M := M_mem) hs2_eq
    (by simp [RExpr.eval, hs1_r0, hs1_lt (L0 + 2) (by clear * -; omega), hm_pl])
    (by simp only [RExpr.maxVal, RExpr.eval, hs1_r0, hs1_lt (L0 + 2) (by clear * -; omega), hm_pl]; repeat' apply max_le
        all_goals (clear * - hV houtBase_eq hM_le_E; omega))
  obtain ⟨s3, hs3_eq, hs3_o, hs3_m, hs3_s, hs3_u⟩ := exists_setReg s2 5 basePr
  have hp_r5 := imp_assign_step (dst := 5) (e := .load (.add (.reg 0) (.const 8))) (V := V) (M := M_mem) hs3_eq
    (by simp [RExpr.eval, hs2_m, hs2_u 0 (ne_of_beq_false rfl), hs1_r0, hs1_lt (L0 + 8) (by clear * -; omega), hm_bpr])
    (by simp only [RExpr.maxVal, RExpr.eval, hs2_m, hs2_u 0 (ne_of_beq_false rfl), hs1_r0, hs1_lt (L0 + 8) (by clear * -; omega), hm_bpr]; repeat' apply max_le
        all_goals (clear * - hV houtBase_eq; omega))
  -- Loop 2: dimerSites
  let acc1 := acc ++ origSeg N
  let dimSeg (k : ℕ) : List ℕ :=
    ((pairs.take k).flatMap fun pr =>
      let p0 := G.sites[pr.2.1]?.getD (0, 0)
      [(5 * p0.1 + 1, 5 * p0.2), (5 * p0.1 + 2, 5 * p0.2)]).flatMap fun p => [encZ p.1, encZ p.2]
  have hdim_len : ∀ k ≤ M, (dimSeg k).length = 4 * k := fun k hk => by
    have hflat2 : ∀ l : List Point, (l.flatMap fun p => [encZ p.1, encZ p.2]).length = 2 * l.length := fun l => by
      induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    have hflatP : ∀ l : List (ℕ × ℕ × ℤ × ℕ × ℤ),
        (l.flatMap fun pr => let p0 := G.sites[pr.2.1]?.getD (0, 0); [(5 * p0.1 + 1, 5 * p0.2), (5 * p0.1 + 2, 5 * p0.2)]).length = 2 * l.length := fun l => by
      induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    dsimp only [dimSeg]; rw [hflat2, hflatP, List.length_take, Nat.min_eq_left hk]; omega
  have hacc1_len : acc1.length = acc.length + 2 * N := by dsimp only [acc1]; rw [List.length_append, horig_len N le_rfl]
  let Inv2 (k : ℕ) (st : ImpState) : Prop :=
    st.out = s.out ∧ st.regs 0 = L0 ∧ st.regs 2 = N ∧ st.regs 3 = E ∧ st.regs 4 = M ∧ st.regs 5 = basePr ∧
    st.regs 6 = k ∧ st.regs 13 = outBase ∧ st.regs 14 = (acc1 ++ dimSeg k).length ∧
    (∀ a < outBase, memRead st.mem a = memRead s.mem a) ∧
    (∀ j (hj : j < (acc1 ++ dimSeg k).length), memRead st.mem (outBase + j) = (acc1 ++ dimSeg k)[j]'hj)
  have hs3_r4 : s3.regs 4 = M := (hs3_u 4 (ne_of_beq_false rfl)).trans hs2_s
  have hs3_m' : s3.mem = s1.mem := hs3_m.trans hs2_m
  obtain ⟨s4, ⟨hs4_o, hs4_r0, hs4_r2, hs4_r3, _, _, _, hs4_r13, hs4_r14, hs4_lt, hs4_out⟩, hs4_run⟩ :=
    BImp.Run.forLoop (i := 6) (limReg := 7) (lim := .reg 4)
      (body := bSeq [
        .assign 8 (.load (.add (.add (.reg 5) (.mul (.const 5) (.reg 6))) (.const 1))),
        .assign 9 (.load (.add (.const 6) (.mul (.const 2) (.reg 8)))),
        encZScaleConstBImp 5 9 10,
        .assign 9 (.load (.add (.const 7) (.mul (.const 2) (.reg 8)))),
        encZScaleConstBImp 5 9 11,
        .assign 9 (.const 2),
        encZAddBImp 10 9 12,
        .store (.add (.reg 13) (.reg 14)) (.reg 12),
        .store (.add (.reg 13) (.add (.reg 14) (.const 1))) (.reg 11),
        .assign 9 (.const 4),
        encZAddBImp 10 9 12,
        .store (.add (.reg 13) (.add (.reg 14) (.const 2))) (.reg 12),
        .store (.add (.reg 13) (.add (.reg 14) (.const 3))) (.reg 11),
        .assign 14 (.add (.reg 14) (.const 4))])
      (s := s3) (N := M) (K := 260) (V := V) (M := M_mem) Inv2
      (by simp [RExpr.eval, hs3_r4]) (by simp [RExpr.maxVal, hs3_r4]; clear * - hV houtBase_eq hM_le_E; omega) (by clear * - hV houtBase_eq hM_le_E; omega)
      (by refine ⟨hs3_o.trans (hs2_o.trans hs1_o),
            by simp [ImpState.setReg, hs3_u 0 (ne_of_beq_false rfl), hs2_u 0 (ne_of_beq_false rfl), hs1_r0],
            by simp [ImpState.setReg, hs3_u 2 (ne_of_beq_false rfl), hs2_u 2 (ne_of_beq_false rfl), hs1_r2],
            by simp [ImpState.setReg, hs3_u 3 (ne_of_beq_false rfl), hs2_u 3 (ne_of_beq_false rfl), hs1_r3],
            by simp [ImpState.setReg, hs3_r4], by simp [ImpState.setReg, hs3_s], by simp [ImpState.setReg],
            by simp [ImpState.setReg, hs3_u 13 (ne_of_beq_false rfl), hs2_u 13 (ne_of_beq_false rfl), hs1_r13],
            by simp [ImpState.setReg, hs3_u 14 (ne_of_beq_false rfl), hs2_u 14 (ne_of_beq_false rfl), hs1_r14, acc1, dimSeg],
            fun a ha => by simp only [ImpState.setReg]; rw [hs3_m']; exact hs1_lt a ha,
            fun j hj => by
              simp only [ImpState.setReg, dimSeg, List.take_zero, List.flatMap_nil, List.append_nil] at hj ⊢
              rw [hs3_m']; exact hs1_out j hj⟩)
      (fun k hk st ⟨ho, hr0', hr2', hr3', hr4', hr5', hr6', hr13', hr14', hlt', hout'⟩ => by
        have hpr := hm_pairs k hk
        set pr := pairs[k]'hk; set i0 := pr.2.1
        have hi0_ltN : i0 < N := by
          have hmem : (pr.1, pr.2.1, pr.2.2.1) ∈ G.edges :=
            (forkPairScan_spec nHub G.edges).1.subset (List.mem_append_right _ (List.mem_flatMap.mpr ⟨pr, List.getElem_mem hk, by simp⟩))
          exact (hedges_lt _ hmem).2
        have hlt0 : 6 + 2 * i0 < L0 := by clear * - hlen hi0_ltN; omega
        have hlt1 : 7 + 2 * i0 < L0 := by clear * - hlen hi0_ltN; omega
        set ex := xs[6 + 2 * i0]'hlt0; set ey := xs[7 + 2 * i0]'hlt1
        have hex_le : ex ≤ V_in := hxs_le _ hlt0
        have hey_le : ey ≤ V_in := hxs_le _ hlt1
        have hpos_len : (acc1 ++ dimSeg k).length = acc.length + 2 * N + 4 * k := by
          rw [List.length_append, hacc1_len, hdim_len k (by omega)]
        set pos := (acc1 ++ dimSeg k).length
        set c5x := encZScaleNat 5 ex; set c5y := encZScaleNat 5 ey
        set c5x1 := encZAddNat c5x 2; set c5x2 := encZAddNat c5x 4
        have hseg_succ : dimSeg (k + 1) = dimSeg k ++ [c5x1, c5y, c5x2, c5y] := by
          have h2 : decZ 2 = (1 : ℤ) := by decide
          have h4 : decZ 4 = (2 : ℤ) := by decide
          have h1 : c5x1 = encZ (5 * decZ ex + 1) := by dsimp only [c5x1, c5x]; rw [encZAddNat_eq_encZ, encZScaleNat_eq_encZ, decZ_encZ, h2]; rfl
          have h3 : c5x2 = encZ (5 * decZ ex + 2) := by dsimp only [c5x2, c5x]; rw [encZAddNat_eq_encZ, encZScaleNat_eq_encZ, decZ_encZ, h4]; rfl
          have hy : c5y = encZ (5 * decZ ey) := by dsimp only [c5y]; rw [encZScaleNat_eq_encZ]; rfl
          dsimp only [dimSeg]
          rw [List.take_succ_eq_append_getElem hk, List.flatMap_append, List.flatMap_append,
            List.flatMap_cons, List.flatMap_nil, List.append_nil]
          change _ ++ (((let p0 := G.sites[i0]?.getD (0, 0); [(5 * p0.1 + 1, 5 * p0.2), (5 * p0.1 + 2, 5 * p0.2)]).flatMap fun p => [encZ p.1, encZ p.2])) = _
          rw [hsites_get i0 hi0_ltN]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
            h1, h3, hy, ex, ey, List.getElem?_eq_getElem hlt0, List.getElem?_eq_getElem hlt1, Option.getD_some]
        have hk_out : basePr + 5 * k + 1 < outBase := by clear * - hk hM_le_E; omega
        have hi0_m : memRead st.mem (basePr + 5 * k + 1) = i0 := (hlt' _ hk_out).trans hpr.2.1
        have hex_m : memRead st.mem (6 + 2 * i0) = ex := (hlt' _ (by clear * - hlt0; omega)).trans (hxs_m _ hlt0)
        have hey_m : memRead st.mem (7 + 2 * i0) = ey := (hlt' _ (by clear * - hlt1; omega)).trans (hxs_m _ hlt1)
        obtain ⟨q1, hq1_eq, hq1_o, hq1_m, hq1_s, hq1_u⟩ := exists_setReg st 8 i0
        have hb1 := imp_assign_step (dst := 8) (e := .load (.add (.add (.reg 5) (.mul (.const 5) (.reg 6))) (.const 1))) (V := V) (M := M_mem) hq1_eq
          (by simp [RExpr.eval, hr5', hr6', hi0_m])
          (by simp only [RExpr.maxVal, RExpr.eval, hr5', hr6', hi0_m]; repeat' apply max_le
              all_goals (change _ ≤ V; clear * - hV houtBase_eq hk hM_le_E hlen hi0_ltN; omega))
        obtain ⟨q2, hq2_eq, hq2_o, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 9 ex
        have hb2 := imp_assign_step (dst := 9) (e := .load (.add (.const 6) (.mul (.const 2) (.reg 8)))) (V := V) (M := M_mem) hq2_eq
          (by simp [RExpr.eval, hq1_m, hq1_s, hex_m])
          (by simp only [RExpr.maxVal, RExpr.eval, hq1_m, hq1_s, hex_m]; repeat' apply max_le
              all_goals (clear * - hV houtBase_eq hlt0 hex_le; omega))
        have hb3 := encZScaleConstBImp_run (k := 5) (src := 9) (dst := 10) (s := q2) (V := V) (M := M_mem) hq2_s
          (by simp only [max_le_iff]; clear * - hV hex_le; omega)
        set q3 := q2.setReg 10 c5x
        have hq3_r8 : q3.regs 8 = i0 := by simp [q3, ImpState.setReg, hq2_u 8 (ne_of_beq_false rfl), hq1_s]
        have hq3_m : q3.mem = st.mem := by simp only [q3, ImpState.setReg]; exact hq2_m.trans hq1_m
        obtain ⟨q4, hq4_eq, hq4_o, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 9 ey
        have hb4 := imp_assign_step (dst := 9) (e := .load (.add (.const 7) (.mul (.const 2) (.reg 8)))) (V := V) (M := M_mem) hq4_eq
          (by simp [RExpr.eval, hq3_m, hq3_r8, hey_m])
          (by simp only [RExpr.maxVal, RExpr.eval, hq3_m, hq3_r8, hey_m]; repeat' apply max_le
              all_goals (clear * - hV houtBase_eq hlt1 hey_le; omega))
        have hb5 := encZScaleConstBImp_run (k := 5) (src := 9) (dst := 11) (s := q4) (V := V) (M := M_mem) hq4_s
          (by simp only [max_le_iff]; clear * - hV hey_le; omega)
        set q5 := q4.setReg 11 c5y
        have hc5x_le : c5x ≤ 5 * V_in + 1 := le_trans (encZScaleNat_le 5 ex) (by clear * - hex_le; omega)
        have hc5y_le : c5y ≤ 5 * V_in + 1 := le_trans (encZScaleNat_le 5 ey) (by clear * - hey_le; omega)
        have hc5x1_le : c5x1 ≤ 5 * V_in + 5 := le_trans (encZAddNat_le c5x 2) (by clear * - hc5x_le; omega)
        have hc5x2_le : c5x2 ≤ 5 * V_in + 7 := le_trans (encZAddNat_le c5x 4) (by clear * - hc5x_le; omega)
        obtain ⟨q6, hq6_eq, hq6_o, hq6_m, hq6_s, hq6_u⟩ := exists_setReg q5 9 2
        have hb6 := imp_assign_step (dst := 9) (e := .const 2) (V := V) (M := M_mem) hq6_eq rfl (by simp [RExpr.maxVal]; clear * - hV; omega)
        have hq6_r10 : q6.regs 10 = c5x := (hq6_u 10 (ne_of_beq_false rfl)).trans (by simp [q5, q3, ImpState.setReg, hq4_u 10 (ne_of_beq_false rfl)])
        have hb7 := encZAddBImp_run (aReg := 10) (bReg := 9) (dst := 12) (s := q6) (V := V) (M := M_mem) hq6_r10 hq6_s
          (by clear * - hc5x_le hV; omega)
        set q7 := q6.setReg 12 c5x1
        have hq7_r10 : q7.regs 10 = c5x := by simp [q7, ImpState.setReg, hq6_r10]
        have hq7_r11 : q7.regs 11 = c5y := by simp [q7, q5, ImpState.setReg, hq6_u 11 (ne_of_beq_false rfl)]
        have hq7_r13 : q7.regs 13 = outBase := by simp [q7, q5, q3, ImpState.setReg, hq6_u 13 (ne_of_beq_false rfl), hq4_u 13 (ne_of_beq_false rfl), hq2_u 13 (ne_of_beq_false rfl), hq1_u 13 (ne_of_beq_false rfl), hr13']
        have hq7_r14 : q7.regs 14 = pos := by simp [q7, q5, q3, ImpState.setReg, hq6_u 14 (ne_of_beq_false rfl), hq4_u 14 (ne_of_beq_false rfl), hq2_u 14 (ne_of_beq_false rfl), hq1_u 14 (ne_of_beq_false rfl), hr14']
        obtain ⟨q8, hq8_eq, hq8_o, hq8_r, hq8_ms, hq8_mu⟩ := exists_setMem' q7 (outBase + pos) c5x1
        have hb8 := imp_store_step (a := .add (.reg 13) (.reg 14)) (v := .reg 12) (V := V) (M := M_mem) hq8_eq
          (by simp [RExpr.eval, hq7_r13, hq7_r14]) (by simp [RExpr.eval, q7, ImpState.setReg])
          (by simp [RExpr.maxVal, RExpr.eval, hq7_r13, hq7_r14]; clear * - hV houtBase_eq hpos_len hk hM_le_E; omega)
          (by simp [RExpr.maxVal, q7, ImpState.setReg]; clear * - hc5x1_le hV; omega)
          (by clear * - hM houtBase_eq hpos_len hk hM_le_E; omega)
        obtain ⟨q9, hq9_eq, hq9_o, hq9_r, hq9_ms, hq9_mu⟩ := exists_setMem' q8 (outBase + (pos + 1)) c5y
        have hb9 := imp_store_step (a := .add (.reg 13) (.add (.reg 14) (.const 1))) (v := .reg 11) (V := V) (M := M_mem) hq9_eq
          (by simp [RExpr.eval, hq8_r, hq7_r13, hq7_r14]) (by simp [RExpr.eval, hq8_r, hq7_r11])
          (by simp only [RExpr.maxVal, RExpr.eval, hq8_r, hq7_r13, hq7_r14]; repeat' apply max_le
              all_goals (clear * - hV houtBase_eq hpos_len hk hM_le_E; omega))
          (by simp [RExpr.maxVal, hq8_r, hq7_r11]; clear * - hc5y_le hV; omega)
          (by clear * - hM houtBase_eq hpos_len hk hM_le_E; omega)
        obtain ⟨q10, hq10_eq, hq10_o, hq10_m, hq10_s, hq10_u⟩ := exists_setReg q9 9 4
        have hb10 := imp_assign_step (dst := 9) (e := .const 4) (V := V) (M := M_mem) hq10_eq rfl (by simp [RExpr.maxVal]; clear * - hV; omega)
        have hq10_r10 : q10.regs 10 = c5x := (hq10_u 10 (ne_of_beq_false rfl)).trans (by rw [hq9_r, hq8_r, hq7_r10])
        have hb11 := encZAddBImp_run (aReg := 10) (bReg := 9) (dst := 12) (s := q10) (V := V) (M := M_mem) hq10_r10 hq10_s
          (by clear * - hc5x_le hV; omega)
        set q11 := q10.setReg 12 c5x2
        have hq11_r11 : q11.regs 11 = c5y := by simp [q11, ImpState.setReg, hq10_u 11 (ne_of_beq_false rfl), hq9_r, hq8_r, hq7_r11]
        have hq11_r13 : q11.regs 13 = outBase := by simp [q11, ImpState.setReg, hq10_u 13 (ne_of_beq_false rfl), hq9_r, hq8_r, hq7_r13]
        have hq11_r14 : q11.regs 14 = pos := by simp [q11, ImpState.setReg, hq10_u 14 (ne_of_beq_false rfl), hq9_r, hq8_r, hq7_r14]
        obtain ⟨q12, hq12_eq, hq12_o, hq12_r, hq12_ms, hq12_mu⟩ := exists_setMem' q11 (outBase + (pos + 2)) c5x2
        have hb12 := imp_store_step (a := .add (.reg 13) (.add (.reg 14) (.const 2))) (v := .reg 12) (V := V) (M := M_mem) hq12_eq
          (by simp [RExpr.eval, hq11_r13, hq11_r14]) (by simp [RExpr.eval, q11, ImpState.setReg])
          (by simp only [RExpr.maxVal, RExpr.eval, hq11_r13, hq11_r14]; repeat' apply max_le
              all_goals (clear * - hV houtBase_eq hpos_len hk hM_le_E; omega))
          (by simp [RExpr.maxVal, q11, ImpState.setReg]; clear * - hc5x2_le hV; omega)
          (by clear * - hM houtBase_eq hpos_len hk hM_le_E; omega)
        obtain ⟨q13, hq13_eq, hq13_o, hq13_r, hq13_ms, hq13_mu⟩ := exists_setMem' q12 (outBase + (pos + 3)) c5y
        have hb13 := imp_store_step (a := .add (.reg 13) (.add (.reg 14) (.const 3))) (v := .reg 11) (V := V) (M := M_mem) hq13_eq
          (by simp [RExpr.eval, hq12_r, hq11_r13, hq11_r14]) (by simp [RExpr.eval, hq12_r, hq11_r11])
          (by simp only [RExpr.maxVal, RExpr.eval, hq12_r, hq11_r13, hq11_r14]; repeat' apply max_le
              all_goals (clear * - hV houtBase_eq hpos_len hk hM_le_E; omega))
          (by simp [RExpr.maxVal, hq12_r, hq11_r11]; clear * - hc5y_le hV; omega)
          (by clear * - hM houtBase_eq hpos_len hk hM_le_E; omega)
        obtain ⟨q14, hq14_eq, hq14_o, hq14_m, hq14_s, hq14_u⟩ := exists_setReg q13 14 (pos + 4)
        have hb14 := imp_assign_step (dst := 14) (e := .add (.reg 14) (.const 4)) (V := V) (M := M_mem) hq14_eq
          (by simp [RExpr.eval, hq13_r, hq12_r, hq11_r14])
          (by simp [RExpr.maxVal, RExpr.eval, hq13_r, hq12_r, hq11_r14]; clear * - hV houtBase_eq hpos_len hk hM_le_E; omega)
        have hq14_unt : ∀ r : Fin 16, r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → q14.regs r = st.regs r :=
          fun r h8 h9 h10 h11 h12 h14 => by
            rw [hq14_u r h14, hq13_r, hq12_r]; simp only [q11, ImpState.setReg, Function.update_of_ne h12]
            rw [hq10_u r h9, hq9_r, hq8_r]; simp only [q7, ImpState.setReg, Function.update_of_ne h12]
            rw [hq6_u r h9]; simp only [q5, ImpState.setReg, Function.update_of_ne h11]
            rw [hq4_u r h9]; simp only [q3, ImpState.setReg, Function.update_of_ne h10]
            rw [hq2_u r h9, hq1_u r h8]
        have hq14_mem_out : ∀ a, a ≠ outBase + pos → a ≠ outBase + (pos + 1) → a ≠ outBase + (pos + 2) → a ≠ outBase + (pos + 3) →
            memRead q14.mem a = memRead st.mem a := fun a ha0 ha1 ha2 ha3 => by
          rw [hq14_m, hq13_mu a ha3, hq12_mu a ha2]; simp only [q11, ImpState.setReg]
          rw [hq10_m, hq9_mu a ha1, hq8_mu a ha0]; simp only [q7, ImpState.setReg]
          rw [hq6_m]; simp only [q5, ImpState.setReg]; rw [hq4_m, hq3_m]
        have hrun_k : (bSeq [
          .assign 8 (.load (.add (.add (.reg 5) (.mul (.const 5) (.reg 6))) (.const 1))),
          .assign 9 (.load (.add (.const 6) (.mul (.const 2) (.reg 8)))), encZScaleConstBImp 5 9 10,
          .assign 9 (.load (.add (.const 7) (.mul (.const 2) (.reg 8)))), encZScaleConstBImp 5 9 11,
          .assign 9 (.const 2), encZAddBImp 10 9 12,
          .store (.add (.reg 13) (.reg 14)) (.reg 12),
          .store (.add (.reg 13) (.add (.reg 14) (.const 1))) (.reg 11),
          .assign 9 (.const 4), encZAddBImp 10 9 12,
          .store (.add (.reg 13) (.add (.reg 14) (.const 2))) (.reg 12),
          .store (.add (.reg 13) (.add (.reg 14) (.const 3))) (.reg 11),
          .assign 14 (.add (.reg 14) (.const 4))]).Run st q14 260 V M_mem :=
          (hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq (hb6.seq (hb7.seq
            (hb8.seq (hb9.seq (hb10.seq (hb11.seq (hb12.seq (hb13.seq (hb14.seq (BImp.Run.skip _ V M_mem))))))))))))))).mono
          (by simp only [RExpr.steps]; omega) le_rfl le_rfl
        refine ⟨q14, hrun_k,
          hq14_o.trans (hq13_o.trans (hq12_o.trans (hq10_o.trans (hq9_o.trans (hq8_o.trans (hq6_o.trans (hq4_o.trans (hq2_o.trans (hq1_o.trans ho))))))))),
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 6)]; exact (hq14_unt 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr0',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 6)]; exact (hq14_unt 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr2',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 6)]; exact (hq14_unt 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr3',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (4 : Fin 16) ≠ 6)]; exact (hq14_unt 4 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr4',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (5 : Fin 16) ≠ 6)]; exact (hq14_unt 5 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr5',
          by simp [ImpState.setReg],
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 6)]; exact (hq14_unt 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr13',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 6), hq14_s, hseg_succ, ← List.append_assoc, List.length_append, List.length_cons, List.length_nil, pos],
          fun a ha => (hq14_mem_out a (by clear * - ha; omega) (by clear * - ha; omega) (by clear * - ha; omega) (by clear * - ha; omega)).trans (hlt' a ha),
          fun j hj => by
            have hj' : j < ((acc1 ++ dimSeg k) ++ [c5x1, c5y, c5x2, c5y]).length := by simpa only [hseg_succ, List.append_assoc] using hj
            have hget_eq : (acc1 ++ dimSeg (k + 1))[j]'hj = ((acc1 ++ dimSeg k) ++ [c5x1, c5y, c5x2, c5y])[j]'hj' := by
              simp only [hseg_succ, List.append_assoc]
            rw [hget_eq]
            simp only [ImpState.setReg]
            by_cases hjp : j < pos
            · rw [List.getElem_append_left hjp]
              exact (hq14_mem_out _ (by clear * - hjp; omega) (by clear * - hjp; omega) (by clear * - hjp; omega) (by clear * - hjp; omega)).trans (hout' j hjp)
            · rw [List.getElem_append_right (by omega)]
              have hsub_lt : j - pos < 4 := by rw [List.length_append, List.length_cons, List.length_cons, List.length_cons, List.length_cons, List.length_nil] at hj'; clear * - hj' hjp; omega
              rcases (by clear * - hsub_lt hjp; omega : j = pos ∨ j = pos + 1 ∨ j = pos + 2 ∨ j = pos + 3) with rfl | rfl | rfl | rfl
              · simp only [pos, Nat.sub_self, List.getElem_cons_zero]
                rw [hq14_m, hq13_mu _ (by omega), hq12_mu _ (by omega)]
                simp only [q11, ImpState.setReg]; rw [hq10_m, hq9_mu _ (by omega), hq8_ms]
              · simp only [pos, show (acc1 ++ dimSeg k).length + 1 - (acc1 ++ dimSeg k).length = 1 by omega, List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hq14_m, hq13_mu _ (by omega), hq12_mu _ (by omega)]
                simp only [q11, ImpState.setReg]; rw [hq10_m, hq9_ms]
              · simp only [pos, show (acc1 ++ dimSeg k).length + 2 - (acc1 ++ dimSeg k).length = 2 by omega, List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hq14_m, hq13_mu _ (by omega), hq12_ms]
              · simp only [pos, show (acc1 ++ dimSeg k).length + 3 - (acc1 ++ dimSeg k).length = 3 by omega, List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hq14_m, hq13_ms]⟩)
  have hsites_full : origSeg N ++ dimSeg M = (forkStepStruct G).sites.flatMap fun p => [encZ p.1, encZ p.2] := by
    have hslen : G.sites.length = N := by rw [hsites_eq]; simp [N]
    dsimp only [origSeg, dimSeg, forkStepStruct]
    rw [List.take_of_length_le (by omega), List.take_of_length_le le_rfl, List.flatMap_append]
  have hacc_eq : acc1 ++ dimSeg M = acc ++ ((forkStepStruct G).sites.flatMap fun p => [encZ p.1, encZ p.2]) := by
    dsimp only [acc1]; rw [List.append_assoc, hsites_full]
  have hfull : forkSitesBImp.Run s s4 (120 * N + 280 * M + 60) V M_mem :=
    (hs1_run.seq (hp_r4.seq (hp_r5.seq (hs4_run.seq (BImp.Run.skip _ V M_mem))))).mono
      (by simp only [RExpr.steps]; omega) le_rfl le_rfl
  exact ⟨s4, hfull, hs4_o, hs4_r0, hs4_r2, hs4_r3, by rw [hs4_r13, houtBase_eq], by rw [hs4_r14, hacc_eq],
    fun a ha => hs4_lt a (by rw [houtBase_eq]; exact ha),
    fun j hj => by rw [hs4_r13]; simpa only [hacc_eq] using hs4_out j (by rwa [hacc_eq])⟩

/-- `BImp` Phase 6 of `forkStepBImp`: emits `keepEdges'` (scaled by 4) and `forkEdges'` (5 edges per pair). -/
def forkEdgesBImp : BImp :=
  bSeq [
    .assign 4 (.load (.add (.reg 0) (.const 1))),
    .assign 5 (.load (.add (.reg 0) (.const 7))),
    .forLoop 6 7 (.reg 4) (bSeq [
      .assign 8 (.add (.reg 5) (.mul (.const 3) (.reg 6))),
      .store (.add (.reg 13) (.reg 14)) (.load (.reg 8)),
      .store (.add (.reg 13) (.add (.reg 14) (.const 1))) (.load (.add (.reg 8) (.const 1))),
      .assign 9 (.load (.add (.reg 8) (.const 2))),
      encZScaleConstBImp 4 9 10,
      .store (.add (.reg 13) (.add (.reg 14) (.const 2))) (.reg 10),
      .assign 14 (.add (.reg 14) (.const 3))
    ]),
    .assign 4 (.load (.add (.reg 0) (.const 2))),
    .assign 5 (.load (.add (.reg 0) (.const 8))),
    .forLoop 6 7 (.reg 4) (bSeq [
      .assign 8 (.add (.reg 5) (.mul (.const 5) (.reg 6))),
      .assign 9 (.load (.add (.reg 8) (.const 2))),
      .assign 10 (.load (.add (.reg 8) (.const 4))),
      encZMulBImp 9 10 11 12,
      encZScaleConstBImp 4 11 12,
      .store (.add (.reg 13) (.reg 14)) (.load (.add (.reg 8) (.const 1))),
      .store (.add (.reg 13) (.add (.reg 14) (.const 1))) (.load (.add (.reg 8) (.const 3))),
      .store (.add (.reg 13) (.add (.reg 14) (.const 2))) (.reg 12),
      .assign 15 (.load (.add (.reg 0) (.const 4))),
      encZScaleBImp 15 9 11,
      .store (.add (.reg 13) (.add (.reg 14) (.const 3))) (.load (.add (.reg 8) (.const 1))),
      .store (.add (.reg 13) (.add (.reg 14) (.const 4))) (.add (.reg 2) (.mul (.const 2) (.reg 6))),
      .store (.add (.reg 13) (.add (.reg 14) (.const 5))) (.reg 11),
      encZScaleBImp 15 10 11,
      .store (.add (.reg 13) (.add (.reg 14) (.const 6))) (.load (.add (.reg 8) (.const 3))),
      .store (.add (.reg 13) (.add (.reg 14) (.const 7))) (.add (.reg 2) (.mul (.const 2) (.reg 6))),
      .store (.add (.reg 13) (.add (.reg 14) (.const 8))) (.reg 11),
      .store (.add (.reg 13) (.add (.reg 14) (.const 9))) (.load (.reg 8)),
      .store (.add (.reg 13) (.add (.reg 14) (.const 10))) (.add (.add (.reg 2) (.mul (.const 2) (.reg 6))) (.const 1)),
      .store (.add (.reg 13) (.add (.reg 14) (.const 11))) (.mul (.const 2) (.reg 15)),
      .store (.add (.reg 13) (.add (.reg 14) (.const 12))) (.add (.reg 2) (.mul (.const 2) (.reg 6))),
      .store (.add (.reg 13) (.add (.reg 14) (.const 13))) (.add (.add (.reg 2) (.mul (.const 2) (.reg 6))) (.const 1)),
      .store (.add (.reg 13) (.add (.reg 14) (.const 14))) (.mul (.const 2) (.load (.add (.reg 0) (.const 5)))),
      .assign 14 (.add (.reg 14) (.const 15))
    ])
  ]

lemma forkEdgesBImp_ok : forkEdgesBImp.ok = true := by
  simp [forkEdgesBImp, encZScaleConstBImp, encZMulBImp, encZScaleBImp, bSeq, BImp.ok, BImp.writesReg, RExpr.depth]

set_option maxHeartbeats 1200000 in
lemma forkEdgesBImp_run {xs : List ℕ} {G : StarGridInt} {s : ImpState}
    {pend : ℕ → Option (ℕ × ℤ)} {acc : List ℕ} {V_in V M_mem : ℕ}
    (hdec : natListToStarGridInt? xs = some G)
    (hr0 : s.regs 0 = xs.length) (hr2 : s.regs 2 = G.N) (hr3 : s.regs 3 = G.edges.length)
    (hr13 : s.regs 13 = xs.length + 10 + 3 * G.nHub + 8 * G.edges.length)
    (hr14 : s.regs 14 = acc.length)
    (hmem0 : let (keep, pairs) := forkPairScan G.nHub G.edges
             forkScanMemInv xs G V_in s pend keep pairs)
    (hm_4s0 : let pairs := (forkPairScan G.nHub G.edges).2
              memRead s.mem (xs.length + 4) = 4 * dimerS0 pairs.length (dimerW G.constShift G.edges))
    (hm_2s02 : let pairs := (forkPairScan G.nHub G.edges).2
               let s0 := dimerS0 pairs.length (dimerW G.constShift G.edges)
               memRead s.mem (xs.length + 5) = 2 * s0 * s0)
    (hacc : ∀ j (hj : j < acc.length), memRead s.mem (s.regs 13 + j) = acc[j]'hj)
    (hV : let pairs := (forkPairScan G.nHub G.edges).2
          let s0 := dimerS0 pairs.length (dimerW G.constShift G.edges)
          20 * V_in * V_in + 20 * s0 * V_in + 20 * s0 * s0 +
            20 * (xs.length + 10 + 3 * G.nHub + 8 * G.edges.length + acc.length + 18 * G.edges.length) + 100 ≤ V)
    (hM : xs.length + 10 + 3 * G.nHub + 8 * G.edges.length + acc.length + 18 * G.edges.length + 20 ≤ M_mem) :
    let (keep, pairs) := forkPairScan G.nHub G.edges
    let edgesSeg := (forkStepStruct G).edges.flatMap fun e => [e.1, e.2.1, encZ e.2.2]
    ∃ s', forkEdgesBImp.Run s s' (90 * keep.length + 420 * pairs.length + 60) V M_mem ∧
      s'.out = s.out ∧
      s'.regs 13 = xs.length + 10 + 3 * G.nHub + 8 * G.edges.length ∧
      s'.regs 14 = (acc ++ edgesSeg).length ∧
      (∀ j (hj : j < (acc ++ edgesSeg).length), memRead s'.mem (s'.regs 13 + j) = (acc ++ edgesSeg)[j]'hj) := by
  set keep := (forkPairScan G.nHub G.edges).1
  set pairs := (forkPairScan G.nHub G.edges).2
  set L0 := xs.length; set N := G.N; set E := G.edges.length; set nHub := G.nHub
  set Klen := keep.length; set M := pairs.length
  set baseP := L0 + 10; set baseK := baseP + 3 * nHub; set basePr := baseK + 3 * E; set outBase := basePr + 5 * E
  set s0 := dimerS0 M (dimerW G.constShift G.edges)
  have houtBase_eq : outBase = L0 + 10 + 3 * nHub + 8 * E := by clear * -; dsimp only [outBase, basePr, baseK, baseP]; omega
  obtain ⟨_, hlen, _, _, _, _, _, _, _, _, _, _⟩ := natListToStarGridInt?_eq_some hdec
  have hKM_le : Klen + 2 * M = E := by
    have h1 := (forkPairScan_spec nHub G.edges).1.length_eq
    have hfm : ∀ l : List (ℕ × ℕ × ℤ × ℕ × ℤ), (l.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)]).length = 2 * l.length := fun l => by
      induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    rw [List.length_append, hfm] at h1; exact h1
  have hmem0' := hmem0
  dsimp only [forkScanMemInv] at hmem0'
  have hm_kl : memRead s.mem (L0 + 1) = Klen := hmem0'.2.2.1
  have hm_pl : memRead s.mem (L0 + 2) = M := hmem0'.2.2.2.1
  have hm_bk : memRead s.mem (L0 + 7) = baseK := hmem0'.2.2.2.2.2.1
  have hm_bpr : memRead s.mem (L0 + 8) = basePr := hmem0'.2.2.2.2.2.2.1
  have hm_keep : ∀ i (hi : i < Klen), let e := keep[i]'hi
      memRead s.mem (baseK + 3 * i) = e.1 ∧ memRead s.mem (baseK + 3 * i + 1) = e.2.1 ∧
      decZ (memRead s.mem (baseK + 3 * i + 2)) = e.2.2 ∧
      memRead s.mem (baseK + 3 * i) ≤ V_in ∧ memRead s.mem (baseK + 3 * i + 1) ≤ V_in ∧ memRead s.mem (baseK + 3 * i + 2) ≤ V_in := hmem0'.2.2.2.2.2.2.2.2.1
  have hm_pairs : ∀ j (hj : j < M), let pr := pairs[j]'hj
      memRead s.mem (basePr + 5 * j) = pr.1 ∧ memRead s.mem (basePr + 5 * j + 1) = pr.2.1 ∧
      decZ (memRead s.mem (basePr + 5 * j + 2)) = pr.2.2.1 ∧ memRead s.mem (basePr + 5 * j + 3) = pr.2.2.2.1 ∧
      decZ (memRead s.mem (basePr + 5 * j + 4)) = pr.2.2.2.2 ∧
      memRead s.mem (basePr + 5 * j) ≤ V_in ∧ memRead s.mem (basePr + 5 * j + 1) ≤ V_in ∧ memRead s.mem (basePr + 5 * j + 2) ≤ V_in ∧
      memRead s.mem (basePr + 5 * j + 3) ≤ V_in ∧ memRead s.mem (basePr + 5 * j + 4) ≤ V_in := hmem0'.2.2.2.2.2.2.2.2.2
  have hs0_ge400 : 400 ≤ s0 := (dimerS0_ge_bound M (dimerW G.constShift G.edges)).2.1
  have hs0_def : dimerS0 pairs.length (dimerW G.constShift G.edges) = s0 := rfl
  have hV_mul : 20 * V_in * V_in + 20 * s0 * V_in + 20 * s0 * s0 ≤ V := by
    dsimp only at hV; rw [hs0_def] at hV; clear * - hV; omega
  have hV_lin : 20 * V_in + 20 * s0 + 20 * (outBase + acc.length + 18 * E) + 100 ≤ V := by
    have h1 : V_in ≤ V_in * V_in := by cases V_in with | zero => simp | succ n => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
    have h2 : s0 ≤ s0 * s0 := Nat.le_mul_of_pos_right s0 (by clear * - hs0_ge400; omega)
    dsimp only at hV; rw [hs0_def] at hV
    have hV' : 20 * V_in * V_in + 20 * s0 * V_in + 20 * s0 * s0 + 20 * (outBase + acc.length + 18 * E) + 100 ≤ V := by
      rw [houtBase_eq]; exact hV
    have h1' : 20 * V_in ≤ 20 * V_in * V_in := by nlinarith
    have h2' : 20 * s0 ≤ 20 * s0 * s0 := by nlinarith
    clear * - h1' h2' hV'; omega
  -- Setup Loop 1
  obtain ⟨s1, hs1_eq, hs1_o, hs1_m, hs1_s, hs1_u⟩ := exists_setReg s 4 Klen
  have hp1 := imp_assign_step (dst := 4) (e := .load (.add (.reg 0) (.const 1))) (V := V) (M := M_mem) hs1_eq
    (by simp [RExpr.eval, hr0, hm_kl])
    (by simp only [RExpr.maxVal, RExpr.eval, hr0, hm_kl]; repeat' apply max_le
        all_goals (clear * - hV_lin hKM_le; omega))
  obtain ⟨s2, hs2_eq, hs2_o, hs2_m, hs2_s, hs2_u⟩ := exists_setReg s1 5 baseK
  have hp2 := imp_assign_step (dst := 5) (e := .load (.add (.reg 0) (.const 7))) (V := V) (M := M_mem) hs2_eq
    (by simp [RExpr.eval, hs1_m, hs1_u 0 (ne_of_beq_false rfl), hr0, hm_bk])
    (by simp only [RExpr.maxVal, RExpr.eval, hs1_m, hs1_u 0 (ne_of_beq_false rfl), hr0, hm_bk]; repeat' apply max_le
        all_goals (clear * - hV_lin; omega))
  -- Loop 1: keepEdges'
  let keepSeg (k : ℕ) : List ℕ :=
    ((keep.take k).map fun e => (e.1, e.2.1, 4 * e.2.2)).flatMap fun e => [e.1, e.2.1, encZ e.2.2]
  have hkeep_len : ∀ k ≤ Klen, (keepSeg k).length = 3 * k := fun k hk => by
    have h3 : ∀ l : List (ℕ × ℕ × ℤ), (l.flatMap fun e => [e.1, e.2.1, encZ e.2.2]).length = 3 * l.length := fun l => by
      induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    dsimp only [keepSeg]; rw [h3, List.length_map, List.length_take, Nat.min_eq_left hk]
  let Inv1 (k : ℕ) (st : ImpState) : Prop :=
    st.out = s.out ∧ st.regs 0 = L0 ∧ st.regs 2 = N ∧ st.regs 3 = E ∧ st.regs 4 = Klen ∧ st.regs 5 = baseK ∧
    st.regs 6 = k ∧ st.regs 13 = outBase ∧ st.regs 14 = (acc ++ keepSeg k).length ∧
    (∀ a < outBase, memRead st.mem a = memRead s.mem a) ∧
    (∀ j (hj : j < (acc ++ keepSeg k).length), memRead st.mem (outBase + j) = (acc ++ keepSeg k)[j]'hj)
  have hs2_r4 : s2.regs 4 = Klen := (hs2_u 4 (ne_of_beq_false rfl)).trans hs1_s
  have hs2_m' : s2.mem = s.mem := hs2_m.trans hs1_m
  obtain ⟨s3, ⟨hs3_o, hs3_r0, hs3_r2, hs3_r3, _, _, _, hs3_r13, hs3_r14, hs3_lt, hs3_out⟩, hs3_run⟩ :=
    BImp.Run.forLoop (i := 6) (limReg := 7) (lim := .reg 4)
      (body := bSeq [
        .assign 8 (.add (.reg 5) (.mul (.const 3) (.reg 6))),
        .store (.add (.reg 13) (.reg 14)) (.load (.reg 8)),
        .store (.add (.reg 13) (.add (.reg 14) (.const 1))) (.load (.add (.reg 8) (.const 1))),
        .assign 9 (.load (.add (.reg 8) (.const 2))),
        encZScaleConstBImp 4 9 10,
        .store (.add (.reg 13) (.add (.reg 14) (.const 2))) (.reg 10),
        .assign 14 (.add (.reg 14) (.const 3))])
      (s := s2) (N := Klen) (K := 75) (V := V) (M := M_mem) Inv1
      (by simp [RExpr.eval, hs2_r4]) (by simp [RExpr.maxVal, hs2_r4]; clear * - hV_lin hKM_le; omega) (by clear * - hV_lin hKM_le; omega)
      (by refine ⟨hs2_o.trans hs1_o,
            by simp [ImpState.setReg, hs2_u 0 (ne_of_beq_false rfl), hs1_u 0 (ne_of_beq_false rfl), hr0],
            by simp [ImpState.setReg, hs2_u 2 (ne_of_beq_false rfl), hs1_u 2 (ne_of_beq_false rfl), hr2],
            by simp [ImpState.setReg, hs2_u 3 (ne_of_beq_false rfl), hs1_u 3 (ne_of_beq_false rfl), hr3],
            by simp [ImpState.setReg, hs2_r4], by simp [ImpState.setReg, hs2_s], by simp [ImpState.setReg],
            by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 6), Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 7), hs2_u 13 (ne_of_beq_false rfl), hs1_u 13 (ne_of_beq_false rfl), hr13, houtBase_eq]; rfl,
            by simp [ImpState.setReg, hs2_u 14 (ne_of_beq_false rfl), hs1_u 14 (ne_of_beq_false rfl), hr14, keepSeg],
            fun a _ => by simp only [ImpState.setReg]; rw [hs2_m'],
            fun j hj => by
              simp only [ImpState.setReg, keepSeg, List.take_zero, List.map_nil, List.flatMap_nil, List.append_nil] at hj ⊢
              rw [hs2_m', houtBase_eq, ← hr13]; exact hacc j hj⟩)
      (fun i hi st ⟨ho, hr0', hr2', hr3', hr4', hr5', hr6', hr13', hr14', hlt', hout'⟩ => by
        have hki := hm_keep i hi
        set e := keep[i]'hi
        set ew := memRead s.mem (baseK + 3 * i + 2)
        have hiE : i < E := by clear * - hi hKM_le; omega
        have hm0 : memRead st.mem (baseK + 3 * i) = e.1 := (hlt' _ (by clear * - hiE; omega)).trans hki.1
        have hm1 : memRead st.mem (baseK + 3 * i + 1) = e.2.1 := (hlt' _ (by clear * - hiE; omega)).trans hki.2.1
        have hm2 : memRead st.mem (baseK + 3 * i + 2) = ew := hlt' _ (by clear * - hiE; omega)
        have hu_le : e.1 ≤ V_in := by rw [← hki.1]; exact hki.2.2.2.1
        have hv_le : e.2.1 ≤ V_in := by rw [← hki.2.1]; exact hki.2.2.2.2.1
        have hew_le : ew ≤ V_in := hki.2.2.2.2.2
        have hpos_len : (acc ++ keepSeg i).length = acc.length + 3 * i := by rw [List.length_append, hkeep_len i (by omega)]
        set pos := (acc ++ keepSeg i).length
        set w4 := encZScaleNat 4 ew
        have hseg_succ : keepSeg (i + 1) = keepSeg i ++ [e.1, e.2.1, w4] := by
          have hw4 : w4 = encZ (4 * e.2.2) := by dsimp only [w4, ew]; rw [encZScaleNat_eq_encZ, hki.2.2.1]; rfl
          dsimp only [keepSeg]
          rw [List.take_succ_eq_append_getElem hi, List.map_append, List.flatMap_append,
            List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, hw4]
        obtain ⟨q1, hq1_eq, hq1_o, hq1_m, hq1_s, hq1_u⟩ := exists_setReg st 8 (baseK + 3 * i)
        have ha1 := imp_assign_step (dst := 8) (e := .add (.reg 5) (.mul (.const 3) (.reg 6))) (V := V) (M := M_mem) hq1_eq
          (by simp [RExpr.eval, hr5', hr6'])
          (by simp only [RExpr.maxVal, RExpr.eval, hr5', hr6']; repeat' apply max_le
              all_goals (clear * - hV_lin hiE; omega))
        have hq1_r13 : q1.regs 13 = outBase := (hq1_u 13 (ne_of_beq_false rfl)).trans hr13'
        have hq1_r14 : q1.regs 14 = pos := (hq1_u 14 (ne_of_beq_false rfl)).trans hr14'
        obtain ⟨q2, hq2_eq, hq2_o, hq2_r, hq2_ms, hq2_mu⟩ := exists_setMem' q1 (outBase + pos) e.1
        have ha2 := imp_store_step (a := .add (.reg 13) (.reg 14)) (v := .load (.reg 8)) (V := V) (M := M_mem) hq2_eq
          (by simp [RExpr.eval, hq1_r13, hq1_r14]) (by simp [RExpr.eval, hq1_m, hq1_s, hm0])
          (by simp [RExpr.maxVal, RExpr.eval, hq1_r13, hq1_r14]; clear * - hV_lin hpos_len hiE; omega)
          (by simp only [RExpr.maxVal, RExpr.eval, hq1_m, hq1_s, hm0]; apply max_le <;> (clear * - hV_lin hiE hu_le; omega))
          (by clear * - hM houtBase_eq hpos_len hiE; omega)
        have hq2_m1 : memRead q2.mem (baseK + 3 * i + 1) = e.2.1 := (hq2_mu _ (by clear * - hiE; omega)).trans (by rw [hq1_m, hm1])
        obtain ⟨q3, hq3_eq, hq3_o, hq3_r, hq3_ms, hq3_mu⟩ := exists_setMem' q2 (outBase + (pos + 1)) e.2.1
        have ha3 := imp_store_step (a := .add (.reg 13) (.add (.reg 14) (.const 1))) (v := .load (.add (.reg 8) (.const 1))) (V := V) (M := M_mem) hq3_eq
          (by simp [RExpr.eval, hq2_r, hq1_r13, hq1_r14]) (by simp [RExpr.eval, hq2_r, hq1_s, hq2_m1])
          (by simp only [RExpr.maxVal, RExpr.eval, hq2_r, hq1_r13, hq1_r14]; repeat' apply max_le
              all_goals (clear * - hV_lin hpos_len hiE; omega))
          (by simp only [RExpr.maxVal, RExpr.eval, hq2_r, hq1_s, hq2_m1]; repeat' apply max_le
              all_goals (clear * - hV_lin hiE hv_le; omega))
          (by clear * - hM houtBase_eq hpos_len hiE; omega)
        have hq3_m2 : memRead q3.mem (baseK + 3 * i + 2) = ew := (hq3_mu _ (by clear * - hiE; omega)).trans ((hq2_mu _ (by clear * - hiE; omega)).trans (by rw [hq1_m, hm2]))
        obtain ⟨q4, hq4_eq, hq4_o, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 9 ew
        have ha4 := imp_assign_step (dst := 9) (e := .load (.add (.reg 8) (.const 2))) (V := V) (M := M_mem) hq4_eq
          (by simp [RExpr.eval, hq3_r, hq2_r, hq1_s, hq3_m2])
          (by simp only [RExpr.maxVal, RExpr.eval, hq3_r, hq2_r, hq1_s, hq3_m2]; repeat' apply max_le
              all_goals (clear * - hV_lin hiE hew_le; omega))
        have ha5 := encZScaleConstBImp_run (k := 4) (src := 9) (dst := 10) (s := q4) (V := V) (M := M_mem) hq4_s
          (by simp only [max_le_iff]; clear * - hV_lin hew_le; omega)
        set q5 := q4.setReg 10 w4
        have hq5_r13 : q5.regs 13 = outBase := by simp [q5, ImpState.setReg, hq4_u 13 (ne_of_beq_false rfl), hq3_r, hq2_r, hq1_r13]
        have hq5_r14 : q5.regs 14 = pos := by simp [q5, ImpState.setReg, hq4_u 14 (ne_of_beq_false rfl), hq3_r, hq2_r, hq1_r14]
        obtain ⟨q6, hq6_eq, hq6_o, hq6_r, hq6_ms, hq6_mu⟩ := exists_setMem' q5 (outBase + (pos + 2)) w4
        have ha6 := imp_store_step (a := .add (.reg 13) (.add (.reg 14) (.const 2))) (v := .reg 10) (V := V) (M := M_mem) hq6_eq
          (by simp [RExpr.eval, hq5_r13, hq5_r14]) (by simp [RExpr.eval, q5, ImpState.setReg])
          (by simp only [RExpr.maxVal, RExpr.eval, hq5_r13, hq5_r14]; repeat' apply max_le
              all_goals (clear * - hV_lin hpos_len hiE; omega))
          (by simp [RExpr.maxVal, q5, ImpState.setReg]; have := encZScaleNat_le 4 ew; clear * - this hV_lin hew_le; omega)
          (by clear * - hM houtBase_eq hpos_len hiE; omega)
        obtain ⟨q7, hq7_eq, hq7_o, hq7_m, hq7_s, hq7_u⟩ := exists_setReg q6 14 (pos + 3)
        have ha7 := imp_assign_step (dst := 14) (e := .add (.reg 14) (.const 3)) (V := V) (M := M_mem) hq7_eq
          (by simp [RExpr.eval, hq6_r, hq5_r14])
          (by simp [RExpr.maxVal, RExpr.eval, hq6_r, hq5_r14]; clear * - hV_lin hpos_len hiE; omega)
        have hq7_unt : ∀ r : Fin 16, r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 14 → q7.regs r = st.regs r := fun r h8 h9 h10 h14 => by
          rw [hq7_u r h14, hq6_r]; simp only [q5, ImpState.setReg, Function.update_of_ne h10]
          rw [hq4_u r h9, hq3_r, hq2_r, hq1_u r h8]
        have hq7_mem_out : ∀ a, a ≠ outBase + pos → a ≠ outBase + (pos + 1) → a ≠ outBase + (pos + 2) →
            memRead q7.mem a = memRead st.mem a := fun a h0 h1 h2 => by
          rw [hq7_m, hq6_mu a h2]; simp only [q5, ImpState.setReg]; rw [hq4_m, hq3_mu a h1, hq2_mu a h0, hq1_m]
        refine ⟨q7, (ha1.seq (ha2.seq (ha3.seq (ha4.seq (ha5.seq (ha6.seq (ha7.seq (BImp.Run.skip _ V M_mem)))))))).mono (by simp only [RExpr.steps]; omega) le_rfl le_rfl,
          hq7_o.trans (hq6_o.trans (hq4_o.trans (hq3_o.trans (hq2_o.trans (hq1_o.trans ho))))),
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 6)]; exact (hq7_unt 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr0',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 6)]; exact (hq7_unt 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr2',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 6)]; exact (hq7_unt 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr3',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (4 : Fin 16) ≠ 6)]; exact (hq7_unt 4 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr4',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (5 : Fin 16) ≠ 6)]; exact (hq7_unt 5 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr5',
          by simp [ImpState.setReg],
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 6)]; exact (hq7_unt 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr13',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 6), hq7_s, pos, hseg_succ, ← List.append_assoc, List.length_append, List.length_cons, List.length_nil],
          fun a ha => (hq7_mem_out a (by clear * - ha; omega) (by clear * - ha; omega) (by clear * - ha; omega)).trans (hlt' a ha),
          fun j hj => by
            have hj' : j < ((acc ++ keepSeg i) ++ [e.1, e.2.1, w4]).length := by simpa only [hseg_succ, List.append_assoc] using hj
            have hget_eq : (acc ++ keepSeg (i + 1))[j]'hj = ((acc ++ keepSeg i) ++ [e.1, e.2.1, w4])[j]'hj' := by simp only [hseg_succ, List.append_assoc]
            rw [hget_eq]
            by_cases hjp : j < pos
            · rw [List.getElem_append_left hjp]
              exact (hq7_mem_out _ (by clear * - hjp; omega) (by clear * - hjp; omega) (by clear * - hjp; omega)).trans (hout' j hjp)
            · rw [List.getElem_append_right (by omega)]
              have hsub_lt : j - pos < 3 := by rw [List.length_append, List.length_cons, List.length_cons, List.length_cons, List.length_nil] at hj'; clear * - hj' hjp; omega
              simp only [ImpState.setReg]
              rcases (by clear * - hsub_lt hjp; omega : j = pos ∨ j = pos + 1 ∨ j = pos + 2) with rfl | rfl | rfl
              · simp only [pos, Nat.sub_self, List.getElem_cons_zero]
                rw [hq7_m, hq6_mu _ (by omega)]
                simp only [q5, ImpState.setReg]; rw [hq4_m, hq3_mu _ (by omega), hq2_ms]
              · simp only [pos, show (acc ++ keepSeg i).length + 1 - (acc ++ keepSeg i).length = 1 by omega, List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hq7_m, hq6_mu _ (by omega)]
                simp only [q5, ImpState.setReg]; rw [hq4_m, hq3_ms]
              · simp only [pos, show (acc ++ keepSeg i).length + 2 - (acc ++ keepSeg i).length = 2 by omega, List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hq7_m, hq6_ms]⟩)
  -- Setup Loop 2
  obtain ⟨s4, hs4_eq, hs4_o, hs4_m, hs4_s, hs4_u⟩ := exists_setReg s3 4 M
  have hp3 := imp_assign_step (dst := 4) (e := .load (.add (.reg 0) (.const 2))) (V := V) (M := M_mem) hs4_eq
    (by simp [RExpr.eval, hs3_r0, hs3_lt (L0 + 2) (by clear * -; omega), hm_pl])
    (by simp only [RExpr.maxVal, RExpr.eval, hs3_r0, hs3_lt (L0 + 2) (by clear * -; omega), hm_pl]; repeat' apply max_le
        all_goals (clear * - hV_lin hKM_le; omega))
  obtain ⟨s5, hs5_eq, hs5_o, hs5_m, hs5_s, hs5_u⟩ := exists_setReg s4 5 basePr
  have hp4 := imp_assign_step (dst := 5) (e := .load (.add (.reg 0) (.const 8))) (V := V) (M := M_mem) hs5_eq
    (by simp [RExpr.eval, hs4_m, hs4_u 0 (ne_of_beq_false rfl), hs3_r0, hs3_lt (L0 + 8) (by clear * -; omega), hm_bpr])
    (by simp only [RExpr.maxVal, RExpr.eval, hs4_m, hs4_u 0 (ne_of_beq_false rfl), hs3_r0, hs3_lt (L0 + 8) (by clear * -; omega), hm_bpr]; repeat' apply max_le
        all_goals (clear * - hV_lin; omega))
  -- Loop 2: forkEdges'
  let acc1 := acc ++ keepSeg Klen
  let forkEdgeBlock (k : ℕ) : List ℕ :=
    let pr := pairs[k]?.getD (0, 0, 0, 0, 0)
    [pr.2.1, pr.2.2.2.1, encZ (4 * pr.2.2.1 * pr.2.2.2.2),
     pr.2.1, N + 2 * k, encZ (((4 * s0 : ℕ) : ℤ) * pr.2.2.1),
     pr.2.2.2.1, N + 2 * k, encZ (((4 * s0 : ℕ) : ℤ) * pr.2.2.2.2),
     pr.1, N + 2 * k + 1, encZ ((4 * s0 : ℕ) : ℤ),
     N + 2 * k, N + 2 * k + 1, encZ ((2 * s0 * s0 : ℕ) : ℤ)]
  let forkSeg (k : ℕ) : List ℕ := (List.range k).flatMap forkEdgeBlock
  have hfork_len : ∀ k, (forkSeg k).length = 15 * k := fun k => by
    have h15 : ∀ l : List ℕ, (l.flatMap forkEdgeBlock).length = 15 * l.length := fun l => by
      induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, forkEdgeBlock, ih]; omega
    dsimp only [forkSeg]; rw [h15, List.length_range]
  have hacc1_len : acc1.length = acc.length + 3 * Klen := by dsimp only [acc1]; rw [List.length_append, hkeep_len Klen le_rfl]
  let Inv2 (k : ℕ) (st : ImpState) : Prop :=
    st.out = s.out ∧ st.regs 0 = L0 ∧ st.regs 2 = N ∧ st.regs 3 = E ∧ st.regs 4 = M ∧ st.regs 5 = basePr ∧
    st.regs 6 = k ∧ st.regs 13 = outBase ∧ st.regs 14 = (acc1 ++ forkSeg k).length ∧
    (∀ a < outBase, memRead st.mem a = memRead s.mem a) ∧
    (∀ j (hj : j < (acc1 ++ forkSeg k).length), memRead st.mem (outBase + j) = (acc1 ++ forkSeg k)[j]'hj)
  have hs5_r4 : s5.regs 4 = M := (hs5_u 4 (ne_of_beq_false rfl)).trans hs4_s
  have hs5_m' : s5.mem = s3.mem := hs5_m.trans hs4_m
  obtain ⟨s6, ⟨hs6_o, _, _, _, _, _, _, hs6_r13, hs6_r14, _, hs6_out⟩, hs6_run⟩ :=
    BImp.Run.forLoop (i := 6) (limReg := 7) (lim := .reg 4)
      (body := bSeq [
        .assign 8 (.add (.reg 5) (.mul (.const 5) (.reg 6))),
        .assign 9 (.load (.add (.reg 8) (.const 2))),
        .assign 10 (.load (.add (.reg 8) (.const 4))),
        encZMulBImp 9 10 11 12,
        encZScaleConstBImp 4 11 12,
        .store (.add (.reg 13) (.reg 14)) (.load (.add (.reg 8) (.const 1))),
        .store (.add (.reg 13) (.add (.reg 14) (.const 1))) (.load (.add (.reg 8) (.const 3))),
        .store (.add (.reg 13) (.add (.reg 14) (.const 2))) (.reg 12),
        .assign 15 (.load (.add (.reg 0) (.const 4))),
        encZScaleBImp 15 9 11,
        .store (.add (.reg 13) (.add (.reg 14) (.const 3))) (.load (.add (.reg 8) (.const 1))),
        .store (.add (.reg 13) (.add (.reg 14) (.const 4))) (.add (.reg 2) (.mul (.const 2) (.reg 6))),
        .store (.add (.reg 13) (.add (.reg 14) (.const 5))) (.reg 11),
        encZScaleBImp 15 10 11,
        .store (.add (.reg 13) (.add (.reg 14) (.const 6))) (.load (.add (.reg 8) (.const 3))),
        .store (.add (.reg 13) (.add (.reg 14) (.const 7))) (.add (.reg 2) (.mul (.const 2) (.reg 6))),
        .store (.add (.reg 13) (.add (.reg 14) (.const 8))) (.reg 11),
        .store (.add (.reg 13) (.add (.reg 14) (.const 9))) (.load (.reg 8)),
        .store (.add (.reg 13) (.add (.reg 14) (.const 10))) (.add (.add (.reg 2) (.mul (.const 2) (.reg 6))) (.const 1)),
        .store (.add (.reg 13) (.add (.reg 14) (.const 11))) (.mul (.const 2) (.reg 15)),
        .store (.add (.reg 13) (.add (.reg 14) (.const 12))) (.add (.reg 2) (.mul (.const 2) (.reg 6))),
        .store (.add (.reg 13) (.add (.reg 14) (.const 13))) (.add (.add (.reg 2) (.mul (.const 2) (.reg 6))) (.const 1)),
        .store (.add (.reg 13) (.add (.reg 14) (.const 14))) (.mul (.const 2) (.load (.add (.reg 0) (.const 5)))),
        .assign 14 (.add (.reg 14) (.const 15))])
      (s := s5) (N := M) (K := 400) (V := V) (M := M_mem) Inv2
      (by simp [RExpr.eval, hs5_r4]) (by simp [RExpr.maxVal, hs5_r4]; clear * - hV_lin hKM_le; omega) (by clear * - hV_lin hKM_le; omega)
      (by refine ⟨hs5_o.trans (hs4_o.trans hs3_o),
            by simp [ImpState.setReg, hs5_u 0 (ne_of_beq_false rfl), hs4_u 0 (ne_of_beq_false rfl), hs3_r0],
            by simp [ImpState.setReg, hs5_u 2 (ne_of_beq_false rfl), hs4_u 2 (ne_of_beq_false rfl), hs3_r2],
            by simp [ImpState.setReg, hs5_u 3 (ne_of_beq_false rfl), hs4_u 3 (ne_of_beq_false rfl), hs3_r3],
            by simp [ImpState.setReg, hs5_r4], by simp [ImpState.setReg, hs5_s], by simp [ImpState.setReg],
            by simp [ImpState.setReg, hs5_u 13 (ne_of_beq_false rfl), hs4_u 13 (ne_of_beq_false rfl), hs3_r13],
            by simp [ImpState.setReg, hs5_u 14 (ne_of_beq_false rfl), hs4_u 14 (ne_of_beq_false rfl), hs3_r14, acc1, forkSeg],
            fun a ha => by simp only [ImpState.setReg]; rw [hs5_m']; exact hs3_lt a ha,
            fun j hj => by
              simp only [ImpState.setReg, forkSeg, List.range_zero, List.flatMap_nil, List.append_nil] at hj ⊢
              rw [hs5_m']; exact hs3_out j hj⟩)
      (fun k hk st ⟨ho, hr0', hr2', hr3', hr4', hr5', hr6', hr13', hr14', hlt', hout'⟩ => by
        have hpr := hm_pairs k hk
        set pr := pairs[k]'hk
        set ew0 := memRead s.mem (basePr + 5 * k + 2); set ew1 := memRead s.mem (basePr + 5 * k + 4)
        have hkE : k < E := by clear * - hk hKM_le; omega
        have hpos_len : (acc1 ++ forkSeg k).length = acc.length + 3 * Klen + 15 * k := by
          rw [List.length_append, hacc1_len, hfork_len k]
        set pos := (acc1 ++ forkSeg k).length
        have hpos_bnd : pos + 15 ≤ acc.length + 18 * E := by clear * - hpos_len hk hKM_le; omega
        have hq_le : pr.1 ≤ V_in := by rw [← hpr.1]; exact hpr.2.2.2.2.2.1
        have hi0_le : pr.2.1 ≤ V_in := by rw [← hpr.2.1]; exact hpr.2.2.2.2.2.2.1
        have hew0_le : ew0 ≤ V_in := hpr.2.2.2.2.2.2.2.1
        have hi1_le : pr.2.2.2.1 ≤ V_in := by rw [← hpr.2.2.2.1]; exact hpr.2.2.2.2.2.2.2.2.1
        have hew1_le : ew1 ≤ V_in := hpr.2.2.2.2.2.2.2.2.2
        -- Values of the 15 emitted words
        set w01 := encZScaleNat 4 (encZMulNat ew0 ew1)
        set ws0 := encZScaleNat (4 * s0) ew0
        set ws1 := encZScaleNat (4 * s0) ew1
        set w4s := 2 * (4 * s0)
        set w2s2 := 2 * (2 * s0 * s0)
        have hw01_eq : w01 = encZ (4 * pr.2.2.1 * pr.2.2.2.2) := by
          dsimp only [w01, ew0, ew1]; rw [encZScaleNat_eq_encZ, encZMulNat_eq_encZ, decZ_encZ, hpr.2.2.1, hpr.2.2.2.2.1]; congr 1; ring
        have hws0_eq : ws0 = encZ (((4 * s0 : ℕ) : ℤ) * pr.2.2.1) := by
          dsimp only [ws0, ew0]; rw [encZScaleNat_eq_encZ, hpr.2.2.1]
        have hws1_eq : ws1 = encZ (((4 * s0 : ℕ) : ℤ) * pr.2.2.2.2) := by
          dsimp only [ws1, ew1]; rw [encZScaleNat_eq_encZ, hpr.2.2.2.2.1]
        have hw4s_eq : w4s = encZ ((4 * s0 : ℕ) : ℤ) := by dsimp only [w4s]; unfold encZ; rw [if_neg (by omega), Int.natAbs_natCast]
        have hw2s2_eq : w2s2 = encZ ((2 * s0 * s0 : ℕ) : ℤ) := by dsimp only [w2s2]; unfold encZ; rw [if_neg (by omega), Int.natAbs_natCast]
        have hw01_le : w01 ≤ 8 * (V_in * V_in) + 10 := by
          have h1 : encZMulNat ew0 ew1 ≤ 2 * ((ew0 / 2) * (ew1 / 2)) + 1 := by
            unfold encZMulNat; dsimp only; split_ifs <;> omega
          have h2 : (ew0 / 2) * (ew1 / 2) ≤ V_in * V_in := Nat.mul_le_mul (by clear * - hew0_le; omega) (by clear * - hew1_le; omega)
          have h3 := encZScaleNat_le 4 (encZMulNat ew0 ew1)
          clear * - h1 h2 h3; dsimp only [w01]; omega
        have hws0_le : ws0 ≤ 4 * (s0 * V_in) + 1 := by
          have h1 := encZScaleNat_le (4 * s0) ew0
          have h2 : 4 * s0 * ew0 ≤ 4 * (s0 * V_in) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left s0 hew0_le)
          clear * - h1 h2; dsimp only [ws0]; omega
        have hws1_le : ws1 ≤ 4 * (s0 * V_in) + 1 := by
          have h1 := encZScaleNat_le (4 * s0) ew1
          have h2 : 4 * s0 * ew1 ≤ 4 * (s0 * V_in) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left s0 hew1_le)
          clear * - h1 h2; dsimp only [ws1]; omega
        have hblock_eq : forkEdgeBlock k = [pr.2.1, pr.2.2.2.1, w01, pr.2.1, N + 2 * k, ws0,
            pr.2.2.2.1, N + 2 * k, ws1, pr.1, N + 2 * k + 1, w4s, N + 2 * k, N + 2 * k + 1, w2s2] := by
          dsimp only [forkEdgeBlock, pr]; rw [List.getElem?_eq_getElem hk, Option.getD_some, hw01_eq, hws0_eq, hws1_eq, hw4s_eq, hw2s2_eq]
        have hseg_succ : forkSeg (k + 1) = forkSeg k ++ forkEdgeBlock k := by
          dsimp only [forkSeg]; rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        -- Execute the 24 statements cleanly using `st` reads via `hlt'`!
        obtain ⟨a1, ha1_eq, ha1_o, ha1_m, ha1_s, ha1_u⟩ := exists_setReg st 8 (basePr + 5 * k)
        have hb1 := imp_assign_step (dst := 8) (e := .add (.reg 5) (.mul (.const 5) (.reg 6))) (V := V) (M := M_mem) ha1_eq
          (by simp [RExpr.eval, hr5', hr6'])
          (by simp only [RExpr.maxVal, RExpr.eval, hr5', hr6']; repeat' apply max_le
              all_goals (clear * - hV_lin hkE; omega))
        have hst_m2 : memRead st.mem (basePr + 5 * k + 2) = ew0 := hlt' _ (by clear * - hkE; omega)
        have hst_m4 : memRead st.mem (basePr + 5 * k + 4) = ew1 := hlt' _ (by clear * - hkE; omega)
        obtain ⟨a2, ha2_eq, ha2_o, ha2_m, ha2_s, ha2_u⟩ := exists_setReg a1 9 ew0
        have hb2 := imp_assign_step (dst := 9) (e := .load (.add (.reg 8) (.const 2))) (V := V) (M := M_mem) ha2_eq
          (by simp [RExpr.eval, ha1_m, ha1_s, hst_m2])
          (by simp only [RExpr.maxVal, RExpr.eval, ha1_m, ha1_s, hst_m2]; repeat' apply max_le
              all_goals (clear * - hV_lin hkE hew0_le; omega))
        have ha2_r8 : a2.regs 8 = basePr + 5 * k := (ha2_u 8 (ne_of_beq_false rfl)).trans ha1_s
        obtain ⟨a3, ha3_eq, ha3_o, ha3_m, ha3_s, ha3_u⟩ := exists_setReg a2 10 ew1
        have hb3 := imp_assign_step (dst := 10) (e := .load (.add (.reg 8) (.const 4))) (V := V) (M := M_mem) ha3_eq
          (by simp [RExpr.eval, ha2_m, ha1_m, ha2_r8, hst_m4])
          (by simp only [RExpr.maxVal, RExpr.eval, ha2_m, ha1_m, ha2_r8, hst_m4]; repeat' apply max_le
              all_goals (clear * - hV_lin hkE hew1_le; omega))
        have ha3_r9 : a3.regs 9 = ew0 := (ha3_u 9 (ne_of_beq_false rfl)).trans ha2_s
        have hb4 := encZMulBImp_run (aReg := 9) (bReg := 10) (dst := 11) (tmp := 12) (s := a3) (V := V) (M := M_mem)
          (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) ha3_r9 ha3_s
          ⟨by clear * - hV_lin hew0_le; omega, by clear * - hV_lin hew1_le; omega, by
            have h1 : (ew0 / 2) * (ew1 / 2) ≤ V_in * V_in := Nat.mul_le_mul (by clear * - hew0_le; omega) (by clear * - hew1_le; omega)
            have h2 : 20 * V_in * V_in = 20 * (V_in * V_in) := by ring
            clear * - h1 h2 hV_mul hV_lin; omega⟩
        set a4 := (a3.setReg 11 (encZMulNat ew0 ew1)).setReg 12 ((ew0 % 2 + ew1 % 2) % 2)
        have ha4_r11 : a4.regs 11 = encZMulNat ew0 ew1 := by simp [a4, ImpState.setReg]
        have hb5 := encZScaleConstBImp_run (k := 4) (src := 11) (dst := 12) (s := a4) (V := V) (M := M_mem) ha4_r11
          (by simp only [max_le_iff]
              have h1 : encZMulNat ew0 ew1 ≤ 2 * ((ew0 / 2) * (ew1 / 2)) + 1 := by unfold encZMulNat; dsimp only; split_ifs <;> omega
              have h2 : (ew0 / 2) * (ew1 / 2) ≤ V_in * V_in := Nat.mul_le_mul (by clear * - hew0_le; omega) (by clear * - hew1_le; omega)
              have h3 : 20 * V_in * V_in = 20 * (V_in * V_in) := by ring
              clear * - h1 h2 h3 hV_mul hV_lin; omega)
        set a5 := a4.setReg 12 w01
        -- Collect `a5` state
        have ha5_m : a5.mem = st.mem := by simp only [a5, a4, ImpState.setReg]; exact ha3_m.trans (ha2_m.trans ha1_m)
        have ha5_o : a5.out = s.out := by simp only [a5, a4, ImpState.setReg]; exact ha3_o.trans (ha2_o.trans (ha1_o.trans ho))
        have ha5_unt : ∀ r : Fin 16, r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → a5.regs r = st.regs r := fun r h8 h9 h10 h11 h12 => by
          simp only [a5, a4, ImpState.setReg, Function.update_of_ne h12, Function.update_of_ne h11]
          rw [ha3_u r h10, ha2_u r h9, ha1_u r h8]
        have ha5_r0 : a5.regs 0 = L0 := (ha5_unt 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr0'
        have ha5_r2 : a5.regs 2 = N := (ha5_unt 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr2'
        have ha5_r6 : a5.regs 6 = k := (ha5_unt 6 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr6'
        have ha5_r8 : a5.regs 8 = basePr + 5 * k := by simp [a5, a4, ImpState.setReg, ha3_u 8 (ne_of_beq_false rfl), ha2_r8]
        have ha5_r9 : a5.regs 9 = ew0 := by simp [a5, a4, ImpState.setReg, ha3_r9]
        have ha5_r10 : a5.regs 10 = ew1 := by simp [a5, a4, ImpState.setReg, ha3_s]
        have ha5_r12 : a5.regs 12 = w01 := by simp [a5, ImpState.setReg]
        have ha5_r13 : a5.regs 13 = outBase := (ha5_unt 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr13'
        have ha5_r14 : a5.regs 14 = pos := (ha5_unt 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr14'
        -- Emit Edge 1 (pos + 0..2), load r15 := 4*s0, scale ws0, emit Edge 2 (pos + 3..5)
        have ha5_m1 : memRead a5.mem (basePr + 5 * k + 1) = pr.2.1 := by rw [ha5_m]; exact (hlt' _ (by clear * - hkE; omega)).trans hpr.2.1
        obtain ⟨b0, hb0_eq, hb0_o, hb0_r, hb0_ms, hb0_mu⟩ := exists_setMem' a5 (outBase + pos) pr.2.1
        have hs_b0 := imp_store_step (a := .add (.reg 13) (.reg 14)) (v := .load (.add (.reg 8) (.const 1))) (V := V) (M := M_mem) hb0_eq
          (by simp [RExpr.eval, ha5_r13, ha5_r14])
          (by simp [RExpr.eval, ha5_r8, ha5_m1])
          (by simp [RExpr.maxVal, RExpr.eval, ha5_r13, ha5_r14]; clear * - hV_lin hpos_bnd; omega)
          (by simp only [RExpr.maxVal, RExpr.eval, ha5_r8, ha5_m1]; repeat' apply max_le
              all_goals (clear * - hV_lin hkE hi0_le; omega)) (by clear * - hM houtBase_eq hpos_bnd; omega)
        obtain ⟨b1, hb1_eq, hb1_o, hb1_r, hb1_ms, hb1_mu⟩ := exists_setMem' b0 (outBase + (pos + 1)) pr.2.2.2.1
        have hb0_m3 : memRead b0.mem (basePr + 5 * k + 3) = pr.2.2.2.1 := (hb0_mu _ (by clear * - hkE; omega)).trans (by rw [ha5_m]; exact (hlt' _ (by clear * - hkE; omega)).trans hpr.2.2.2.1)
        have hs_b1 := imp_store_step (a := .add (.reg 13) (.add (.reg 14) (.const 1))) (v := .load (.add (.reg 8) (.const 3))) (V := V) (M := M_mem) hb1_eq
          (by simp [RExpr.eval, hb0_r, ha5_r13, ha5_r14]) (by simp [RExpr.eval, hb0_r, ha5_r8, hb0_m3])
          (by simp only [RExpr.maxVal, RExpr.eval, hb0_r, ha5_r13, ha5_r14]; repeat' apply max_le
              all_goals (clear * - hV_lin hpos_bnd; omega))
          (by simp only [RExpr.maxVal, RExpr.eval, hb0_r, ha5_r8, hb0_m3]; repeat' apply max_le
              all_goals (clear * - hV_lin hkE hi1_le; omega)) (by clear * - hM houtBase_eq hpos_bnd; omega)
        obtain ⟨b2, hb2_eq, hb2_o, hb2_r, hb2_ms, hb2_mu⟩ := exists_setMem' b1 (outBase + (pos + 2)) w01
        have hs_b2 := imp_store_step (a := .add (.reg 13) (.add (.reg 14) (.const 2))) (v := .reg 12) (V := V) (M := M_mem) hb2_eq
          (by simp [RExpr.eval, hb1_r, hb0_r, ha5_r13, ha5_r14]) (by simp [RExpr.eval, hb1_r, hb0_r, ha5_r12])
          (by simp only [RExpr.maxVal, RExpr.eval, hb1_r, hb0_r, ha5_r13, ha5_r14]; repeat' apply max_le
              all_goals (clear * - hV_lin hpos_bnd; omega))
          (by simp only [RExpr.maxVal, hb1_r, hb0_r, ha5_r12]; have h20 : 20 * V_in * V_in = 20 * (V_in * V_in) := by ring
              have hV2 := hV_mul; rw [h20] at hV2; clear * - hw01_le hV2 hV_lin; omega)
          (by clear * - hM houtBase_eq hpos_bnd; omega)
        have hb2_lt : ∀ a < outBase, memRead b2.mem a = memRead s.mem a := fun a ha => by
          rw [hb2_mu a (by clear * - ha; omega), hb1_mu a (by clear * - ha; omega), hb0_mu a (by clear * - ha; omega), ha5_m]; exact hlt' a ha
        obtain ⟨c0, hc0_eq, hc0_o, hc0_m, hc0_s, hc0_u⟩ := exists_setReg b2 15 (4 * s0)
        have hs_c0 := imp_assign_step (dst := 15) (e := .load (.add (.reg 0) (.const 4))) (V := V) (M := M_mem) hc0_eq
          (by simp [RExpr.eval, hb2_r, hb1_r, hb0_r, ha5_r0, hb2_lt (L0 + 4) (by clear * -; omega), hm_4s0, hs0_def])
          (by simp only [RExpr.maxVal, RExpr.eval, hb2_r, hb1_r, hb0_r, ha5_r0, hb2_lt (L0 + 4) (by clear * -; omega), hm_4s0, hs0_def]; repeat' apply max_le
              all_goals (clear * - hV_lin; omega))
        have hc0_r9 : c0.regs 9 = ew0 := (hc0_u 9 (ne_of_beq_false rfl)).trans (by rw [hb2_r, hb1_r, hb0_r, ha5_r9])
        have hs_c1 := encZScaleBImp_run (kReg := 15) (src := 9) (dst := 11) (s := c0) (V := V) (M := M_mem) hc0_s hc0_r9
          (by simp only [max_le_iff]
              have h1 : 2 * (4 * s0 * (ew0 / 2)) ≤ 8 * (s0 * V_in) := by
                have : 4 * s0 * (ew0 / 2) ≤ 4 * (s0 * V_in) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left s0 (by clear * - hew0_le; omega))
                clear * - this; omega
              have h20 : 20 * s0 * V_in = 20 * (s0 * V_in) := by ring
              clear * - h1 h20 hV_mul hV_lin hew0_le; omega)
        set c1 := c0.setReg 11 ws0
        have hc1_reg : ∀ r : Fin 16, r ≠ 11 → r ≠ 15 → c1.regs r = a5.regs r := fun r h11 h15 => by
          simp only [c1, ImpState.setReg, Function.update_of_ne h11]; rw [hc0_u r h15, hb2_r, hb1_r, hb0_r]
        have hc1_lt : ∀ a < outBase, memRead c1.mem a = memRead s.mem a := fun a ha => by
          simp only [c1, ImpState.setReg]; rw [hc0_m]; exact hb2_lt a ha
        have hN2k_V : N + 2 * k + 1 ≤ V := by clear * - hV_lin hlen hkE; omega
        have hc1_m1 : memRead c1.mem (basePr + 5 * k + 1) = pr.2.1 := (hc1_lt _ (by clear * - hkE; omega)).trans hpr.2.1
        obtain ⟨b3, hb3_eq, hb3_o, hb3_r, hb3_ms, hb3_mu⟩ := exists_setMem' c1 (outBase + (pos + 3)) pr.2.1
        have hs_b3 := imp_store_step (a := .add (.reg 13) (.add (.reg 14) (.const 3))) (v := .load (.add (.reg 8) (.const 1))) (V := V) (M := M_mem) hb3_eq
          (by simp [RExpr.eval, hc1_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc1_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14])
          (by simp [RExpr.eval, hc1_reg 8 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r8, hc1_m1])
          (by simp only [RExpr.maxVal, RExpr.eval, hc1_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc1_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14]; repeat' apply max_le
              all_goals (clear * - hV_lin hpos_bnd; omega))
          (by simp only [RExpr.maxVal, RExpr.eval, hc1_reg 8 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r8, hc1_m1]; repeat' apply max_le
              all_goals (clear * - hV_lin hkE hi0_le; omega)) (by clear * - hM houtBase_eq hpos_bnd; omega)
        obtain ⟨b4, hb4_eq, hb4_o, hb4_r, hb4_ms, hb4_mu⟩ := exists_setMem' b3 (outBase + (pos + 4)) (N + 2 * k)
        have hs_b4 := imp_store_step (a := .add (.reg 13) (.add (.reg 14) (.const 4))) (v := .add (.reg 2) (.mul (.const 2) (.reg 6))) (V := V) (M := M_mem) hb4_eq
          (by simp [RExpr.eval, hb3_r, hc1_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc1_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14])
          (by simp [RExpr.eval, hb3_r, hc1_reg 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc1_reg 6 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r2, ha5_r6])
          (by simp only [RExpr.maxVal, RExpr.eval, hb3_r, hc1_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc1_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14]; repeat' apply max_le
              all_goals (clear * - hV_lin hpos_bnd; omega))
          (by simp only [RExpr.maxVal, RExpr.eval, hb3_r, hc1_reg 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc1_reg 6 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r2, ha5_r6]; repeat' apply max_le
              all_goals (clear * - hN2k_V hV_lin; omega)) (by clear * - hM houtBase_eq hpos_bnd; omega)
        obtain ⟨b5, hb5_eq, hb5_o, hb5_r, hb5_ms, hb5_mu⟩ := exists_setMem' b4 (outBase + (pos + 5)) ws0
        have hs_b5 := imp_store_step (a := .add (.reg 13) (.add (.reg 14) (.const 5))) (v := .reg 11) (V := V) (M := M_mem) hb5_eq
          (by simp [RExpr.eval, hb4_r, hb3_r, hc1_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc1_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14])
          (by simp [RExpr.eval, hb4_r, hb3_r, c1, ImpState.setReg])
          (by simp only [RExpr.maxVal, RExpr.eval, hb4_r, hb3_r, hc1_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc1_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14]; repeat' apply max_le
              all_goals (clear * - hV_lin hpos_bnd; omega))
          (by simp only [RExpr.maxVal, hb4_r, hb3_r, c1, ImpState.setReg, Function.update_self]; have h20 : 20 * s0 * V_in = 20 * (s0 * V_in) := by ring
              have hV2 := hV_mul; rw [h20] at hV2; clear * - hws0_le hV2 hV_lin; omega)
          (by clear * - hM houtBase_eq hpos_bnd; omega)
        -- Scale ws1 and emit Edges 3, 4, 5 (pos + 6..14)
        have hb5_r15 : b5.regs 15 = 4 * s0 := by rw [hb5_r, hb4_r, hb3_r]; simp [c1, ImpState.setReg, hc0_s]
        have hb5_r10 : b5.regs 10 = ew1 := by rw [hb5_r, hb4_r, hb3_r, hc1_reg 10 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r10]
        have hs_c2 := encZScaleBImp_run (kReg := 15) (src := 10) (dst := 11) (s := b5) (V := V) (M := M_mem) hb5_r15 hb5_r10
          (by simp only [max_le_iff]
              have h1 : 2 * (4 * s0 * (ew1 / 2)) ≤ 8 * (s0 * V_in) := by
                have : 4 * s0 * (ew1 / 2) ≤ 4 * (s0 * V_in) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left s0 (by clear * - hew1_le; omega))
                clear * - this; omega
              have h20 : 20 * s0 * V_in = 20 * (s0 * V_in) := by ring
              clear * - h1 h20 hV_mul hV_lin hew1_le; omega)
        set c2 := b5.setReg 11 ws1
        have hc2_reg : ∀ r : Fin 16, r ≠ 11 → r ≠ 15 → c2.regs r = a5.regs r := fun r h11 h15 => by
          simp only [c2, ImpState.setReg, Function.update_of_ne h11]; rw [hb5_r, hb4_r, hb3_r]; exact hc1_reg r h11 h15
        have hc2_r15 : c2.regs 15 = 4 * s0 := by simp [c2, ImpState.setReg, hb5_r15]
        have hc2_lt : ∀ a < outBase, memRead c2.mem a = memRead s.mem a := fun a ha => by
          simp only [c2, ImpState.setReg]; rw [hb5_mu a (by clear * - ha; omega), hb4_mu a (by clear * - ha; omega), hb3_mu a (by clear * - ha; omega)]; exact hc1_lt a ha
        have hc2_m3 : memRead c2.mem (basePr + 5 * k + 3) = pr.2.2.2.1 := (hc2_lt _ (by clear * - hkE; omega)).trans hpr.2.2.2.1
        obtain ⟨b6, hb6_eq, hb6_o, hb6_r, hb6_ms, hb6_mu⟩ := exists_setMem' c2 (outBase + (pos + 6)) pr.2.2.2.1
        have hs_b6 := imp_store_step (a := .add (.reg 13) (.add (.reg 14) (.const 6))) (v := .load (.add (.reg 8) (.const 3))) (V := V) (M := M_mem) hb6_eq
          (by simp [RExpr.eval, hc2_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14])
          (by simp [RExpr.eval, hc2_reg 8 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r8, hc2_m3])
          (by simp only [RExpr.maxVal, RExpr.eval, hc2_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14]; repeat' apply max_le
              all_goals (clear * - hV_lin hpos_bnd; omega))
          (by simp only [RExpr.maxVal, RExpr.eval, hc2_reg 8 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r8, hc2_m3]; repeat' apply max_le
              all_goals (clear * - hV_lin hkE hi1_le; omega)) (by clear * - hM houtBase_eq hpos_bnd; omega)
        obtain ⟨b7, hb7_eq, hb7_o, hb7_r, hb7_ms, hb7_mu⟩ := exists_setMem' b6 (outBase + (pos + 7)) (N + 2 * k)
        have hs_b7 := imp_store_step (a := .add (.reg 13) (.add (.reg 14) (.const 7))) (v := .add (.reg 2) (.mul (.const 2) (.reg 6))) (V := V) (M := M_mem) hb7_eq
          (by simp [RExpr.eval, hb6_r, hc2_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14])
          (by simp [RExpr.eval, hb6_r, hc2_reg 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 6 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r2, ha5_r6])
          (by simp only [RExpr.maxVal, RExpr.eval, hb6_r, hc2_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14]; repeat' apply max_le
              all_goals (clear * - hV_lin hpos_bnd; omega))
          (by simp only [RExpr.maxVal, RExpr.eval, hb6_r, hc2_reg 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 6 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r2, ha5_r6]; repeat' apply max_le
              all_goals (clear * - hN2k_V hV_lin; omega)) (by clear * - hM houtBase_eq hpos_bnd; omega)
        obtain ⟨b8, hb8_eq, hb8_o, hb8_r, hb8_ms, hb8_mu⟩ := exists_setMem' b7 (outBase + (pos + 8)) ws1
        have hs_b8 := imp_store_step (a := .add (.reg 13) (.add (.reg 14) (.const 8))) (v := .reg 11) (V := V) (M := M_mem) hb8_eq
          (by simp [RExpr.eval, hb7_r, hb6_r, hc2_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14])
          (by simp [RExpr.eval, hb7_r, hb6_r, c2, ImpState.setReg])
          (by simp only [RExpr.maxVal, RExpr.eval, hb7_r, hb6_r, hc2_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14]; repeat' apply max_le
              all_goals (clear * - hV_lin hpos_bnd; omega))
          (by simp only [RExpr.maxVal, hb7_r, hb6_r, c2, ImpState.setReg, Function.update_self]; have h20 : 20 * s0 * V_in = 20 * (s0 * V_in) := by ring
              have hV2 := hV_mul; rw [h20] at hV2; clear * - hws1_le hV2 hV_lin; omega)
          (by clear * - hM houtBase_eq hpos_bnd; omega)
        have hb8_lt : ∀ a < outBase, memRead b8.mem a = memRead s.mem a := fun a ha => by
          rw [hb8_mu a (by clear * - ha; omega), hb7_mu a (by clear * - ha; omega), hb6_mu a (by clear * - ha; omega)]; exact hc2_lt a ha
        have hb8_m0 : memRead b8.mem (basePr + 5 * k) = pr.1 := (hb8_lt _ (by clear * - hkE; omega)).trans hpr.1
        obtain ⟨b9, hb9_eq, hb9_o, hb9_r, hb9_ms, hb9_mu⟩ := exists_setMem' b8 (outBase + (pos + 9)) pr.1
        have hs_b9 := imp_store_step (a := .add (.reg 13) (.add (.reg 14) (.const 9))) (v := .load (.reg 8)) (V := V) (M := M_mem) hb9_eq
          (by simp [RExpr.eval, hb8_r, hb7_r, hb6_r, hc2_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14])
          (by simp [RExpr.eval, hb8_r, hb7_r, hb6_r, hc2_reg 8 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r8, hb8_m0])
          (by simp only [RExpr.maxVal, RExpr.eval, hb8_r, hb7_r, hb6_r, hc2_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14]; repeat' apply max_le
              all_goals (clear * - hV_lin hpos_bnd; omega))
          (by simp only [RExpr.maxVal, RExpr.eval, hb8_r, hb7_r, hb6_r, hc2_reg 8 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r8, hb8_m0]; apply max_le <;> (clear * - hV_lin hkE hq_le; omega))
          (by clear * - hM houtBase_eq hpos_bnd; omega)
        obtain ⟨b10, hb10_eq, hb10_o, hb10_r, hb10_ms, hb10_mu⟩ := exists_setMem' b9 (outBase + (pos + 10)) (N + 2 * k + 1)
        have hs_b10 := imp_store_step (a := .add (.reg 13) (.add (.reg 14) (.const 10))) (v := .add (.add (.reg 2) (.mul (.const 2) (.reg 6))) (.const 1)) (V := V) (M := M_mem) hb10_eq
          (by simp [RExpr.eval, hb9_r, hb8_r, hb7_r, hb6_r, hc2_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14])
          (by simp [RExpr.eval, hb9_r, hb8_r, hb7_r, hb6_r, hc2_reg 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 6 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r2, ha5_r6])
          (by simp only [RExpr.maxVal, RExpr.eval, hb9_r, hb8_r, hb7_r, hb6_r, hc2_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14]; repeat' apply max_le
              all_goals (clear * - hV_lin hpos_bnd; omega))
          (by simp only [RExpr.maxVal, RExpr.eval, hb9_r, hb8_r, hb7_r, hb6_r, hc2_reg 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 6 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r2, ha5_r6]; repeat' apply max_le
              all_goals (clear * - hN2k_V hV_lin; omega)) (by clear * - hM houtBase_eq hpos_bnd; omega)
        obtain ⟨b11, hb11_eq, hb11_o, hb11_r, hb11_ms, hb11_mu⟩ := exists_setMem' b10 (outBase + (pos + 11)) w4s
        have hs_b11 := imp_store_step (a := .add (.reg 13) (.add (.reg 14) (.const 11))) (v := .mul (.const 2) (.reg 15)) (V := V) (M := M_mem) hb11_eq
          (by simp [RExpr.eval, hb10_r, hb9_r, hb8_r, hb7_r, hb6_r, hc2_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14])
          (by simp [RExpr.eval, hb10_r, hb9_r, hb8_r, hb7_r, hb6_r, hc2_r15, w4s])
          (by simp only [RExpr.maxVal, RExpr.eval, hb10_r, hb9_r, hb8_r, hb7_r, hb6_r, hc2_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14]; repeat' apply max_le
              all_goals (clear * - hV_lin hpos_bnd; omega))
          (by simp [RExpr.maxVal, RExpr.eval, hb10_r, hb9_r, hb8_r, hb7_r, hb6_r, hc2_r15]; clear * - hV_lin; omega)
          (by clear * - hM houtBase_eq hpos_bnd; omega)
        obtain ⟨b12, hb12_eq, hb12_o, hb12_r, hb12_ms, hb12_mu⟩ := exists_setMem' b11 (outBase + (pos + 12)) (N + 2 * k)
        have hs_b12 := imp_store_step (a := .add (.reg 13) (.add (.reg 14) (.const 12))) (v := .add (.reg 2) (.mul (.const 2) (.reg 6))) (V := V) (M := M_mem) hb12_eq
          (by simp [RExpr.eval, hb11_r, hb10_r, hb9_r, hb8_r, hb7_r, hb6_r, hc2_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14])
          (by simp [RExpr.eval, hb11_r, hb10_r, hb9_r, hb8_r, hb7_r, hb6_r, hc2_reg 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 6 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r2, ha5_r6])
          (by simp only [RExpr.maxVal, RExpr.eval, hb11_r, hb10_r, hb9_r, hb8_r, hb7_r, hb6_r, hc2_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14]; repeat' apply max_le
              all_goals (clear * - hV_lin hpos_bnd; omega))
          (by simp only [RExpr.maxVal, RExpr.eval, hb11_r, hb10_r, hb9_r, hb8_r, hb7_r, hb6_r, hc2_reg 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 6 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r2, ha5_r6]; repeat' apply max_le
              all_goals (clear * - hN2k_V hV_lin; omega)) (by clear * - hM houtBase_eq hpos_bnd; omega)
        obtain ⟨b13, hb13_eq, hb13_o, hb13_r, hb13_ms, hb13_mu⟩ := exists_setMem' b12 (outBase + (pos + 13)) (N + 2 * k + 1)
        have hs_b13 := imp_store_step (a := .add (.reg 13) (.add (.reg 14) (.const 13))) (v := .add (.add (.reg 2) (.mul (.const 2) (.reg 6))) (.const 1)) (V := V) (M := M_mem) hb13_eq
          (by simp [RExpr.eval, hb12_r, hb11_r, hb10_r, hb9_r, hb8_r, hb7_r, hb6_r, hc2_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14])
          (by simp [RExpr.eval, hb12_r, hb11_r, hb10_r, hb9_r, hb8_r, hb7_r, hb6_r, hc2_reg 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 6 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r2, ha5_r6])
          (by simp only [RExpr.maxVal, RExpr.eval, hb12_r, hb11_r, hb10_r, hb9_r, hb8_r, hb7_r, hb6_r, hc2_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14]; repeat' apply max_le
              all_goals (clear * - hV_lin hpos_bnd; omega))
          (by simp only [RExpr.maxVal, RExpr.eval, hb12_r, hb11_r, hb10_r, hb9_r, hb8_r, hb7_r, hb6_r, hc2_reg 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 6 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r2, ha5_r6]; repeat' apply max_le
              all_goals (clear * - hN2k_V hV_lin; omega)) (by clear * - hM houtBase_eq hpos_bnd; omega)
        have hb13_m5 : memRead b13.mem (L0 + 5) = 2 * s0 * s0 := by
          rw [hb13_mu _ (by clear * -; omega), hb12_mu _ (by clear * -; omega), hb11_mu _ (by clear * -; omega),
            hb10_mu _ (by clear * -; omega), hb9_mu _ (by clear * -; omega), hb8_lt (L0 + 5) (by clear * -; omega)]
          exact hm_2s02
        obtain ⟨b14, hb14_eq, hb14_o, hb14_r, hb14_ms, hb14_mu⟩ := exists_setMem' b13 (outBase + (pos + 14)) w2s2
        have hs_b14 := imp_store_step (a := .add (.reg 13) (.add (.reg 14) (.const 14))) (v := .mul (.const 2) (.load (.add (.reg 0) (.const 5)))) (V := V) (M := M_mem) hb14_eq
          (by simp [RExpr.eval, hb13_r, hb12_r, hb11_r, hb10_r, hb9_r, hb8_r, hb7_r, hb6_r, hc2_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14])
          (by simp [RExpr.eval, hb13_r, hb12_r, hb11_r, hb10_r, hb9_r, hb8_r, hb7_r, hb6_r, hc2_reg 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r0, hb13_m5, w2s2])
          (by simp only [RExpr.maxVal, RExpr.eval, hb13_r, hb12_r, hb11_r, hb10_r, hb9_r, hb8_r, hb7_r, hb6_r, hc2_reg 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl), hc2_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r13, ha5_r14]; repeat' apply max_le
              all_goals (clear * - hV_lin hpos_bnd; omega))
          (by have h4 : 2 * (2 * s0 * s0) = 4 * (s0 * s0) := by ring
              have h2s : 2 * s0 * s0 = 2 * (s0 * s0) := by ring
              have h20 : 20 * s0 * s0 = 20 * (s0 * s0) := by ring
              have hV2 := hV_mul; rw [h20] at hV2
              simp only [RExpr.maxVal, RExpr.eval, hb13_r, hb12_r, hb11_r, hb10_r, hb9_r, hb8_r, hb7_r, hb6_r, hc2_reg 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r0, hb13_m5, h4, h2s]
              repeat' apply max_le
              all_goals (clear * - hV2 hV_lin; omega))
          (by clear * - hM houtBase_eq hpos_bnd; omega)
        obtain ⟨b15, hb15_eq, hb15_o, hb15_m, hb15_s, hb15_u⟩ := exists_setReg b14 14 (pos + 15)
        have hs_b15 := imp_assign_step (dst := 14) (e := .add (.reg 14) (.const 15)) (V := V) (M := M_mem) hb15_eq
          (by simp [RExpr.eval, hb14_r, hb13_r, hb12_r, hb11_r, hb10_r, hb9_r, hb8_r, hb7_r, hb6_r, hc2_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r14])
          (by simp [RExpr.maxVal, RExpr.eval, hb14_r, hb13_r, hb12_r, hb11_r, hb10_r, hb9_r, hb8_r, hb7_r, hb6_r, hc2_reg 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl), ha5_r14]; clear * - hV_lin hpos_bnd; omega)
        -- Stitch runs in 2 clean halves
        have hhalf2 : (bSeq [
          encZScaleBImp 15 10 11,
          .store (.add (.reg 13) (.add (.reg 14) (.const 6))) (.load (.add (.reg 8) (.const 3))),
          .store (.add (.reg 13) (.add (.reg 14) (.const 7))) (.add (.reg 2) (.mul (.const 2) (.reg 6))),
          .store (.add (.reg 13) (.add (.reg 14) (.const 8))) (.reg 11),
          .store (.add (.reg 13) (.add (.reg 14) (.const 9))) (.load (.reg 8)),
          .store (.add (.reg 13) (.add (.reg 14) (.const 10))) (.add (.add (.reg 2) (.mul (.const 2) (.reg 6))) (.const 1)),
          .store (.add (.reg 13) (.add (.reg 14) (.const 11))) (.mul (.const 2) (.reg 15)),
          .store (.add (.reg 13) (.add (.reg 14) (.const 12))) (.add (.reg 2) (.mul (.const 2) (.reg 6))),
          .store (.add (.reg 13) (.add (.reg 14) (.const 13))) (.add (.add (.reg 2) (.mul (.const 2) (.reg 6))) (.const 1)),
          .store (.add (.reg 13) (.add (.reg 14) (.const 14))) (.mul (.const 2) (.load (.add (.reg 0) (.const 5)))),
          .assign 14 (.add (.reg 14) (.const 15))
        ]).Run b5 b15 170 V M_mem :=
          (hs_c2.seq (hs_b6.seq (hs_b7.seq (hs_b8.seq (hs_b9.seq (hs_b10.seq
            (hs_b11.seq (hs_b12.seq (hs_b13.seq (hs_b14.seq (hs_b15.seq (BImp.Run.skip _ V M_mem)))))))))))).mono
            (by simp only [RExpr.steps]; omega) le_rfl le_rfl
        have hrun_k : (bSeq [
          .assign 8 (.add (.reg 5) (.mul (.const 5) (.reg 6))),
          .assign 9 (.load (.add (.reg 8) (.const 2))),
          .assign 10 (.load (.add (.reg 8) (.const 4))),
          encZMulBImp 9 10 11 12,
          encZScaleConstBImp 4 11 12,
          .store (.add (.reg 13) (.reg 14)) (.load (.add (.reg 8) (.const 1))),
          .store (.add (.reg 13) (.add (.reg 14) (.const 1))) (.load (.add (.reg 8) (.const 3))),
          .store (.add (.reg 13) (.add (.reg 14) (.const 2))) (.reg 12),
          .assign 15 (.load (.add (.reg 0) (.const 4))),
          encZScaleBImp 15 9 11,
          .store (.add (.reg 13) (.add (.reg 14) (.const 3))) (.load (.add (.reg 8) (.const 1))),
          .store (.add (.reg 13) (.add (.reg 14) (.const 4))) (.add (.reg 2) (.mul (.const 2) (.reg 6))),
          .store (.add (.reg 13) (.add (.reg 14) (.const 5))) (.reg 11),
          encZScaleBImp 15 10 11,
          .store (.add (.reg 13) (.add (.reg 14) (.const 6))) (.load (.add (.reg 8) (.const 3))),
          .store (.add (.reg 13) (.add (.reg 14) (.const 7))) (.add (.reg 2) (.mul (.const 2) (.reg 6))),
          .store (.add (.reg 13) (.add (.reg 14) (.const 8))) (.reg 11),
          .store (.add (.reg 13) (.add (.reg 14) (.const 9))) (.load (.reg 8)),
          .store (.add (.reg 13) (.add (.reg 14) (.const 10))) (.add (.add (.reg 2) (.mul (.const 2) (.reg 6))) (.const 1)),
          .store (.add (.reg 13) (.add (.reg 14) (.const 11))) (.mul (.const 2) (.reg 15)),
          .store (.add (.reg 13) (.add (.reg 14) (.const 12))) (.add (.reg 2) (.mul (.const 2) (.reg 6))),
          .store (.add (.reg 13) (.add (.reg 14) (.const 13))) (.add (.add (.reg 2) (.mul (.const 2) (.reg 6))) (.const 1)),
          .store (.add (.reg 13) (.add (.reg 14) (.const 14))) (.mul (.const 2) (.load (.add (.reg 0) (.const 5)))),
          .assign 14 (.add (.reg 14) (.const 15))
        ]).Run st b15 400 V M_mem :=
          (hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq (hs_b0.seq (hs_b1.seq (hs_b2.seq
            (hs_c0.seq (hs_c1.seq (hs_b3.seq (hs_b4.seq (hs_b5.seq hhalf2))))))))))))).mono
          (by simp only [RExpr.steps]; omega) le_rfl le_rfl
        have hb15_unt : ∀ r : Fin 16, r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 14 → r ≠ 15 → b15.regs r = st.regs r :=
          fun r h8 h9 h10 h11 h12 h14 h15 => by
            rw [hb15_u r h14, hb14_r, hb13_r, hb12_r, hb11_r, hb10_r, hb9_r, hb8_r, hb7_r, hb6_r, hc2_reg r h11 h15]
            exact ha5_unt r h8 h9 h10 h11 h12
        have hb15_lt_pos : ∀ a, a < outBase + pos → memRead b15.mem a = memRead st.mem a := fun a ha => by
          rw [hb15_m, hb14_mu a (by clear * - ha; omega), hb13_mu a (by clear * - ha; omega),
            hb12_mu a (by clear * - ha; omega), hb11_mu a (by clear * - ha; omega),
            hb10_mu a (by clear * - ha; omega), hb9_mu a (by clear * - ha; omega),
            hb8_mu a (by clear * - ha; omega), hb7_mu a (by clear * - ha; omega),
            hb6_mu a (by clear * - ha; omega)]
          simp only [c2, ImpState.setReg]
          rw [hb5_mu a (by clear * - ha; omega), hb4_mu a (by clear * - ha; omega), hb3_mu a (by clear * - ha; omega)]
          simp only [c1, ImpState.setReg]
          rw [hc0_m, hb2_mu a (by clear * - ha; omega), hb1_mu a (by clear * - ha; omega), hb0_mu a (by clear * - ha; omega), ha5_m]
        refine ⟨b15, hrun_k,
          hb15_o.trans (hb14_o.trans (hb13_o.trans (hb12_o.trans (hb11_o.trans (hb10_o.trans (hb9_o.trans (hb8_o.trans (hb7_o.trans (hb6_o.trans (hb5_o.trans (hb4_o.trans (hb3_o.trans (hc0_o.trans (hb2_o.trans (hb1_o.trans (hb0_o.trans ha5_o)))))))))))))))),
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 6)]; exact (hb15_unt 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr0',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 6)]; exact (hb15_unt 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr2',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 6)]; exact (hb15_unt 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr3',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (4 : Fin 16) ≠ 6)]; exact (hb15_unt 4 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr4',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (5 : Fin 16) ≠ 6)]; exact (hb15_unt 5 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr5',
          by simp [ImpState.setReg],
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 6)]; exact (hb15_unt 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr13',
          by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 6), hb15_s, pos, hseg_succ, ← List.append_assoc, List.length_append, hblock_eq, List.length_cons, List.length_nil],
          fun a ha => (hb15_lt_pos a (by clear * - ha; omega)).trans (hlt' a ha),
          fun j hj => by
            have hj' : j < ((acc1 ++ forkSeg k) ++ forkEdgeBlock k).length := by simpa only [hseg_succ, List.append_assoc] using hj
            have hget_eq : (acc1 ++ forkSeg (k + 1))[j]'hj = ((acc1 ++ forkSeg k) ++ forkEdgeBlock k)[j]'hj' := by
              simp only [hseg_succ, List.append_assoc]
            rw [hget_eq]
            by_cases hjp : j < pos
            · rw [List.getElem_append_left hjp]
              exact (hb15_lt_pos _ (by clear * - hjp; omega)).trans (hout' j hjp)
            · rw [List.getElem_append_right (by omega)]
              have hsub_lt : j - pos < 15 := by rw [List.length_append, hblock_eq, List.length_cons] at hj'; simp only [List.length_cons, List.length_nil] at hj'; clear * - hj' hjp; omega
              have hbl_get : (forkEdgeBlock k)[j - pos]'(by rw [hblock_eq]; simp only [List.length_cons, List.length_nil]; omega) =
                  ([pr.2.1, pr.2.2.2.1, w01, pr.2.1, N + 2 * k, ws0,
                    pr.2.2.2.1, N + 2 * k, ws1, pr.1, N + 2 * k + 1, w4s, N + 2 * k, N + 2 * k + 1, w2s2])[j - pos]'(by simp only [List.length_cons, List.length_nil]; omega) := by
                simp only [hblock_eq]
              rw [hbl_get]
              have hjd : outBase + j = outBase + (pos + (j - pos)) := by clear * - hjp; omega
              simp only [ImpState.setReg]
              rw [hjd, hb15_m]
              change memRead b14.mem (outBase + (pos + (j - pos))) =
                ([pr.2.1, pr.2.2.2.1, w01, pr.2.1, N + 2 * k, ws0,
                  pr.2.2.2.1, N + 2 * k, ws1, pr.1, N + 2 * k + 1, w4s, N + 2 * k, N + 2 * k + 1, w2s2])[j - pos]'(by simp only [List.length_cons, List.length_nil]; omega)
              generalize hd : j - pos = d at hsub_lt ⊢
              match d with
              | 0 =>
                simp only [Nat.add_zero, List.getElem_cons_zero]
                rw [hb14_mu _ (by omega), hb13_mu _ (by omega), hb12_mu _ (by omega), hb11_mu _ (by omega),
                  hb10_mu _ (by omega), hb9_mu _ (by omega), hb8_mu _ (by omega), hb7_mu _ (by omega), hb6_mu _ (by omega)]
                simp only [c2, ImpState.setReg]; rw [hb5_mu _ (by omega), hb4_mu _ (by omega), hb3_mu _ (by omega)]
                simp only [c1, ImpState.setReg]; rw [hc0_m, hb2_mu _ (by omega), hb1_mu _ (by omega), hb0_ms]
              | 1 =>
                simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hb14_mu _ (by omega), hb13_mu _ (by omega), hb12_mu _ (by omega), hb11_mu _ (by omega),
                  hb10_mu _ (by omega), hb9_mu _ (by omega), hb8_mu _ (by omega), hb7_mu _ (by omega), hb6_mu _ (by omega)]
                simp only [c2, ImpState.setReg]; rw [hb5_mu _ (by omega), hb4_mu _ (by omega), hb3_mu _ (by omega)]
                simp only [c1, ImpState.setReg]; rw [hc0_m, hb2_mu _ (by omega), hb1_ms]
              | 2 =>
                simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hb14_mu _ (by omega), hb13_mu _ (by omega), hb12_mu _ (by omega), hb11_mu _ (by omega),
                  hb10_mu _ (by omega), hb9_mu _ (by omega), hb8_mu _ (by omega), hb7_mu _ (by omega), hb6_mu _ (by omega)]
                simp only [c2, ImpState.setReg]; rw [hb5_mu _ (by omega), hb4_mu _ (by omega), hb3_mu _ (by omega)]
                simp only [c1, ImpState.setReg]; rw [hc0_m, hb2_ms]
              | 3 =>
                simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hb14_mu _ (by omega), hb13_mu _ (by omega), hb12_mu _ (by omega), hb11_mu _ (by omega),
                  hb10_mu _ (by omega), hb9_mu _ (by omega), hb8_mu _ (by omega), hb7_mu _ (by omega), hb6_mu _ (by omega)]
                simp only [c2, ImpState.setReg]; rw [hb5_mu _ (by omega), hb4_mu _ (by omega), hb3_ms]
              | 4 =>
                simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hb14_mu _ (by omega), hb13_mu _ (by omega), hb12_mu _ (by omega), hb11_mu _ (by omega),
                  hb10_mu _ (by omega), hb9_mu _ (by omega), hb8_mu _ (by omega), hb7_mu _ (by omega), hb6_mu _ (by omega)]
                simp only [c2, ImpState.setReg]; rw [hb5_mu _ (by omega), hb4_ms]
              | 5 =>
                simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hb14_mu _ (by omega), hb13_mu _ (by omega), hb12_mu _ (by omega), hb11_mu _ (by omega),
                  hb10_mu _ (by omega), hb9_mu _ (by omega), hb8_mu _ (by omega), hb7_mu _ (by omega), hb6_mu _ (by omega)]
                simp only [c2, ImpState.setReg]; rw [hb5_ms]
              | 6 =>
                simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hb14_mu _ (by omega), hb13_mu _ (by omega), hb12_mu _ (by omega), hb11_mu _ (by omega),
                  hb10_mu _ (by omega), hb9_mu _ (by omega), hb8_mu _ (by omega), hb7_mu _ (by omega), hb6_ms]
              | 7 =>
                simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hb14_mu _ (by omega), hb13_mu _ (by omega), hb12_mu _ (by omega), hb11_mu _ (by omega),
                  hb10_mu _ (by omega), hb9_mu _ (by omega), hb8_mu _ (by omega), hb7_ms]
              | 8 =>
                simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hb14_mu _ (by omega), hb13_mu _ (by omega), hb12_mu _ (by omega), hb11_mu _ (by omega),
                  hb10_mu _ (by omega), hb9_mu _ (by omega), hb8_ms]
              | 9 =>
                simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hb14_mu _ (by omega), hb13_mu _ (by omega), hb12_mu _ (by omega), hb11_mu _ (by omega),
                  hb10_mu _ (by omega), hb9_ms]
              | 10 =>
                simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hb14_mu _ (by omega), hb13_mu _ (by omega), hb12_mu _ (by omega), hb11_mu _ (by omega), hb10_ms]
              | 11 =>
                simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hb14_mu _ (by omega), hb13_mu _ (by omega), hb12_mu _ (by omega), hb11_ms]
              | 12 =>
                simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hb14_mu _ (by omega), hb13_mu _ (by omega), hb12_ms]
              | 13 =>
                simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                rw [hb14_mu _ (by omega), hb13_ms]
              | 14 =>
                simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                exact hb14_ms
              | d' + 15 => omega⟩)
  have hedges_full : keepSeg Klen ++ forkSeg M = (forkStepStruct G).edges.flatMap fun e => [e.1, e.2.1, encZ e.2.2] := by
    dsimp only [keepSeg, forkSeg, forkStepStruct]
    rw [List.take_of_length_le le_rfl, List.flatMap_append]
    congr 1
    rw [List.flatMap_assoc]; apply List.flatMap_congr; intro k _
    simp [forkEdgeBlock, N, s0, M, pairs, nHub]
  have hacc_eq : acc1 ++ forkSeg M = acc ++ ((forkStepStruct G).edges.flatMap fun e => [e.1, e.2.1, encZ e.2.2]) := by
    dsimp only [acc1]; rw [List.append_assoc, hedges_full]
  have hfull : forkEdgesBImp.Run s s6 (90 * Klen + 420 * M + 60) V M_mem :=
    (hp1.seq (hp2.seq (hs3_run.seq (hp3.seq (hp4.seq (hs6_run.seq (BImp.Run.skip _ V M_mem))))))).mono
      (by simp only [RExpr.steps]; omega) le_rfl le_rfl
  dsimp only
  exact ⟨s6, hfull, hs6_o, by rw [hs6_r13, houtBase_eq], by rw [hs6_r14, hacc_eq],
    fun j hj => by rw [hs6_r13]; simpa only [hacc_eq] using hs6_out j (by rwa [hacc_eq])⟩

/-- Full `BImp` compiler for Stage 7B (`forkStepFlat`). -/
def forkStepBImp : BImp :=
  bSeq [
    .assign 14 (.const 0),
    starGridValidateBImp,
    .ifNz (.reg 1)
      (bSeq [
        forkSetupScratchBImp,
        forkScanEdgesBImp,
        forkFlushPendBImp,
        forkHeaderBImp,
        forkSitesBImp,
        forkEdgesBImp
      ])
      (.assign 13 (.const 0))
  ]

lemma forkStepBImp_ok : forkStepBImp.ok = true := by
  unfold forkStepBImp
  simp only [bSeq, BImp.ok, RExpr.depth, starGridValidateBImp_ok, forkSetupScratchBImp_ok,
    forkScanEdgesBImp_ok, forkFlushPendBImp_ok, forkHeaderBImp_ok, forkSitesBImp_ok, forkEdgesBImp_ok]
  decide

set_option maxHeartbeats 800000 in
/-- **STAGE 7B POLYNOMIAL-TIME COMPUTABILITY**: `forkStepFlat` is TM2 poly-time computable! -/
theorem forkStepFlat_polyTimeComputable :
    PolyTimeComputable (liftNatListFn forkStepFlat) := by
  let valBound : ℕ → ℕ := fun L => 2 ^ (60 * L + 200)
  let pBits : Polynomial ℕ := Polynomial.C 60 * Polynomial.X + Polynomial.C 205
  let pMem : Polynomial ℕ := Polynomial.C 40 * Polynomial.X + Polynomial.C 120
  let pSteps : Polynomial ℕ := Polynomial.C 2000 * Polynomial.X + Polynomial.C 2500
  have hpow2 : ∀ {a b : ℕ}, a ≤ b → 2 ^ a ≤ 2 ^ b := fun h => Nat.pow_le_pow_right (by decide) h
  refine bimpNatListStage_run_polyTimeComputable forkStepFlat forkStepBImp forkStepBImp_ok
    pSteps pBits pMem valBound
    (fun L => by
      dsimp only [valBound]
      have h1 : 2 ^ (L + 1) ≤ 2 ^ (60 * L + 199) := hpow2 (by omega)
      have h2 : 2 ^ (60 * L + 200) = 2 * 2 ^ (60 * L + 199) := by rw [show 60 * L + 200 = (60 * L + 199) + 1 by omega, pow_succ]; ring
      have h3 : 2 ≤ 2 ^ (60 * L + 199) := le_trans (by decide : 2 ≤ 2 ^ 1) (hpow2 (by omega))
      clear * - h1 h2 h3; omega)
    (fun L => by simp [pMem]; omega)
    (fun L v hv => by
      have hlt : v < 2 ^ (60 * L + 201) := by
        dsimp only [valBound] at hv
        have h1 : 2 ^ (60 * L + 201) = 2 * 2 ^ (60 * L + 200) := by rw [show 60 * L + 201 = (60 * L + 200) + 1 by omega, pow_succ]; ring
        have h2 : 1 ≤ 2 ^ (60 * L + 200) := Nat.one_le_two_pow
        clear * - hv h1 h2; omega
      have hb := bitsOfNat_length_le_of_lt_two_pow hlt
      simp only [pBits, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      clear * - hb; omega)
    (fun L xs st hlen hlt hr0 _ hout hmem _ => by
      set V := valBound L
      set M_mem := pMem.eval L
      have hM_eq : M_mem = 40 * L + 120 := by dsimp only [M_mem, pMem]; simp
      have hS_eq : pSteps.eval L = 2000 * L + 2500 := by dsimp only [pSteps]; simp
      have hL_pow : L < 2 ^ L := Nat.lt_two_pow_self
      have hV10 : 1024 * 2 ^ (60 * L + 190) = V := by
        dsimp only [V, valBound]; rw [show (1024 : ℕ) = 2 ^ 10 by decide, ← pow_add, show 10 + (60 * L + 190) = 60 * L + 200 by omega]
      have hB200 : 1 ≤ 2 ^ (60 * L + 190) := Nat.one_le_two_pow
      have hxs_le_pow : ∀ i (hi : i < xs.length), xs[i]'hi ≤ 2 ^ L := fun i hi => le_of_lt (hlt _ (List.getElem_mem hi))
      have hV_xs : ∀ i (hi : i < xs.length), xs[i]'hi ≤ V := fun i hi =>
        le_trans (hxs_le_pow i hi) (le_trans (hpow2 (by omega : L ≤ 60 * L + 190)) (by clear * - hV10 hB200; omega))
      have hV_len : 6 + 6 * xs.length + 10 ≤ V := by
        have h1 : 2 ^ L ≤ 2 ^ (60 * L + 190) := hpow2 (by omega)
        clear * - hlen hL_pow h1 hV10 hB200; omega
      have hV_hdr : 6 ≤ xs.length → 6 + 2 * (xs[0]?.getD 0) + 3 * (xs[1]?.getD 0) + 10 ≤ V := fun h6 => by
        have h0 : xs[0]?.getD 0 ≤ 2 ^ L := by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hxs_le_pow 0 (by omega)
        have h1 : xs[1]?.getD 0 ≤ 2 ^ L := by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hxs_le_pow 1 (by omega)
        have h2 : 2 ^ L ≤ 2 ^ (60 * L + 190) := hpow2 (by omega)
        clear * - h0 h1 h2 hV10 hB200; omega
      obtain ⟨s0b, hs0b_eq, hs0b_o, hs0b_m, hs0b_s, hs0b_u⟩ := exists_setReg st 14 0
      have hp0b := imp_assign_step (dst := 14) (e := .const 0) (V := V) (M := M_mem) hs0b_eq rfl (by simp [RExpr.maxVal])
      have hs0b_r0 : s0b.regs 0 = xs.length := (hs0b_u 0 (ne_of_beq_false rfl)).trans hr0
      have hs0b_m' : s0b.mem = st.mem := hs0b_m
      have hs0b_o' : s0b.out = [] := hs0b_o.trans hout
      obtain ⟨s1, hs1_run, hs1_o, hs1_m, hs1_r0, hs1_r14, hs1_val⟩ :=
        starGridValidateBImp_run (V := V) (M := M_mem) hs0b_r0 hs0b_s (fun i hi => by rw [hs0b_m']; exact hmem i hi) hV_xs hV_len hV_hdr
      cases hdec : natListToStarGridInt? xs with
      | none =>
        rw [hdec] at hs1_val
        have hflat_nil : forkStepFlat xs = [] := by unfold forkStepFlat; rw [hdec]
        obtain ⟨s1b, hs1b_eq, hs1b_o, _, hs1b_s, hs1b_u⟩ := exists_setReg s1 13 0
        have hp1b := imp_assign_step (dst := 13) (e := .const 0) (V := V) (M := M_mem) hs1b_eq rfl (by simp [RExpr.maxVal])
        have hif := BImp.Run.ifNz_false (c := .reg 1)
          (t := bSeq [forkSetupScratchBImp, forkScanEdgesBImp, forkFlushPendBImp, forkHeaderBImp, forkSitesBImp, forkEdgesBImp])
          (by simp [RExpr.eval, hs1_val]) (by simp [RExpr.maxVal, hs1_val]) hp1b
        have hfull : forkStepBImp.Run st s1b (pSteps.eval L) V M_mem :=
          (hp0b.seq (hs1_run.seq (hif.seq (BImp.Run.skip _ V M_mem)))).mono (by simp only [RExpr.steps]; clear * - hlen hS_eq; omega) le_rfl le_rfl
        refine ⟨s1b, hfull, hs1b_o.trans (hs1_o.trans hs0b_o'),
          by rw [hs1b_u 14 (ne_of_beq_false rfl), hs1_r14, hflat_nil]; rfl,
          by simp [hflat_nil, hs1b_s], by simp [hflat_nil, hs1b_s], by simp [hflat_nil],
          fun j hj => by rw [hflat_nil] at hj; simp at hj⟩
      | some G =>
        rw [hdec] at hs1_val
        rcases hs1_val with ⟨hs1_r1, hs1_r2, hs1_r3, hs1_r4⟩
        have hflat_eq : forkStepFlat xs = starGridIntToNatList (forkStepStruct G) := by unfold forkStepFlat; rw [hdec]
        obtain ⟨h6, hlenG, hnh, _, _, hcs_eq, ha_eq, hb_eq, _, hsites_eq, hedges_eq, _⟩ := natListToStarGridInt?_eq_some hdec
        set N := G.N; set E := G.edges.length; set nHub := G.nHub
        set keep := (forkPairScan nHub G.edges).1; set pairs := (forkPairScan nHub G.edges).2
        set Klen := keep.length; set M := pairs.length
        set W := dimerW G.constShift G.edges; set s0 := dimerS0 M W
        have hKM_eq : Klen + 2 * M = E := by
          have h1 := (forkPairScan_spec nHub G.edges).1.length_eq
          have hfm : ∀ l : List (ℕ × ℕ × ℤ × ℕ × ℤ), (l.flatMap fun pr => [(pr.1, pr.2.1, pr.2.2.1), (pr.1, pr.2.2.2.1, pr.2.2.2.2)]).length = 2 * l.length := fun l => by
            induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
          rw [List.length_append, hfm] at h1; exact h1
        have hlen_NE : 2 * N + 3 * E ≤ L := by clear * - hlenG hlen; omega
        -- Exponential bounds on W, s0, V_in = 2^L
        have hW_pow : W ≤ 2 ^ (2 * L + 2) := by
          have hcs_lt : G.constShift.natAbs < 2 ^ L := by
            have h1 := hlt _ (List.getElem_mem (show 2 < xs.length by clear * - h6; omega))
            have h2 : G.constShift.natAbs = xs[2]?.getD 0 / 2 := by rw [← decZ_natAbs_eq_div2, hcs_eq]
            rw [List.getElem?_eq_getElem (by clear * - h6; omega), Option.getD_some] at h2; clear * - h1 h2; omega
          have he_sum_le : (G.edges.map fun e => e.2.2.natAbs).sum ≤ E * 2 ^ L := by
            have h1 : ∀ e ∈ G.edges, e.2.2.natAbs ≤ 2 ^ L := fun e he => by
              rw [hedges_eq] at he; rcases List.mem_map.mp he with ⟨j, hj, rfl⟩
              have hjE := List.mem_range.mp hj
              have hidx : 6 + 2 * N + 3 * j + 2 < xs.length := by clear * - hlenG hjE; omega
              have hx := hlt _ (List.getElem_mem hidx)
              rw [decZ_natAbs_eq_div2, List.getElem?_eq_getElem hidx, Option.getD_some]; clear * - hx; omega
            simpa [E] using List.sum_le_card_nsmul (G.edges.map fun e => e.2.2.natAbs) (2 ^ L)
              (fun x hx => by rcases List.mem_map.mp hx with ⟨e, he, rfl⟩; exact h1 e he)
          have h1L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
          have hEL : E + 2 ≤ 2 ^ (L + 2) := by
            have h1 : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
            clear * - hlen_NE hL_pow h1L h1; omega
          have hmul : (E + 2) * 2 ^ L ≤ 2 ^ (2 * L + 2) := by
            have := Nat.mul_le_mul_right (2 ^ L) hEL
            rw [← pow_add, show L + 2 + L = 2 * L + 2 by omega] at this; exact this
          have hW_le : W ≤ (E + 2) * 2 ^ L := by
            have h2 : (E + 2) * 2 ^ L = E * 2 ^ L + 2 ^ L + 2 ^ L := by ring
            dsimp only [W, dimerW]; clear * - hcs_lt he_sum_le h1L h2; omega
          exact le_trans hW_le hmul
        have hs0_pow : s0 ≤ 2 ^ (18 * L + 80) := by
          have h1L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
          have hM1 : M + 1 ≤ 2 ^ (L + 1) := by
            have h1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_add]; ring
            clear * - hKM_eq hlen_NE hL_pow h1L h1; omega
          have hΛ : 100 * (M + 1) * W * W + 1 ≤ 2 ^ (6 * L + 20) := by
            have h1 : 100 * (M + 1) * W * W ≤ 128 * 2 ^ (L + 1) * 2 ^ (2 * L + 2) * 2 ^ (2 * L + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by decide) hM1) hW_pow) hW_pow
            have h2 : 128 * 2 ^ (L + 1) * 2 ^ (2 * L + 2) * 2 ^ (2 * L + 2) = 2 ^ (5 * L + 12) := by
              rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_add, ← pow_add, ← pow_add, show 7 + (L + 1) + (2 * L + 2) + (2 * L + 2) = 5 * L + 12 by omega]
            have h3 : 2 ^ (5 * L + 12) ≤ 2 ^ (6 * L + 19) := hpow2 (by omega)
            have h4 : 2 ^ (6 * L + 20) = 2 ^ (6 * L + 19) * 2 := by rw [show 6 * L + 20 = (6 * L + 19) + 1 by omega, pow_succ]
            have h5 : 1 ≤ 2 ^ (6 * L + 19) := Nat.one_le_two_pow
            clear * - h1 h2 h3 h4 h5; omega
          have hpow := Nat.pow_le_pow_left hΛ 3
          rw [← pow_mul, show (6 * L + 20) * 3 = 18 * L + 60 by omega] at hpow
          have h400_le : 400 ≤ 2 ^ 20 := le_trans (by decide : 400 ≤ 2 ^ 9) (hpow2 (by omega))
          have h4 : 400 * 2 ^ (18 * L + 60) ≤ 2 ^ (18 * L + 80) := by
            have := Nat.mul_le_mul_right (2 ^ (18 * L + 60)) h400_le
            rw [← pow_add, show 20 + (18 * L + 60) = 18 * L + 80 by omega] at this; exact this
          have hassoc : s0 = 400 * (100 * (M + 1) * W * W + 1) ^ 3 := by dsimp only [s0, dimerS0]; ring
          rw [hassoc]; exact le_trans (Nat.mul_le_mul_left 400 hpow) h4
        have ha_lt : G.alpha.natAbs < 2 ^ L := by
          have h1 := hlt _ (List.getElem_mem (show 3 < xs.length by clear * - h6; omega))
          have h2 : G.alpha.natAbs = xs[3]?.getD 0 / 2 := by rw [← decZ_natAbs_eq_div2, ha_eq]
          rw [List.getElem?_eq_getElem (by clear * - h6; omega), Option.getD_some] at h2; clear * - h1 h2; omega
        have hb_lt : G.beta.natAbs < 2 ^ L := by
          have h1 := hlt _ (List.getElem_mem (show 4 < xs.length by clear * - h6; omega))
          have h2 : G.beta.natAbs = xs[4]?.getD 0 / 2 := by rw [← decZ_natAbs_eq_div2, hb_eq]
          rw [List.getElem?_eq_getElem (by clear * - h6; omega), Option.getD_some] at h2; clear * - h1 h2; omega
        have hV_nh : nHub ≤ 2 ^ L := by clear * - hnh hlen_NE hL_pow; omega
        have houtBase_le : xs.length + 10 + 3 * nHub + 8 * E ≤ 10 * L + 10 := by clear * - hlen hnh hlen_NE; omega
        have hV_scratch : 2 ^ L + xs.length + 10 + 3 * nHub + 8 * E + 20 ≤ V := by
          have h1 : 2 ^ L ≤ 2 ^ (60 * L + 190) := hpow2 (by omega)
          clear * - h1 houtBase_le hL_pow hV10 hB200; omega
        have hM_scratch : xs.length + 10 + 3 * nHub + 8 * E + 20 ≤ M_mem := by clear * - houtBase_le hM_eq; omega
        -- Run Phase 1..6!
        obtain ⟨s2, hs2_run, hs2_o, hs2_r0, hs2_r2, hs2_r3, _, hs2_r13, hs2_r14,
          hs2_in, hs2_m0, hs2_m1, hs2_m2, hs2_m6, hs2_m7, hs2_m8, hs2_p⟩ :=
          forkSetupScratchBImp_run (V := V) (M := M_mem) hs1_r0 hs1_r2 hs1_r3 hs1_r4 hs1_r14
            (by have h2L1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow; clear * - hV_scratch h2L1; omega) hM_scratch
        have hs2_mem0 : forkScanMemInv xs G (2 ^ L) s2 (fun _ => none) [] [] :=
          ⟨fun i hi => (hs2_in i hi).trans (by rw [hs1_m, hs0b_m']; exact hmem i hi),
           hs2_m0, hs2_m1, hs2_m2, hs2_m6, hs2_m7, hs2_m8, hs2_p, fun i hi => by simp at hi, fun j hj => by simp at hj⟩
        have hs2_r13' : s2.regs 13 = xs.length + 10 + 3 * nHub + 8 * E := by rw [hs2_r13]; clear * -; omega
        obtain ⟨s3, hs3_run, hs3_o, hs3_r0, hs3_r2, hs3_r3, hs3_r13, hs3_r14, hs3_mi⟩ :=
          forkScanEdgesBImp_run (V_in := 2 ^ L) (V := V) (M := M_mem) hdec hxs_le_pow
            hs2_r0 hs2_r2 hs2_r3 hs2_r13' hs2_r14 hs2_mem0 hV_scratch hM_scratch
        obtain ⟨s4, hs4_run, hs4_o, hs4_r0, hs4_r2, hs4_r3, hs4_r13, _, hs4_mi⟩ :=
          forkFlushPendBImp_run (V_in := 2 ^ L) (V := V) (M := M_mem)
            hs3_r0 hs3_r2 hs3_r3 hs3_r13 hs3_r14 hs3_mi hV_nh hV_scratch hM_scratch
        have hV_hdr4 : 40 * s0 ^ 2 * (E + 1) + 40 * W ^ 2 + 20 * G.alpha.natAbs + 20 * G.beta.natAbs +
            20 * 2 ^ L + 20 * (xs.length + 10 + 3 * nHub + 8 * E) + 200 ≤ V := by
          have h1L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
          have hE1 : E + 1 ≤ 2 ^ (L + 1) := by
            have h1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
            have hEL : E ≤ L := by clear * - hlen_NE; omega
            clear * - hEL hL_pow h1L h1; omega
          have hs02 : s0 ^ 2 ≤ 2 ^ (36 * L + 160) := by
            have := Nat.pow_le_pow_left hs0_pow 2; rw [← pow_mul, show (18 * L + 80) * 2 = 36 * L + 160 by omega] at this; exact this
          have h1 : 40 * s0 ^ 2 * (E + 1) ≤ 2 ^ (37 * L + 170) := by
            have := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 40 ≤ 2 ^ 9) hs02) hE1
            rw [← pow_add, ← pow_add, show 9 + (36 * L + 160) + (L + 1) = 37 * L + 170 by omega] at this; exact this
          have h2 : 40 * W ^ 2 ≤ 2 ^ (4 * L + 15) := by
            have hW2 := Nat.pow_le_pow_left hW_pow 2; rw [← pow_mul] at hW2
            have := Nat.mul_le_mul (by decide : 40 ≤ 2 ^ 11) hW2
            rw [← pow_add, show 11 + (2 * L + 2) * 2 = 4 * L + 15 by omega] at this; exact this
          have hp1 : 2 ^ (37 * L + 170) ≤ 2 ^ (60 * L + 190) := hpow2 (by omega)
          have hp2 : 2 ^ (4 * L + 15) ≤ 2 ^ (60 * L + 190) := hpow2 (by omega)
          have hp3 : 2 ^ L ≤ 2 ^ (60 * L + 190) := hpow2 (by omega)
          clear * - h1 h2 hp1 hp2 hp3 hV10 hB200 ha_lt hb_lt houtBase_le hL_pow; omega
        obtain ⟨s5, hs5_run, hs5_o, hs5_r0, hs5_r2, hs5_r3, hs5_r13, hs5_r14, hs5_mi, _, hs5_m4, hs5_m5, hs5_out⟩ :=
          forkHeaderBImp_run (V_in := 2 ^ L) (V := V) (M_mem := M_mem) hdec
            hs4_r0 hs4_r2 hs4_r3 hs4_r13 hs4_mi (by dsimp only; exact hV_hdr4) hM_scratch
        set hdr : List ℕ := [N + 2 * M, Klen + 5 * M, encZ (forkStepStruct G).constShift, encZ (forkStepStruct G).alpha, encZ (forkStepStruct G).beta, nHub]
        have hV_sites : 20 * 2 ^ L + 20 * (xs.length + 10 + 3 * nHub + 8 * E + hdr.length + 2 * N + 4 * E) + 100 ≤ V := by
          have hp3 : 2 ^ L ≤ 2 ^ (60 * L + 190) := hpow2 (by omega)
          simp only [hdr, List.length_cons, List.length_nil]
          clear * - hp3 hV10 hB200 houtBase_le hlen_NE hL_pow; omega
        have hM_sites : xs.length + 10 + 3 * nHub + 8 * E + hdr.length + 2 * N + 4 * E + 20 ≤ M_mem := by
          simp only [hdr, List.length_cons, List.length_nil]; clear * - houtBase_le hlen_NE hM_eq; omega
        obtain ⟨s6, hs6_run, hs6_o, hs6_r0, hs6_r2, hs6_r3, hs6_r13, hs6_r14, hs6_lt, hs6_out⟩ :=
          forkSitesBImp_run (acc := hdr) (V_in := 2 ^ L) (V := V) (M_mem := M_mem) hdec hxs_le_pow
            hs5_r0 hs5_r2 hs5_r3 hs5_r13 (by simpa [hdr] using hs5_r14) hs5_mi hs5_out hV_sites hM_sites
        -- Preserve `forkScanMemInv` and `mem[L0+4..5]` across `forkSitesBImp` via `hs6_lt`!
        have hs6_mi : forkScanMemInv xs G (2 ^ L) s6 (G.edges.foldl (forkPairStep nHub) (fun _ => none, [], [])).1 keep pairs := by
          have hs5' := hs5_mi; dsimp only [forkScanMemInv] at hs5'
          rcases hs5' with ⟨hm_xs, hm_nh, hm_kl, hm_pl, hm_bp, hm_bk, hm_bpr, hm_p, hm_k, hm_pr⟩
          refine ⟨fun i hi => (hs6_lt i (by clear * - hi; omega)).trans (hm_xs i hi),
            (hs6_lt xs.length (by clear * -; omega)).trans hm_nh,
            (hs6_lt (xs.length + 1) (by clear * -; omega)).trans hm_kl,
            (hs6_lt (xs.length + 2) (by clear * -; omega)).trans hm_pl,
            (hs6_lt (xs.length + 6) (by clear * -; omega)).trans hm_bp,
            (hs6_lt (xs.length + 7) (by clear * -; omega)).trans hm_bk,
            (hs6_lt (xs.length + 8) (by clear * -; omega)).trans hm_bpr,
            fun q hq => by
              have h1 := hm_p q hq
              have h0 := hs6_lt (xs.length + 10 + 3 * q) (by clear * - hq; omega)
              have h1' := hs6_lt (xs.length + 10 + 3 * q + 1) (by clear * - hq; omega)
              have h2 := hs6_lt (xs.length + 10 + 3 * q + 2) (by clear * - hq; omega)
              cases hpq : (G.edges.foldl (forkPairStep nHub) (fun _ => none, [], [])).1 q with
              | none => rw [hpq] at h1; exact h0.trans h1
              | some vw => rw [hpq] at h1; rcases vw with ⟨v', w'⟩; rw [h0, h1', h2]; exact h1,
            fun i hi => by
              have hiE : i < E := by clear * - hi hKM_eq; omega
              have h0 := hs6_lt (xs.length + 10 + 3 * nHub + 3 * i) (by clear * - hiE; omega)
              have h1 := hs6_lt (xs.length + 10 + 3 * nHub + 3 * i + 1) (by clear * - hiE; omega)
              have h2 := hs6_lt (xs.length + 10 + 3 * nHub + 3 * i + 2) (by clear * - hiE; omega)
              rw [h0, h1, h2]; exact hm_k i hi,
            fun j hj => by
              have hjE : j < E := by clear * - hj hKM_eq; omega
              have h0 := hs6_lt (xs.length + 10 + 3 * nHub + 3 * E + 5 * j) (by clear * - hjE; omega)
              have h1 := hs6_lt (xs.length + 10 + 3 * nHub + 3 * E + 5 * j + 1) (by clear * - hjE; omega)
              have h2 := hs6_lt (xs.length + 10 + 3 * nHub + 3 * E + 5 * j + 2) (by clear * - hjE; omega)
              have h3 := hs6_lt (xs.length + 10 + 3 * nHub + 3 * E + 5 * j + 3) (by clear * - hjE; omega)
              have h4 := hs6_lt (xs.length + 10 + 3 * nHub + 3 * E + 5 * j + 4) (by clear * - hjE; omega)
              rw [h0, h1, h2, h3, h4]; exact hm_pr j hj⟩
        set sitesSeg := (forkStepStruct G).sites.flatMap fun p => [encZ p.1, encZ p.2]
        have hsitesSeg_len : sitesSeg.length = 2 * N + 4 * M := by
          have hflat2 : ∀ l : List Point, (l.flatMap fun p => [encZ p.1, encZ p.2]).length = 2 * l.length := fun l => by
            induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
          have hflatP : ∀ l : List (ℕ × ℕ × ℤ × ℕ × ℤ),
              (l.flatMap fun pr => let p0 := G.sites[pr.2.1]?.getD (0, 0); [(5 * p0.1 + 1, 5 * p0.2), (5 * p0.1 + 2, 5 * p0.2)]).length = 2 * l.length := fun l => by
            induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
          have hslen : G.sites.length = N := by rw [hsites_eq]; simp [N]
          dsimp only [sitesSeg, forkStepStruct]; rw [hflat2, List.length_append, List.length_map, hslen, hflatP]; dsimp only [M]; ring
        have hV_edges : 20 * 2 ^ L * 2 ^ L + 20 * s0 * 2 ^ L + 20 * s0 * s0 +
            20 * (xs.length + 10 + 3 * nHub + 8 * E + (hdr ++ sitesSeg).length + 18 * E) + 100 ≤ V := by
          have h2L2 : 20 * 2 ^ L * 2 ^ L ≤ 2 ^ (2 * L + 8) := by
            have := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 20 ≤ 2 ^ 8) (le_refl (2 ^ L))) (le_refl (2 ^ L))
            rw [← pow_add, ← pow_add, show 8 + L + L = 2 * L + 8 by omega] at this; exact this
          have hs0L : 20 * s0 * 2 ^ L ≤ 2 ^ (19 * L + 88) := by
            have := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 20 ≤ 2 ^ 8) hs0_pow) (le_refl (2 ^ L))
            rw [← pow_add, ← pow_add, show 8 + (18 * L + 80) + L = 19 * L + 88 by omega] at this; exact this
          have hs02 : 20 * s0 * s0 ≤ 2 ^ (36 * L + 168) := by
            have := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 20 ≤ 2 ^ 8) hs0_pow) hs0_pow
            rw [← pow_add, ← pow_add, show 8 + (18 * L + 80) + (18 * L + 80) = 36 * L + 168 by omega] at this; exact this
          have hp1 : 2 ^ (2 * L + 8) ≤ 2 ^ (60 * L + 190) := hpow2 (by omega)
          have hp2 : 2 ^ (19 * L + 88) ≤ 2 ^ (60 * L + 190) := hpow2 (by omega)
          have hp3 : 2 ^ (36 * L + 168) ≤ 2 ^ (60 * L + 190) := hpow2 (by omega)
          have hp4 : 2 ^ L ≤ 2 ^ (60 * L + 190) := hpow2 (by omega)
          simp only [List.length_append, hsitesSeg_len, hdr, List.length_cons, List.length_nil]
          clear * - h2L2 hs0L hs02 hp1 hp2 hp3 hp4 hV10 hB200 houtBase_le hlen_NE hKM_eq hL_pow; omega
        have hM_edges : xs.length + 10 + 3 * nHub + 8 * E + (hdr ++ sitesSeg).length + 18 * E + 20 ≤ M_mem := by
          simp only [List.length_append, hsitesSeg_len, hdr, List.length_cons, List.length_nil]
          clear * - houtBase_le hlen_NE hKM_eq hM_eq; omega
        obtain ⟨s7, hs7_run, hs7_o, hs7_r13, hs7_r14, hs7_out⟩ :=
          forkEdgesBImp_run (acc := hdr ++ sitesSeg) (V_in := 2 ^ L) (V := V) (M_mem := M_mem) hdec
            hs6_r0 hs6_r2 hs6_r3 hs6_r13 hs6_r14 hs6_mi
            ((hs6_lt (xs.length + 4) (by clear * -; omega)).trans hs5_m4)
            ((hs6_lt (xs.length + 5) (by clear * -; omega)).trans hs5_m5)
            hs6_out (by dsimp only; exact hV_edges) hM_edges
        have hout_list_eq : (hdr ++ sitesSeg) ++ ((forkStepStruct G).edges.flatMap fun e => [e.1, e.2.1, encZ e.2.2]) =
            forkStepFlat xs := by
          rw [hflat_eq]; unfold starGridIntToNatList
          have he_len' : (forkStepStruct G).edges.length = Klen + 5 * M := by
            have h5 : ∀ l : List ℕ, (l.flatMap fun k =>
              let pr := pairs[k]?.getD (0, 0, 0, 0, 0)
              [(pr.2.1, pr.2.2.2.1, 4 * pr.2.2.1 * pr.2.2.2.2),
               (pr.2.1, N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.1),
               (pr.2.2.2.1, N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.2.2),
               (pr.1, N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)),
               (N + 2 * k, N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))]).length = 5 * l.length := fun l => by
              induction l with | nil => simp | cons _ tl ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
            dsimp only [forkStepStruct]; rw [List.length_append, List.length_map, h5, List.length_range]
          simp only [he_len', List.append_assoc]; rfl
        have hlen_out : (forkStepFlat xs).length ≤ 6 + 2 * N + 19 * E := by
          have he_flat : ((forkStepStruct G).edges.flatMap fun e => [e.1, e.2.1, encZ e.2.2]).length = 3 * (Klen + 5 * M) := by
            have h3 : ∀ l : List (ℕ × ℕ × ℤ), (l.flatMap fun e => [e.1, e.2.1, encZ e.2.2]).length = 3 * l.length := fun l => by
              induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
            have h5 : ∀ l : List ℕ, (l.flatMap fun k =>
              let pr := pairs[k]?.getD (0, 0, 0, 0, 0)
              [(pr.2.1, pr.2.2.2.1, 4 * pr.2.2.1 * pr.2.2.2.2),
               (pr.2.1, N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.1),
               (pr.2.2.2.1, N + 2 * k, ((4 * s0 : ℕ) : ℤ) * pr.2.2.2.2),
               (pr.1, N + 2 * k + 1, ((4 * s0 : ℕ) : ℤ)),
               (N + 2 * k, N + 2 * k + 1, ((2 * s0 * s0 : ℕ) : ℤ))]).length = 5 * l.length := fun l => by
              induction l with | nil => simp | cons _ tl ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
            rw [h3]; dsimp only [forkStepStruct]; rw [List.length_append, List.length_map, h5, List.length_range]
          rw [← hout_list_eq, List.length_append, List.length_append, hsitesSeg_len, he_flat]
          simp only [hdr, List.length_cons, List.length_nil]; clear * - hKM_eq; omega
        have hif := BImp.Run.ifNz_true (c := .reg 1) (e := .assign 13 (.const 0))
          (by simp [RExpr.eval, hs1_r1]) (by simp [RExpr.maxVal, hs1_r1]; clear * - hV10 hB200; omega)
          (hs2_run.seq (hs3_run.seq (hs4_run.seq (hs5_run.seq (hs6_run.seq (hs7_run.seq (BImp.Run.skip _ V M_mem)))))))
        have hfull : forkStepBImp.Run st s7 (pSteps.eval L) V M_mem :=
          (hp0b.seq (hs1_run.seq (hif.seq (BImp.Run.skip _ V M_mem)))).mono
            (by simp only [RExpr.steps]
                have hM_f : (G.edges.foldl (forkPairStep G.nHub) (fun _ => none, [], [])).2.2.reverse.length = M := rfl
                have hK_f : ((G.edges.foldl (forkPairStep G.nHub) (fun _ => none, [], [])).2.1.reverse ++
                  (List.range G.nHub).filterMap (fun q => ((G.edges.foldl (forkPairStep G.nHub) (fun _ => none, [], [])).1 q).map fun vw => (q, vw.1, vw.2))).length = Klen := rfl
                rw [hM_f, hK_f]
                clear * - hlen hlen_NE hnh hKM_eq hS_eq; omega) le_rfl le_rfl
        refine ⟨s7, hfull, hs7_o.trans (hs6_o.trans (hs5_o.trans (hs4_o.trans (hs3_o.trans (hs2_o.trans (hs1_o.trans hs0b_o')))))),
          by rw [hs7_r14, hout_list_eq],
          by rw [hs7_r13]; have hp4 : 2 ^ L ≤ 2 ^ (60 * L + 190) := hpow2 (by omega); clear * - houtBase_le hlen_out hlen_NE hp4 hL_pow hV10 hB200; omega,
          by rw [hs7_r13]; clear * - houtBase_le hlen_out hlen_NE hM_eq; omega,
          by clear * - hlen_out hlen_NE hS_eq; omega,
          fun j hj => by simpa only [← hout_list_eq] using hs7_out j (by rwa [hout_list_eq])⟩)

/-- **STAGE 7 POLYNOMIAL-TIME COMPUTABILITY**: `stage7Flat R = forkStepFlat^[deg3Rounds R] ∘ starSplitFlat R`
    is TM2 polynomial-time computable for every fixed constant `R : ℕ`! -/
theorem stage7Flat_polyTimeComputable (R : ℕ) :
    PolyTimeComputable (liftNatListFn (stage7Flat R)) := by
  unfold stage7Flat
  by_cases h0 : deg3Rounds R = 0
  · rw [h0, Function.iterate_zero]
    exact starSplitFlat_polyTimeComputable R
  · exact liftNatListFn_comp_polyTimeComputable (starSplitFlat_polyTimeComputable R)
      (liftNatListFn_iterate_polyTimeComputable forkStepFlat_polyTimeComputable (deg3Rounds R) (Nat.pos_of_ne_zero h0))


end Stage7to10

end QMC.QMA
